import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2471332 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139650862661696) (lf 155653) (lf 155653)) (lf 12013854883) (lf 141300197630113) (lf 16040927409)) (node (lf 385055) (lf 22542605918217) (lf 6107619411) (lf 9408965512754617893054)) (node (lf 10256632915856673923090) (lf 8781505959783715651750) (lf 191321466421276) (lf 3293515)) (node (lf 4228112407) (lf 100617327796375) (lf 1044961022799544484) (lf 105563585773596))) (node (node (node (lf 1409359877) (lf 14362001487) (lf 1409359877) (lf 1409359877)) (lf 29140078338053) (lf 13758931077) (lf 679987)) (node (lf 3288473609) (lf 1044931881915957412) (lf 52232641470487) (lf 3178761)) (node (lf 18143619768341) (lf 12953460911) (lf 123710025162911) (lf 3228003)) (node (lf 18144022470681) (lf 106115557138589) (lf 1908841) (lf 11274936360))) (node (node (node (lf 1122313) (lf 139653010145376) (lf 1122313) (lf 1122313)) (lf 125905424130181) (lf 876623) (lf 974935)) (node (lf 7674638256168252833928) (lf 128654538793122) (lf 9076798001593970114710) (lf 3227927)) (node (lf 972865490711134344) (lf 3557187603) (lf 141302345441489) (lf 11543830572)) (node (lf 87046200935750735069642768) (lf 69823350956063) (lf 1925227) (lf 125355869110316))) (node (node (lf 756683911430455428) (lf 10847144907794660253730) (lf 647239) (lf 139654822969562)) (node (lf 29138736029715) (lf 4228259887) (lf 123159866687640) (lf 3309867)) (node (lf 2214830101) (lf 3557064724) (lf 15504023779) (lf 98966247473176)) (node (lf 123708011454617) (lf 1144019871287591070) (lf 1957999) (lf 12214403126)))) (node (node (node (node (lf 1106053) (lf 14362894422) (lf 1106053) (lf 1106053)) (lf 1351717) (lf 9445602264933595480224) (lf 17248886961)) (node (lf 1187975) (lf 3837138962656239321096) (lf 1761491) (lf 17248821441)) (node (lf 118207768879251) (lf 35737416622121) (lf 69825498701911) (lf 3162451)) (node (lf 10805829787) (lf 855784546461073558) (lf 61029808136231) (lf 13892812828))) (node (node (node (lf 4630683653) (lf 15301640271) (lf 4630683653) (lf 4630683653)) (lf 88255274414894044026257412) (lf 56630687899719) (lf 2023635)) (node (lf 5436219409) (lf 1044931881915941000) (lf 4353854988144777773078) (lf 3195149)) (node (lf 18143619751945) (lf 106114751766673) (lf 140202699579551) (lf 3211631)) (node (lf 53330676293663) (lf 105565801316508) (lf 7047274569) (lf 125355600674856))) (node (node (lf 22541666230281) (lf 125906229436549) (lf 1794253) (lf 8523800631)) (node (lf 3422724115) (lf 3020251173) (lf 53332287348761) (lf 3244315)) (node (lf 6107144219) (lf 417827) (lf 1013431976446263456) (lf 1597575)) (node (lf 123705863954589) (lf 8523341871) (lf 7449960547) (lf 105565196386356))) (node (node (lf 95117487743109) (lf 127004935774371) (lf 1695943) (lf 69826908110910)) (node (lf 29138736029701) (lf 4228243495) (lf 745499) (lf 3309873)) (node (lf 103364831715482) (lf 12148162724) (lf 15504007331) (lf 10201137176)) (node (lf 8265006124671624773776) (lf 4362584112) (lf 13503584176538449985582) (lf 123157516910646)))) (node (node (node (node (lf 1204359) (lf 17047249022) (lf 1204359) (lf 1204359)) (lf 29140078338083) (lf 1630403) (lf 130857454665904)) (node (lf 1302663) (lf 97318121824421) (lf 14430134419) (lf 3195139)) (node (lf 100615985488019) (lf 35737416572945) (lf 69825364418591) (lf 3178845)) (node (lf 10671579287) (lf 1107989974220062870) (lf 4353927054535982366758) (lf 126454307012636))) (node (node (node (lf 11074117765) (lf 17046683727) (lf 11074117765) (lf 11074117765)) (lf 99517413499043) (lf 1035941177349128326) (lf 2056371)) (node (lf 11879456909) (lf 7181017131) (lf 122610110881943) (lf 3260687)) (node (lf 396334361072533512) (lf 12953460905) (lf 1843297) (lf 3309935)) (node (lf 35736342732817) (lf 4362592311) (lf 7047258153) (lf 100067101294636))) (node (node (lf 9740061028098951421956) (lf 30239321546787) (lf 1794243) (lf 17114783975)) (node (lf 5570224147) (lf 103915728511141) (lf 6510288969) (lf 3178789)) (node (lf 120407060603027) (lf 12148170899) (lf 1153045214162190496) (lf 14362402902)) (node (lf 88521223381137) (lf 106115691372719) (lf 15772442795) (lf 13893009460))) (node (node (lf 95118293049477) (lf 100617059360931) (lf 53331750363153) (lf 140204578824415)) (node (lf 1237015) (lf 11879702695) (lf 14967070875) (lf 3342661)) (node (lf 1302559) (lf 34638307680279) (lf 6778806309) (lf 123155503644696)) (node (lf 3422855203) (lf 4362469408) (lf 17114718439) (lf 13087801408)))) (node (node (node (node (lf 1597603) (lf 15033172040) (lf 1597603) (lf 1597603)) (lf 55528357437477) (lf 55530236715013) (lf 974947)) (node (lf 1695919) (lf 97318121808009) (lf 1720516) (lf 3285391)) (node (lf 7895918115861830975622) (lf 106114751783085) (lf 123710025195735) (lf 3244383)) (node (lf 14966579351) (lf 4161093658) (lf 8781695141208057757862) (lf 100066832859176))) (node (node (node (lf 1122439) (lf 126458199326806) (lf 1122439) (lf 1122439)) (lf 95119098552453) (lf 3837319124235667931144) (lf 1126035161941164210)) (node (lf 14026940553) (lf 129204227498147) (lf 8191327264458147414166) (lf 3195157)) (node (lf 87971199107208) (lf 1466419) (lf 436900846807679008) (lf 3219847)) (node (lf 53328528744465) (lf 35738356211759) (lf 128108608659625) (lf 11543371820))) (node (node (lf 92918464454789) (lf 56628540153895) (lf 14027432133) (lf 16577781943)) (node (lf 12013756563) (lf 846773498580074636) (lf 15101272279) (lf 3227943)) (node (lf 1286173) (lf 29140480991253) (lf 6778806307) (lf 17046757502)) (node (lf 123705863938193) (lf 140200686117023) (lf 7181475885) (lf 126455917625396))) (node (node (lf 918828891648401540) (lf 8486285992611741450374) (lf 14027432081) (lf 9445881521099734106302)) (node (lf 47830836387863) (lf 16040452267) (lf 794715) (lf 3162443)) (node (lf 6375612447) (lf 531458844581576742) (lf 125909316706469) (lf 92369446043676)) (node (lf 11208532131) (lf 141300197744817) (lf 140203773452463) (lf 117660629778496))))) (node (node (node (node (node (lf 286725) (lf 1597512) (lf 286725) (lf 286725)) (lf 15235080355) (lf 869299194305052832) (lf 17248936113)) (node (lf 647199) (lf 26940786663433) (lf 5839151123) (lf 17249067233)) (node (lf 10256777031044749778962) (lf 1450033) (lf 1826911) (lf 3342667)) (node (lf 6375596055) (lf 105015642742935) (lf 125909249589412) (lf 13087506460))) (node (node (node (lf 2483101701) (lf 14362992726) (lf 2483101701) (lf 2483101701)) (lf 55528894341157) (lf 15369543813) (lf 64877763379250)) (node (lf 5435957257) (lf 8560081976655523119240) (lf 47834326425623) (lf 3211529)) (node (lf 13745439023113) (lf 106114751766697) (lf 140202833862815) (lf 3309923)) (node (lf 35736342749213) (lf 106115557073053) (lf 7047274597) (lf 13892911144))) (node (node (node (lf 22541666164741) (lf 126459138850916) (lf 22541666164741) (lf 22541666164741)) (lf 99517413499013) (lf 876635) (lf 974903)) (node (lf 1204243) (lf 1417261) (lf 1777753) (lf 3277079)) (node (lf 118757994471560) (lf 450611) (lf 123709622460577) (lf 12080701492)) (node (lf 87046201075363972919820304) (lf 4228309039) (lf 909419) (lf 126455380754476))) (node (node (lf 1206980094371930116) (lf 10847144912193109418018) (lf 778319) (lf 2089087)) (node (lf 29139004465171) (lf 7449485359) (lf 1794139) (lf 3178801)) (node (lf 88521223397517) (lf 103915996995749) (lf 15772459235) (lf 100065759117336)) (node (lf 123708011454609) (lf 1144019320927797406) (lf 69826438324327) (lf 12214460470)))) (node (node (node (node (lf 1204357) (lf 15033983072) (lf 1204357) (lf 1204357)) (lf 24741763391523) (lf 1153027620231053472) (lf 15638077617)) (node (lf 1302673) (lf 468396903785332744) (lf 1794259) (lf 141304291655872)) (node (lf 100615985504407) (lf 35737416605737) (lf 53332690001951) (lf 3227987)) (node (lf 10805829783) (lf 1107989974220161190) (lf 4353927054535982596166) (lf 117658213859356))) (node (node (node (lf 4630814725) (lf 15302516836) (lf 4630814725) (lf 4630814725)) (lf 95119098552483) (lf 1468220762757857351) (lf 2023603)) (node (lf 2951695242168969035784) (lf 1400875) (lf 4353827965996922093590) (lf 3162383)) (node (lf 396334361072549908) (lf 12953460909) (lf 8265145767599913156766) (lf 3244399)) (node (lf 18143888220177) (lf 105565801250972) (lf 7047274537) (lf 126455112319016))) (node (node (lf 40133852274697) (lf 8412490009117514285188) (lf 1925325) (lf 7986798679)) (node (lf 5570207763) (lf 3288703013) (lf 5973401673) (lf 3326235)) (node (lf 10404368998033204142098) (lf 417811) (lf 1153045214564909216) (lf 1105992)) (node (lf 106113677910169) (lf 8523341855) (lf 7449960491) (lf 13087703092))) (node (node (lf 95118293082253) (lf 100617059377319) (lf 1827023) (lf 69826907979838)) (node (lf 29139004465157) (lf 7449468967) (lf 6376087579) (lf 3350935)) (node (lf 846764701413228684) (lf 103366241173668) (lf 15772442787) (lf 10201194520)) (node (lf 1335331) (lf 4362584096) (lf 16040943847) (lf 125356540198966)))) (node (node (node (node (lf 1335431) (lf 647240) (lf 1335431) (lf 1335431)) (lf 55528894275619) (lf 1728707) (lf 140753461969072)) (node (lf 1433735) (lf 92919941079177) (lf 14497235140) (lf 3227907)) (node (lf 118209782145171) (lf 11215841098488869093392) (lf 105784551419033653416149022) (lf 3277149)) (node (lf 12819095707) (lf 9076653868811560468630) (lf 4353927053985891008550) (lf 139648446742556))) (node (node (node (lf 13221601413) (lf 17047347326) (lf 13221601413) (lf 13221601413)) (lf 125905692565667) (lf 40136939708425) (lf 1859795)) (node (lf 14026940557) (lf 10994736874783114616866) (lf 119311441649815) (lf 3293455)) (node (lf 88520954929289) (lf 11879653521) (lf 6510338129) (lf 3342703)) (node (lf 53328528777233) (lf 4362592303) (lf 57731139051561) (lf 105564659515436))) (node (node (lf 9740205143287027277828) (lf 56627600613411) (lf 1925315) (lf 17114783959)) (node (lf 5570256915) (lf 846773498580123812) (lf 53332287234073) (lf 3227941)) (node (lf 120407194820755) (lf 12282388643) (lf 1859683) (lf 15033491552)) (node (lf 106113677893785) (lf 106115691372703) (lf 16846250155) (lf 117659824472116))) (node (node (lf 112710479093893) (lf 127005875298467) (lf 1513254010252492816) (lf 140204310257855)) (node (lf 30238247673875) (lf 12819243183) (lf 14698569883) (lf 3211591)) (node (lf 2214846491) (lf 30239992635415) (lf 7047258149) (lf 125354526933016)) (node (lf 6644080675) (lf 106115691421873) (lf 16040911023) (lf 12885491776)))) (node (node (node (node (lf 873787397950718084) (lf 15301640264) (lf 873787397950718084) (lf 873787397950718084)) (lf 29139809902597) (lf 178125716103172) (lf 974899)) (node (lf 927837191354318982) (lf 128104984289445) (lf 1769668) (lf 3293443)) (node (lf 7896026205551489900678) (lf 11879702701) (lf 140202833862875) (lf 3277151)) (node (lf 14966841503) (lf 3355787290) (lf 9076843046387410583718) (lf 105564391079976))) (node (node (node (lf 1237127) (lf 139652339056726) (lf 1237127) (lf 1237127)) (lf 125905692598437) (lf 3837319128084159971336) (lf 2023543)) (node (lf 11879587985) (lf 95669055742114) (lf 9076798002144061571222) (lf 3227925)) (node (lf 972865490711134344) (lf 3691421747) (lf 123710025179345) (lf 10201653272)) (node (lf 53330676293657) (lf 35738356211743) (lf 15638257833) (lf 13892943916))) (node (node (lf 92919001325701) (lf 56628540137507) (lf 13758931085) (lf 16577650871)) (node (lf 14161240211) (lf 1433647) (lf 14564384921) (lf 3309863)) (node (lf 18143888236565) (lf 3557179428) (lf 7181492323) (lf 85772107743256)) (node (lf 123708011454621) (lf 140200551833775) (lf 876589) (lf 139650057355316))) (node (node (lf 253969) (lf 8486322024707295297670) (lf 15101206673) (lf 9445881521099733975230)) (node (lf 47832447000599) (lf 12819226791) (lf 6510305309) (lf 3195211)) (node (lf 2080595991) (lf 531458844581576726) (lf 128108474179749) (lf 94568469331996)) (node (lf 11476967587) (lf 141300197744801) (lf 9372022478413690945710) (lf 123158187999296))))) (node (node (node (node (node (lf 286739) (lf 1597519) (lf 286739) (lf 286739)) (lf 15235113123) (lf 1153027620231151792) (lf 16040730801)) (node (lf 647215) (lf 26940786647049) (lf 6107586579) (lf 17249067201)) (node (lf 10256777044239291965458) (lf 26941189365801) (lf 53332690034775) (lf 3178833)) (node (lf 6375858207) (lf 135802505322647) (lf 127558718357668) (lf 10469572636))) (node (node (node (lf 4630585349) (lf 15033172047) (lf 4630585349) (lf 4630585349)) (lf 55528894275589) (lf 1026932878448541828) (lf 2056439)) (node (lf 3288604689) (lf 1044928033423917192) (lf 52232641372183) (lf 3227913)) (node (lf 48929945346069) (lf 97318390276241) (lf 140202699612375) (lf 3178861)) (node (lf 35736342749209) (lf 103915996946589) (lf 57731273498697) (lf 117659019165736))) (node (node (node (lf 40133852209157) (lf 139653278580836) (lf 40133852209157) (lf 40133852209157)) (lf 125906229502117) (lf 181426532859982) (lf 8523800679)) (node (lf 1543675923) (lf 26941055131685) (lf 53332287348809) (lf 3326231)) (node (lf 1269787) (lf 3691405347) (lf 141302345441441) (lf 12214919222)) (node (lf 88521357631641) (lf 4228309023) (lf 876643) (lf 139649520484396))) (node (node (lf 1206988891270258692) (lf 96218610196643) (lf 909391) (lf 69826438225983)) (node (lf 15944596496389) (lf 4228243499) (lf 778331) (lf 3211569)) (node (lf 103914654638235) (lf 103366241173668) (lf 15369789603) (lf 105563317338136)) (node (lf 7084274890716363292816) (lf 1581121) (lf 69826438291503) (lf 13893025846)))) (node (node (node (node (lf 1335429) (lf 15302418532) (lf 1335429) (lf 1335429)) (lf 29139809902627) (lf 1153027620096835744) (lf 140753462165712)) (node (lf 1433745) (lf 468400752277372936) (lf 1728659) (lf 3162371)) (node (lf 118208171548823) (lf 26941055115281) (lf 69825498701855) (lf 3277139)) (node (lf 12819112095) (lf 1107989974220161174) (lf 4353927054535982596134) (lf 123155772080156))) (node (node (node (lf 11074084997) (lf 15435874383) (lf 11074084997) (lf 11074084997)) (lf 99517145063587) (lf 1468229559387799623) (lf 2056419)) (node (lf 9731940489) (lf 3154485291) (lf 4353854988144777674774) (lf 3211535)) (node (lf 396330512580509704) (lf 11879686289) (lf 9371954918371161129118) (lf 3260783)) (node (lf 35736342732825) (lf 103915929829532) (lf 57731273269289) (lf 139649252048936))) (node (node (lf 40134926016521) (lf 8412526040113556504708) (lf 1794255) (lf 7986798647)) (node (lf 1812127763) (lf 216197523944275980) (lf 48934106505241) (lf 3178785)) (node (lf 87421711769747) (lf 12282405043) (lf 1153045214564843680) (lf 1105999)) (node (lf 123705863954585) (lf 69823216672815) (lf 16846282987) (lf 12080185396))) (node (node (lf 112710479126669) (lf 127005338443943) (lf 1958095) (lf 141304358887615)) (node (lf 10182728842672787832836) (lf 7449600047) (lf 14967070931) (lf 3178821)) (node (lf 103364630364300) (lf 12617949348) (lf 8634112179769926238370) (lf 13892780056)) (node (lf 2617548835) (lf 35738289045536) (lf 17114718443) (lf 126456051843126)))) (node (node (node (node (lf 1335443) (lf 1695816) (lf 1335443) (lf 1335443)) (lf 29140078370853) (lf 1859779) (lf 1153052362061512880)) (node (lf 1433759) (lf 128104447402149) (lf 1769682) (lf 3252619)) (node (lf 118209782210711) (lf 11215908654132681342992) (lf 105785658228184424664121374) (lf 3342685)) (node (lf 14966579355) (lf 4161159210) (lf 9076870068535266394310) (lf 94569274638376))) (node (node (node (lf 13221798021) (lf 123159664394326) (lf 13221798021) (lf 13221798021)) (lf 125906229436579) (lf 3837319128084159971396) (lf 1859763)) (node (lf 10805715081) (lf 96218878664867) (lf 122609976533143) (lf 3326223)) (node (lf 119307817394327) (lf 12953460881) (lf 6510338081) (lf 3252619)) (node (lf 53330676293661) (lf 4362592287) (lf 7047028777) (lf 13087637548))) (node (node (lf 9740205152083120300036) (lf 30239724216359) (lf 1925339) (lf 17114783927)) (node (lf 10403111059) (lf 792728653582860428) (lf 6510288921) (lf 3326245)) (node (lf 119857371906203) (lf 12282388627) (lf 6913040483) (lf 15301927012)) (node (lf 123705863938201) (lf 140200686117047) (lf 1126030764498763946) (lf 123157382692916))) (node (node (lf 112711552966797) (lf 127005875364007) (lf 1513262256791076880) (lf 140203773386943)) (node (lf 47830433718291) (lf 11745452199) (lf 16846119067) (lf 3227975)) (node (lf 2214846487) (lf 34638307581975) (lf 6778560549) (lf 126454038577176)) (node (lf 2886000675) (lf 106115691421857) (lf 17114718383) (lf 12885549120)))) (node (node (node (node (lf 1089541) (lf 15435874376) (lf 1089541) (lf 1089541)) (lf 55528894308389) (lf 178127595151364) (lf 811091)) (node (lf 1187857) (lf 128104447385737) (lf 1761367) (lf 3326211)) (node (lf 7896026205551422750854) (lf 106114751783081) (lf 123710025195679) (lf 3318163)) (node (lf 8191210140627843104918) (lf 34088216248346) (lf 9076870068535266164902) (lf 13087604776))) (node (node (node (lf 1368199) (lf 125359358771296) (lf 1368199) (lf 1368199)) (lf 99517145063557) (lf 3837319128084159954952) (lf 1040503)) (node (lf 14027071633) (lf 128654538801323) (lf 9076770979996205891734) (lf 3277077)) (node (lf 118757994471574) (lf 434227) (lf 123710025179297) (lf 10470088732)) (node (lf 53330676293649) (lf 69823350956087) (lf 15638241449) (lf 117659287601196))) (node (node (lf 92919001391241) (lf 56628540203047) (lf 1695823) (lf 17114816747)) (node (lf 945853788618670227) (lf 3288719403) (lf 123709622509721) (lf 3326247)) (node (lf 2214830107) (lf 3557179412) (lf 6913024035) (lf 92369177608216)) (node (lf 106113677861009) (lf 140200551833759) (lf 827437) (lf 105565330604086))) (node (node (lf 385041) (lf 1384489) (lf 1008921229322190992) (lf 9445881521099197104318)) (node (lf 47832446984211) (lf 16040452263) (lf 745501) (lf 3244363)) (node (lf 4228112411) (lf 531454995955236886) (lf 127558718603460) (lf 98966515908636)) (node (lf 12013838499) (lf 106115557105825) (lf 17248936169) (lf 125357211287616))))) (node (node (node (node (node (lf 141839281831940) (lf 1695939) (lf 141839281831940) (lf 141839281831940)) (lf 8338730055520019054755) (lf 1153027620231151776) (lf 17248886993)) (node (lf 1216014783430770704) (lf 468400752277372964) (lf 1522266157846519826) (lf 141304358772929)) (node (lf 100615582834835) (lf 35737416622125) (lf 69825498701915) (lf 3211601)) (node (lf 3468267126628559306774) (lf 135801968320663) (lf 1892455) (lf 10469629980))) (node (node (node (lf 2483200005) (lf 15034081376) (lf 2483200005) (lf 2483200005)) (lf 88255274378863047984037892) (lf 1630279) (lf 2023651)) (node (lf 5436088337) (lf 1044931881915957384) (lf 4353854988144777773126) (lf 3178765)) (node (lf 18143619768329) (lf 11879686313) (lf 140202699612319) (lf 3244397)) (node (lf 53328528793625) (lf 105565801316524) (lf 57731273498665) (lf 123156577386536))) (node (node (node (lf 40134925950981) (lf 139653412798566) (lf 40134925950981) (lf 40134925950981)) (lf 125905692565637) (lf 1695949) (lf 8523800663)) (node (lf 1812111379) (lf 3288703019) (lf 6510288983) (lf 3195163)) (node (lf 1946378259) (lf 3691405331) (lf 1153045214564909264) (lf 12886007872)) (node (lf 106113677910173) (lf 8523341879) (lf 876587) (lf 100067638165556))) (node (node (lf 86321394720901) (lf 100616656707747) (lf 1712335) (lf 69826908110942)) (node (lf 29139004497941) (lf 7449468971) (lf 745555) (lf 3244337)) (node (lf 87971467575436) (lf 12617949362) (lf 15772475619) (lf 13087473688)) (node (lf 8264866511433774596240) (lf 35738356162593) (lf 13503516619794991923246) (lf 117659958689846)))) (node (node (node (node (lf 1597573) (lf 15436636262) (lf 1597573) (lf 1597573)) (lf 55528088969251) (lf 1614019) (lf 140753462165680)) (node (lf 1695889) (lf 468400752277356552) (lf 14698602707) (lf 3187075)) (node (lf 118209782161559) (lf 35737416605713) (lf 69825364451415) (lf 3342675)) (node (lf 14966595743) (lf 1107986125593821334) (lf 4353900032388126785574) (lf 125354795368476))) (node (node (node (lf 13221568645) (lf 15436734566) (lf 13221568645) (lf 13221568645)) (lf 125905424130211) (lf 963883583311200390) (lf 2056403)) (node (lf 10805715085) (lf 3020251171) (lf 122610110881991) (lf 3244303)) (node (lf 396334361072549896) (lf 106114751733905) (lf 9371950412022486253726) (lf 3285391)) (node (lf 53328528777241) (lf 1564735) (lf 7047258185) (lf 98967589650476))) (node (node (lf 40134926082057) (lf 1368103) (lf 1925327) (lf 7986667575)) (node (lf 3422740499) (lf 103915460059301) (lf 5973401625) (lf 3244321)) (node (lf 120407194837147) (lf 12148170915) (lf 9445746397715736690848) (lf 1695879)) (node (lf 123708011454623) (lf 69823216672799) (lf 16040943787) (lf 12080242740))) (node (node (lf 112711552868493) (lf 127005875314855) (lf 1712209) (lf 141304358756543)) (node (lf 10182836931262867980292) (lf 11879702699) (lf 16846151899) (lf 3227973)) (node (lf 103364831715468) (lf 1499191) (lf 1876069) (lf 117657945423896)) (node (lf 2885984291) (lf 35738289045536) (lf 16040943791) (lf 139650191573046)))) (node (node (node (node (lf 1597587) (lf 14362001480) (lf 1597587) (lf 1597587)) (lf 24741763391493) (lf 1613893) (lf 140753059315888)) (node (lf 1695903) (lf 97318121824393) (lf 14497235140) (lf 3260675)) (node (lf 6715326495144419672198) (lf 97318524526761) (lf 105785658223678075989245982) (lf 3211615)) (node (lf 12819095703) (lf 4161159194) (lf 9076870068535266394278) (lf 98967321215016))) (node (node (node (lf 882795696314450053) (lf 125358687682646) (lf 882795696314450053) (lf 882795696314450053)) (lf 99517413531813) (lf 3837283095438648967176) (lf 1728691)) (node (lf 11879456905) (lf 129204361732267) (lf 9076798002144061571270) (lf 3178773)) (node (lf 119307280507017) (lf 7084346957107568115856) (lf 6510223393) (lf 3187075)) (node (lf 35736342700049) (lf 8523358271) (lf 15638257893) (lf 11543314476))) (node (node (lf 84122371432581) (lf 56628003282983) (lf 1053962173398220994) (lf 16577781975)) (node (lf 14161207443) (lf 846773498580123788) (lf 5973286937) (lf 3211559)) (node (lf 119857371898002) (lf 1482805) (lf 7181475939) (lf 15436144742)) (node (lf 106113677893777) (lf 140200686117039) (lf 876645) (lf 125356405981236))) (node (node (lf 918820095555379332) (lf 6715398561535624495238) (lf 15101206733) (lf 9445881521099734106334)) (node (lf 30238650343447) (lf 12819226795) (lf 1126021967331868826) (lf 3342663)) (node (lf 4228128799) (lf 279253416822489110) (lf 468429893160960036) (lf 139648178307096)) (node (lf 3615787041520735256611) (lf 141300197744829) (lf 140203773485287) (lf 13893107776)))) (node (node (node (node (lf 872488965) (lf 17046683720) (lf 872488965) (lf 872488965)) (lf 55528088969221) (lf 15369609413) (lf 811059)) (node (lf 2214731785) (lf 792726454291169416) (lf 52232641470535) (lf 3350935)) (node (lf 1253401) (lf 11879702697) (lf 140202833862871) (lf 3342687)) (node (lf 1318945) (lf 106115557138605) (lf 9076870067985174806694) (lf 11274879016))) (node (node (node (lf 1630343) (lf 126458870415456) (lf 1630343) (lf 1630343)) (lf 125906229469349) (lf 745551) (lf 974951)) (node (lf 14027202705) (lf 128654404575394) (lf 9076798002144061472918) (lf 3211543)) (node (lf 118757524684936) (lf 3557187619) (lf 123710025113761) (lf 11275395112)) (node (lf 87045020344130017658339344) (lf 69823350956079) (lf 128108541542568) (lf 123156845821996))) (node (node (lf 684626317392527492) (lf 10846928735012546469922) (lf 663631) (lf 17114816731)) (node (lf 15944596496403) (lf 3288719399) (lf 15101272217) (lf 3195179)) (node (lf 1946378261) (lf 29140413874196) (lf 13060772241828668530722) (lf 94568200896536)) (node (lf 123705863905425) (lf 864796144030826654) (lf 200118230614060) (lf 13087719478))) (node (node (lf 647185) (lf 26940786663461) (lf 1728595) (lf 9445881518900173848766)) (node (lf 47832447049751) (lf 16040583343) (lf 794653) (lf 3260747)) (node (lf 6375596059) (lf 531458844581478422) (lf 127558718603428) (lf 100066027552796)) (node (lf 11476983971) (lf 141300197728433) (lf 16040927441) (lf 126456722931776))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x212626384d50edd 0x212e41a84cb1031 0x212c26384d1102d 0x12a4310837a9097) (w 0x3fc28583bb109b 0x163430f8378909f 0x114c00d485184b2 0x16ec13782a688a7)) (q (w 0x8b411e801a90a7 0x7640e4809a90ab 0x8dc12285be90af 0x1aac39b86e290b3) (w 0x1a7242dc0870626 0x185234ec0070d3e 0xfa242ec47b0666 0x7e413d485f8606))) (q (q (w 0x1bf2430c2a70552 0x1c22286930e6a 0x219619d835c90c7 0x1a4a433c33d06b5) (w 0x1a5600386938d2a 0x21c34887390d59 0x541254869800e 0x2e430b486b8016)) (q (w 0x21b62de83330552 0x1532437c1b507d5 0x8fc436487188f6 0x21d60dd83ea90e7) (w 0xb6416b81fb0581 0x21de19e835c83f7 0x214243cc21d06b5 0x9142bf48518c9a)))) (q (q (q (w 0x26c02e886090f7 0xfa2430c3d90662 0xde243ec395058e 0x78c04d487f84b2) (w 0x7fc13d4881839e 0x2216111835a9107 0xd6a443c21506b5 0xe8c3c248898412)) (q (w 0x1a7c35a488b8f6e 0x1ad637b869f810e 0xa8a446c06b05b1 0xd0c1be488f8172) (w 0x163430f837c9123 0x1cdc35048938c9a 0x15604380550d56 0x1a8619881cb0815))) (q (q (w 0x225614382090afd 0x218244bc3030c02 0x16ac40e486187aa 0x226e24684949133) (w 0x205a44ec489096d 0x9642c6489f899e 0x228e0c984f69143 0xfc2452c5030ccd)) (q (w 0x35408b48a7835a 0x5141cb48a98322 0x22b61a883669157 0x125a457c4890979) (w 0x65c08c48b1882e 0x1bea459c38b071e 0x111435688b58e72 0xf1c33548b7810e))))) (q (q (q (q (w 0x1e7c2de881a9173 0x22f6198860e9177 0x22fe3fe81e11079 0x2156401874b10a9) (w 0x15da460c48d01b9 0x1f02461c5550b46 0x1ce436f48c5846e 0xc9c19887b28dbf)) (q (w 0xc8c11b829e918f 0x1b1e39c86c69193 0x194c25d48cb8d7e 0x233e3198496919b) (w 0xd92468c48b0929 0x8b41b248d3869e 0x235e18e809a91ab 0x236618e826b054d))) (q (q (w 0x26a46dc3d10711 0xbce17988dd831a 0x237e13383530711 0xf44470c62b0721) (w 0xde246dc26b11b6 0x239632188e38676 0x239e1ea86550cf1 0xe3a1afc33b06bd)) (q (w 0xa8a474c26706a6 0x9bc152426584ca 0x19541ee838c91d7 0x8dc19382a891db) (w 0x23c61de866891df 0x15f2479c23106d5 0x8ec15448f58ac2 0x9ac04d48f7864e)))) (q (q (q (w 0xa9c0fc82a891f3 0xf5c1ec809a91f7 0x23fe319849491fb 0x15da480c1d30271) (w 0x142433549038aa6 0x241e0ea813a920b 0x2002484c4890929 0x194c33d490b878e)) (q (w 0x19541c6490d8a3e 0x244611f8368921f 0x15fa489c6fb0889 0xf1c1bd49158aca) (w 0x1fea48cc649122f 0x19aa48dc1d303aa 0x28c21a491d8c36 0x13c4296491f8872))) (q (q (w 0x1ce43484921832a 0x1a3c37c84449247 0xcd4190809a8d1f 0x249e3168678924b) (w 0x24a62f8826f0b2d 0xfa2495c31f0135 0x67c1f5492d877a 0x1a240f08550925f)) (q (w 0x24ce085809a9263 0x24d628c848f096d 0x24de2f585670b29 0x24e612084230b01) (w 0x1ada49dc48b0931 0x1c076868d0e6e 0x774197840a927b 0x9642d6828a927f)))))) (q (q (q (q (q (w 0x169c12c82869283 0x25162dc82a09287 0xe3a43fc64d10fd 0xcf44434947821e) (w 0x13c26b812c9293 0x25360c881569297 0x7fe17a81ff0581 0x253e12a83c306f1)) (q (w 0x1a6622286990dfd 0x85c14746ff8e26 0x254620f85828e27 0xa7a4a9c2670715) (w 0x16e42bf49558266 0x25660ab816892af 0x4c24adc63f108d 0x257e0d7895d809e))) (q (q (w 0xe324b0c3af0715 0x3544a64963821e 0x259608784bc929b 0x11124b3c1ad07d5) (w 0x190c3f749698dfa 0x25b6089838e92d7 0xdaa4b7c5b70afd 0x8fc1b24971848a)) (q (w 0x25d60da83f092e7 0x55a4bbc26f0715 0x105c21c4979832a 0x25f618583f092f7) (w 0x21a4bfc5550b15 0x134c4af46ad8d5a 0x26061cf836492bf 0xc6619483190135)))) (q (q (q (w 0xdea4c1c4290b1d 0x22ca4c2c0fb0c9e 0x93c1c7498784ce 0xd7e10e835e9313) (w 0x262e07b80f310d1 0x218a4c6c33b06b5 0xe2a4c7c55b0aba 0xe841b649918c4a)) (q (w 0x265631b84969327 0x18cc2cf499786d2 0xe2414983689333 0x26761d883ea9337) (w 0xe3c1c682fb11b9 0x267e238843a91bb 0xdf24d0c6290925 0x39c1ae49a38676))) (q (q (w 0x1c0e3818444934b 0x126424d848909c1 0x12fc247852c934f 0x17c42ca49a9897a) (w 0x1cd435249ab8ca2 0x26b607884aa8d4b 0x1bba4d7c0fb0259 0x187425346ef8e6a)) (q (w 0x1cdc34680069363 0x120428284a69367 0x15842b185fa936b 0x26e6198840a936f) (w 0xd724ddc5611355 0x17e42cb49bd8c36 0x189433e49bf84da 0x174060467d8cfe))))) (q (q (q (q (w 0xf6c1ee809a8cff 0x235e19788d69383 0x1d2a4e1c2151319 0x19f24e2c73f0b6a) (w 0x1e7a4e3c8fd0a46 0x16a43d548999132 0x19da44cc8990b6a 0x8543d449c98c5e)) (q (w 0xebc43f49cb8446 0x1e8c417867d139b 0x273e236846b0fca 0x27461e983d10135) (w 0x274e1d780f10721 0x256a4eac0f10951 0x1784334495b8c7a 0x9ac1c549d7875e))) (q (q (w 0x276e083813893b3 0xe341c5810b11f1 0x2776017858091f3 0x17524efc7270bbd) (w 0x8244c649e18572 0x279619d887893c7 0x1f9a4f3c19f0811 0x21fa4f4c6410c86)) (q (w 0x82416c49eb8676 0x27be10e87c093db 0x26aa4b5c63d12d5 0x163a4f8c5f1124e) (w 0x1cbc35849f3894a 0x12e431484be8d63 0x12fe2fb86788973 0x27d6046808b07c5)))) (q (q (q (w 0x19a44fbc5e10c1d 0x27ee11d858493f3 0x1b3635587370d99 0x13020dfc087037e) (w 0x1b3404349fd8c56 0x1a142f8860e8d9b 0x144428788b693ff 0x280e4a6813a9403)) (q (w 0x80e10182010c71 0x281619a847b0c25 0x281e3ae821d0ee5 0xe4a504c10f0971) (w 0xec01e87590caa 0x196c08a838c9417 0x283e02e8142941b 0x179c37d87390e51))) (q (q (w 0x140c33546fb888a 0x1c34986c89423 0x52c1cd46938296 0xcb418d809a9427) (w 0x285e302867c942b 0x1be439b87250bbd 0x1cdc36846f9888a 0x1a3600382270d1a)) (q (w 0x165a392c1130719 0x15941034a198c5a 0xbce05d82f29437 0xcf450ec8ab02d1) (w 0x288615c82d2943f 0x157c37e87350e41 0x96414546fd888a 0x28962a488269447))))))) (q (q (q (q (q (q (w 0x1c5a348c691000d 0x160a45ac445116a 0x3ec1be4a278c4e 0xcfc10d86949453) (w 0x248c35f4a2b8682 0x1ac40434923800e 0x28b628f854a8d63 0x102a517c5550b19)) (q (w 0x2892518c3d50d0a 0x22a2512c46b08ce 0x11ac49048a98076 0x10c620884309243) (w 0x10ba2fdc46d0bf5 0x11ac295442f8822 0x14be235852e8a57 0x10922b6c4150ad9))) (q (q (w 0x11ac2964425881e 0x9ee01e827a8a5b 0x9e213bc03d04ed 0xbd44414279807a) (w 0x46e01d811a9107 0x47208bc03b022d 0xec08c411d8076 0x11f6233847c8233)) (q (w 0x18202fc03900bd 0x11b44db40618072 0x11d622f8474936f 0x144a28ac4630a29) (w 0x118c28b451388c6 0x179e23285e68a2f 0x17a2239c45f08e5 0x16f447b45e988ca)))) (q (q (q (w 0x24661a1891891ef 0x1bea4dfc651137d 0x193c42746fb88ca 0x1a5e34b8006909f) (w 0x21a003c69b000d 0x1aac043469b8d5e 0x21e35980868d57 0x121a222c7010889)) (q (w 0x1c2424346af8e1a 0x1c0638784868d67 0x157a243c70b090d 0x1c8c2af47098e42) (w 0x1aae39b86aa8abf 0x1aa2359c7370d65 0x1ce435c46a98e72 0x1a4639c86908d73))) (q (q (w 0x1bd2385c7391225 0x1cd435d46f58e6a 0x1b0639a86c08d77 0x1b62369c7350da5) (w 0x1cd424346d98e6a 0x1c2639a8708890f 0x1a5a386c72f0e59 0x1c7400346978e5e)) (q (w 0x21e38e8086800f 0x1b12222c71d0889 0x1bac36546c58dd6 0x1b5637586d48d97) (w 0x6a36ec6eb0db9 0x103c00d4415882a 0x104e209801a881f 0x6a208c4110035))))) (q (q (q (q (w 0x201400d445188a2 0x1c3e403801a8dd7 0x6a38ec8030035 0x1e7400d47218f6a) (w 0x1cb6408801a8e47 0x6a397c80d0035 0x203c00d47358f06 0x1ce6404801a8e6f)) (q (w 0x6a3c1c7cb0035 0x1f7c00d479d8fe2 0x1d9e3b3801a8f6b 0x115a00dc80b0035) (w 0x3c22b4017802e 0x6600c8456801f 0x10aa22bc74908ad 0x1184216442b88c2))) (q (q (w 0x1c3e3a7870e885b 0x10ba218c4690861 0xf4441442f88d2 0x104601f84108e93) (w 0x115a375c74d0dd5 0x1d2c38e44578e9e 0x1c863a087208e3b 0x1cb2391c73f0e45)) (q (w 0x1d54397472d8eb2 0x1cd639e87348e5f 0x1ce239bc7570e6d 0x1d0c3c147398ea2) (w 0x1d3e3a3879c8e7b 0x1d9a3c1c7450f69 0x1d4c00d47678e76 0x1e761eb88608037)))) (q (q (q (w 0x12623dac03300ed 0x189c2ce47cb881e 0xcec1bd45998b32 0x1de410e878e8fbf) (w 0x200e31b84988fe3 0x1262402c5590c45 0xd0434a480788b6 0x158c31c4809867e)) (q (w 0x12ec32b84309017 0x13443b4480d8972 0x2062408c4d5101f 0x2186408877109ae) (w 0x220e26584d70edd 0x220e441889f0ed1 0x1ddc44fc4d7103d 0x1f8426b87629227))) (q (q (w 0x28d626388229467 0x20ea512c4c3144a 0x1dc251bc841098e 0x21264248835099e) (w 0x28e63bb84d51081 0x28ee3b384cf0e71 0x28f640a84d1104d 0x100a51aca35104d)) (q (w 0x1bac4344a3f8646 0x17dc2b385d49483 0x29434f871e9487 0xfa40bc84e50a26) (w 0x185a522c66b07d6 0x1542523c47b0d06 0x21a2524c47b0d06 0x18bc24a4a4b904a)))))) (q (q (q (q (q (w 0x64406a811c949b 0x29463248378949f 0x10b2529c219051d 0xa2a52ac4610d6a) (w 0xa3252bc2510416 0x29664c58255060a 0x52a52dc2511315 0x1c6c2894a5d8d92)) (q (w 0x296e12a8a5a94bf 0x298600c80170e69 0x1c82531c30b07d1 0xaca532c0170032) (w 0x172c003c0070dc2 0x23ce1a788f294cf 0x6400b800f0e9d 0x5c007873c94d3))) (q (q (w 0x3c5324a6b8032 0x29b6021828a94cb 0x7de157855d03ed 0x4c24ccc9990981) (w 0x22da537c0490372 0x163a538c5070a1a 0x9642d38a738aaa 0x191c4824a758c9a)) (q (w 0x29de20b8576920b 0x9e253cc9050fcd 0x5c3c14a7b85f6 0x29f63f28019001e) (w 0x29fe0dd81ad0f19 0xa3c540c20906d1 0x1f445354a83869a 0x2a161db890494d7)))) (q (q (q (w 0x11ce239868f0e09 0x2a1e1df83c10d35 0x27ba544c21506c1 0x3c53049ef842a) (w 0x29a63fb8a6894c3 0x19aa545c3b712cd 0xf4c4924a8d8796 0x6400b8722951f)) (q (w 0xedc3354a91801e 0x2a56121836c9527 0x2a4254bc5e10b2d 0x14345464a918f46) (w 0x119423186669533 0x2a7636681c29537 0x2a7e0bb81790cd5 0x412546c1831519))) (q (q (w 0x2a340954aa19246 0x1c5c2894aa3953e 0xc241d983e8954b 0x2aa61da83ea954f) (w 0xc0c1434aab834a 0x10c015828e955b 0x117c2318538955f 0x104c20a86389563)) (q (w 0x2ad61a683669567 0x298a55bc04f0515 0x91441e4ab9876e 0x8c1464abb8f7e) (w 0x6dc0984abd850e 0x6040954abf8092 0x2b0e1a683649583 0x1ab2562c80912d1))))) (q (q (q (q (w 0x19e21e6c3cf079a 0x6ec1f84ac7875e 0x1240d581309593 0x2b36186828e9597) (w 0xe2a567c30b114d 0x2b4632a834d07aa 0xa32569c3c506f5 0x7b41464ad584c6)) (q (w 0x87c1474ad7851e 0x15942c14ad98086 0x2b760db869a95b7 0xdea368c6d10451) (w 0xa1a56fc37914b6 0x1c4a570c20b04a2 0x2b8434a87138086 0x1034547840695c7))) (q (q (w 0x2b962478638951f 0x1e0a573c7b9116d 0x13c21d4ae986a2 0x2bb60bd839695d7) (w 0x2bbe1d0839f0ef5 0x1402487c3d5121d 0x13c21c46ff8dfe 0x69c07b812e95e3)) (q (w 0x20f4341884495e7 0x1e341d287be95eb 0xc440db83f095ef 0x2bee052813095f3) (w 0xe7257ec6e90629 0xf1c334439d878e 0x2c0631e8a9295ff 0x4ba581c34310fd)))) (q (q (q (w 0xc5456b4b05820a 0x1ab404386910dd2 0x2c261068690960f 0x3a45844b0b8d5a) (w 0x21dc1ad86ad01c2 0xcf45538aab15f2 0xe761a1839c9613 0x165a4c0c2451301)) (q (w 0x2c3632c856904e6 0x2c3e18483bf07d1 0xa32588c30b1591 0x156434a437586ea) (w 0x197433b455992d2 0x26cc3684b138bda 0x2c5630e858e8da3 0x2b4e1a180f715a5))) (q (q (w 0x1bea4a7c343129d 0x5cc1cb4b1785c6 0xbac171828682e7 0x20161a488049633) (w 0x144c2f3870d0e35 0xed40b983ea8e1b 0xca6194888c82e7 0x22da43dc56110f5)) (q (w 0x1e40b7488d904a 0xf141e1869a9637 0x2c7e2e48622963b 0x2ad2590c3a506d5) (w 0x9243904b2395de 0x1df41d187ae964b 0x1efc1d1878c964f 0x52c36587029653)))))))) (q (q (q (q (q (q (q (w 0x2cae1ca83970b8e 0x9da596c397019a 0xe7c2064b2f85fa 0x14243334b318656) (w 0xe8c2044b338c8e 0x19243354b358656 0x9641464b37877a 0x2cee1d1840c9673)) (q (w 0x184a59ec51f1139 0x21a223cc32d08f2 0x103a59fc0f901ea 0x218a5a0c35306aa) (w 0xe3a5a1c4810906 0x9d44994b45869a 0x24ce4e8838b071a 0x2d1e02180e50261))) (q (q (w 0x9da5a4c51b0a95 0x11dc2a84b4b8402 0x2d3e31b8494969b 0x1ad42154b5189be) (w 0x1ad62c6858b04ae 0x2d4e21586f512d1 0x2c2a4b0c24f12c1 0xccc4954b0b8436)) (q (w 0x1a44379842a9257 0xbec17e867896ab 0x2d660cf814296af 0x1a5c0c086c30205) (w 0xfaa5adc37d06f2 0x2d7e1dd8b5d8352 0xdb25b0c423081d 0x140c4064b63847e)))) (q (q (q (w 0x15842cd4b6581e2 0xd441a78b6096cf 0x261a5b0c369132e 0x6ec1f74987869e) (w 0x2dae34e86f096d3 0x12a25b6c4290b15 0x3ec26489850c42 0x125c017813e8993)) (q (w 0x2dc62b3863896df 0x129c5b9c61d0b15 0x2dde07884b896eb 0x20225bcc4890925) (w 0xce44c44b7b8832 0x2df622484249313 0x26a431b819b1419 0x167a4d4c4b9097a))) (q (q (w 0x19442f88683124e 0x2dfe1cf8ac2924f 0x4025c0c0291279 0x10a421d4b838d82) (w 0x2e1e0628100970b 0xa925c4c24f0b21 0x4ba5c5c02f006a 0xd724e9c3eb13a6)) (q (w 0x1262515c3611456 0xf0445b4b8d882e 0x175c4b44b8f877e 0x2024070835c9723) (w 0x2e4e356869b0d22 0xd6c5cac0e91011 0x39c1b04b9786c2 0x142c28288b69733))))) (q (q (q (q (w 0xc440de83f08a0b 0x2e760de88b69737 0xfa41f88b5f0772 0x2e8627c8968973f) (w 0xa825d1c1d30279 0x170c4314ba58412 0x2ea65278168974f 0x1a525d5c3a506d9)) (q (w 0xdd40974bad81be 0x2ebe31084aa86eb 0x16742b482fb04ed 0x16762f889f11356) (w 0x10a4255862106f9 0x2ec632680fb099a 0x95612a825110d1 0x12b25d9c7170a29))) (q (q (w 0x7b434a4bb58852 0x176c1894bb792d2 0x1aac37184f90e06 0x1b8e1dc83bb0d3e) (w 0x183a5dcc1ed06b5 0x18044e34bbb864e 0x26a4e3c335124a 0x184c33e847b0a46)) (q (w 0x2efe58a84a6977b 0x28e051809f0a71 0x194433b819b0cf1 0x13e45cf4bc18be2) (w 0x1a0c33b4bc38bb6 0x16dc4dd4bc58a3e 0x2f1e012841c9377 0x10325e4c5530b05)))) (q (q (q (w 0x71c04d4bcb83a6 0x17ac2b38596979b 0x2f4619882a0979f 0x21ea5e6c1d71799) (w 0x88c189487b8b6e 0x2f56109869497a7 0x15da5e9c21d17a5 0xd725ebc35b0c3e)) (q (w 0x187c43c4bd981c6 0x10dc265842c97b7 0xb7c2c64437887a 0x1b6434d4bdd85c6) (w 0x50c0c5813e97bf 0x2f8e376841a97c3 0x17b44734be59366 0x24ce32c893297cf))) (q (q (w 0xcfc34a84fd1721 0xd841ad80e301d6 0x196c26d88ae9723 0x42c1c84be9821e) (w 0xcbc18e89d10136 0x155e2ab85588723 0x1dd22acc2150f31 0x234a5f5c87f130a)) (q (w 0x272426048d3846a 0x11a4235846d0ca6 0x197c3298ae49393 0xbdc17d820695cb) (w 0x13c269813097db 0xe26470838897df 0x166a3c4c78914c1 0x1584120822f0822)))))) (q (q (q (q (q (w 0x25b61aa896c91c3 0x298615080b70549 0xe3a5f8c3530821 0x19ea5f9c35304e6) (w 0x4c25fac51b0cbe 0x4625fbc0e9008a 0xb744344bf98322 0x6f41f3839503de)) (q (w 0x2ff6088838c97f7 0x2ffe236846b0ced 0x1d3a5fecbfd0135 0x27445fe4c0186a2) (w 0x154c3114bfd86aa 0xf5c2fa86789807 0xe401e82a6980b 0x30261d08ab4980f))) (q (q (w 0x1cb246ac34f11a9 0xaa2605c22d047a 0x17943344c0d8482 0x304632283bf181f) (w 0x12aa5fcc0d517f1 0x123424c4b15962a 0x305631984989827 0xd4c4a94c179272)) (q (w 0x306611c82a892a7 0xa9a60dc32500b2 0xe2a60ec2a1005a 0xda260fc26b07b6) (w 0xf41c74c2186a2 0x108c60b4c238076 0x8b411e8412982f 0x309431b8368984b)))) (q (q (q (w 0xe8c3d84c27891a 0xbc14f4c298efe 0x10141eb8bcc9857 0x65c1c54c2d881a) (w 0x10644314c2f871e 0x30ce238843c9863 0x260a61ac5d71741 0x200a4c1c5a50aaa)) (q (w 0x11c429c4c37806a 0x124408984c09873 0x16962d28a729877 0x29ce2b482690b2d) (w 0xcbe19780590551 0x2986530805f0549 0x30f64e88a0d0135 0x30fe046805f11b1))) (q (q (w 0x22ca217c03f085d 0xb415048b39846 0x2364135831d187e 0x2d9e2dc8b6691b3) (w 0x30fe1a983550e79 0x2d4e284850716a5 0x3106137865916cd 0x12aa621c6270afd)) (q (w 0x18a424a4b7396e6 0x6400b872c988b 0x8942bb4c479066 0x11c4344c498832) (w 0x9645d84c4b809a 0x2c0e1d88b029763 0x182626c0211279 0x2f8408e4c4f816a))))) (q (q (q (q (w 0x314e11e836898a3 0x311e419800f188d 0xfc41d981bd0d35 0x8cc5104c5587d2) (w 0x10c601f84309443 0x29923dac45b0f69 0x19745214a658f76 0x2c9e5778b269487)) (q (w 0x25b261dc65b1875 0x137c622496d8cb6 0xca61d1832898af 0x25ba62cc3511641) (w 0x196c4b2496f8ac2 0x2f163298bc492cb 0x301260fc655183d 0xd240fb4c058d0a))) (q (q (w 0x316e19e89a483ef 0x23824f8c65113e1 0x308c46e48e18b72 0x1e1e3c388b691bb) (w 0x261a62ec831116d 0x18244e34987802a 0x1676328859c938f 0x2d4a5fec01117f9)) (q (w 0x192c5b94b5388c6 0x29c62318a7096e7 0x1322500c4631401 0x193c42644c98c9e) (w 0x14162318504909b 0x2ef262fc4d3133d 0x193c1be4bbd8d06 0xf401f859898c3)))) (q (q (q (w 0x261e009898698c7 0x4e262fc04b18bd 0x18cc2be4c6580ba 0x2a5e1278a9698cf) (w 0x1934634c25906f9 0x197433c4c6b8676 0x16ce2d98a5298db 0x702529c91d10fd)) (q (w 0x83434a41c18d9a 0x114433046cd8436 0xf82637cab308a6 0x30bc1c5820705ee) (w 0xd6c5ca8c3485ef 0x13e445b4b9586c2 0x1ec2639c5d718e3 0x1b0c0824c758bba))) (q (q (w 0x3140824c778d62 0x5ba63cc12f0262 0x221263dc1d700ce 0xcd447e4c7d867a) (w 0x1f8263fc40d080e 0x21c3984c81809e 0x3216024812e9907 0xbb43334c878372)) (q (w 0xd3c5744c898cd6 0x31fc0e3892495d3 0xdaa645c685185a 0x25243e34c8d9006) (w 0x10241988799191a 0x27bc4334c8d8f62 0x1e641b685850f8e 0x323420183310c12))))))) (q (q (q (q (q (q (w 0xcc01881690326 0x11540ab4c8d82de 0x1262647c00b02d2 0x5a46478a7d09e6) (w 0x1e4646816f0066 0x36c24c4c8d82de 0x10a43f040db82ae 0x2ccc64485db0df6)) (q (w 0x1f9c28484f9094e 0x11fc24d84890986 0x1fbc3f4896b0932 0xdaa647c6850d12) (w 0x17743e387eb046a 0x1ec424c86371292 0x323c20483310f32 0x36c0a681930f06))) (q (q (w 0x116c22481690f62 0x1ce0b78c8d00e6 0x184a06dc22306c1 0xebc3354c8d8bda) (w 0x21c42048c8f8a06 0xd6a648c3350d12 0x324e19e839b0592 0x22dc1e482ad0731)) (q (w 0x25ac54c85db09f2 0x1cc04e87b10fc6 0x1fa43318169028a 0xab44b58c90855b) (w 0x1ec2156c66300e6 0x31d43f54c919926 0x1f1c574836b046a 0x5443c181451922)))) (q (q (q (w 0x31d6039816918f6 0x1a1463a8c8d14f9 0x1b405982ad0fde 0x1ce039833502de) (w 0xd9a059c2451641 0x1cc0b7807115d2 0xaac10482d2855b 0xcf4195839b06b6)) (q (w 0x51403982ad0f8e 0x16f43f5407382d2 0x1a543cc82130542 0xe6c0a586c90d9a) (w 0x82419e82ab05ea 0xbd634a8ba0855b 0x1ec42ed8c758422 0xd6c10482ad05a6))) (q (q (w 0x3a407084f91532 0x1d8c3f1833d06ba 0xd9c61b8ae8855b 0x25ac15687c71326) (w 0x76c3f48c8b0fde 0x1f945e681c7124a 0x56403981d30e8a 0xab6211880280e7)) (q (w 0x219a61bc6311809 0x1b5c1314c7b8412 0x2840984c8b8d22 0x32460758808991b) (w 0x1e2528c3c714a1 0x32560b4816d015e 0x1fa24cfc04d133d 0x8c45904a7994f2))))) (q (q (q (q (w 0x326619d8984992f 0x2e1a4a8c23312a1 0x18641bc49239246 0xb8c1444c9b8c3e) (w 0x186c1bb428985d6 0x8743ec437786fe 0x285416b437f9086 0x29461a18a50993b)) (q (w 0x74c41384ff0f11 0x1134227844703c2 0x328631984c0993f 0xdf24ccc6571331) (w 0xfa2651c34701e6 0x19545ff4ca5875e 0x16f411f8bd0994f 0x32a61d7890497a3))) (q (q (w 0x32ae1e389051045 0x20ba656c30f116d 0x18f431f88331376 0x3141be4caf88d2) (w 0x32ce11b8b209963 0x208c65ac65b1139 0x32e61ea867c996f 0x24b265dc21d0515)) (q (w 0x282451a4cbd8616 0x32fe1ef8680946b 0x273a660c25914a1 0x20ca4e7c7e50686) (w 0x20bc12c89cf14a2 0x18b4127859e9987 0x12343874cc586f2 0xe0c2cf4cc78486)))) (q (q (q (w 0x19f465389c90c5a 0x20cc41787e51046 0x18f431f86430c82 0x11a4235846d0c76) (w 0x13fc60487889393 0x329e226844f088e 0x11a423584c31469 0x33262348be8946b)) (q (w 0x24141d78c9f0805 0xe8c4a487ba993f 0x13fc65387890fa2 0x20cc6648823193e) (w 0x113c22386090d0a 0x1f4264fc827089a 0x1eec4138ca71292 0x11b464f86130656))) (q (q (w 0x7842a64c9f88ce 0x119c2358c9f0d12 0xd941fe854c993f 0x82410a87d1069a) (w 0x11ac40a804f051e 0xcac3dd830308ce 0x327c3b685a10d12 0x119c23686890c26)) (q (w 0x130c2678cb686cb 0x1eea65bc46908d6 0xc0c195828f042a 0x176c27c8ac49993) (w 0x3222562c45d110e 0x18f45628b070a6a 0x332430986851066 0x30243e880e101d2)))))) (q (q (q (q (q (w 0x4bc0d781a70f12 0x2054027894b190e 0x11b424484c101e2 0x113c233846b088e) (w 0x1fdc234845d089a 0xd94413865b196e 0x16843fb8c9f0eda 0x11b43428cb8960f)) (q (w 0x3a41b04cb988d6 0x2e82664c215158a 0xcf41ad85c30d9a 0x1f44333887701c2) (w 0x32e44198509194e 0x209c58388230c82 0x117464f876d06ca 0x266441743658fee))) (q (q (w 0x21fc12780f11046 0xf1c5288919120a 0xd0c234846b08da 0x2ffc1d78cc49333) (w 0x1a1433e89cf0ca2 0x11b41a189991066 0x190c13e846908d6 0x136c44e49998fca)) (q (w 0x273e234846b0cae 0x26661b289990fed 0x1f9413e85b71985 0x17744154b078d12) (w 0x2c1e19587bb160e 0x184a5ffc34306f1 0x26644138689160e 0x1fdc233846d06ca)))) (q (q (q (w 0x266611b836c86cb 0x188c10980cb10c5 0x30d42eb880906b6 0x155431f845d1892) (w 0x8f43874b0789f2 0x327e456836d11aa 0x1e2458387d10742 0x1134227844709fe)) (q (w 0x1eea653c7a30fee 0x327e64f839f0bba 0x117461a880906b9 0x327c3e88c491973) (w 0x15543d187f7194e 0x20543098689104e 0x16ec198882b105e 0x1fdc1b287a30b7a))) (q (q (w 0xd962d0846708da 0x2c3c0de81a918e5 0xc9c3d1845d07e2 0x327e18185dd0f76) (w 0x1f943c4834d1641 0xcdc42c892d12ea 0x327c41585bd0b6e 0x264047844f088e)) (q (w 0x327e18183e5089a 0x184a653c25906ed 0x11b4331868b193e 0x14c41b283e508ce) (w 0x11b4652867c993f 0x330e181860908d6 0x1e242ee8cb30f75 0x113c223834d09fe))))) (q (q (q (q (w 0x10a428b4cb3889a 0x6f4054858b0a72 0x1c5c394869f0bd2 0x2e7c381870b17ba) (w 0x11742eb8b5f09f2 0x18fc65987e50aaa 0x20ac4178815147a 0x14c42d085bd0b76)) (q (w 0x15ec01a84249967 0x18bc65f4cc58932 0x111c2368cc50c52 0xf9404c809708d6) (w 0x32fe1b28c9f1066 0xb02665c1bd0d3d 0xe9459082d3069e 0x6d418587890f76))) (q (q (w 0x32fc1d883eb07d2 0x113404c844f088e 0x20cc6618cb30f46 0x32fe1b287e5193e) (w 0xd342238cc506d1 0xe943c44cc38c5e 0xd9c531886f0f76 0x19546618681075e)) (q (w 0x32cc3d18cbf069a 0x111c2368c9f1066 0xd94226844f08d6 0x327e1818ca490df) (w 0x11b434186130cfa 0xfa2659c46708d6 0x170c5004cbf876e 0x11743358669148a)))) (q (q (q (w 0x20545b6882e9987 0x170c2eb882b0b6e 0x3312666c5a10b8a 0x111c5908c97198e) (w 0x33342898666998f 0x1e2427e88b70b86 0xf0434f871f198e 0xc2c18887bb1986)) (q (w 0x11342278447197e 0x20cc587834d08ba 0x20ca38fc8271966 0x272631e89c90d06) (w 0x17743dd823706d1 0x1c7c3d185bd1056 0xd941a688271392 0x29445b471f90de))) (q (q (w 0x170c17184e5153e 0x24b4335866907d6 0x11746598833077a 0x20cc341867c997f) (w 0x11ac23683af077a 0x1c7c65f87e49987 0xd9443788271392 0x21be10e8b948e3f)) (q (w 0x16ec4e787a30eda 0x32bc41788231056 0x273e22e863f0c82 0x3124657c80906b5) (w 0x205461a821d17b6 0x209c22e85b71056 0x13c4e94cc78b42 0x2fa432d876d0376))))))))) (q (q (q (q (q (q (q (q (w 0x208c12782590fca 0x17142e18ccd0b1a 0x28f42df856f0df2 0x1684234845d102a) (w 0x9f43e88827139e 0x209c27c8cc7105e 0x273e1b2871f0fa2 0x15546248b071971)) (q (w 0x16ec415882f102a 0x209c4e787a30b7a 0x273e2d0871f0fa2 0x273a4e9c3af10e9) (w 0x1acc31149cf8586 0x1bfc38885c5199a 0x117407380e10a02 0x1c4610988628d67))) (q (q (w 0x333437f86f901c6 0x1acc3b68be91046 0x1ace234845d06b2 0x19a433383c10a25) (w 0x28f64b485c3199a 0x1acc1ad88090e32 0x139454946b388ba 0x1f9429882c30d66)) (q (w 0x1ace6598833197e 0x28f638c845d1479 0x32d2359c6b310ed 0x2c1e234846b09b2) (w 0x3a4098802306c1 0x7543b68cb71973 0x6dc6414cc7833e 0x20542148bf70bce)))) (q (q (q (w 0x289426f84a70eda 0x2c1c4118cc70a92 0x19ac64486670782 0x139c27e84e50f12) (w 0x119c23584470886 0x272422e844d089e 0x20ac2de87a2944b 0x208a663c2250436)) (q (w 0x2fa407586ff199a 0x331c1b08b970eda 0x1f943598a25147a 0x27246598cbf1066) (w 0x11a422e89cf0a62 0x1ace1b2871f0fa2 0xfa414783c11895 0x221c185833f0682))) (q (q (w 0x1e8c40a8b0f042a 0x1774419882b0b7a 0x273e2d0845d1966 0xc2c5628047051d) (w 0x16f43d18815042a 0x209c2d085dd1056 0x1f4435987bb139e 0x1a6a1b2c3650e3e)) (q (w 0x258a359c0530d4a 0x95c146471f8cb6 0x5140b487889057 0xfc4649819f036a) (w 0xcc419387f70f76 0xc0c226844f088e 0x7458d4963904e 0x1eec19b8ac50802))))) (q (q (q (q (w 0x1e8c04c808f088e 0x55c06186cc939f 0x6a40b48c5510ce 0xcac3fb83f1033e) (w 0x111c27f8789139e 0x11742268097089e 0x273e3d188270606 0x208c2ca810f1941)) (q (w 0x18ec31f8641105e 0x20be234846b08da 0x1f424b1c963139d 0x1e224b1c963156a) (w 0x113c22383a512ea 0xe3a4e7c303089a 0xa443878a25820e 0xda41a6823d045a))) (q (q (w 0x23c1a689cf066e 0x23e1ff87f70132 0x14d45c380cb0951 0xd6c41186c10d9a) (w 0x1e8c0d48be918aa 0xcf419383f106ba 0x195404787d1074e 0x258c1ff87f70d16)) (q (w 0x11741b78a35105e 0x209c08f830308d2 0x2661d883e8811f 0xec4195885f0fed) (w 0x23c3f2832b0fee 0x119c23686110c1a 0x11745e1433786ca 0x1c3e3dd88270606)))) (q (q (q (w 0x20be234846b1139 0x13fc3c48ba91745 0x11342278447105e 0x11361e38904888f) (w 0x113e3f284db1955 0x1252223c827088e 0x20cc2238629089e 0x1fdc1ff84010d0a)) (q (w 0x23c3f283370e1e 0xd943068611104e 0xda2047c46d08ce 0x67c2a44337869a) (w 0xc0c233846b07e2 0x23c34484df0fee 0x119c1b2860d0c22 0x10a42f3408f88da))) (q (q (w 0x208c40a8667094e 0x2c1c22184e709ca 0x1c5439985310a02 0xfa2223c7e50d3e) (w 0x113e65b87e51986 0xfa449683bf088d 0xfc40d681b7034a 0x1a0c3fb8833089e)) (q (w 0xc0c22e86891392 0x119c1b2860d0c22 0x111e047876d08da 0x32aa227c3031591) (w 0xd9c31586370982 0x22b455a81170fca 0x1f44234809708d6 0x1a143d188331992)))))) (q (q (q (q (q (w 0x113c3fb833107fe 0x25e413876d0f76 0xc0c1958ac90fed 0x111c04b88270eda) (w 0x119c1b2860d0c22 0x12b2047c08f08da 0x1234209409781e2 0x98e5ef826286cb)) (q (w 0x100a223cc9106c1 0xe9455a444f83a6 0x119e038816c88bb 0x129a234c1ed10d1) (w 0x3a434e446b8852 0x74c51f446d81c2 0x1db607883888e1f 0xfaa3d1c6f50855))) (q (q (w 0x2a8409747bb876e 0x52c46581048fa3 0x38434e47e5819a 0x13be27786388fef) (w 0x205605c80bf054d 0x1584470893914c1 0x23844a248238b72 0x1086210849a904f)) (q (w 0x26a417c08f10ad 0x23c3ce409b811e 0x20ce04788808f3b 0x237242bc08f1249) (w 0x23c50a485f811e 0x220604788f890d3 0x2702465c08f11f9 0x23c17948dd811e)))) (q (q (q (w 0x23e604789d085e7 0xc6200cc08f0031 0x23c00b4319811e 0x3e047800e802f) (w 0x24aa47ec08f151d 0x23c4994925811e 0x24ce0478bcc9257 0x271a4a2c08f1779)) (q (w 0x23c4d44963811e 0x27060478c3c9353 0xe424e3c08f17f9 0x23c63f4391811e) (w 0x273e0478c2c9393 0x327246bc08f11ad 0x15842bf408f811e 0x8ec2bf49d18476))) (q (q (w 0x139428b4a158c5a 0x272c4f78794946b 0x4bc07888ae93df 0x1e2c3258790947b) (w 0x2a3e2f88596947f 0x13da562c1f904ed 0xebc1c44b0782a2 0xb845c94b1b849e)) (q (w 0x2ea61d783ea9747 0xe225dec181025d 0x26a5e1c03b007a 0xfc25e4bcd8bea) (w 0x6045c94bdf8076 0xfac1848bfd841a 0x2fdc1f8835b15f2 0x6ec40f804f025e))))) (q (q (q (q (w 0x47c30d88411472 0x28e631e88011062 0x30b624484d90929 0x18f451c86411076) (w 0x26ea51cc63d0f5a 0x108c24c4c3d885e 0xd4c1aa871d1897 0x295421c4c7f8fc2)) (q (w 0xfac09784170302 0xfc418883090932 0x190431f85b5009e 0x327600c871c9923) (w 0x1264211841f002e 0x31fc31c8ae50cba 0x1354321863b1922 0x158461e84890376))) (q (q (w 0x20e42448c90987b 0x18fc0dd8c3d103a 0x25ba61ec4d50c82 0x1ffc63fc35b0412) (w 0x18fc51c861b187a 0xd6c1068a4a987b 0x3840b98af9154e 0x30f43fd835d01d2)) (q (w 0x3c40974c3d8c36 0x206c409886e9923 0x4bc5588bfc90df 0xc4418483eb06b6) (w 0x3a4437804f07e2 0x186c26a81bb137a 0x2ff643c883c90df 0x21be61e861b10de)))) (q (q (q (w 0x30f443788790ff9 0x186c63f486f8c36 0x31fe31f87ab187b 0x32865ca8bd51869) (w 0x32ae1ae80e901c2 0x1e843d38c7f0f52 0x20e2437c61b10de 0x20da63fc42f1376)) (q (w 0x186c63f8cb390f2 0x28e461686410c7e 0x11ec2a34cb790de 0x1a0c2f8867d11ba) (w 0x18ec24484d917be 0x190c3cc863f0f56 0x190465b87a50a3e 0x1612437c86f1472))) (q (q (w 0x239c5a54a39883e 0x17c42db86390b2e 0x2d2e60286850ac2 0x211265bc5650c71) (w 0x30f44ad4cbf90f2 0x32fe31e861b197e 0x239a661c0e70ef5 0x3c39b4cc78bee)) (q (w 0x239a664c0170032 0x2d2a666c6850be2 0x21bc31d8c7f0912 0x103a5a5c6410c7e) (w 0x107c22b80170032 0x14944d38ccf8846 0x1a14473867b0bda 0x2d2c3f6883907aa))))))) (q (q (q (q (q (q (w 0x18fc437811f0c76 0x239e65f86430c82 0x27a25a5cccd0fd1 0x33344374cd1999a) (w 0x1cc2ee8c2899a7 0x21bc6698cd58fd6 0x5644738cbf0c86 0x335c1bf835a99af)) (q (w 0x239c31f83570c36 0x13fc669877e86ff 0x190c4378b4b0c86 0x1e42473c37f197e) (w 0x334e41f8b4b89fe 0xdfe31f837f11ce 0x333c473c62f0931 0xdfc66bc65d0cbe))) (q (q (w 0x16c440d4cd9997e 0x11bc3094cdb8b6a 0x1f0421e832b19bb 0x1a142f8804f082e) (w 0x336c40d88e71292 0x21e630d887899bf 0x2ff443784d519be 0x336465f837f0c36)) (q (w 0xdfc43c884286ff 0x1ce21bfc63f19b2 0x2ff600780170032 0x1cb465fc423092d) (w 0x136431c835506a6 0x15844b5863b0912 0x18f4320883b12b6 0x13645264cd986fe)))) (q (q (q (w 0x18f4320883b19bf 0x20e266cc37f19b2 0x18fc343890d19a2 0x21bc1bf8cd90c82) (w 0x20cc438809a99c3 0xf5c4f487450a3e 0x1a1c67083d507b2 0x190c437837f19b2)) (q (w 0x31fe31f8c7e99c3 0x2de2671c64119b2 0x125a672c4d9199e 0xdfc67184d9199e) (w 0x338432f865d0c5e 0x29dc24d4cd999b2 0x13642d8821d0c32 0x211431e86411076))) (q (q (w 0x29de66c837f0c7a 0x2512663c65d198d 0x249c505896304ea 0x334431885f113e2) (w 0x18f44f48839085e 0x2516320863f0d0e 0x1a1c4a28cdf1219 0x2436437837f14ee)) (q (w 0x147c41988711195 0xf5c32189e90e8a 0x29dc343890d07aa 0x184a1bfc86f06fe) (w 0x2a4442b88e708b2 0x18c432f85291416 0x17c46668cc70cfa 0x1e9431f87ab0d0a))))) (q (q (q (q (w 0x190c3cc83d50c82 0x18f41bf87ad10de 0x21be1aa8bf086ff 0x238410382f90579) (w 0x17340898a150822 0x24e443786390b2e 0xdfc1378b670b72 0x18ec4ad856112d6)) (q (w 0x18f4320883b0912 0x239e5d4839291c3 0x6ec49c886f11c2 0x9bc2dc8b671002) (w 0x158431d837f12d6 0x18e2470c63d12b6 0x186c655490d8922 0x18f447088451062))) (q (q (w 0xd6a470c63d1082 0x231c2dd8945974a 0x186c41188450bba 0x20ec4b683e5023e) (w 0x256c137863b0c82 0x18f44b588e106fe 0x258e2928c3a91c3 0x197c50acccf0b01)) (q (w 0x2e96135809a94ef 0x2d9a5f8c5c70735 0x18e4663c26f10de 0x33462dc85611272) (w 0x16ec2f8842f0b31 0xdfc4f4826f19b3 0x12cc4734cdf91c2 0x122431d81bb092a)))) (q (q (q (w 0xa8c02084388967 0xc9c1ad82090aea 0x20f42d785dd0f7e 0x158421384b31032) (w 0x165c2cc88610c6a 0x47c30d863b04de 0x17c41bf85bb19be 0xaec52144b391c2)) (q (w 0x12bc32f8b068577 0xaec6098495199e 0x26fc2cb82690f06 0x15844dd89d1182e) (w 0x1fac2f885bb0912 0x26f407480e11942 0x1fa43f184ff0efe 0xdfc31d8cdf0966))) (q (q (w 0x202a15dc64311c2 0x126466784b38cba 0x18ec1aa8c3b0a4a 0x174c66748e78912) (w 0x81c2c0863915ca 0x99c1a98565045e 0x16f460b88e70e6e 0x3a40708ca11086)) (q (w 0x20e42448431137a 0xaec3f6883f105a 0x18fc470837f0c76 0x2a3a15dc6430c82) (w 0x174e13785b90ac2 0x175c070821305e9 0x16bc624835d06b6 0x1f743f985d30ffa)))))) (q (q (q (q (q (w 0xaec3fa87fb0ffe 0x186c31d863f0c86 0xaee470837f0c32 0x9bc2cd8c1d10dd) (w 0xbc5a042f58c6a 0xd6c104829f1006 0xe2c01d811511ae 0x18ec13783d50712)) (q (w 0x27fa2e9c37f0c36 0x1dfc66a85b90662 0x23841bf84ff0ba6 0x174e3218cdf0576) (w 0xf541c586311999 0x190c2e987e904de 0xaec470837f0c76 0x18fc32088388ba7))) (q (q (w 0x301c46c89328c33 0x334c1988a310b7a 0x190c3f688e1023e 0x174c31f837f0576) (w 0xe8c44287c291cf 0x334c3428331080a 0x1fb41ea88e71086 0xaec2e9863f0c86)) (q (w 0xaee470837f0c36 0x167a2e9c17b0fc9 0x20ea3f2c5f70ace 0xaec26c86411212) (w 0x238631e86411076 0x1662473ca191789 0x33624dec5bb0be2 0xdfc13782bb185a)))) (q (q (q (w 0x10bc2cf437f91c2 0x239e2dd88e691c3 0x239a4dfcc2d13d1 0x26fc15d48e78be2) (w 0x10c444e437f86fe 0x186428f863b09b2 0xaee1bf82bb12b6 0x4fa1bfc5c3162d)) (q (w 0x16e449c495b80b6 0xbd41798138937f 0x16c1378389071e 0x290e0d48bfa9433) (w 0x19f202bc0570285 0xebc2f08b078a06 0x2fee4058cce978b 0x301e1208067006d))) (q (q (w 0x328661188dd1101 0x333a669c2730b35 0x2fc3074cd58cbe 0x17e447040bf8c1a) (w 0x337e49288528bf3 0x3c00b80190e5d 0x338e063893c99c3 0x26a673c1d10135)) (q (w 0x4f40a1810d00ba 0x33a600b8766821b 0x19da675c26d0135 0x2eea676c65f0a4a) (w 0x11bc21e4bbb8b76 0x7740e5809a99df 0x108c123858299e3 0x14a6294809a848f))))) (q (q (q (q (w 0xe4225fc65d097d 0x9bc1c44cf384de 0xe3c1a9872c99eb 0x21e44224cf792da) (w 0x33da43cc63d187a 0x1d6413785bb1432 0x21e43d64cf7821e 0x1ddc4b5863b19ee)) (q (w 0x18f4320883b0576 0x33de026843a90f3 0x281e503861b06b5 0x31fe43c864118fd) (w 0x184267cc46f0869 0x31fc6594cfb8172 0x242463fc6410c36 0x197432f80189967))) (q (q (w 0x33fe216843899fb 0x281a680c417123d 0x30f426d827d0576 0x33a2503cc7f1966) (w 0x242261ec00f0032 0x136c09e4c7f89b6 0x1cc3bf4cb3821e 0x1dfc614807299d3)) (q (w 0x290e0638a429853 0x26fe31a89bf198d 0x136c5f48b6f0821 0x16ec50c4b6f821e) (w 0x331e3a78a198012 0x21e2294c5290cf5 0x281c3d2826f19b2 0x31fc3ae4cd98c82)))) (q (q (q (w 0x142503ca070576 0x3362028c439123e 0x12d41c94a07940e 0xccc4a24d038d02) (w 0x18b431a8d0311ba 0x16ec2cc8c630b2e 0x21e430d863b0be2 0x21e6503826f19b2)) (q (w 0x27a415d8c7f0ec5 0x4e243cc64310f2 0x10c45f449458082 0xaec3ba8619140f) (w 0x18fc32188790fda 0x31bc0c988c08577 0x334a43cc24307c2 0x2bb45964c638ad2))) (q (q (w 0x2cb60e8885e95db 0x334e19e83b7072d 0x199a596c1351659 0x337a66ccc890df6) (w 0xe3c681cc2f026e 0x19642dd859b0c6a 0x22c0304d0584de 0x341e1b483e1005a)) (q (w 0x4e4684c02d00c1 0x2fca0c6c08b031a 0x2a143e94bf38cb2 0x343654287bc9a17) (w 0x1eec687c5350cd5 0x2112689c3b71a23 0x219c104821d12de 0x342a68acd130f5a)))))))) (q (q (q (q (q (q (q (w 0x345668a87db09b6 0xa1a68bc4f919b1 0x2a143c54d198616 0x34760da897c9a37) (w 0x1bea223c44706b5 0x348627c8d1f8b86 0x1df2691c4ff0ef1 0x33c1ae4d2589fe)) (q (w 0x2d725c3cb870202 0x2940e04b5d8782 0xedc3dd817307d2 0x209408f8159067a) (w 0x349e42087a7161e 0x111a5ecc34117b1 0x6c434d4d298d9a 0xc445434d2b8346))) (q (q (w 0x34ac1f883eb1a5b 0x1e345ec8d291a57 0x1e9c5878d279a4e 0x34543ea8841104a) (w 0x1ff42b0859e9a2b 0xa3c146821d049e 0x199a697c0a5009a 0x6fa697cd2f0bc2)) (q (w 0x1fd46978a9f1912 0x24f20dfc5b50a12 0xd741ad821b041a 0x1ac2697c6210906) (w 0x34c65c386c31912 0x12a469881811209 0x6fc29c84711a5e 0x10bc3fc87f30a12)))) (q (q (q (w 0xdbc08f815909b6 0x1f2426187f50cb2 0x34543fd88010f36 0x6ce0d98c38837f) (w 0x2f646948c890d35 0x34c627f87809873 0x6fe68a87fb037e 0xfa418185bb05e9)) (q (w 0x43c67a838f075e 0x338a68ac26f0cb2 0xe5c1098d33804e 0xcf41db886710ee) (w 0x18d44704d35906e 0x199c1d785e10716 0x14241378659120a 0x2d9c5428d349a6f))) (q (q (w 0x196408f8d15085e 0x286439e4d3584de 0x1964087896d17e6 0x6d43dd4a1984de) (w 0x1d646824d359a6a 0x345668a842f1a6a 0x34543ed8a191a15 0x10bc6824a19837e)) (q (w 0x6fc50c875309b6 0x25b45f98cc69433 0x331e1378659021e 0x331c682cd370ff1) (w 0x28643fd8801037e 0x286628386fa837f 0x19ac16d85db0cd2 0xd9c1d283e11a1a))))) (q (q (q (q (w 0x43c6178587075e 0x6fc1a6838b168a 0x298c3e24cc78cb2 0x1eb4685c367074a) (w 0x19641c583af198e 0x2bda663c1bf069a 0x34560ac83671572 0x331c69ac8410f4e)) (q (w 0x4e2663c1bf069a 0x341e1a6838d1a0e 0x34342ee8a85106d 0x341c0838c6f0492) (w 0x308c1b38369074a 0x6fc32c834d165a 0x136c663827304ea 0x82468c87c498df))) (q (q (w 0xd9c2da8369074a 0x31bc3d68d0d903e 0x331c12781bf069a 0x31be0df834d1a6a) (w 0x32a61a68ca90715 0x924663c5dd0ff9 0xe9408387b30e9e 0x9cc1b383691a0e)) (q (w 0x136c3fc8ca904ea 0x2cb463788010ff6 0x31be0df834d0cb2 0x1dea0c6c18d06d1) (w 0xfa41f5830b036a 0x341e49781389953 0x136c63784ff1a35 0x346e27f87929a33)))) (q (q (q (w 0x1efa68ccc6f1a32 0x9d414388790616 0x2d141c68bf3049e 0xda410486591846) (w 0x6c434f4879869a 0x176c4be87030346 0x90c00d4d3589fa 0x34d43df8d398462)) (q (w 0x20642da8879020e 0x20941a68b0f06d2 0x1e9c3c68841037e 0x34c243ccc6f1a32) (w 0x21e643c87fb18de 0x31be11a82490e9d 0x2d1268cc2ff11c1 0x308c43c826f1a06))) (q (q (w 0x6fe32c81bf069a 0x1df243cc30f07e1 0x1ef2681c7af1a3a 0x30e268ec78b1a3a) (w 0x1dec3db87b90366 0xd046264c398a12 0x25d41b0828f067e 0x30e41858215110e)) (q (w 0x32a41e08d1d1a06 0xfac6948d2c9873 0x1e2c0da8bd912ea 0x1e12626c7d31042) (w 0x340e3c88ca98852 0x7041db80a507d1 0xcf43dd8aa702e6 0x34b604f81c09a3b)))))) (q (q (q (q (q (w 0x130c08f88991871 0x34c636181009873 0x2e744be4d3b8d62 0x34bc2354b9d8bb6) (w 0x28c1474d3d8a12 0x22dc10e83111a7f 0x350633385e30df2 0xfa46a1c2ed0b21)) (q (w 0x1b0c358830904ae 0x12ac4cf850b170e 0x34bc40f8429094e 0x20c4423883b0b56) (w 0xdbc08f84db1a26 0x35162618159037e 0x12b45d086c1170d 0x142459984290bc6))) (q (q (w 0x2d7426d87a50f3e 0x35143d687ab0f42 0x6fc261836f023e 0x120c5c18a869a8b) (w 0x10a4253899f095a 0x142448283c10f9a 0x1e5c2d584db0fa6 0x35143e787db0fb2)) (q (w 0x6fc261836f023e 0x13e46a087909707 0x14245878b5d09fe 0x35042328b329a83) (w 0x136c6268c390586 0x346c69184c31132 0x2e0e0df8b831a4a 0xfa41f583110381)))) (q (q (q (w 0x1e9c6088d269873 0x1f54420883f104a 0x1fca5c1c1bf1706 0x13fc26d87f91a7a) (w 0x20043cd87fb0ffe 0x130c08f8b830f92 0x21a416c4b83837e 0x348e29a83ea989b)) (q (w 0x43c1c683af1a21 0x34465c1834d0cb6 0x2e743c583a50f79 0x2ad45ae84f909fe) (w 0x344441088391822 0x22da5cec1bf1706 0x22da688c4f91736 0x2a145ce4d25933e))) (q (q (w 0x136c54287a4973b 0x2c3c5224b9d973a 0x196c087838d075e 0x20945c1834d106a) (w 0x162a693cb9d0f4e 0x2164168855513ee 0x10a469a87bf1576 0xd9c1b488190f1a)) (q (w 0x349c3458c111a2a 0x20fc5c1834d0b56 0x2e743d38825037e 0x27de53d8b4485a3) (w 0x29ee12482350035 0x12b44cf84831a75 0x47c54c8b9d894e 0x142421487f506de))))) (q (q (q (q (w 0x1fcc2d58b330bca 0x130c26d87f91a4f 0xb443ff87fb0f36 0x14d44be42d1837e) (w 0x95c3e283b5173a 0x47c6858d0d074a 0x16ac42084c31062 0x20ec40f842906ce)) (q (w 0xd341b78d1b09b6 0x1eb440088411706 0xb460df82d1108e 0x2e0e5e18ba50711) (w 0x4e25cec1c519cd 0x1f2a5d2c05d03a2 0x10a421c47cb8826 0x1eec52183e899cf))) (q (q (w 0x9c19e83b7072e 0x290e19e835d06b6 0x2a4c23185090fa6 0x4e40e2809a9a17) (w 0x163a686c05b174a 0x129c30e866b1636 0x1fcc2d484291637 0x1ffc26184db0ff2)) (q (w 0x1fca69dcd13037e 0x3c408787f9176a 0x6fc3ff84c31a76 0x136c3fc4d3b9a26) (w 0x34ee6898d3b0a12 0x34f6116823d0e71 0x21dc1ca81ef1a65 0xedc19e8867072e)))) (q (q (q (w 0x350608f81591a67 0x351634886d704bd 0x187c19f8c110b1e 0x2f641b0835b01d6) (w 0x19945c483889a8f 0x7b45254b89875e 0xac4c7858f17ba 0x6c409c80410872)) (q (w 0x2e241f583e9033e 0x2c6c28785111a8e 0x10a46a0878d17b2 0x9f41b788190b52) (w 0x136c41a84c3104a 0x222414f4d49907e 0x163c12789251a97 0x10a425586210c3a))) (q (q (w 0x130c3a988190b52 0x7026a6c8350faa 0xfac1f480a5060e 0x42c09b8d4c9a9f) (w 0x1f546a480f1021e 0x1fec0df883f05a2 0x177441e4d499a76 0x8fc6a8c7bf1a9b)) (q (w 0x354e1a68369046e 0x3556116823d0035 0x34ec1688d531a91 0x3526135829e9a77) (w 0x67c0e28ba91705 0x26a5d4cba50272 0x8ac14f8317064a 0x355e0f6858e9aa7))))))) (q (q (q (q (q (q (w 0x12aa6acc98f127a 0x35646adc483018a 0x10e443388770056 0x47c0ac8ba90082) (w 0x248a5d4c4291062 0x129c25580eb0a16 0x187c30e855d06ba 0xebc1c4824f0b1e)) (q (w 0x1e4c0da8bd907d6 0x16a41b7811f1752 0xa7a491c429136a 0x22243ac8ba9924a) (w 0x188430e858f049e 0x3c408581370956 0x211c40f84290b52 0x130c40f89230986))) (q (q (w 0xb4426d883b108e 0x34ec4008841037e 0x357639485e89ab3 0x162c17585d90e16) (w 0x21142aa89b51306 0xda411b823f0f8a 0x130c40f85a90852 0xd3441d88411062)) (q (w 0x136c4238d590fb6 0x6fe69d81bf05a2 0xb4631b886f12c9 0x14e22ecc3110d35) (w 0x10c4457486f8152 0x87443349658cb6 0x43c2c389649a77 0x357e08789649ab3)))) (q (q (q (w 0x4fc09e80b510bd 0x358e32d810f1ac3 0x349a6b2c4ff0f15 0x6fc6af87f9098e) (w 0x349e689879b0b0e 0x34a2695cb0f1a55 0x34ae6958d2997b2 0x14442f183111119)) (q (w 0x19ac33483e90a1e 0x356441a83b71822 0x6fc69387fb0f4e 0x35665ed85769a4f) (w 0x81a6b3c1810951 0x1d3c1cd82730556 0x108c06180c71682 0x23fc24d893d0ffa))) (q (q (w 0x9c104820d043a 0xcf427f887706b6 0x1e6c0df811f0f92 0x344c3a38d270ffe) (w 0x35ae1a68d629ad3 0x1eca68bc5db1a2d 0x13fc3c08d17074a 0x35ac3fc850906ce)) (q (w 0x6fc6898d69069a 0x34ac68e4d139a4e 0x1f543d38825023e 0x6a68bcd130ff6) (w 0x123401a87bf0462 0x1e3424a849b1a6a 0xda44128d15161e 0x1e9c3fd8d17069a))))) (q (q (q (q (w 0x26a2689c1bf1a26 0x25c58d49a9821e 0x3456083813e9637 0x104268bc039027d) (w 0x26a44b688e912b6 0x26a61378659021e 0x349e0df8d131a6e 0x34de3e988211485)) (q (w 0x2c6a68cc5691a31 0x1fcc58dc5a90852 0x357a6b4c509098e 0x2d0424b4d6b837e) (w 0x2e9402d885f0c6e 0x342a6b6c13f027a 0x349c69b4d0b9ad6 0x344c0df8d0b1352))) (q (q (w 0x357c6b487f89a17 0x3412693c7ff037e 0x6fc6858d271352 0x24bc0a04d059a26) (w 0xfaa5c4cb89125f 0x3c45b9866516b2 0x2c6c21485a91712 0x163c2f18bb69713)) (q (w 0x10e4015898f0b16 0x351c2878b890082 0xdbc2d484291636 0x2fa441a4b8997b2) (w 0x209440c84311712 0x6fc6a0878d107e 0x2e263fd8d1304fa 0x6fc5c48d5f1095)))) (q (q (q (w 0x6a5c4cd050faa 0x19645f9838f06aa 0x26c68c8952976f 0x2edc083810b0036) (w 0x19643a9805b00ba 0x2d643dd4bb784de 0x2e244d48bb70ff6 0x2d6668981bf1a0a)) (q (w 0x8b4612840f092d 0x4fc1b48c530076 0x8b41b284949713 0x2ede02d803906d2) (w 0xd345db8d151711 0x6fc6898b591a0b 0x2aa60d48aa896b3 0x318a685c1070e59))) (q (q (w 0x2c2a689c6590b6e 0xb6c04d4b0b954e 0x1b0c0e281d10d62 0x142c0788b870276) (w 0x56469784a70956 0x20c43ac81bf023e 0x1ac65ac836f1082 0x1a6c28581810959)) (q (w 0xfc41f58d290612 0x267c3588793036a 0x13445f4883b0852 0x16ac418881f0862) (w 0x2d644008841108e 0xcfc1a08b808d63 0x126a4cfc35b06c2 0x10a421c8417037e)))))) (q (q (q (q (q (w 0x1ac4020881f0b56 0x211c6af8a371076 0x1ac65ac87ad037e 0x126c24a842306c9) (w 0x24f21b2c7591a26 0x31245c0c33f0682 0x8745ed835b06c2 0x10bc2da8365108a)) (q (w 0x2d640ac811f103e 0xa45f24365837e 0xd925c3c33f0682 0x21021b2c1bf1212) (w 0xd943c94d1389fe 0x2d643d686b11a26 0x31c21b2cb590fb6 0x6a455386b18bb6))) (q (q (w 0x1f141858b9b07e2 0x210468d883108ba 0x2d6440087ad06ca 0x344e0f6893c86cb) (w 0xd741ad858f004e 0x12ac310861d0906 0x16a4214892301e2 0x20ec51b881f023e)) (q (w 0x1f6c42088471abe 0x337a51bc1591a0a 0x8ac17b4cdf8eb2 0x16c39683530ad2) (w 0x21142ee87c519be 0x41c085842f16ce 0x196413789a91ada 0x6fc1b28759146e)))) (q (q (q (w 0x125217bcb591002 0x3c425589a988fe 0x1f6c26884291246 0x10c45f4883b1a0a) (w 0xd944208847103e 0x248e5ac8801037e 0x1cb419c805b1a95 0x33d44a9838b020e)) (q (w 0xfc418183eb075e 0x6d4491865904de 0x200442082f70f26 0x6fc1b28d050fb6) (w 0x31bc1b541bf96b2 0xd96124878285ef 0x1e0e12482350e45 0x248e2f0824f0b31))) (q (q (w 0x27ca437c0a510dd 0x16ac5298ca71936 0x7e459749f384b2 0x155a51bc59b0b2a) (w 0xcc2124b2f89ca 0xd9611a836496b3 0x332a637c44d0ff1 0x9644c14ccb8352)) (q (w 0x8d4124873699bf 0x3466121836a9a2b 0xfbe0de830f07dd 0x28ba693c08b00f1) (w 0x109c5bb4a2f84b2 0x9642d585911126 0xef46918b3696ef 0x2d965b2866a9a47))))) (q (q (q (q (w 0x333a697c45b00f1 0xda269bc48b0b82 0x350631b848d0f06 0x13142d68429177d) (w 0x128e251837c898b 0x2efe404821106b5 0x25fa6a3c23b1885 0x226c5c4497f8b46)) (q (w 0xedc53c4b89976e 0x29e60df8c7f1a46 0x1fe25dbc4db18dd 0x1f742268bb71212) (w 0x6a53cc1bf14f2 0x18d41b44bb79842 0xb8c2e1888c98df 0xef449683eb014a))) (q (q (w 0x19ac33485110a1e 0x31fc41a87e9077a 0xb8e0df8a790ff6 0x17661f88d290bb1) (w 0x238c05282df08d1 0xdb2234c3e907d6 0xdb2471c8ad1816 0x24b6469872d0492)) (q (w 0x11a253cc30918b9 0x11a601387df018a 0x2d7c2ed8cad173d 0x26341d884689a47) (w 0x2104418835d16be 0x20040df87ef0676 0xc1c6914d4b85c6 0x29e26b4cb9f1abf)))) (q (q (q (w 0xc2c5cf4d6b9736 0x108c3964d6d8bb6 0x31646b7c34f1006 0x35b43e2824512e2) (w 0x35b641888e30f5a 0xe943e28d5f0131 0x1f126b6c8311ada 0x1eb447183a51abe)) (q (w 0x2d7c2eb8b9f1ad6 0x13e43c98d6d108a 0x20c46a587db09fe 0x210440081bf0fde) (w 0xc4453c41bf85c6 0x141e283866a85c7 0xa8a53cc5630afd 0x1be25cfc24f0082))) (q (q (w 0x188a6a5c21d042a 0x4ba6afc809090e 0x176c65640a38146 0x35ae174858c995b) (w 0x2ea26b6c2f90bf5 0xbe40fd4ba9985e 0x13c2da828e9ae3 0x245611a89149ae7)) (q (w 0x2a5e5288a970cd1 0x1ab26baca011069 0x2b4c5954d77836e 0x32b61838cac9af3) (w 0x1e5412182310e45 0x8b411e87209af7 0x25da6bdcd7b046e 0x8fc3c149778cb2)))))))))) (q (q (q (q (w 0x1de411e87348f07 0x10a433285909afb 0x2eaa6bfcb1b0b52 0x41c6bd4d81846e) (w 0x26243114d83827a 0x3724c4c5550b4a 0x2eaa6c2c111029a 0xa326c3c791048a)) (q (w 0x30c34a4d89809e 0xe540fa82609b17 0x2b5656b8ad49b1b 0x70256ec1a515b9) (w 0xc0c3074d8f82f2 0x5c0078c9c9b23 0x364e59f84a8993b 0x26226bbc1a51aed))) (q (q (w 0x251a4c4c429135a 0x361c3e14d958cb6 0x365e0d883f09b0f 0x366601d81150135) (w 0xa7a6cdc34106b9 0xd345744d9d80ba 0x2d6622d8b5895d3 0x266264bc34f192d)) (q (w 0x19646314999873e 0x1f9632887e498c7 0x33b225fc651097d 0x9f444c4ced8ca6) (w 0x1f7e15d87de9b3f 0x2542502c6891409 0x77463249518aca 0x1ce1d0807298cb)))) (q (w 0x2742233c3a508cd 0x18ac4df49d18b6e 0x36863258982937f 0x27226c2c3551b09) (w 0xaec4d149c98d0a 0x239e32988e69347 0xbd2603c059180d 0x2f58c56))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,32038231518424479794610180),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(40,5354813653491273922465216791248900),(42,193140408490553001469529890820),(43,972865490711093381),(47,83572548509828),(48,92368641532036),(57,869294795788623926),(67,1824000733125787664),(71,6936754987919419211910),(75,5571448186699267104838),(76,4362526768),(77,95668115996806),(81,29319919509874975954878481),(89,1031423832416952477),(95,140753462165649),(109,55528894341140),(134,65289927142860925175013510),(139,819742003801809042),(140,963857191877664914),(141,963870386419859607),(142,963870386419851410),(185,4362485791),(198,57732886409686329270149270),(217,3579091737048036646929),(223,1144037463540572278),(224,237708063293524588113074257936),(251,463895503181217827),(253,8633922999994717413516),(255,15704875175),(257,1126035160867070115),(291,125909249400965),(298,193135270371347694958948777988),(305,252563344060155608334577418256),(306,70124191579785292424700040),(315,819750800968704162),(316,1035923583082487970),(317,1035927981531652258),(324,4095645584566042001416),(342,15369396357),(349,974901),(360,7969961814379738636420),(369,628911625031406143798063210526),(377,105015240040582),(378,8560329682332482404521),(379,69218087569438072414289984),(396,869292046472691846),(404,869289846845448337),(407,8560158537849054044293),(411,12282405028),(431,454893802491289620),(434,8449428540408032542774),(442,2109588495269298967992738181750792),(443,34088551759894),(447,61029741183025),(452,104465886920854),(456,609124836751509062139663032454),(462,69822679695386),(486,14462819353826146312208),(503,436884902143959057),(519,887298196832829572),(520,109412279795844),(521,950348591616016516),(522,1022406185653944452),(528,14497194117),(530,125358017388676),(533,179226167279687),(534,179227241136199),(535,1753287),(536,1884359),(539,98531291680770756681695240),(546,222658218901582),(547,218256615178269),(550,69825498636343),(551,7121298999746992775321),(552,986377388634980484),(553,1058434982672908420),(555,128657491853447),(558,100617462063261),(563,815246650847215749),(564,2393517471524357842078643035291669),(565,35667112131297494145056841),(566,1842001386934575125),(569,3911115112128344293392),(570,184724396580880),(572,1153052360249286801),(574,123159329734800),(579,1787978535861379090),(593,35666521785938191541747750),(601,9408947492308190380210),(604,999917878962077846),(607,1153061708111863998),(610,292184982690296558075722932262),(612,3579091736497542848537),(631,9076816020391130185906),(642,3911146645022921048080),(643,572022030372397118),(649,12913153249393756520478),(650,12913288357932669026334),(651,12913288357382577635358),(660,5192928283521803664847668568522886),(661,1008928926708973726),(662,1144037465621479582),(663,1144036915530088606),(683,3726688208735696994308),(684,6715371477258046119973),(687,14905446649199623692322),(694,1053968771944571042),(716,1071984270166769830),(718,77380661339775979484528808),(722,4353895527687310065702),(729,3726571092053426774024),(745,3320801272524366372887),(748,193138293128650120546559967261),(755,1648378493627318318),(756,1648386740300103726),(764,77078097838972648086167718),(765,1144045712696983726),(780,15436791927),(830,1153061708313116862),(831,62870636635070971071570060),(838,30224768984008544149979140),(839,213862125879374),(840,216056316706820),(841,27202085455049552476389380),(842,218255339962372),(843,220454363217924),(844,220459195646030),(845,1783468336479453200),(846,224852409729028),(847,1842015131635269648),(848,9445602264932320272537),(850,3252489),(852,3219725),(853,1751943139087859728),(854,1765453937969971216),(855,1801489334743490578),(856,3579019656362375495696),(857,193140408490507962174721302532),(858,160631556181250641397687526341465732268048),(860,3219733),(861,3252501),(864,3252503),(866,3350807),(867,3219739),(869,3350811),(870,1787958191875989522),(872,30225064149928122012286980),(873,3252517),(874,3350821),(876,3252519),(878,3350823),(879,3219755),(881,240183944073206745197961347088),(885,89070240825423),(887,3252549),(890,3252551),(892,477436542123098156),(893,499957839600238638),(894,32040297805993104481304610),(895,477434343099842588),(896,1837518131762454546),(897,224307486343246),(900,14647192232167689969698),(901,216061149134926),(902,2251609940124814520603068091187230),(903,58337681405925716353327257),(904,262473817026211130843471167492),(905,3837138964855463813125),(910,89070240825416),(911,968378385771675801),(912,774708206148550700),(913,756693807639068712),(914,9076766462650871070867),(918,1144003375592931454),(919,1026909785281298532),(922,729668911339962396),(923,1035916984536039526),(924,963859390498111574),(926,810737003167514676),(932,126456052408487),(935,864780198695960640),(947,729666712316706840),(950,104465886920727),(961,1031423831544315944),(963,47152018080063421482762256),(964,1053962173263609884),(974,631419546219453162339865665670),(977,218258830065735),(986,108312365498509),(989,8523358240),(997,89070240841860),(1000,14623252374567789938612873615120596996),(1007,34088551882774),(1010,1148547113099509926),(1016,8412471988114417819676),(1019,15089675361768039424004),(1025,1605811),(1026,64877964705827),(1027,14094540941),(1028,218256615301124),(1029,9224480051571094864050),(1030,8191327264458147020934),(1031,83569393999896),(1032,10201342041),(1034,1044950023857815697),(1041,74357461333478982598983826),(1043,74357461333482831091122322),(1045,3837386664484639416328),(1047,1013405584475791494),(1049,1013416030708703366),(1060,123159664853081),(1061,15034138713),(1062,3468384250457521315862),(1063,3579064714899979952159),(1064,4058752127206357917737),(1065,1040432131049070728),(1066,815244452360765512),(1067,106114751643782),(1068,1049465169162641573),(1069,23575861470594267242283024),(1070,9445804950009054306449),(1071,9076622340864248823952),(1072,15033630809),(1073,3911115110476123619332),(1074,3691421716),(1075,434212),(1076,97318390186118),(1077,1026915284316102803),(1078,1153047410030968977),(1079,436900846807425041),(1080,1153045214564450449),(1081,1153047410836316305),(1082,53330676531225),(1083,434196),(1084,35737148063761),(1085,127008962420909),(1086,35738289061933),(1087,463904850171019305),(1088,609123930057148854766536884358),(1089,14362542169),(1090,55528894382125),(1091,29140413947945),(1092,11073396786),(1093,869298636763529244),(1094,67703757040557905546559504),(1095,70125409069397757016703121),(1096,64874877337622),(1097,4058752127205888016406),(1098,70126147164304944719536166),(1099,72241767348670681707782182),(1100,15436415081),(1101,1769619),(1102,1108007568621101254),(1103,139646433173529),(1104,35667370430758769427669033),(1105,9224371956382669725855),(1106,122604070289518),(1107,35737349365785),(1108,100065961246871),(1109,10402381874),(1110,12617949331),(1111,1108004270018969750),(1112,14497235013),(1113,74356833937019841417511058),(1114,192971404951630),(1115,3911115110476929024016),(1116,69826907979831),(1117,128099816112168),(1118,1153052362061389993),(1119,8412440461270913384512),(1120,97866870866067),(1121,56631627382820),(1122,8412530542063915925548),(1123,97318120980524),(1124,7121258459103539544200),(1125,1148524020670529670),(1126,9408839395470833500310),(1127,15235481796),(1128,1794264),(1129,125906699329699),(1130,103366241099939),(1131,869292046204256390),(1132,8560158545546373832856),(1133,869295345141883030),(1134,1148522920622030982),(1135,855784545857069206),(1136,9076870067985174937766),(1137,1144017671593205886),(1138,34088551882790),(1139,9408879932815281823910),(1140,1107986124989816982),(1141,8560329682331811217544),(1142,1148518522240098454),(1143,1044934630963486856),(1144,572022031244599351),(1145,103366241132707),(1146,127558852845764),(1147,125905692598408),(1148,869299743725060230),(1149,1044931881915932808),(1150,9445602263833748177030),(1151,1859800),(1152,869281050014171272),(1153,1022374296796299300),(1154,69825498636350),(1155,8302007697010741919880),(1156,1769687),(1157,1144019862763855927),(1158,9224480046622352752787),(1159,1148524020133937302),(1160,125906229543081),(1161,139648178307161),(1162,127558718234787),(1163,572022027553488918),(1164,8523276310),(1165,725165861937872960),(1166,69825297104947),(1167,3837319124235667931153),(1168,139653010940059),(1169,1044962120431427623),(1170,97318121750662),(1171,9408879932814141145254),(1172,77078097843478997297979561),(1173,69822587350213885338714246),(1174,9371977417125360975998),(1175,7969682573058013405246),(1176,1013428677374386329),(1177,869290396399935622),(1178,9076811514592278274246),(1179,1108014716520554694),(1180,1044961022799323269),(1181,1794244),(1182,1254504710997364850692),(1183,9445602264932320223377),(1184,3800358072196287201288),(1185,3800484172986323378212),(1186,87971199107081),(1187,9076766458802244731033),(1188,3557138473),(1189,328785314464317460),(1190,14631002263),(1191,64874877411369),(1192,125907840114851),(1193,1107989974220087459),(1194,53198971810228306418278551),(1195,1040457423171952804),(1196,8043627180838844866706),(1197,972870438513459333),(1198,3246955742287815188500),(1199,3578997135614385790996),(1200,1107986125592977447),(1201,9408825884121054503059),(1202,1035946675980918934),(1203,35738288889881),(1204,217710416576590),(1205,17047142519),(1206,118209782268051),(1207,15504023716),(1208,1031427680909017261),(1209,1031427680909017257),(1210,53330676416541),(1211,1040435979809603753),(1212,122610177499282),(1213,7268485587786221010952),(1214,35737148137504),(1215,531485236082286662),(1216,1031430429688086701),(1217,4353895527688249614374),(1218,391847256133091353),(1219,74356833937021490886369432),(1220,4989925884219801536294328432476233),(1221,193135270555792614949463916548),(1222,3691421732),(1223,3800475185030535200772),(1224,1130507972357013670),(1225,106115020128413),(1226,14497120435),(1227,118760410620068),(1228,106115020202153),(1229,57430728755275263925993609),(1230,4362526752),(1231,310777513762848792),(1232,16577659076),(1233,30240126844950),(1234,29140413816857),(1235,15033991320),(1236,1769555),(1237,1148545463832297670),(1238,5571448183400665071686),(1239,3247018800378709966856),(1240,4353877509441516658758),(1241,213857293451268),(1242,4353868500592994476102),(1243,1144045712361414830),(1244,1153027620230996128),(1245,140203236565190),(1246,1148544911861424294),(1247,1040457420286353577),(1248,64986884071755370049175686),(1249,30240126902313),(1250,11275395177),(1251,9076667379610173989008),(1252,1148524020469334150),(1253,1026913077574344741),(1254,860244157367992361),(1255,77380661164111953040482438),(1256,127008962355369),(1257,105009870544921),(1258,5571448186699267104850),(1259,131404458352758),(1260,9076653868811560542377),(1261,824246703007883400),(1262,8560320698771720708229),(1263,217710416658476),(1264,9224444022773874270371),(1265,11073413173),(1266,55529028624425),(1267,9445602264933595480097),(1268,14362787959),(1269,463904850171043881),(1270,846773498579877925),(1271,1026915284315185189),(1272,9445881511203122495678),(1273,38387748668284466287271977),(1274,139650796011665),(1275,609136019610515430833850171542),(1276,9445777897618387419198),(1277,1044961020786090153),(1278,8191322758108935512214),(1279,1148545463832027312),(1280,4685950428515368550416),(1281,8043753281628209881224),(1282,130856984780945),(1283,126458267099289),(1284,8191327264457341984921),(1285,855784546460819582),(1286,968378385771675807),(1287,972870438983245969),(1288,122604070289470),(1289,85232590921967697662279698),(1290,8634121187518869880996),(1291,9445881505704087896241),(1292,38387490427386481922007086),(1293,8449410519962276364451),(1294,846764701412474930),(1295,846764701412474933),(1296,8671001142324062691491),(1297,3837386668332527419400),(1298,9076622340864584392851),(1299,135805055565988),(1300,4353823444802960932889),(1301,218256615219220),(1302,9445881507353825304736),(1303,35667370430758769628995625),(1304,1148524020133920928),(1305,100065759404086),(1306,1576329145188270110),(1307,609136625549358428175966994597),(1308,127558718431396),(1309,7895936130260004798553),(1310,609131789255657998027789115400),(1311,1035945572509343772),(1312,3286111874179291240596150509764612),(1313,572010484225024053),(1314,314472436832327435990535225390),(1315,1148545463429234833),(1316,1148541614534426769),(1317,554626153516774707917492453380),(1318,2056408),(1319,117659959255191),(1320,8523276326),(1321,4685936917165052977193),(1322,3763523139640452431888),(1323,3837170490052855488520),(1324,141570425727713258927646348601890483273732),(1325,193135270371347692210505252868),(1326,14610226646838981910546),(1327,14757827656764711682078),(1328,8560050449808729768068),(1329,35738289020969),(1330,1053962173263740972),(1331,33549388792942766262992900),(1332,1053962173263904832),(1333,1053962173263806516),(1334,3837107435809445978117),(1335,3579064689608527872017),(1336,4685950429615417049104),(1337,9076870068535265927331),(1338,463926291654434857),(1339,77078282319927483605729444),(1340,129208187396260),(1341,8449617691592382103648),(1342,1053962173263822902),(1343,1008892082800304153),(1344,12148162597),(1345,6752323539688076156936),(1346,69825498636353),(1347,14610393306415957008400),(1348,29140078370836),(1349,69823350677529),(1350,69826907463703),(1351,9408947490659057287334),(1352,1053962173263708200),(1353,69826907979841),(1354,103366241132677),(1355,609136625549358389139008372791),(1356,69826908004383),(1357,8523792463),(1358,237708063957665923211175624720),(1359,69826907480095),(1360,25993897523213369436422148),(1361,4686004467858848030740),(1362,14462679751585358856222),(1363,4362461225),(1364,6510092319),(1365,4362330137),(1366,797194311400996900),(1367,3837233542096906035205),(1368,53332220174368),(1369,75566940325728392431321220),(1370,12617965749),(1371,3837251552646923583513),(1372,69823350808617),(1373,8264956587270854148140),(1374,468400752277372933),(1375,3246919713490326421521),(1376,3246910701343672049684),(1377,103366375415972),(1378,819750800968704165),(1379,9445881521099734106175),(1380,53330676416537),(1381,3246811620502199762961),(1382,3837125451857222836232),(1383,292758717542408217),(1384,1148524020133961894),(1385,64874877280281),(1386,727940178934492593807220350984),(1387,468400752277348360),(1388,3837377657284981891077),(1389,125907236061347),(1390,14610172622886114959385),(1391,2393517470617405200426043208499204),(1392,3837170491702391414819),(1393,982955825293259964260374749202),(1394,1148542164492017842),(1395,51987721358521939121127440),(1396,99517815881782),(1397,31435318297265438485454873),(1398,3320765248126870323223),(1399,869298644078395420),(1400,31435318265738591692202009),(1401,3579064697305511960584),(1402,1157550457016320096),(1403,8264992624863697272860),(1404,35736879570961),(1405,3246847647099859902472),(1406,14905257468874591666192),(1407,69826908110903),(1408,8523595841),(1409,56629211357225),(1410,5638727773255976118991888419274760),(1411,1153061708312854623),(1412,351316508619907097),(1413,193138293128627600349265543184),(1414,1071984270166646947),(1415,69823350825001),(1416,436884901003075609),(1417,1153061708850094302),(1418,292185285143085369019565654038),(1419,499957839600238641),(1420,499956736397221924),(1421,453124442127117468929402527817),(1422,1783468337620508688),(1423,531485786106380338),(1424,815249400700108957),(1425,869295345543512092),(1426,69217681669002059599462444),(1427,869298635421351964),(1428,8265010643660253265948),(1429,27203708912655321822101522),(1430,74356944617484283339317401),(1431,3726688211484476063748),(1432,1153027619627049120),(1433,69826371133527),(1434,9445602264932588716189),(1435,69825297129527),(1436,3837386668332997222408),(1437,9445602257236007321757),(1438,9408947486809759867078),(1439,215425142586392244015402713092),(1440,887309743919513732),(1441,3911101602428973498372),(1442,1107986125795147926),(1443,3246811622151735681029),(1444,9445881507354026639520),(1445,126454307012705),(1446,1153045214162165920),(1447,1769651),(1448,15100960921),(1449,4685950429615417262151),(1450,3173164278886158188548),(1451,9445881521099733590183),(1452,15302434957),(1453,2393537275542229060697059556999172),(1454,69825498456095),(1455,53330676473887),(1456,1031443074071691398),(1457,125906699329705),(1458,534855084482324628209549164567),(1459,9076838541686392299686),(1460,436884902143983641),(1461,178672921362436),(1462,35667370430758769427931209),(1463,7933045808233041830034),(1464,9224480051571229081778),(1465,33249297426088779860983830),(1466,292187098568775836954656432198),(1467,549710667369599468961834393641),(1468,14497276100),(1469,14647169698224553762867),(1470,125359024021636),(1471,869295345544568996),(1472,1955584570788981940228),(1473,7010586999660775391376),(1474,31435871735624144043712520),(1475,324297109879021589),(1476,972877037261103257),(1477,1044943426788049029),(1478,1720389),(1479,38387305887874954501283856),(1480,454906446874968093),(1481,193134666092882810383789850628),(1482,3726679194937694912537),(1483,218256615178265),(1484,29139474292761),(1485,53330676359185),(1486,783714856385847430),(1487,8560081976655387877385),(1488,217710416633934),(1489,1582183945549855294934464673742852),(1490,761194658957279377),(1491,4095582551213219135492),(1492,609121814252456554383209988230),(1493,99517413490845),(1494,14646867932857311076356),(1495,4353827965996116631574),(1496,3800421132487614603289),(1497,14462814860124271362078),(1498,35667112131297494144983062),(1499,8264956586725259378784),(1500,29140413898787),(1501,1153052361994117289),(1502,3246910701343672049672),(1503,1787958192144408580),(1504,1153061709118496927),(1505,12752183431),(1506,1153061699789250623),(1507,178127595151369),(1508,125907236061283),(1509,9445602263833278390425),(1510,1148549307223376006),(1511,1108014716520554662),(1512,1031430429688012966),(1513,91882088771732427979923472),(1514,14647169687227289714692),(1515,468429891147571236),(1516,3557007379),(1517,55531981414441),(1518,4353900032388126613551),(1519,1108004270019068039),(1520,118757927362696),(1521,213310088192004),(1522,324297108603682820),(1523,9445881521098995540151),(1524,118210789040281),(1525,69518842829886841382387753),(1526,8338788606713825362083),(1527,3578997135614587117588),(1528,7181058074),(1529,127005875265686),(1530,9445881518899301408958),(1531,3246955748884884955141),(1532,117658147291287),(1533,75566940555442764048277682),(1534,1053962173935091798),(1535,64875347238950),(1536,7084364974254185283648),(1537,124802489270322),(1538,1148555360443310255),(1539,8449491584205209084037),(1540,106115154485405),(1541,9371761233896812986494),(1542,8560320671284265549957),(1543,572022030774812719),(1544,69825901109295),(1545,1605779),(1546,1859780),(1547,127558718136453),(1548,8560081978854747472005),(1549,1044930232648343685),(1550,1044931881915957381),(1551,1148518522240229545),(1552,12148048019),(1553,135252212596871),(1554,7785341243557791547526),(1555,116010624819334),(1556,869294787264872476),(1557,7268809891495854506117),(1558,1843415),(1559,1107986125593821343),(1560,262473817026211141840735059986),(1561,31435650374687562141933576),(1562,217710081089614),(1563,1148553157863170223),(1564,1947304460244021052212809321119768),(1565,999917328065290387),(1566,1053962173263577112),(1567,824257699868868660),(1568,1040457421293019305),(1569,135805257162916),(1570,2023640),(1571,1144042962843959422),(1572,3837377684774920298501),(1573,15369650309),(1574,6936754984620884328582),(1575,92369782382724),(1576,65289890285392778077814920),(1577,99517749076101),(1578,14610258198427135770654),(1579,16577732761),(1580,815246651317002387),(1581,3557007385),(1582,76771438602466569012625424),(1583,3837359656632313913361),(1584,391843407506751510),(1585,1044962120432017571),(1586,869287647083937937),(1587,127558718480580),(1588,4353895502396998885398),(1589,463901001746030614),(1590,9445881518900173955262),(1591,15235195044),(1592,3911146635674320617488),(1593,3726679194937225101328),(1594,262472607657557064056536449028),(1595,212949262803023434589264822288),(1596,688321261383786147337877004296),(1597,1351733),(1598,6778429485),(1599,1761433),(1600,819684821747048457),(1601,1652863947285708816),(1602,3246811622151467221009),(1603,3579064689608527888401),(1604,69826907979823),(1605,30829600855720030204215300),(1606,3246847650948486168593),(1607,122608365330550),(1608,680091924392255496),(1609,3557138458),(1610,7527118353371980054660),(1611,99517413482653),(1612,391847256133115929),(1613,54429986775078),(1614,128657491853384),(1615,12819243073),(1616,77078097622773474673238160),(1617,531454995149824019),(1618,12818325552),(1619,463904850170945558),(1620,702618172557680668),(1621,3726679194937695027225),(1622,3320765249776070795294),(1623,218256615178244),(1624,4353679326865300561939),(1625,118209782218905),(1626,999917878962077879),(1627,9224480048271284650147),(1628,396345906414428165),(1629,3837377660033761067016),(1630,571992890495311913),(1631,125908578615429),(1632,69825901027369),(1633,6346382552037966684181),(1634,128107199168677),(1635,125357210992685),(1636,1053968771273293926),(1637,15089873544343584096289),(1638,1148555359436677303),(1639,128658230165701),(1640,75566940564456010616856745),(1641,69823350874138),(1642,1148555909394112709),(1643,17114816741),(1644,4686004477759217975386),(1645,15301681193),(1646,140753461706833),(1647,35667112162822140841091113),(1648,1053967671761666148),(1649,1254504712646833643524),(1650,1053968221987356887),(1651,31435871735624143573909512),(1652,869298094389772316),(1653,8523156962210663760006),(1654,1153061708313092311),(1655,7711207445555250233352),(1656,869290396399902854),(1657,609136321915757308587025834118),(1658,1040435979809530006),(1659,31435318297265438485454865),(1660,7711207445555250249796),(1661,1071984266475348105),(1662,140204578537635),(1663,807168341448910074680627986440),(1664,7268485587786221010961),(1665,1035913682041233436),(1666,972878136974057625),(1667,689133215487107134),(1668,92370050875529),(1669,76773541783527192697798782),(1670,52594508859882547132285061),(1671,572022030372159521),(1672,32040113239454480932872222),(1673,11788391926418074075545604),(1674,8486533697737938059366),(1675,118757524684935),(1676,846776247694762117),(1677,139648446742625),(1678,314465787076142179538849464344),(1679,61029741183022),(1680,61029741240366),(1681,29319771890904533960081453),(1682,144297005506039699775348035013817909190686),(1683,918828892655034500),(1684,218256615219229),(1685,4685824311230846017565),(1686,237708063293524588113074257929),(1687,887303694256808068),(1688,14757638469841804517394),(1689,571992890360954904),(1690,2877984834766256807965),(1691,125908242964587),(1692,8264956591673263145056),(1693,6778429481),(1694,7896021708000048857174),(1695,257520848090868980952139595793),(1696,1031440325292654632),(1697,35667149065308140994945062),(1698,16322195845417702990692356),(1699,1112516666678681769),(1700,6752301060730723270792),(1701,3911115110477398876197),(1702,125359358738477),(1703,237708063994631475549702422552),(1704,125359359361120),(1705,52292277445516784579969158),(1706,8264956589474239889504),(1707,35667149065323534627414051),(1708,3837377668280903606308),(1709,4353827965996116385811),(1710,1765480330611736622),(1711,982960058120237779526650839044),(1712,9076770962401871995030),(1713,972895729294393497),(1714,117658213949526),(1715,35666780062882019517390879),(1716,32040113293504824562081837),(1717,35667370430758769427734575),(1718,1144045712696983723),(1719,9371977413276936061054),(1720,72241951644974087838982284),(1721,328789163828871193),(1722,554661819817150174881315667984),(1723,14462598670296438546457),(1724,2393547186014309604951135560605714),(1725,815242252061605928),(1726,54709981492775205646696476),(1727,3711995429905346278447517048234022),(1728,99517413531805),(1729,534845412005996184633736527912),(1730,945856537733341331),(1731,8486533697733709365276),(1732,3837251556495415623705),(1733,218262923395076),(1734,88859811156716948864434215),(1735,237713202408908119448901320720),(1736,140753462165553),(1737,160628897400700898990259289275616456736772),(1738,968374537145335961),(1739,35737349365777),(1740,968374536876777616),(1741,3556933651),(1742,6494015113553259995281),(1743,15435898921),(1744,463926292795432998)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471332,get4 s2471332 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471332 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x354a679c65919e5 0x193c66f4d538026 0x28be2d38a2e99bf 0x2dba686c0091a19) (w 0x19646684b6f8912 0x131632584c499a3 0x6325d4cc231751 0x191c4f9418d832e)) (q (w 0x27ce32a8ca08c8f 0x2cba517c64d145d 0x19345bb4b2f88c6 0xfa40528d8e96ef) (w 0x251c4704ca187d6 0x9bc32c862d0c62 0x5ec48e837a928f 0x3634528491d82fe))) (q (q (w 0x645594d8d8686 0x19243344ab3801e 0x1744102856c9b1f 0x179c36e8732840b) (w 0x19a417585cb1b1a 0x15b61a18a51072a 0x17462d485a31035 0xda22f3c961050d)) (q (w 0x122c66747338492 0x18841ad4d8d8936 0x369652781669b47 0x218a698c6971a61) (w 0x51c0804da78422 0x36a601a840e828f 0x16dc4b7857d18c6 0xc446cb4dab8ac2)))) (q (q (q (w 0x36b6211849a9b2f 0xdda6d7cb5905a9 0x248e07d8d8f1246 0x13946d8c481094d) (w 0x2ebe5d789849b67 0x199a5b2cb651231 0x3845154db59402 0x2a5a515cb970d9a)) (q (w 0x3ec5d74a978c92 0x24d44058ce4975f 0x156c2c5480b8912 0x28ac56e49358b86) (w 0x36de382847499cb 0x76442f4db98d56 0x36f62ed87029b77 0x2ca6dfc5db0dfd))) (q (q (w 0x13e46de40b3869a 0xdfe272837e9b83 0x22a626088a909ed 0x1e526e1c3431309) (w 0x262a6e2c779074a 0xde41bd825d04b6 0x37261a6871e9b8f 0x33626acc21d1ab1)) (q (w 0x2a9654d870b154a 0x372e00880090ecd 0x31325dfcbbf0d29 0x313600480710486) (w 0xe526e6c2091185 0x15da157c349055e 0x32341f84dcf8aae 0x37460dd8ab0991b))))) (q (q (q (q (w 0x19ec33c85231799 0x25408c4bcd8d06 0x37562ee87a89ba7 0x208445b4dd78f2a) (w 0x2b060bb8ac09bb3 0x7de105825303ed 0x2ace22b80171565 0xe6a6edc3b10fd1)) (q (w 0xd346114ddd89d2 0x378610786909bbf 0x378e34d8a2b10b5 0x22a2327c64f175d) (w 0x2f32247c48f0a4a 0x2924454c65511ba 0x16411c80369493 0x2f361128bd480b3))) (q (q (w 0x2e4a5eac5bd0549 0x2cf26f2c98d0442 0x8446f24b3d89b2 0x7b43464de5931a) (w 0xd740708bbe9bcf 0x21c633a88709bd3 0x37a26f5cb971741 0x14946674de99012)) (q (w 0x29de3168a769bdb 0xa825d6c0e51759 0x340c2564def845e 0x26f613789bc9a07) (w 0x12626f8cccf0af9 0x333c2c14df3884a 0x37de07388649beb 0x21b42c2842300bd)))) (q (q (q (w 0x21b611d85bd11ee 0x1a4a516c4d91459 0x145a6fcc1ef09d2 0x21bc36084e50e32) (w 0x1c92092c125020a 0x18c4340472586aa 0x59c4bc854a9bf7 0x340e681878a9bfb)) (q (w 0x21d26ffc8ad1af5 0x6ec1f8830f0dc6 0x1ac655586b09c03 0x316c701c4e90dfd) (w 0x31d2702c5db1926 0x2b046f580e901c2 0x37a4074887698eb 0x176c63a869b1bd7))) (q (q (w 0xfc4187830710ea 0x239a63ac4d50376 0x62c218847b19d6 0x2f7c59e8a2d0a8e) (w 0x147c24488cd0ca6 0xc1c1f448cd89b2 0x12a2516c3b911cf 0x1a7c6de848109ca)) (q (w 0x29e4667858499d7 0x1fac271823f0b7a 0x2aac34f85dd1b7a 0x1f8c1f8830f060e) (w 0xec443e4e07933a 0x10a43f6487d8686 0x1fac37f89bb1b66 0x10bc3f085db0bba)))))) (q (q (q (q (q (w 0x21f43f187e7099e 0x27a42988e07035a 0xee41dd885a9c0f 0x4bc1f883eb0142) (w 0xd0c1d889849c13 0x381c3d887bd1c17 0xeec6f24e07919a 0xfc4187830707d6)) (q (w 0x12b2706c8210fa6 0x33ae675846108c6 0xc3c18383eb0776 0x383407d84cf07e2) (w 0x28b46f24e0d93d2 0x33aa6f2c8210fa6 0x379407d84cf145a 0x27a470681a5036e))) (q (q (w 0x1f8c70287c69bcb 0x38226f2c5311bca 0xeec0f68b93036e 0x32641be898d0772) (w 0x3ec267835d01d2 0x1ec43d787bd0676 0x27a47038de50f72 0x32c3114de5919a)) (q (w 0x1efc1d888749c0b 0x38266f2887d1c0f 0x1ac243cc1b710f1 0x2b24183830f0fc6) (w 0x38243d886b18fd2 0x320c2f44de59bca 0x1a0c7034c8388ca 0x1ac243ecde510fa)))) (q (q (q (w 0x379443e87b10d06 0x21f60bb8bbc8d63 0xe2a5dec21d051d 0x16a42c74de5869a) (w 0x6fa703c6410852 0xe2a704c1df19e2 0xaa20fec1f903fa 0x50a706c23f0b7a)) (q (w 0xb1c42d4e0f89be 0xe540b983e905ba 0xe5c2e38e029c23 0x122c0ab4e13872a) (w 0xa4c0604e15891a 0x23740fc824b0522 0xe941c6838f1846 0xd340b3816f129a))) (q (q (w 0x44c2704e178caa 0x8b424a87cb1182 0x2e744178c27047a 0x307c6ef836902ca) (w 0x59632a834d156a 0x377e39785dd0e41 0x2dc270cc4e10929 0x36142074b718cba)) (q (w 0x331c3d94e1b8122 0x46270fc3eb1c3b 0xd346294e218316 0x20dc2ee87bc9c47) (w 0x13e45538ae69c4b 0x1d7c3df8aab15f2 0x1dcc588883c95cf 0x175c2ed87c09c4f))))) (q (q (q (q (w 0x1d7c56487be9c53 0x38ac10c8e269c57 0x389e6eb8cdb050e 0x1d943f982191ae5) (w 0x389c3d987fd0f36 0x1d7c43a87be8433 0x1d7443a87a69c4f 0x2b9a713ce2714c6)) (q (w 0x59a573c7951c52 0x67c1c9894d929a 0xc2c10c83f1049e 0x38745738e27075e) (w 0x86670e8ae71baa 0x1eaa573c2350825 0x389e3e187ff14c6 0x12642598cd50c71))) (q (q (w 0x38540188d2699ab 0x862693c16902de 0x7f41ed882f173a 0x116470b81650496) (w 0x30245ac84250892 0xd9c1d286551846 0x5961a68369006a 0x15e46d4848d19a9)) (q (w 0x308c1b48165046a 0x2b9a0b2c655069a 0x2fe40b342198492 0x59a417c1c911da) (w 0x20bc70a81191b76 0x1234244865509c2 0x2cb44a68138905f 0xb4018882f129b)))) (q (q (q (w 0x86461383a50496 0x122c1b48c23091a 0xd9c0b2849b0932 0x1eda417c34d0caa) (w 0xc2c3e087bd1312 0x38746eb83e91c4e 0x1b455987e50c32 0x22cc09b894d085e)) (q (w 0x7e41d788dd071e 0x130c10c882f03fa 0x1224246848b184e 0x126424d847f0c5e) (w 0xda461183a502ca 0xd34604865506ce 0x213c4a78d1080db 0x1ec43dc87bf0f7a))) (q (q (w 0x298a0b2c9e90bba 0x1f043f586198762 0x1ee471481648f73 0x1d520b2ce1d1bae) (w 0x20be6bd87b98bba 0x12340b2827d184e 0x1d3c30c8720909f 0x92411a8d4106ca)) (q (w 0xe841d2884f047e 0x200c24c8367091a 0x11c6c58c54909f 0xd943f087ed04a6) (w 0xa3c6ed83b50fc6 0xc2c5318099050e 0x2c0c6c348b38412 0x367c12288b30f62))))))) (q (q (q (q (q (q (w 0x25363288a369167 0xec41a183ef1c21 0x1e543d087a70f32 0xfbe11f82451166) (w 0x1e0c459c3a11159 0x22da4c4c23f0f36 0x176c186830501fe 0x10a41438c61136a)) (q (w 0x1fec3ff834304b2 0x1ecc3ee87f90fe6 0x27a64f483a10fea 0x1d3c01d80391201) (w 0x26244f488ad1b52 0x130c0ac889907de 0xd410484db09be 0x253411a823f048a))) (q (q (w 0x10bc11f857b0af2 0x130c26f84db109e 0x7140ab43ef80da 0x2406456816f02da) (w 0x25363f588291ad1 0x262671484f90bba 0x20946ed83431c25 0x262670e89890fd2)) (q (w 0x26243e088c30f85 0x16624f4c2091313 0xa462f886110522 0x2b9e0b38a4f0271) (w 0x5944f485bb0521 0x116448083a1074a 0xfbc5ac84250892 0x5644278417006a)))) (q (q (q (w 0x10bc26f84c300da 0x9b42fc429189b6 0x2e746d28d0c87df 0x180447045f98f96) (w 0xe401e829f054a 0x308403683ef0bf2 0xda41a7862b0c6a 0x17e62f8859e87df)) (q (w 0x130c03683ef02c9 0x2eac4c984db09be 0xa441b4880316b2 0xe402d87ca87df) (w 0xb2c37187b0909f 0x1a04281886f1312 0x376c14f8ab105fa 0xfc470f8303075e))) (q (q (w 0xda4318862b02b2 0x264c686806d04fa 0x2eac6108ddf1756 0x264c70e8369069e) (w 0x2b9c0cf81351756 0x2d641f78165109e 0x136c26f84c300da 0xd3c5d58c211326)) (q (w 0xa441b48803082e 0x298c5ea873e82cb 0x1c841d88039007a 0x108c574840f0e9e) (w 0x2eac1a7880302ca 0xa444c983691842 0xa4601d8d1682cb 0x59a1f7cc51027d))))) (q (q (q (q (w 0x18405a808b1c2a 0xa4410c8b5907de 0x12241b48b89006a 0x126c24a889b0c6e) (w 0x17e205ac06d02ca 0x16ec4d541658ca2 0x1b8e13e86b08bf3 0x1252427c5dd0ee5)) (q (w 0x13f45c748e189be 0x37fc56149019b2e 0x19542dd89289313 0x18c404b83929253) (w 0x185a04bc6550cf2 0x99c6a949e98b7a 0x2cb62ed8ba095cf 0x16ec547c651151d))) (q (q (w 0xe5417386689757 0x15c47024bd58792 0x13fc1128213127a 0xaec19e886710ee) (w 0x119c0c4816e97f3 0x119e1d28c4d00e2 0x160a488c34d1221 0x5fc3354c4d982a)) (q (w 0x5ba0bfc3cb072e 0x24d437c4c518742 0x19a41bf83e8926b 0xedc630c63d0cd6) (w 0x345e1a7874e9a23 0x193c5b98bc50959 0x105c49d4bc581f6 0x35062d68d889277)))) (q (q (q (w 0x4ba257c4af085d 0x2ed26a9c04b0372 0xf1c5b24bb58a06 0x26b64d6838e9b0f) (w 0x2e4a6c4c63708fe 0x104c2494d8b804e 0x640078017081e 0x19043e9445788ae)) (q (w 0x21c450244938576 0x299a438c6871196 0xe5433480c503da 0x9c1e3891914a2) (w 0x31c0034a0597aa 0xe5c33485cb03de 0x1e5ea8027072a 0xdf41bc81810205))) (q (q (w 0x188c6248b428207 0x36960ee840c9b3f 0x160a6ddc8570815 0x31be211824918de) (w 0x12f26e4c3d51b91 0x25da25ec4910212 0xcba6ebc5bb05ea 0x13c44bc432f8482)) (q (w 0x82c10b886292f3 0x255e2b089568417 0x15c46efc4e70c45 0xcf415d85d70dfe) (w 0x384e4b787fc9c0b 0x1be426584291b65 0x188c40585c50ff2 0x137c5a880cb149a)))))) (q (q (q (q (q (w 0x1fd443b893d18ae 0xcf43fe82bb02b2 0x1ffc3f984310eca 0x85410d820d1c26) (w 0x202e69d88670412 0x1fe25a8c0e11b35 0x13c21c8429185a 0x1ffc3f9889909ae)) (q (w 0x824626896f082e 0x1ff4405827d10ce 0xcfc1ad480b9a76 0x13443f94c57841a) (w 0x384e2e286229b37 0x2d4434e88630e02 0x122424a84db0eca 0x385e15d87f5093a))) (q (q (w 0x13844318d370929 0x1bf269bc11f16a2 0x356c31184290b8a 0x1fe469b893d0196) (w 0x13e462687f31c2e 0x21dc104821b041a 0xaec3fa8867067a 0x34ec0ac87fd0ff6)) (q (w 0x202c3fd8d9b1016 0x202e26d84948dfb 0x349269bc65116e1 0x142c2ad8c9b05da) (w 0x131470389b50b22 0x16d432082590852 0x190405a81be9937 0x14c440580b58ff2)))) (q (q (q (w 0x2d2405c6fd0f92 0x1bf43e485310912 0x8641b440b59016 0x123431b87471017) (w 0x331e37e87c9198e 0x19ac692c06d1001 0x385e579887d0fba 0x387652a825918ed)) (q (w 0x385c3ee863d1a49 0x1b43ee4d2595e6 0x385e31e86431002 0x31dc0368c891001) (w 0x250270fc7f50fba 0x34940628e1f0416 0x14cc2388131025e 0x10e421e842d0a6e))) (q (q (w 0x12642708417093a 0x2cb427c86f5092a 0x1fcc2da804f0bb6 0x1d946cd85310fea) (w 0x1bf43e48e17016a 0x22b43a740b5998e 0xe9464b836d0486 0x1bf43e480b50f66)) (q (w 0x16a42148bc4816b 0x2f345ca46fd8c7e 0x2e5a5cacb51186a 0x17b43074bc5979a) (w 0x2d345a484570b7e 0xfa4341819f0606 0x137c630884707d6 0x34ec3ec4cc784fa))))) (q (q (q (q (w 0x23845f54d259086 0x1fb424683b10686 0x211c233806d0f96 0x30b464b88391a22) (w 0x1dd2233c7570f22 0x22dc55583b5198e 0x210c2eb882d154e 0x34942338d9709fa)) (q (w 0x119c27f883e88cf 0x23862ee87c288cf 0x34b2233c84308ce 0xa1c147817705d2) (w 0x295c52c4beb87d2 0x18bc5c68d5894b3 0x199a616c8430b62 0x1c042e1891f093e))) (q (q (w 0x1b3434e86f90d36 0x85415d80cb09ce 0x277a24fc20d0436 0x127c31185c50e12) (w 0x130c423817f17aa 0x21dc24a8cd5103a 0x18bc318882d067a 0x83410a856f0c4a)) (q (w 0xaec1048583082e 0x2264433862d185a 0x22242bf449f84fa 0x127c3d585bd0c5a) (w 0x1c40b74701867a 0x90c11887368e13 0x2634234835c93bf 0x574595446982e6)))) (q (q (q (w 0x5cc1f580cd09d2 0xd0c321837b072e 0x2cae416815d8762 0xdfe335837f0cd1) (w 0x41c1aa8ba513e5 0x99c6ce89f2985b 0x343439b4cc786a6 0x41c4fb838c9a4b)) (q (w 0x210a4fbc34d002a 0x1f0c696c5dd1a2a 0xeac45649df93be 0x8dc116823d0e6e) (w 0x2d2a6cdc36900da 0x1ffc688884700da 0x385e68888469b3b 0x333c24c4e1f8ffe))) (q (q (w 0xfac1d7868317ea 0x125426f8775035a 0x202a259c6550966 0xd343ab84b3091a) (w 0x1b43c88d9d107e 0x1eaa259c7ff1c3e 0x1e4425984671b36 0x387c3ff834d00da)) (q (w 0x25940898d2c88cf 0x2ad41b4839f0f86 0x2d2a259c467069a 0x136441f84671812) (w 0x22b44ef44b38966 0x10f418684749017 0x207444c804f1ae6 0x126426f84170eea)))))))) (q (q (q (q (q (q (q (w 0x8fc24687ab092a 0x1a3c42187051a2a 0x13f42ed85dd107e 0x1e44104882d09fe) (w 0x202c1cf87c30742 0x2072233c33708ce 0x12cc41c84670996 0x101c1e988d688cf)) (q (w 0x1a2441f44b3881a 0xd3c6d484989017 0x22b41b683670c6e 0x1a2420649658eae) (w 0xb7c52a49df83b6 0x25941cf88e094ab 0x2d8444d8d149a5b 0xfd44384d158eae))) (q (q (w 0x148c6dd48718eae 0x15326cdc6890a7a 0x17d4419840b0c0a 0x1d5c4388d9b0cfa) (w 0x20ce4b28d150d12 0x11ec4658a170815 0x210a438c6890a9e 0x285e41f8d2d1066)) (q (w 0x261456985db1549 0xf1c321834309fa 0x119c3f68a17108e 0xe7c3e183a10f22) (w 0xe843c884ff12ca 0xe845a54a1792ca 0xac437d4d1592ca 0x143c334839517aa)))) (q (q (q (w 0xf1c32183430cd6 0x1fb44b2839f0f86 0x20cc2df4d2d88ce 0x19d423d8a0f0c2a) (w 0x148c42b840b1196 0x20fc34481e110e2 0x1d5c50b87751a2a 0x1dd4696884709be)) (q (w 0x20ce68a883f142e 0x1c32438c51f10e1 0x19ac33482b10292 0xe540bf8bd5072e) (w 0x13744388847078e 0x78432188331072 0x285c3ba8d15107e 0x1f0c1d087910eae))) (q (q (w 0x119c3f68343073e 0x6ac642414992ca 0x20ce1d78dc28e1b 0x11bc30589e70a71) (w 0x19f430786130a06 0x21c620489330bea 0x1fb24b2c3511181 0x5243ff84671656)) (q (w 0x119e268881c8293 0x60405080231745 0x4ac09883eb07e2 0xd7419f83610376) (w 0x3b435d86c893cf 0x188c1cd80cb0296 0xb2c37c85c50b8e 0xaec4168bf909f2))))) (q (q (q (q (w 0xcf45a58159023e 0x1f6443b8867004e 0xfac1da8a178292 0x2e8c0d48a169747) (w 0x188c2e2855e942f 0x3b400280cb17f2 0xecc62a80870d76 0xfc41f481a9037a)) (q (w 0x21dc4338027142e 0x1f6415d882d067a 0x2d2c0ac811f0292 0x171459786f881db) (w 0x4bc09284a10c46 0x13e46f1886f0142 0xb8419e8aab18ea 0x279c1f583f101d2))) (q (q (w 0x3b43ba81bb16a2 0x1f6415d882d08ce 0x290a076cb2b0292 0x3b40a487d9105a) (w 0x4965cd8b0a81db 0x1a1419583a310e1 0xcc44a487aa88cf 0x1d5c23388710f86)) (q (w 0x3b43ff81490fb2 0x1fb419e8d7888cf 0x20b423383af07aa 0x1e4407687ff0576) (w 0x119e0a487d916a2 0x25a440e8bf71bd1 0x19a429a85c30df2 0x1f6415d882d0cd6)))) (q (q (q (w 0x2cb22afc4f90292 0xaec6af48719bd6 0x1f0c1958404942f 0x211c2af83af10e2) (w 0x5243ec882d08ce 0x13fc3ba84d509f2 0x1f0a233c0ed0ffe 0x1f6441683a310e2)) (q (w 0xcf41cd455f8292 0x285c364814b1617 0x143429a881d17ee 0x17142e386671666) (w 0x211c43886f90b86 0xaec41684670d0a 0x157c26a84f916a2 0x1e443ba81490fb2))) (q (q (w 0x119e07687ff09fe 0x15b441c8a070fd9 0xebc3ce8847120a 0x1f6415d87570816) (w 0xcc413e81d30292 0x34822afc0ed0ffe 0x1b264828b3305da 0x211c3648c7f1071)) (q (w 0x16f42af86850d93 0x2cd22afc0ed0ffe 0x1f0c10483291196 0x1a1419e894906b6) (w 0x1b240a487d90eae 0x119c0e9855f0f56 0x1e4442180ed0ffe 0x99c6f7446789fe)))))) (q (q (q (q (q (w 0x1b2602d8c0c8abf 0x113c470c3a311c1 0x30ec4748d24942f 0x20e4281865b021e) (w 0xebc1e889050cd6 0x285c0a487d90576 0x74c51888470862 0x3b43ff833108ce)) (q (w 0x30dc4f94a179696 0x28c432a893f19e2 0x1dd2596c3310d0a 0x119c4168a17172a) (w 0x15b250bc1490fb2 0xaec3428847078e 0x1fb413e80ed0ffe 0x2cbe0a487d9142e))) (q (q (w 0xcc423388e11795 0x1e4459780ed0ffe 0x32ac3ba40ed89fe 0xcec233882d01da) (w 0x285c3f681490fb2 0x194c465852881db 0x3b469d87aa8a53 0x3b60a487d908ce)) (q (w 0x254a233cbcd12d1 0x16c02e873711ba 0x236a39bc6550eae 0x31c2470ccf1026a) (w 0x27ca50bc3b50766 0x1cde02e873706aa 0x2922597c09f0875 0x202a524c8a903b2)))) (q (q (q (w 0xcf43ec480b81da 0x5243ec835d0292 0x176c7018c929697 0x20b43e18b4b01ce) (w 0x5243ec877501da 0x2cee0ed8b3a9697 0x2cec5d1cc5b0f21 0x20fc4058b4b0646)) (q (w 0x5243ec877501da 0x381443688429017 0x1a0c1ae80e710ce 0x1f0c19e8775105a) (w 0x3b441f8d11108e 0x202c3ff81490fb2 0x22a41998a4690db 0x1c042de8d11108e))) (q (q (w 0x1f64076883f0eae 0x22144214a478292 0x2cac3f6886d148e 0x1ffc0a487d9067a) (w 0xcac59d480b9016 0x5243ec89490f86 0x20fc344880b0f56 0x1f643ba8ba301da)) (q (w 0x2c243ff486d8292 0x1eac3ba882d10da 0x1dd60a487d91016 0xd6a405c0fb1231) (w 0x183a436c33d1c0a 0x1a0c19985ed0b7a 0x298c44287ab1086 0x5243ec80ed107e))))) (q (q (q (q (w 0x2d2466485ed158e 0x1a0c45481df169a 0x1fb432a84df0e02 0x3b441f87571656) (w 0x5243ec833d0eea 0x210a380cd11108e 0x5243ec870118fa 0x84c2b88d9e8e03)) (q (w 0x281c2eb883910ce 0x20b459585af0fda 0x1f6419e87750576 0x1f0a454c81d0292) (w 0x22a4421870111ee 0x1c0439b8e168e03 0x1c063ba8b2b0fda 0x1e4468e8a49108d))) (q (q (w 0x3b441f882d0eae 0x1eac24f8775023e 0x1fb40a487d90e02 0x5842ec449f9656) (w 0x2a9c43b8173093e 0x1c043d5833d105a 0x20fc26f81490fb2 0x20fa24fc77501da)) (q (w 0x17663ba80ed09be 0x232c3f6856d108d 0x9f420583af11f2 0x5243ec82bb0eae) (w 0x1dd424f87ff03c2 0x11ec19880ed107e 0x1ffc34485d91262 0x1dd4076883f093e)))) (q (q (q (w 0x4ec26589d48adb 0x1254030883908fe 0x35644218dad18fe 0x24c423d849b082e) (w 0x17642a58503103a 0x1ffc0f086891132 0x1dd4076883f093e 0x1f6415d856d0f56)) (q (w 0x137c49740ed8292 0x308a0a4c0390076 0x1d14004849f95d2 0xecc4378de28adb) (w 0xcf40b988751592 0xb4a2ecc74d10e2 0x1be419585c10582 0x13e42ec87470746))) (q (q (w 0x1cd44388b950e42 0xd6c28184ff0412 0x13646e584c10036 0x22bc5f484890986) (w 0x4c004803b0022 0x1d14049803f0e9a 0x17662b68743067a 0xec1c483af0291)) (q (w 0x384a0a4c03d0e8a 0x49455388b70196 0xd7415d874d1736 0xe22092c33d02e6) (w 0x49439f829f193e 0x6c433820909f2 0x4c00480110292 0xec5a287430072))))))) (q (q (q (q (q (q (w 0x2c22092c03d0e8a 0x170c2c541498e9a 0x16a46d986ff131e 0x3104076874b0852) (w 0x1d342988e050eaa 0x316c3208745007e 0x282c31b8e188e03 0x6c5218875075e)) (q (w 0x219c39f80e90e02 0xcf40a4835d16a2 0x2451d87450e9a 0x1d440098dcb0022) (w 0x52424f87428293 0x17643a28009024a 0x5fc6fc8866824b 0x3a40708395072e))) (q (q (w 0x4c6e5835d01ce 0x1d4a0a4c33d0576 0x127e09c890503c2 0x522380c0390076) (w 0x1d4401c803b093e 0xe241d783d50eb2 0x17643a2803d0076 0x4943a3856d0e86)) (q (w 0x219c1628006824b 0xedc1ae839507d2 0x26946e541498c7a 0x1d44380833d0026) (w 0x49432a87590cb6 0xec01e8389075e 0x17743a042c58e8a 0x27e224fc74516fe)))) (q (q (q (w 0x13fc3a9868910b2 0xebc32a87590c76 0x196401d803d0712 0x127c125832b0e8a) (w 0xb143a1827d0eaa 0x440098735024a 0x15ec1b4424b8012 0x126433485e10c1e)) (q (w 0x18a455a83f707e6 0xebc32a87590c76 0x1d1401d803d0712 0xb143a181250c56) (w 0x4400987350496 0x2f443dc424b8012 0x92c39f88c90e82 0xf401c82c50e86))) (q (q (w 0x2400880130e6a 0xb166df87408497 0x5643a689df0656 0x1d4448287530a1e) (w 0x92c31d866b0cb6 0xec01e8389075e 0x1d1409286550eb2 0x127c1d182c4893f)) (q (w 0xebc33589050a1e 0xec12581590712 0x1d4431d803d0e9a 0x49432a87590cb6) (w 0xcf40a4424b8e8a 0x92c1f08bc28293 0x24c09286550122 0x4964ce80938e8a))))) (q (q (q (q (w 0x1d62125c4c30521 0x194c28182c59172 0x28ec457849f8972 0x2401d80110496) (w 0x24c321803f0026 0x13fc39a424b8986 0x14d44d484a88adb 0x24c32180fb0256)) (q (w 0x22bc32982c48bb3 0xec25c85030126 0x1a1433d4701807e 0xec448c87470e5a) (w 0x24c00980090022 0x3ec048852b075e 0x372c32187010ea2 0x234400980930522))) (q (q (w 0x1af427f80ee8e6f 0x14d409780210d2e 0x132464c8345068e 0x1d4404980fb130a) (w 0x4c00480110036 0x132462287368993 0x1c043a885d9149a 0x372c00480110036)) (q (w 0x190c12580130522 0xe842b642918126 0x132600980090022 0x1382051c1b90145) (w 0x27f2148c291093a 0x440b4836712f2 0x1324244803f0076 0x1cd40dd8747033e)))) (q (q (q (w 0x44009801b035e 0x29022b6c7510012 0x4b407480e11772 0x15b43a181a70372) (w 0xdec1be829105d2 0x6c6e580930c86 0x92c00980090022 0x176409488648bb3)) (q (w 0xa44049856d0e86 0x21922b6c0131b96 0x4c6e5856d0242 0x116c4d3456d8126) (w 0x444ac445b98a2 0x6bc39a84c90122 0x4400d81bb0e8e 0x67c0098dcb0012))) (q (q (w 0x13c44fe89708bb3 0x269c0b4807916b2 0x116c2ec870198a2 0x15b43a184c90912) (w 0x6ec0d787470e6a 0x22401f803b033e 0x372c00480110036 0x116e14887510026)) (q (w 0xfc004803b0e01 0x15b622484890112 0xa2c390832b13d9 0x10f4238825514b2) (w 0x2d1c06f812f15e6 0x1cfc4e2895f009e 0x269c20b842516c6 0x24c6e5801b0e9a)))))) (q (q (q (q (q (w 0x4400987350e96 0x15b4044800900ee 0x1124148875108b6 0x4400d824b0992) (w 0xa2a2b6c0130012 0x13c6b9894114aa 0x2b7c35d8b1c8bb3 0x11c42ec802701de)) (q (w 0x2bcc21e843901e6 0x27140278bef025e 0x105c2128b630e7e 0x15b40f38159134e) (w 0x244044874d0992 0x372c00480110036 0x24c321824b0026 0xd5c148874b08b6))) (q (q (w 0x1e0c3aa41e78892 0x442da85af0adb 0x79c092874e8e03 0x116c00980090022) (w 0x1cde0278a2283cf 0x3b439b8783105d 0x82404980110cae 0x230c2b647458e02)) (q (w 0x82404980110e6e 0x240c3aa456d8e02 0x1d5c2f889bb0b3e 0x14b44d384170ada) (w 0x82438087450982 0x24401f803d0076 0xa443a8874b0912 0x13241b680131b96)))) (q (q (q (w 0x4c00480110036 0x116c092409183ce 0x4c00880090e9e 0x22243a140918122) (w 0x96c34b41258122 0x188c2d486af0b1a 0x25bc2e285c301da 0x13e45ca87550df2)) (q (w 0x24c3218b510e9a 0x4400d874d10e2 0x2443a18bf70012 0x372c148874b0496) (w 0xd0c092845b0026 0x13fc00d40918126 0xec09c81d30e6a 0x4400980910072))) (q (q (w 0x1d340ae40918012 0x4c00480110e9e 0x2f7a048c0930122 0xec24484d9093e) (w 0x2440498643007e 0x24c32182c4824b 0x372c37e874a83cf 0x92c049801303c2)) (q (w 0x24434381250ea2 0x372c1d789848523 0x4c1488e0f080e 0x4943a880930072) (w 0x383a148c0910d0e 0x249c3ab42c583c2 0x26141d7803f007a 0xe404882c51b96))))) (q (q (q (q (w 0x1d4404983430026 0xd0c148c291024a 0x1cfa0f3c09303ce 0x33ac3aa870d17a2) (w 0x1d0439a8ad30bba 0xba40f3839f0742 0x12a4426862106fa 0x190c01e80090022)) (q (w 0xb146e580fb0496 0x24c00980390122 0x14520f3c1250ea2 0x2b4c2ed84fd116a) (w 0xe843a087351232 0x4c0048011073e 0x1cb222dc0930e9a 0x441a189190522))) (q (q (w 0x3ec0f3845b0012 0xb146e581250ea2 0x24429880130072 0x4ba0f3c0930c86) (w 0x79c3a3429182c2 0x494705875083cf 0x2672092c09303ce 0x1cec26f813b033e)) (q (w 0xe401d81e7024a 0x1d3a092c0910126 0x4ec0cf81e1133a 0x4462d873b09be) (w 0xe400980090076 0x24c09287430122 0xe401d890683cf 0x5a41d180788073)))) (q (q (q (w 0x2d345a489791bfa 0x1cb40ed86870a96 0x3ec70589190e8e 0x24243a880391b96) (w 0x79c39a80930112 0x24400480110026 0x2fd42b08df48073 0x38143f286510eaa)) (q (w 0x1bf443387570412 0x1d1c1d7872d0d0e 0x3ec7058c991232 0x13646e5874b0ea2) (w 0xfc01e874d09be 0x4943a180910a62 0x4c0f380930496 0x2601c80090022))) (q (q (w 0x3b2008c33113d1 0x214c07640138b6e 0xee2c384308073 0x3b201ec5870bf5) (w 0x159c076403f8ac2 0x2462f880ec8113 0x3b2049c59501d9 0x165c07641258b36)) (q (w 0x92e2cc80ec83cf 0x9ea162c59f01d9 0x161c13c427b8b0e 0x10c62c3874884f3) (w 0x16fa22dc65901d9 0x16e4076449f8b0e 0x15862dd80ec8993 0x3b22b3c5870f39))))))))) (q (q (q (q (q (q (q (q (w 0x1944076456d8cae 0x9be13780ec8b2b 0x3b22b4c56901d9 0x17dc07645978bd6) (w 0x166e2f980ec8b33 0x3b2139c27301d9 0x9b4076426984d2 0x9d613a80ec84db)) (q (w 0x22622cfc9ab01d9 0x2c3407645b78b0e 0x16ee4ff80ec8b73 0x3b22dfc92b01d9) (w 0x2f0407645eb9376 0x17ce47580ec8be3 0x3b22fbc96f01d9 0x27c407645fb979e))) (q (q (w 0x16762ce80ec8ca3 0x3b232bc87b01d9 0x208c076465996ce 0x1c0641380ec8d2f) (w 0x3b239dcc6301d9 0x3344076473f999a 0x1d0e3f280ec8e83 0x3b23a2c8f501d9)) (q (w 0x33d407644bf897e 0x1d262c38a3e8e8f 0x3b23a5c9d101d9 0xbd4076474d9776) (w 0x1d464df80ec85eb 0x3b23a9ccf301d9 0x28dc076475597e6 0x1d6662080ec8eaf)))) (q (q (q (w 0x3b23bac97701d9 0x29cc0764791928e 0x1eae6d580ec8f3b 0x3b23dcc92301d9) (w 0x2a5c07647c3926e 0x1f962c38d028fb3 0x3b23f6c9bd01d9 0x2dc407647ff951e)) (q (w 0x208e5d580ec903b 0x3b2413c92901d9 0x594076482d9bae 0x20be69b80ec82cb) (w 0x3b241cc95701d9 0x161c10240ed8bf2 0x17e62c389f6840b 0x19f22c3c5871ad9))) (q (q (w 0x25a41fc5f507ae 0x9bc0924097960e 0x1f2a421c56108b6 0x33a43ee47cb8012) (w 0x362c1d988e6908f 0xd6c108835d1556 0x13a46de4853867a 0x21e442948599926)) (q (w 0x26e004809a90a7 0x215a2b3c0090acd 0x2443448578012 0x21e6004888090d3) (w 0x237243dc0091195 0x2417948818012 0x226600488f885e7 0x104a406c0091019))))) (q (q (q (q (w 0x2422944138012 0x1146004845088a7 0x103a20ac0090829 0x2418c440f8012) (w 0x22a600488fc8633 0x249245ac00916c1 0x242df48c98012 0x232e0048b408b7f)) (q (w 0x270246ec0091265 0x2461248e78012 0xe46004839091d7 0x273a47ac0091391) (w 0x2446b48f98012 0x23e004808e91af 0x33c2086c0090219 0x243a948fd8012))) (q (q (w 0x240e0048c268ea7 0x2d923d5c0090f55 0x246d449078012 0x24960048d869247) (w 0x862493c0091739 0x2470442198012 0x24ae0048b2c9253 0x2382294c0090a51)) (q (w 0x2425948e18012 0x12242b686388013 0xb8405086b28967 0x27ac0c089431976) (w 0x96419d82bb06fa 0x62c05d809a8d67 0x4b205dc40705e2 0x275c1c5492f81ea)))) (q (q (q (w 0x26a498c2730b72 0x24de68689338216 0x250e1f8821517d5 0x235c4a3c10b0711) (w 0x1aa435143f987f2 0x24aa031c05300c6 0x226420546a987aa 0x20b402e88989257)) (q (w 0x10141e888fc92af 0x62c20449599152 0x70208bc117032e 0xfaa0c5c8251726) (w 0x257e1da81c18346 0x2fa24b7c0e712b9 0x6ac4c549778076 0x19fa4cec131025a))) (q (q (w 0x23ec47e80ad0172 0x254c1c883d11132 0x226443c40ad84ce 0x26a602e8140934b) (w 0x1c024d5c5ef0135 0x116c1378741091a 0x26ee19886128e83 0x26f64568d5506d9)) (q (w 0x16244dfc5610495 0xddc21385e1049e 0x190c1de8baf1b1e 0x24433b49c181f6) (w 0x272653f897c938b 0x298a4e7c4db1ac5 0x274618585e78bce 0x17e2399c34d0e65)))))) (q (q (q (q (q (w 0x72c42b45f98caa 0x6a4efc95913af 0x4f24f6c34f06a2 0x24433c49f18216) (w 0xfc3ff49f78b2a 0x159420a47ff8026 0x27fe5728cce93fb 0x369a503c2ed0bd1)) (q (w 0x176c06384e90442 0x2094649887710ce 0x10bc3f64a0b8f7e 0x22644cd81389447) (w 0xd3446d8c6511fa 0x331423e86109337 0xbf406e81550892 0x6c046809505e2))) (q (q (w 0x266c1b481f904f2 0xe246a88c090e66 0xd341c6845b0c52 0x35d2178ca0b0faa) (w 0x19ac2ed84db0512 0x10440c85b50cd2 0x4f409c87a70412 0x23f404e899b06d2)) (q (w 0xbc41d783d11132 0x243c420863d0f7e 0xa2650587d5069a 0xd341b48a7b1a99) (w 0x282c3ea8289020e 0x4c44a42898f7e 0xc2c2ee883d007e 0xbc614487fb0f7e)))) (q (q (q (w 0x93c17885b51031 0x2a044e842f18f4e 0x1efc3d382f10b56 0x1f5414487fb069a) (w 0x2eda178c6551416 0x99c6a68733047e 0x282c3ea87bf05e2 0x1746aa8ba885e3)) (q (w 0xe3c1c58881020e 0x1f5432a834d05e2 0x298c3d348959416 0xbc41c583af112a) (w 0x1fec1a687bf0caa 0xbc650587d50512 0xbc4420863d037d 0x191c37d42898512))) (q (q (w 0xf1c4a78aff09fa 0xd9c2ed83a10f1a 0x190c0df88410f7e 0x282c3ea82890fd2) (w 0x225621782c485e3 0x190c32386690bc2 0x1e9c178883493a3 0x274441a42f198fe)) (q (w 0x18d431583c718fe 0x1fa43d3884105e2 0x294442042f18512 0xa2451bc7e913a3) (w 0x24e2178c2f1049e 0xda431a89ed0b7a 0x1efc2ee883d047e 0xbc451dca0b0faa))))) (q (q (q (q (w 0x74c1d088f485e3 0x28fe50587d505e2 0xc2c14480990fd1 0x1e9c51f87fb0f7e) (w 0x164418285e8947f 0x9642148209050e 0x27b42da85eb06d2 0x20d46378819085e)) (q (w 0x198c32187bf18fe 0xa243f487a705e2 0x1c2c3948a0b0faa 0x13f42ed85dd107a) (w 0x28fc3c687bf104a 0x10140ee887a8513 0x77450742f191ea 0x18d42de857e91eb))) (q (q (w 0x1f54144823f06d2 0xa263df8d4d1416 0x19f251fc06d1081 0xd3448783d5096a) (w 0x20d43f486850122 0x190432188410bd6 0x282c3ea863d0c7e 0x19f401d8090896b)) (q (w 0x8b41b44a41896e 0x15a413488229487 0xa2c1658d409047 0x16ac3df8819009e) (w 0x1e9c12c82890ee2 0x25ec24b4a479476 0x25b441a84e10852 0x2184027828b049e)))) (q (q (q (w 0x82453d848d1032 0x1dc43df85dd107a 0x28ec3d385ab0512 0x282c3ea8a470fd2) (w 0x291c3f4834d06d2 0xdfa4bdca0b0faa 0x1ffc6dc884110fa 0x10f412782df061a)) (q (w 0x16d4027828b1ae6 0x82440c8861082e 0x25ec00985f70e8a 0x20f425a8a3b0f4e) (w 0x1dc43df88250bba 0x12434d437f8512 0x318225acae3051a 0x28fc6ed4a3b877a))) (q (q (w 0x1efc4e48a631572 0xdfc3fd8a0b0faa 0x1ac23dfc2890ee2 0x344442046b180da) (w 0x25ee4bd837f0ff6 0x25ec35883ab1379 0xdfc3fd87bf0f4e 0x282c3ea82890ee2)) (q (w 0xdfe430812a8513 0x259a358c15d0fd1 0x8dc19b878d1bb6 0x47c1bf47bf8512) (w 0x284430813086ff 0xfac170818110b6 0x9f414482c307e2 0x39c412837f023e))))))) (q (q (q (q (q (q (w 0x29fc3c687bf0faa 0x230425884f686ff 0x103c24a815109c2 0x18b431986350aca) (w 0x16142bf8c17199e 0xa2411d85bd14f2 0x1efe1bf811f0963 0xe945908a9513d9)) (q (w 0x2094436497b8512 0x1efc41e89c982b2 0x25ee1bf897b0faa 0x25ec11b886d0fa9) (w 0xdfc0ac87bf107a 0x28921bfc289104a 0x219c3ea47bf86aa 0xa24104823712f7))) (q (q (w 0xd6c0718bcc9417 0x1ac2512c78d06ba 0x25a451287d5066e 0x13f450588250bae) (w 0x7fc16a4a258f1a 0x161415087b5147f 0x23dc2de8a7900ba 0xda43ea47b5864e)) (q (w 0x289419c833d148f 0x282c14487b5107a 0x9ea512c37f0ee2 0x159430889f305fa) (w 0x20e42bf847d0c6a 0x6fc2de83271472 0x23dc2de805d0542 0x1f5415d886d107a)))) (q (q (q (w 0xc9c51281591b02 0x282c1f28289104a 0x2ffa1bfc37f0ee2 0x11a2505c7e91bb6) (w 0x339a234c33b0576 0x20642d488351096 0xa241d18a1c944b 0x1c3c3ea833d075e)) (q (w 0x1fec1d1891b1b02 0x20f2387c28906fe 0x12c638789c90962 0x1fec25889990fa9) (w 0x1c42258c28906fe 0x3ac071886709fa 0x1c3e19e835d0bae 0x1c46161839f1311))) (q (q (w 0x12c43c688250e1d 0xe7c4de49898faa 0xdfe1bf87fb0512 0x1ed43b849899312) (w 0x20f411d835d01ce 0xdfc3ea8989067a 0xdfe258878d0512 0xe2258cc050a51)) (q (w 0x255446d452992ae 0x26a3dac8fd04d6 0xd9a4aac325062e 0xa244abc34d073e) (w 0x1a1417849898ff6 0x109c09242f18656 0xd9c12189ec937b 0x1e9a4e4c28906da))))) (q (q (q (q (w 0x272250ec37f1982 0x8745c84a49873e 0x25643ea8b2914ab 0x6fc1f2832b1312) (w 0x1e9c14482c3104a 0x34e41b4495986fe 0x257c44649898bf2 0x175c27e8d97111b)) (q (w 0xc2452cc37f0f4e 0x1b43c68a7f07e2 0x364a539c37f0f4e 0x230c0f88a01043e) (w 0x105c31188351092 0x125424d847f0912 0x155441285d715f2 0xdfc3d38c110ee2))) (q (q (w 0x34ec3d341f18c7e 0x17846c8484986fe 0x1fa412c8a2f1a82 0x20641bf87a7107a) (w 0xf046dc843c94f7 0x12744d38a45082e 0x210460881f109c2 0x255c3fd8a7315f2)) (q (w 0x1dc4430804f14f6 0x20f42d38289104a 0x127c31f88190f4e 0x26244ac41f186fe) (w 0xdfc41e8289069a 0xe7c17845a78c7e 0x282c50e87fb1082 0x7c42d387e904b2)))) (q (q (q (w 0x18fc1bf87a70512 0x25042198a7483e3 0x10ce69d87d485e3 0x20f41bf87a703e2) (w 0x169e63d87d483e3 0x36e42f080f916e5 0xc0c16f80a90c26 0x10a42d58d730516)) (q (w 0x160a4a0c46f009e 0x105c4a08209119e 0x1384027843b0872 0x10a442588250ee2) (w 0xdfc3d385ab1032 0xd724a0c1f1093a 0x8a44d983411ab6 0x1bc470386d504a6))) (q (q (w 0x160c20e85530dda 0xb0c21c84170056 0x10a442582890ade 0xdfc3d385ab1032) (w 0x8a632581f1093a 0x6fc33e88811415 0x184c195832d0ff6 0x105c281843508de)) (q (w 0x18742f0858308d6 0xa2470385910aa6 0x16ac40c84291096 0x7c424e837f0f4e) (w 0x8a2196c9410c96 0xcb41bf87a70502 0x6fc1ee80968453 0xa2419588690c02)))))) (q (q (q (q (q (w 0x11ac0c18db8812f 0x10a42c58b730c3a 0x25c30941bf8c96 0x11bc0df85e10c1a) (w 0x2064214884b104a 0x250424e864b0b56 0x9643f48257049e 0x26b204bc37f0f4e)) (q (w 0x127440c84291096 0x9643f4824f0c96 0x291a0dfc37f0f4e 0x18d40df862106b6) (w 0xcb40f88583144e 0x247c04b41bf8452 0xcb40df8417086a 0x16ac40c84291096))) (q (q (w 0x25e24e837f0f4e 0x25c1048abb12f5 0x7c42b782890586 0x2304490880c812f) (w 0x12f4084862b0ca6 0x333a0dfc4db0912 0x2b6c6768cfd13c2 0x37b2114c9510466)) (q (w 0x194c114889d0bda 0x27442b2823315b6 0x1fa465f81bf0036 0x7c41448be909b6) (w 0xec04b88350912 0x17841818cdc837f 0x21842c88d410876 0x1e9c0df8771009e)))) (q (q (q (w 0x6fe31f881906fe 0x20d2114c6671081 0xcb604b82819212 0x161c01e82fd1435) (w 0x18e400d86130b9a 0x232c089846f19aa 0x105c21187e9087a 0x154c30f858306fa)) (q (w 0x8246a083030912 0x18fc26180f10516 0x1dc402781f10b56 0x20641bf87a709b6) (w 0x1b5604b8835065a 0x212e21e8417134d 0x1784490c61308de 0x350418186d50b1a))) (q (q (w 0x13c2d5863f0986 0xcb440c84db0ee2 0xdfc3d38097106a 0x1dc402789208dab) (w 0x248640c837f0f4e 0x108c4658cd50451 0x224c2a987e90b06 0xc0c49085e10b1a)) (q (w 0x130c14582091a82 0x136c3b8804f0c7e 0x1304281832d1032 0x16ac0df84270daa) (w 0x12241bf87a703e2 0x36da0dfc097106a 0x31401382299366 0x25064f683688dab))))) (q (q (q (q (w 0x1b544a0835d0fa9 0x105c211843d0152 0x154c30f855d0b06 0x130c14582091a82) (w 0x1dc402781f10b56 0x20d4196881909b6 0x1b561bf87a7012e 0x1b542c685e11241)) (q (w 0x130c6a08303037e 0x136c3b885ab0c7e 0x25c41a832d1032 0x28da0dfc37f0f4e) (w 0x20d40df86530cb6 0x5d434d41bf812e 0x34a45658131025a 0x5d463b432d81ce))) (q (q (w 0x8a236ac131025a 0x2d4441286d501d2 0x29c5fb87d08453 0x1dc45a8822900f6) (w 0x206420b843d09b6 0x20d426d89a7106a 0x95c12982590502 0xdfc3d385ab037e)) (q (w 0x29fc0974229812e 0x2fa4457877101e2 0x25c41a865b0076 0x1fa45bf87fb0166) (w 0xdfc3d381bf04b2 0xa2411487d5048a 0x21f4525428183e2 0x4c45a383eb018a)))) (q (q (q (w 0x136c3b88a7f025e 0x1e343fd8d970502 0x1f5412280b316fe 0x95c41a82890452) (w 0x6fc12c87e904a6 0xdfc3d381f1012e 0x13c5f4877083e3 0x20d40f888190076)) (q (w 0x6fc12c87e9012e 0x21820f8c37f0f4e 0x7c4114c03b17d2 0x20d40df82590fd2) (w 0x25e1bf87a7012e 0x6fe3fd86851081 0x25c31f8a0b143a 0xdfc3d387e904b2))) (q (q (w 0xa0617888c283e3 0x18d44f684230b05 0xc52178c289048a 0x20403d887d07d6) (w 0xc5236ac12f1542 0x1f4605286e715ba 0x1f4404083090385 0x1b3c37386d5014a)) (q (w 0x86c07380e10d9a 0x2d445504081841a 0x2044a5813102ea 0xb0c412821b041a) (w 0x8a41b7849d0512 0x13c2d5828b1a82 0xec0f88be90ee2 0x2061bf87a71032)))))))) (q (q (q (q (q (q (w 0x4c443e80c518ed 0x365c18483eb025e 0x2c843fd878d14fe 0x2043ea834d16fe) (w 0x20946a0828b0412 0xdbc24e85ab0512 0x2fa43b8804f0452 0xdfc3d3803b03e2)) (q (w 0x19bc34540819032 0x3c4260839312ae 0x196c2448289025e 0x1dc402780970452) (w 0xdfc3d3803b17d2 0xd34040824f1032 0x1b453f41c383e2 0x70c4ab87fb0d16))) (q (q (w 0x2fa43b880970512 0x212a0e1c03b03e2 0x210454f8a9d014e 0x16ac31f83e50d0a) (w 0x95c0e187d5065a 0x1dc402782290102 0x206401d81f117d2 0x20941bf87a7012e)) (q (w 0xcb467287fa865b 0x7c45f48771104a 0x1e9c04082570076 0xcb60e187d506fe) (w 0x19ac420866f0711 0x1304550850310fa 0x4bc09880f1018a 0x70c3ea832d17ee)))) (q (q (q (w 0x13c040824f04a6 0x196c5f482290ee2 0x206401d81f106de 0x1e9c31f849d0912) (w 0x368a040c09706fe 0x21f40c284a9050a 0xc442678de301f2 0x13f45d341c38612)) (q (w 0xd04010858d127a 0xd6c1b0861f067e 0x16ac31f82850506 0x381c20b8bc883e3) (w 0x87441e8819144a 0x7c4433820904fe 0x1fec1f883eb0386 0x18fc14482c3104a))) (q (q (w 0x20441a837f0f4e 0x160c20b8a248387 0x2fc46a541f18102 0x8a619e84fd02be) (w 0x2e4c20b80491449 0x2ca42278771134e 0x1c1d782290f1a 0xcf443b817f17aa)) (q (w 0x2104433821b041a 0xb0c412832b0d0a 0xdfc3d3863f0512 0x300a0bfc081012e) (w 0x27c49e81f10906 0x8a441e818b036e 0x2a9c104821b041a 0x219c43b8d3b02e6))))) (q (q (q (q (w 0x1e9c31f8825067a 0x70c040883506fe 0x6fa0bfc17f0ff6 0x163417685e507d2) (w 0x16ac31f825717ba 0x62e04b837f0f4e 0x209440c84291269 0x1e9c2d5863f0586)) (q (w 0xa24040883506fe 0x31a20e1c4fd037f 0x218c3f4834701fa 0x209452c87fb16fe) (w 0x20441a863f0512 0x82427e817f0faa 0x1e9c2eb820f043e 0x70c2aa818b06fe))) (q (q (w 0x210466087e88387 0x29643fd868516fe 0x25c1bf87a70512 0x6a04bc17f0faa) (w 0x25c11882431826 0x1554461818b082e 0x70c0bf87d50512 0x304a04bc4fd037e)) (q (w 0x90c461801b082e 0x25c3c68c970412 0x6e0bf87d50512 0x1fa412c84a314e9) (w 0xdac19c834d0c46 0x1e9c31f85550036 0x2bdc040883506fe 0x1f5404b82890586)))) (q (q (q (w 0xbc44b8401b82fe 0x25c57b801b107a 0xa24161817f0faa 0x17dc32b85a68037) (w 0x1f62040c2890036 0x11646624097878e 0x5b470a82d90c26 0x166c30789a716b2)) (q (w 0x6c48d88dd038e 0xe8c19583e50102 0xcac1d1840d0512 0x1c3c3ea401b8512) (w 0x20441e88251392 0x5fc1cf843282ff 0x1e9c144801b0f1a 0x6e1bf8081107a))) (q (q (w 0x13f46cb8aa71119 0x20f42eb837f0f4e 0x2bdc219417f8102 0x1e9c14482c302fe) (w 0x5fe040883d06fe 0x5fc4128ab50d61 0x204424883c82ff 0x62c0bf87d48317)) (q (w 0x6e00d817f8ff6 0x2f5c1ad8b8706c1 0x6c342817e8317 0x10cc524828882ff) (w 0x6c345883d0f4e 0x6e1bf808102fe 0x109c16285fd0249 0x2062bb84390aa6)))))) (q (q (q (q (w 0x32b20bfc4670df1 0x145a0dfc4f916ba 0x21bc2c9812f094a 0xc4c2f4807b0142) (w 0x1c6c374873103da 0x218c4c78deb172e 0x13e45d08699088a 0x2d441f8887505c2)) (q (w 0xaec55889e701d2 0x2e820e1c1bb09aa 0x11942c541f19562 0x132c235422988c2) (w 0xa0e26b8aea84ff 0x204a144c4d51ba1 0xbc615d82290b52 0x2cf2189c2bb1535))) (q (q (w 0x204c13f88210ca6 0x187423182bb0076 0xcb617883131062 0x10d420b84890931) (w 0x16a413f84d11042 0x1874196801b1026 0x118422f82bb05e2 0x187411442f188c6)) (q (w 0x2dac20e4229894e 0xa0e2da8282865b 0x29021bfca9b1061 0x1f7c1d7851f0d06) (w 0x2034078810f0fc6 0x2084244856d0a3e 0x132c00d837f05e2 0xa0c3b584c309a2)))) (q (q (q (w 0x10ce15d845f08c2 0x1262232c4db0935 0x119441084a708fe 0x118423182bb08cb) (w 0x1dac2198435082e 0x118422f85b50506 0x158419885ba8867 0x11943b5446785e2)) (q (w 0xaec23387f50512 0x10cc3d0883108c2 0x10d2144c4d108c6 0x105c268846108be) (w 0x22242fb42898512 0xfc41387e30676 0xbc414485af1052 0x2a6c41884330f42))) (q (w 0x1a0c46642898576 0x9b42f8809a88cb 0x10bc2cf824b0c5a 0x244341885d08ca) (w 0xbc42b083131062 0xa2400d84330f42 0x513 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,38387748483616539391860757),(4,9445602263833748250784),(7,128657491853445),(8,1153047412648452265),(9,15638241382),(11,128657491853459),(12,128657491853475),(13,1835104),(28,824255500174557286),(29,1630311),(30,1144045712696524903),(31,15369789542),(40,5354813653491273922465216791248900),(42,193140408490553001469529890820),(43,972865490711093381),(44,7231902892548143808645),(47,83572548509828),(48,92368641532036),(49,21761697878826640902004740),(54,140200014946461),(57,869294795788623926),(64,349851150322732643169124576812221304438792),(67,1824000733125787664),(68,15772442726),(71,846771849111257228),(72,17114718310),(73,9076870068534930620518),(75,9076843043631986950199),(76,4362526768),(77,11678236816),(81,3579091737044815364113),(86,74357498064845240215560345),(89,1031424932129906845),(90,864777446627999785),(93,77378373754336014241161367),(95,140753462165649),(109,55528894341140),(118,1148542163082354790),(129,688330328327437770552456183826),(134,7969961809431265280153),(139,633883637721706630220229042322),(140,963857191877664914),(141,963870386419859607),(142,963870386419851410),(146,9076843043636752203878),(163,84022336846700621825507351),(164,8523358261),(174,5235023927),(178,1148542163082330214),(185,4362485791),(191,32039854985030851795132434),(197,468429891416006692),(198,7047471485557413240985),(217,3579091737048036646929),(223,4685909886771397009453),(224,35738288906269),(225,311992930234601781033416589337),(243,9076870068534930358374),(248,1783483733065269280),(251,56627869065251),(253,8633922999994717413516),(254,1107989974220054691),(255,15704875175),(257,1126035160867070115),(258,125359560679527),(261,32039854985026453547294738),(268,1031440325292630162),(276,292185285143112391168226877510),(291,125909249400965),(293,1071984267951915110),(298,193135270371347694958948777988),(305,252563344060155608334577418256),(306,70124191579785292424700040),(308,92919941062758),(310,96218610196582),(311,100616656707686),(313,100616522457190),(314,100617059360870),(315,819750800968704162),(316,783718705347706983),(317,819750800901554279),(319,4353895523839958990921),(320,3800484182882397790244),(321,360328107062009881),(324,5302198325),(328,3246757575107446743048),(342,15369396357),(343,4161118243),(349,974901),(354,9076870065234516426854),(360,7969961814379738636420),(369,628911625031406143798063210526),(377,12819243169),(378,8560113507351143981158),(379,69218087569438072414289984),(396,106114751766686),(404,869289846845448337),(406,450397898170056708),(407,8560320680630114459781),(411,12282405028),(431,454893802491289620),(434,8449428540408032542774),(442,2109588495269298967992738181750792),(443,34088551759894),(447,17046618191),(452,104465886920854),(456,74356059173768196061970585),(462,69822679695386),(486,14462819353826146312208),(503,7969957310228610564232),(508,77680605177708426292412569),(519,108312768168068),(520,109412279795844),(521,116009349562500),(522,124805442584708),(528,14497194117),(530,125358017388676),(533,179226167279687),(534,179227241136199),(535,1753287),(536,100067035111527),(539,98531291680770756681695240),(546,222658218901582),(547,218256615178269),(550,69825498636343),(551,7121298999746992775321),(552,120407396073604),(553,129203489095812),(555,128657491951820),(557,16577388646),(558,100617462063261),(564,351316509224001589),(565,35667112131297494145056841),(566,1842001386934575125),(569,3911115112128344293392),(570,184724396580880),(572,1153052360249286801),(574,123159329734800),(579,1787978535861379090),(583,631424986976054345316255056024),(585,14362771575),(591,128108406833255),(599,14967054535),(600,77380661420849020255346832),(601,1126024166086426726),(602,141570425727720688079445235837289271336978),(604,999917878962077846),(606,9076770979995400216723),(607,1153061708111528038),(610,31133418946813199529615398),(612,128108473950310),(631,9076816020391130185906),(642,3911146645022921048080),(643,572022030372397118),(649,12913153249393756520478),(650,12913288357932669026334),(660,7121267467952061620326),(661,1008928926708973726),(662,1144037465621479582),(663,1144036915530088606),(683,3726688208735696994308),(684,6715371477258046119973),(687,8560320675133026279587),(688,15637749862),(691,77077581158982553905078375),(692,15235047526),(694,16577650790),(707,1144045712696500327),(714,17114783846),(715,16040943718),(716,140203773485158),(717,16040452198),(718,77380661339757836468813926),(722,4353895527687310065702),(729,3726571092053426774024),(731,11275149415),(732,1071984266945257574),(733,1148545461281751142),(735,7121267469050499432550),(744,15301681255),(745,3320801272524366372887),(748,17281708413190526589696146536373886992),(755,4989925902353725561850333835370532),(756,1648386740300103726),(757,140203102093414),(760,1153061709117907046),(761,8560113501852780265574),(763,15369273446),(764,77075773324007489383063655),(765,1108014716520022118),(780,35737819258921),(803,4685936913316762279977),(807,3247018808627530489881),(808,9445881511200907837542),(811,125906229502054),(812,9076829517442761146470),(830,1153061708313116862),(831,62870636635070971071570060),(838,30224768984008544149979140),(839,213862125879374),(840,216056316706820),(841,27202085455049552476389380),(842,218255339962372),(843,74357387276285059911532646),(844,220459195646030),(845,1783468336479453200),(846,224852409729028),(847,1842015131635269648),(848,9445602264932320272537),(850,3252489),(852,1148524020133863577),(853,1751943139087859728),(854,1765453937969971216),(855,1801489334743490578),(857,141574580498272641970268838973829179179012),(858,160631556181250641397687526341465732268048),(860,3219733),(861,3252501),(864,3252503),(866,3350807),(867,3219739),(868,8560320671284265689221),(869,3350811),(870,1787958191875989522),(872,30225064149928122012286980),(873,3252517),(876,3252519),(878,3350823),(879,3219755),(881,9408659227293394673689),(885,89070240825423),(887,3252549),(890,3252551),(892,477436542123098156),(893,499957839600238638),(894,633902372935540777143270563865),(895,477434343099842588),(896,74357387307811907510091878),(897,224307486343246),(900,846771848440160389),(901,216061149134926),(902,3246811620502199779345),(904,869295345544568872),(905,3837138964855463813125),(910,89070240825416),(911,968378385771675801),(912,774708206148550700),(913,756693807639068712),(914,1108003718585311379),(918,1144003375592931454),(919,1026909785281298532),(921,125906363785349),(922,729668911339962396),(923,31435871668052554829561881),(924,963859390498111574),(925,1044943977483362406),(926,810737003167514676),(927,1148555356886458470),(928,9224403461786570137702),(929,1148547110884655206),(930,127558718357606),(931,855784545856962662),(932,963856090151051292),(933,125905692598374),(934,1153052358101770342),(935,864780198695960640),(936,1031424931995656294),(937,7121267468501817434214),(938,100616253915238),(939,609136625364764877852272533606),(940,1031433178601300070),(947,729666712316706840),(950,104465886920727),(954,855784546461098086),(961,1031423831544315944),(963,47152018080063421482762256),(964,1053962173263609884),(968,9261337482330165682278),(974,9076870068531105128550),(977,218258830065735),(981,1031433178601111654),(986,58337423097463289532391577),(988,574464024742419781414476505113),(989,8523358240),(991,1107986124788408467),(993,1108014716520284262),(997,10872832132),(1000,119686534054625460447617049),(1007,34088551882774),(1010,529885489275003252034664366102),(1014,1148526768912932966),(1016,8412471988114417819676),(1019,15089675361768039424004),(1023,140203101831270),(1025,1605811),(1026,64877964705827),(1027,14094540941),(1028,218256615301124),(1029,69824827285529),(1030,999917878962176150),(1031,83569393999896),(1032,10201342041),(1034,1044950023857815697),(1038,9408947492306915049574),(1041,140199075274854),(1043,1148542162075721830),(1045,3837386664484639416328),(1046,855784546326880358),(1047,1148547111690059878),(1049,105009199374361),(1052,125905424121958),(1055,1153061707239137455),(1057,1017922379719188582),(1059,846776789799190556),(1062,3468384250457521315862),(1063,125354526482456),(1064,4058752127206357917737),(1065,351316508619939865),(1066,815244452360765512),(1067,12953460894),(1068,224305606991917),(1069,23575861470594267242283024),(1071,9076622340864248823952),(1073,3911115110476123619332),(1074,3691421716),(1075,434212),(1076,11879686302),(1077,1026915284316102803),(1078,454916344157478940),(1079,436900846807425041),(1080,436892048365559833),(1081,1153047410836316305),(1082,53330676531225),(1083,434196),(1084,74355948493304303560368272),(1085,140200686117008),(1086,396351403905458184),(1087,463904850171019305),(1088,140200551833744),(1089,14362542169),(1090,55528894382125),(1091,29140413947945),(1093,869298636763529244),(1095,70125409069397757016703121),(1096,64874877337622),(1097,4058752127205888016406),(1098,9076870065235590168678),(1099,72241767348670681707782182),(1100,106115691372688),(1101,1769619),(1102,1108007568621101254),(1103,139646433173529),(1104,35667370430758769427669033),(1105,9224371956382669725855),(1106,122604070289518),(1107,35737349365785),(1108,1153027620096893088),(1109,10402381874),(1110,12617949331),(1111,1108004270018969750),(1112,14497235013),(1113,106115020071059),(1114,125908578377892),(1115,3911115110476929024016),(1116,69826907979831),(1117,128099816112168),(1118,1153052362061389993),(1119,8412440461270913384512),(1120,97866870866067),(1121,56631627382820),(1122,8412530542063915925548),(1123,97318120980524),(1124,11879653534),(1125,108314177724548),(1127,15235481796),(1128,1794264),(1129,125906699329699),(1130,103366241099939),(1131,106114751733918),(1132,8560158545546373832856),(1133,869295345141883030),(1134,106114550341789),(1135,855784545857069206),(1136,8006756223334684565657),(1137,1144017671593205886),(1138,34088551882790),(1139,7932969247040450445456),(1140,1107986124989816982),(1141,950359038520238226),(1142,1148518522240098454),(1143,1044934630963486856),(1144,572022031244599351),(1145,103366241132707),(1146,972883633726759057),(1147,125905692598408),(1148,9445881489759759892637),(1149,1044931881915932808),(1150,106114550341785),(1151,1859800),(1152,38387305833824612012859421),(1153,14161453225),(1154,69825498636350),(1155,65289927304967419196850231),(1156,1769687),(1157,1144019862763855927),(1158,9224480046622352752787),(1159,1148524020133937302),(1160,125906363785385),(1161,139648178307161),(1162,127558718234787),(1163,572022027553488918),(1164,8523276310),(1166,4686004453566807531547),(1167,3837319124235667931153),(1169,108312969625746),(1170,7969961829219655663671),(1171,95668317429913),(1172,9371729704300569567350),(1173,9445602261084499345552),(1174,9371977417125360975998),(1175,3247018783885699997704),(1176,609136623778254805072591372390),(1177,824254399589310608),(1178,292185285143139413864898674732),(1179,55314776475501594624000133),(1180,1044961022799323269),(1181,1794117),(1182,1254504710997364850692),(1183,9445602264932320223377),(1185,17281911249664150036769320665209864216),(1186,87971199107081),(1187,855784545655709849),(1188,3557138473),(1189,328785314464317460),(1190,564555667950086027902966046765),(1191,64874877411369),(1192,125907840114851),(1193,1107989974220087459),(1194,97318390276254),(1195,106115154485421),(1197,972870438513459333),(1198,3246955742287815188500),(1199,4362330141),(1200,1107986125592977447),(1201,9408825884121054503059),(1202,99516138307731),(1203,35738288889881),(1204,217710416576590),(1205,17047142519),(1206,118209782268051),(1207,26599061494869925824798745),(1208,1031427680909017261),(1209,1031427680909017257),(1210,53330676416541),(1211,118209782161511),(1212,14966546578),(1214,35737148137504),(1215,531485236082286662),(1216,1031430429688086701),(1217,4353895527688249614374),(1218,391847256133091353),(1219,74356833937021490886369432),(1221,193135270555792614949463916548),(1222,3691421732),(1223,3800475185030535200772),(1224,1130507972357013670),(1225,106115020128413),(1226,14497120435),(1227,118760410620068),(1228,106115020202153),(1229,7121267470700840689814),(1230,14623090117770467655061559169777729540),(1231,310777513762848792),(1232,16577659076),(1233,30240126844950),(1234,74356059173768745817677968),(1236,7969754636150751019153),(1237,131407411396752),(1239,3247018800378709966856),(1240,4353877509441516658758),(1241,213857293451268),(1242,4353868500592994476102),(1243,1144045712361414830),(1244,1153027620230996128),(1245,1153052360450777257),(1246,9076843043634604195911),(1247,1071965574308085862),(1248,51081801748077405184385049),(1249,30240126902313),(1250,9445881521099733975142),(1251,9076667379610173989008),(1253,1026913077574344741),(1254,860244157367992361),(1255,118209782366361),(1257,105009870544921),(1258,5571448186699267104850),(1259,106114751668377),(1260,9076653868811560542377),(1261,824246703007883400),(1262,8560320698771720708229),(1263,9445602263833748185241),(1265,11073413173),(1266,55529028624425),(1267,29319698103928238987485204),(1268,1153047412648313001),(1269,463904850171043881),(1271,1026915284315185189),(1272,972878135564689561),(1273,9408663734191557648528),(1274,139650796011665),(1275,1153061709118160998),(1276,9445777897618387419198),(1277,1044961020786090153),(1278,125909316288644),(1279,77077655108107679869477042),(1280,4685950428515368550416),(1281,8043753281628209881224),(1282,38387748452091342000267285),(1283,1648386740300103743),(1284,8191327264457341984921),(1286,968378385771675807),(1287,972870438983245969),(1288,122604070289470),(1289,85232590921967697662279698),(1290,8634121187518869880996),(1291,3911146635675595956240),(1292,38387490427386481922007086),(1293,8449410519962276364451),(1295,846764701412474933),(1296,8671001142324062691491),(1297,1148535565005955174),(1299,135805055565988),(1300,4353823444802960932889),(1301,218256615219225),(1302,35737819275309),(1303,495452590638030889),(1304,1148524020133920928),(1305,100065759404086),(1306,1576329145188270110),(1308,127558718431396),(1309,69825834000439),(1310,609131789255657998027789115400),(1311,8633868955149451690124),(1313,99517749076131),(1318,2056408),(1319,117659959255191),(1320,8523276326),(1321,4685936917165052977193),(1322,454906446875009053),(1323,3837170490052855488520),(1325,193135270371347692210505252868),(1326,14610226646838981910546),(1327,14757827656764711682078),(1328,8560050449808729768068),(1329,35738289020969),(1330,1053962173263740972),(1331,33549388792942766262992900),(1332,1053962173263904832),(1333,1053962173263806516),(1334,3837107435809445978117),(1335,3579064689608527872017),(1336,4685950429615417049104),(1338,463926291654434857),(1339,9408970009756772901028),(1340,129208187396260),(1342,1053962173263822902),(1344,12148162597),(1345,6752323539688076156936),(1346,69825498636353),(1347,14610393306415957008400),(1348,29140078370836),(1349,69823350677529),(1350,69826907463703),(1352,1053962173263708200),(1353,69826907979841),(1354,103366241132677),(1356,69826908004383),(1357,8523792463),(1358,237708063957665923211175624720),(1359,69826907480095),(1360,25993897523213369436422148),(1361,4686004467858848030740),(1362,314472437201334384956046753822),(1363,4362461225),(1364,6510092319),(1365,4362330137),(1366,797194311400996900),(1367,3837233542096906035205),(1369,9224480051020600803506),(1370,12617965749),(1371,3837251552646923583513),(1372,69823350808617),(1374,468400752277372933),(1375,3246919713490326421521),(1376,396351403905458196),(1377,103366375415972),(1378,819750800968704165),(1380,53330676416537),(1381,3246811620502199762961),(1382,3837125451857222836232),(1383,292758717542408217),(1384,1148524020133961894),(1385,64874877280281),(1386,727940178934492593807220350984),(1387,468400752277348360),(1388,3837377657284981891077),(1389,125907236061347),(1390,14610172622886114959385),(1392,3837170491702391414819),(1393,982955825293259964260374749202),(1394,1148542164492017842),(1395,6752287546632903573640),(1396,99517815881782),(1398,3320765248126870323223),(1399,869298644078395420),(1400,31435318265738591692202009),(1402,1157550457016320096),(1404,35736879570961),(1405,3246847647099859902472),(1406,14905257468874591666192),(1407,69826908110903),(1408,8523595841),(1409,56629211357225),(1410,5638727773255976118991888419274760),(1413,3557113882),(1415,69823350825001),(1416,436884901003075609),(1417,1153061708850094302),(1418,292185285143085369019565654038),(1419,499957839600238641),(1420,499956736397221924),(1421,453124442127117468929402527817),(1423,531485786106380338),(1424,815249400700108957),(1425,869295345543512092),(1426,69217681669002059599462444),(1427,869298635421351964),(1431,31435318297265438485389329),(1432,1153027619627049120),(1433,69826371133527),(1434,9445602264932588716189),(1435,69825297129527),(1436,3837386668332997222408),(1439,215425142586392244015402713092),(1441,3911101602428973498372),(1443,3246811622151735681029),(1447,1769651),(1448,3556974611),(1449,4685950429615417262151),(1450,3173164278886158188548),(1451,9445881521099733590183),(1452,15302434957),(1453,2393537275542229060697059556999172),(1454,69825498456095),(1455,53330676473887),(1460,436884902143983641),(1462,35667370430758769427931209),(1463,968374536071487634),(1465,33249297426088779860983830),(1466,292187098568775836954656432198),(1467,67103352950386161659338793),(1468,14497276100),(1469,14647169698224553762867),(1470,125359024021636),(1472,1955584570788981940228),(1473,7010586999660775391376),(1474,31435871735624144043712520),(1475,324297109879021589),(1476,972877037261103257),(1477,1044943426788049029),(1478,1720389),(1479,38387305887874954501283856),(1480,454906446874968093),(1481,193134666092882810383789850628),(1484,29139474292761),(1485,53330676359185),(1487,8560081976655387877385),(1488,217710416633934),(1490,761194658957279377),(1492,74355690216364325486231688),(1494,1787947745710120981),(1496,3800421132487614603289),(1497,14462814860124271362078),(1498,67401968339036117913903126),(1500,29140413898787),(1502,3837377660034230853640),(1503,1787958192144269316),(1506,1787984580960264210),(1507,178127595151369),(1509,9445602263833278390425),(1510,1787984580960362514),(1512,1031430429688012966),(1513,91882088771732427979923472),(1515,468429891147571236),(1516,3557007379),(1517,55531981414441),(1518,4353900032388126613551),(1520,118757927362696),(1521,213310088192004),(1522,324297108603682820),(1523,9445881521098995540151),(1524,118210789040281),(1526,8338788606713825362083),(1527,3578997135614587117588),(1531,3246955748884884955141),(1533,75566940555442764048277682),(1534,1053962173935091798),(1536,7084364974254185283648),(1538,1148555360443310255),(1539,8449491584205209084037),(1540,106115154485405),(1541,9371761233896812986494),(1543,572022030774812719),(1544,69825901109295),(1545,1605779),(1546,1859780),(1547,127558718136453),(1548,8560081978854747472005),(1549,1044930232648343685),(1550,1044931881915957381),(1551,1148518522240229545),(1552,12148048019),(1556,869294787264872476),(1557,7268809891495854506117),(1558,9408663729242950017171),(1559,1107986125593821343),(1560,262473817026211141840735059986),(1561,31435650374687562141933576),(1562,217710081089614),(1564,1947304460244021052212809321119768),(1565,999917328065290387),(1566,1053962173263577112),(1567,824257699868868660),(1569,135805257162916),(1570,2023640),(1571,1144042962843959422),(1572,3837377684774920298501),(1573,15369650309),(1574,15369535652),(1575,92369782382724),(1576,869294244623523980),(1577,99517749076101),(1579,3557105699),(1580,815246651317002387),(1581,3557007385),(1582,76771438602466569012625424),(1583,3837359656632313913361),(1584,69825834000446),(1587,127558718480580),(1589,463901001746030614),(1590,9445881518900173955262),(1591,15369412741),(1593,3726679194937225101328),(1595,212949262803023434589264822288),(1596,688321261383786147337877004296),(1597,1351733),(1599,1761433),(1600,819684821747048457),(1601,4649079464410648657936),(1603,3579064689608527888401),(1604,69826907979823),(1605,30829600855720030204215300),(1606,3246919708542524096529),(1607,122608365330550),(1608,680091924392255496),(1609,3557138458),(1610,7527118353371980054660),(1611,99517413482653),(1612,391847256133115929),(1613,255044967790932804413021413417),(1614,128657491853384),(1616,237713202408993703785947955224),(1617,531454995149824019),(1618,12818325552),(1619,463904850170945558),(1620,702618172557680668),(1622,3320765249776070795294),(1623,218256615178244),(1624,4353679326865300561939),(1625,118209782218905),(1626,999917878962077879),(1627,9224480048271284650147),(1628,396345906414428165),(1630,571992890495311913),(1631,125908578615429),(1632,69825901027369),(1633,6346382552037966684181),(1634,128107199168677),(1635,77075773301490041740353689),(1637,15089873544343584096289),(1639,128658230165701),(1641,69823350874138),(1642,9408947489009454170290),(1643,17114816741),(1644,4686004477759217975386),(1645,15301681193),(1647,3800484190580187258921),(1648,1053967671761666148),(1649,1254504712646833643524),(1655,7711207445555250233352),(1659,31435318297265438485454865),(1660,7711207445555250249796),(1661,1071984266475348105),(1663,807168341448910074680627986440),(1664,7268485587786221010961),(1666,972878136974057625),(1667,689133215487107134),(1668,92370050875529),(1669,76773541783527192697798782),(1670,6420228132309881241733),(1671,572022030372159521),(1672,8523661377),(1673,11788391926418074075545604),(1675,7084364974253111541824),(1676,846776247694762117),(1677,139648446742625),(1679,61029741183022),(1681,29319771890904533960081453),(1683,63778364103025061482725533),(1684,218256615219229),(1685,4685824311230846017565),(1687,887303694256808068),(1688,16321753078515690612342788),(1689,571992890360954904),(1690,2877984834766256807965),(1693,6778429481),(1694,7896021708000048857174),(1695,257520848090868980952139595793),(1696,3800358068347996520473),(1697,35667149065308140994945062),(1698,16322195845417702990692356),(1699,1112516666678681769),(1700,6752301060730723270792),(1701,3911115110477398876197),(1703,237708063994631475549702422552),(1705,3579064707200713932817),(1707,35667149065323534627414051),(1708,468429891147571241),(1709,4353827965996116385811),(1710,1765480330611736622),(1712,9076770962401871995030),(1713,972895729294393497),(1714,117658213949526),(1715,35666780062882019517390879),(1716,32040113293504824562081837),(1717,35667370430758769427734575),(1719,9371977413276936061054),(1720,72241951644974087838982284),(1721,328789163828871193),(1723,14462598670296438546457),(1725,815242252061605928),(1726,54709981492775205646696476),(1727,3711995429905346278447517048234022),(1728,99517413531805),(1729,534845412005996184633736527912),(1730,945856537733341331),(1732,609130276917647760332266594374),(1734,128658230149331),(1736,140753462165553),(1738,968374537145335961),(1739,35736879603729),(1740,968374536876777616),(1743,160630891567247797179630826405533975986210),(1744,463926292795432998),(1746,9445602263833278357649),(1750,15369699461),(1751,8412602603506781995172),(1752,4353854989794112364614),(1753,531474789715075142),(1754,38387748699820110716977168),(1756,3542139696606091657232),(1758,224306412503085),(1759,432395047485677596),(1760,224306882265133),(1761,47832917008409),(1762,6973684503756694421532),(1763,2393579372455331024838282736435204),(1764,9408807857626910466201),(1766,90716622331972),(1767,257522056869069617990144770052),(1769,963866537726501010),(1770,125355600224296),(1772,64681442464497535822315536),(1774,6107316266),(1775,64877763452978),(1776,14499595728040543535108),(1777,193134666203617325718492618768),(1778,1107989974220185766),(1779,30224768984009643862933508),(1781,218256615251993),(1784,1053969871523299546),(1785,125358420099204),(1787,30240126771225),(1789,9408947493956987895987),(1791,846776246821290024),(1792,29319329110494471545749529),(1795,463924643527991334),(1797,47833118335001),(1798,1031423832282701960),(1800,2877984843562685366288),(1802,14161264795),(1805,63475874371180876157657220),(1806,14290783158438320202267231978667524112),(1808,963858841145106578),(1809,100617462030469),(1810,125358688272470),(1812,15302230123)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471332 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1baa178c3310811 0xc4e00c8017001e 0x6a0edc1db0035 0x137c00d44338d0e) (w 0x119e344801a88cb 0x6a0ecc1d90035 0x1a0c00d41d583aa 0x11de23b801a8947)) (q (w 0x6a26fc51f0035 0x147400d45178a36 0x1476291801a8a37 0x6a28fc5210035) (w 0x14fc00d45218a82 0x11ee23d801a8a47 0x6a29fc5430035 0x137400d453b8a76))) (q (q (w 0x15062a2801a89bb 0x6a26cc4d90035 0x78400d453d8a7a 0x146628c801a83c3) (w 0x6a0e7c1cf0035 0x72400d41cd839a 0x78e0f1801a8393 0x6a0efc1df0035)) (q (w 0x151c00d45438aa2 0x151e2a5801a8a8b 0x6a2a5c54d0035 0x153c00d45498a92) (w 0x14ae298852a8037 0x11f2296c5310a59 0x14c4270447d8a62 0x7a629881e889c3)))) (q (q (q (w 0x27ea298c5310d15 0x234494454d8b7a 0x1546342883e8a9f 0x2bfa2c9c6491171) (w 0x134c6a9459f8c92 0x11ae325846a8b4f 0x37c2337c6491239 0x16b439b46838892)) (q (w 0x1a26325827e8d0f 0x3872345c7490fc9 0x133437e46b188c2 0x1b563228b1a8d9f) (w 0x371a37ec649120d 0x19146bf464d8c9a 0x1cde3248a048e1f 0x26c42b859b0c29))) (q (q (w 0x1d2626f8dd88c2b 0x192c23184610451 0x194c26f8b128453 0x151c05e85448ee3) (w 0x19042f5837e8f1b 0x1e9c2d482288f4f 0x1f562d782288f4f 0x13c3f187ed0f41)) (q (w 0x2a6c21d80fb1062 0x20a42d787d5095a 0x204c21786410f4e 0x136423288210ed6) (w 0x118c230845f0986 0x10d423f88b08fb3 0x118c230845f094e 0x11dc2a247e58996))))) (q (q (q (q (w 0x1fd631e8a9a8fd3 0x16a441084cb0451 0xc4c58985950ca6 0x1fa43fa883111a2) (w 0x22d2189c8130fb2 0x1f6614487cf047e 0x136425787a71041 0x1e9e18987d90986)) (q (w 0x18f432087491061 0x10fc042808300fe 0x117c14147498882 0x8a42f547d988c2) (w 0x137c410842f0996 0x16d43a48a9b1062 0x204c18987a70f42 0x1e9e0f0813c8453))) (q (q (w 0xc4c3a487e51025 0x1fb43f147e59042 0x12b454d80fb1062 0x204c3ea87d90f42) (w 0x130c23284af0ed6 0x118c23088210fca 0xc4c3a482291052 0x1dac26f837e8ed7)) (q (w 0x204a189c3130e92 0x8a441483130b5e 0x20bc01f89fe8453 0x128c41843138912) (w 0x1baa114c2290fea 0x17aa1bfc351069e 0x16a418986eb885e 0x20c41bf84351026)))) (q (q (q (w 0x108c40984d11536 0x8a4230845f082e 0x1224253882086ff 0x118c230849908fe) (w 0x131c5bc8dd888c7 0x214041807f0986 0x118c1148441087e 0xa24409437f86fe)) (q (w 0x3562144c37f0f9e 0x105c21a437f8b62 0x204c26885af08c6 0x118422f82891052) (w 0x13fc3c342898452 0x1f3c41887e300da 0xa2415d863d0c86 0x10fc042808300fe))) (q (q (w 0x308203fc2290882 0xfcc1504083847e 0x8fc4b9877504de 0x19f2042c34d0992) (w 0x8fc46242298a3a 0x10fe07889188513 0x110627984f50c71 0xc6222fc4ed09dd)) (q (w 0x1186203840d07a6 0xdce30f83730b1d 0x34c2231c9df1151 0x78c44c417b82f6) (w 0x13b62f0859e894f 0x1d64137896d085d 0x13ce23b854289df 0x1523a4c1f904f1)))))) (q (q (q (q (q (w 0x1fc4c5405580fe 0x1e8603f898e8ed7 0x1a6a3e7c07f10c5 0x1fc4b4469b80fe) (w 0x1f6603f8a5a8fab 0x21a355c07f0d55 0x1fc356408780fe 0x1a7e03f869e8d5b)) (q (w 0x1c2a381c07f0e05 0x1fc34c470b80fe 0x1a3e03f868e8d33 0x1bfa222c07f0889) (w 0x1fc37c46ff80fe 0x1f8e03f88b68df3 0x2a1a1e6c07f0799 0x1fc54e47e580fe))) (q (q (w 0x1ad603f86b48fdb 0x2d0a3fac07f167d 0x1fc57647fb80fe 0x206603f8b929027) (w 0x2e8212ac07f04a9 0x1fc5c8482180fe 0x20a603f8c30904b 0x31ca417c07f1869)) (q (w 0x1fc61c483180fe 0x20f603f8cca906b 0x34aa2abc07f0aad 0x1fc69a483f80fe) (w 0x212603f8d4e9083 0x348a425c07f18ed 0x1fc6a5485d80fe 0x218e03f8d6890c3)))) (q (q (q (w 0x32b242dc07f10b5 0x1fc650488980fe 0x22de03f8adc911b 0x2e3a45cc07f1aed) (w 0x1fc32648c580fe 0x233603f8dce8c9b 0x36fa483c07f1b71 0x1fc6de491b80fe)) (q (w 0x248603f8e00923b 0x2402105c07f0415 0x1fc708490180fe 0x11ce03f84729253) (w 0x367a49ac07f1269 0x1fc131494180fe 0x256603f8c9a84c7 0x285a4b4c07f13cd))) (q (q (w 0x1fc429497380fe 0x21c603f887090a7 0x57242cc07f10b1 0x1fc6f1415d80fe) (w 0x262603f8dc092f7 0x250a359c07f0d65 0x1fc4ce494380fe 0x12d603f84b49317)) (q (w 0x11a2436c07f10d9 0x1fc3e8446980fe 0x263e03f8a548fa3 0x6fa0bfc07f02fd) (w 0x1a5434d407f80fe 0x267612b8504837f 0x269e63f889b07dd 0x13940bc83110fc5))))) (q (q (q (q (w 0x26b633583e907d6 0x106c4e4c6ef0fa9 0x277e1e3839693a3 0x201c0b649e18686) (w 0x16544e24807992a 0x78c19a8408938b 0x27b62cb860c93cf 0x27ee1a6845b0c71)) (q (w 0x18524ffca791429 0x185623381e3039e 0x282e1d081db1151 0x1be250ac5d71201) (w 0x32c1ae4a178b86 0x2f342b883410c46 0x19b43084a1d8576 0x31c349466d8c2e))) (q (q (w 0x171c585839502fa 0x2186013820d10c2 0x19ea2e9c4a10ba5 0x24a2512c65309be) (w 0x28de04c83eb014a 0x152a520c42919ed 0x11ec3094a4583b6 0x11ec29f892a948f)) (q (w 0x292e0ed84089493 0x295601e808d08f9 0x85c182830d0ed5 0x13c3438d4114ae) (w 0x78c04d468784b2 0x21a43094a59839e 0x29ce31e866a94b7 0x9642d580fb1125)))) (q (q (q (w 0x29fe6b882d694f7 0x21fc23d80910c25 0x12da543c3af10f6 0x17d404d4a8f89be) (w 0x158419382a0952f 0x5ba54dc23704de 0x23e4203887b0162 0x78c00440b183a6)) (q (w 0x14142354a9d9132 0x142436a45058ff6 0xc2c6b94ab18996 0x193604e864c9577) (w 0x8a2563c19f07e1 0x14aa114c85707e6 0x271256ec9c50be2 0xbf44db4adf8a2e))) (q (q (w 0xdaa4dbc57f0c1e 0x28442a54aeb8742 0x1832576c4ff08f6 0x1f8a579c57d08b2) (w 0x76404d4af78766 0x2c1e1d8846895ff 0x1a52584c5a916d9 0xb740f788b7004e)) (q (w 0xfac433887716a2 0xb7619e839507d2 0x2c361a983550e59 0x2efa58dc22317ad) (w 0xa41b04b1d8442 0x2c344d2402b8056 0x2e946c2809a934b 0xc7c13d4b0d820e))))))) (q (q (q (q (q (q (w 0x16c3648733054a 0xda2594c23f001a 0x2cae11f80831ade 0x1f12596c4650929) (w 0x1e4c1d28b3b8bba 0x240c4718b2d09fe 0xde2595cb2b108a 0x13fc2324b3d8762)) (q (w 0x2cea5a0c495167f 0x1c2c6ae4b43846e 0x2d261758c82968b 0x2d2e4598c0b1325) (w 0x24a2598c4671661 0xd0c1d883eb036e 0x9f44008b4d8eee 0x29e25b0c7ef1656))) (q (q (w 0x16f44db4b63847e 0x1774422823f17a2 0x238c1cf87c50662 0x9f45a648e396c2) (w 0x119a595c7ef1656 0x20045a5879309fe 0x238e19b88e31656 0x239a524c4671491)) (q (w 0x239e32d889913b2 0x238c11f8b431089 0x27660058df291c7 0x2cae2148d5b1279) (w 0x2d0e2e285c31611 0x1d043a88c2f1191 0x5fa3a0c45b04de 0x20942eb84fd17b2)))) (q (q (q (w 0x1cb2412c5dd0ea3 0x2d2e4568a9511e6 0x32fa536c21f14d9 0x1ae40774b4d89b6) (w 0x1ae606281050d7e 0x37c09781a104a9 0x946128898b0fb2 0x22b439682491325)) (q (w 0xd4448647d991a6 0x22f623388bc921b 0xd6c5eb8b7b1041 0x1cc3bf498b8bae) (w 0x2a5439a40738f8e 0x1a6452f4a95915a 0x2a725b0c18314bf 0x119c2024a9d88ce))) (q (q (w 0x2ce254ec331153a 0x23cc54a4b398622 0x2d961de8468952b 0x102a5b3c50910dd) (w 0x12a25b5c46703c2 0x34fa1b8c62106e2 0x2dc628484c716ce 0xc5410b8a570d21)) (q (w 0xfc2bf4217850a 0x2dee18e88fc94af 0x1e025bfc3310805 0x3f425440b5816a) (w 0x2b1462144838906 0x2e3e01f824b0126 0x24642c9850f1025 0x4ba5c8c3c70686))))) (q (q (q (q (w 0x13c182830d0fda 0x18542a54b939ae6 0xbc623382f0972b 0xc4019880315d5) (w 0x2bae23b854a8063 0x12341b589791a4e 0x5a423384991006 0x31440188d2f03b6)) (q (w 0x25c44ec497983b6 0x64c3e58e1506a2 0x25e459a8c9700ea 0x76c62881690062) (w 0x93c4d1403188ce 0xc3c183869a92f3 0x2e5e0ef809a9347 0x3622209c48d0825))) (q (q (w 0x18a43a082670852 0x77c0e6809a8e83 0x176c11087ce973b 0x108c6264ba186c2) (w 0x194c5474ba38482 0x2082547c4d90912 0x16bc2eb898b143a 0x1ed402e892a9317)) (q (w 0x1d4c2944ba7853e 0x2ac44bb87388a53 0x1ed45188b6b134a 0x226438e85290c56) (w 0xd541a9805b00ba 0x1d4c14b83908ea7 0x42c09c43918c56 0x1d4e1c888d70396)))) (q (q (q (w 0xa7c3da83810271 0x1f2a1c8c3910ea6 0x310c43c47539746 0xe442de82a900ba) (w 0x1cb24d2c3f707fe 0x2eae39c871d1562 0x10946d7844b0581 0x2eac58683ad0932)) (q (w 0x23844cd813900b6 0x236c38f83ff0a52 0xe34314890f11be 0x269423283f70722) (w 0x368455888448583 0x266e2ee87b6921f 0x35944878baf9036 0x19fc5d5806700d2))) (q (q (w 0x2dac04d8a310c0e 0xaa4127826b04ce 0x41c0858137053e 0x14a447089a50582) (w 0xe441fb871f07fe 0xa7c1c1813880cf 0xcc45bf889900ba 0x3114033c06711c2)) (q (w 0xa7c02e889910f2 0x4f2160c39107f2 0x9ac47e88f51266 0x2c52033c0670582) (w 0x10a42d482c18c7e 0x2dec3da43918996 0xe0c49f809a87f3 0xfcc4a3467f8216)))))) (q (q (q (q (q (w 0xfe40048ba711ae 0x19c33f400980ce 0x24aa33fc00904d6 0xfe4033805d052e) (w 0x16f43eb40098012 0x19fc004813880cf 0x22641c4400987f2 0xfe6004829300ba)) (q (w 0x19fe46d88fd0271 0x1ed640d82391335 0x8ac4cd490f8012 0x1efc487871d1257) (w 0x243e40d8009052a 0x100c2ee84ff1115 0x12541c288e108ca 0x206c48786290cfe))) (q (q (w 0x19fa14dc0090536 0x8bc14d4385820e 0x90414d488b8012 0x241c2888b0e3a) (w 0x78423281428537 0x2fa45588e249117 0x2412082390076 0x2d245b948e18a52)) (q (w 0x2cec422490f962a 0x1aa411c88e1134b 0xa6c44580090482 0x222c558852891c3) (w 0x8ac1178e249677 0xa6c0048b3b0e72 0xe14294803b17d2 0x1774422429b91c2)))) (q (q (q (w 0x8bc35489a49677 0x1cb25a4c0090456 0x238414d8b490d52 0x3c433f429b870a) (w 0x25dc39c871d0722 0xa9c12783850a52 0xf4c4a343858662 0x7e447d88d70d53)) (q (w 0xe445d748e18012 0x235c153824f1c4a 0x8e433f80f10216 0x14a44bb83850482) (w 0xa6e14d88e10012 0x22641c2c47b0a85 0xc0416782be8723 0x10a42658b730bc2))) (q (q (w 0x1ce4229871d0b52 0x1aa404d802d0a52 0x43c08380f10526 0x4cc02e88990806) (w 0x2414d829907f2 0x18a409b84948533 0x2414c829d015a 0xaf2004c29b07f2)) (q (w 0x157c177832714f2 0xd4c133822f1436 0x64c31480dc815b 0xd544648297185e) (w 0x9ac04d4137820e 0x17409b81930542 0x189c0a989fe826f 0x230409b838d1706))))) (q (q (q (q (w 0x1c74083835500ba 0xe5a09bc05b015a 0xebc4608145067a 0x1f3409b82930712) (w 0x1c740418355020e 0xaa209bc0ad00b6 0x4e40c488c918f6 0xd542d081371182)) (q (w 0x206c04187cd020e 0x4e20a9c5a90b46 0xc0c464810b158e 0x4dc0a9871d0d92) (w 0x168c3f9881b015a 0x54e00485a10b52 0x25d40858d0d0f09 0x1b2418188c9063e))) (q (q (w 0x243f980ad0e3a 0xa66193899a852f 0x32619f80c917c9 0x36c58d8b8706b5) (w 0x16c60c429b8446 0x99c11582a0853b 0xa6c3db829d0e3a 0x54c14b881b0532)) (q (w 0x1c74495881a852f 0xa841538c1d026e 0xa66464809b04d6 0x73415fc4650279) (w 0xa5c14c82cf8216 0x1c7412087b4852f 0x17419982a911f6 0x8b41524297852e)))) (q (q (q (w 0x388c38e429984ce 0x290c38e42998532 0x1f341a6829900b6 0x215419b4297852e) (w 0xa6463d87cc8533 0x1e003887685df 0x36c44280c91635 0x81422081568193)) (q (w 0x42c1c0838702ce 0x1c4686892705aa 0xa7c13587510f0a 0x16c06487b7064e) (w 0x22ec2de8153003a 0xa643e6827d052e 0x1c43340c985de 0x207c19e83b7000f))) (q (q (w 0x17743db8327198e 0x81600487f30c7e 0xd4c663833313e5 0x324102871c8603) (w 0x22ec14c87cd05de 0x27ca064c27d052e 0xc5c6a4420586a6 0x2e0c32a854e852f)) (q (w 0x6241f583af071a 0x1fcc4608139033e 0x32408383550012 0x22ec09b41898c7e) (w 0x54c13e829b1036 0x2a1423241378312 0x1f344bb8d05102e 0x1744f9881f026e)))))))) (q (q (q (q (q (q (q (w 0xd5400487f30312 0x8dc61041378192 0x2466987f28313 0xd5408388c1028a) (w 0xa6e1d78d068533 0x19544f9838d00ba 0x41c1aa8299103e 0x243f981890f9a)) (q (w 0x32606481370f6e 0xd5432a829b0719 0x4e209bc05d020e 0x17408381370a9e) (w 0x1a7442c41378c7e 0x219c01382110313 0x1a3214cc0c310ee 0xa6e7038da10aba))) (q (q (w 0x35140c982db07c1 0xa6c12781ed0712 0x3ac4bb88c11076 0x30c004836f04fa) (w 0x2c32177c10706aa 0xd546ca849104d6 0xe06689829a862f 0x9c3c983171076)) (q (w 0xa6443b886705de 0x30c1aa813713e6 0x4de064811f04fa 0xa7c0a1826b172d) (w 0x2324180873900b6 0x17410287388533 0x119414c420580b6 0x13fc102846517c2)))) (q (q (q (w 0x198c09b835b0412 0x21da14cc977067a 0x20ec3dd8cd302b6 0xfb20adc0090ff2) (w 0x5141db8399058e 0x6d43de81071182 0xda423282371a7a 0x56c3e9834d1a0a)) (q (w 0x56e00487f91076 0x1e2c6c089111c49 0x34cc3e941b582b6 0x1fe441d811f036a) (w 0x1e2a0adc15b0012 0x1fe42118c070532 0x10bc3ac815b0012 0x24e20dace230fa6))) (q (q (w 0x56c4f985bd0c6a 0x4dc3e941b5836a 0x6d439c8083058f 0x56c33180090ff2) (w 0x2ea20dac42f0eb2 0xd4c133822f040a 0x56c32a81b5002a 0xbbe43387d2836b)) (q (w 0xd343e983391109 0xa7218bc1b5106e 0x1ce418b87bd064e 0x56a18bc35506a6) (w 0x2e041ad43879446 0x47c14c80db0733 0x20dc0ad80090ff2 0x34f43e980db836a))))) (q (q (q (q (w 0x7446482a90412 0x23ea1f0c05d0116 0x56c4f9805d0666 0x4e405e866c87db) (w 0x195439c8107071a 0x27cc04588c900ba 0x2c1f040bd82b6 0x27cc3de83ed017a)) (q (w 0xb1a05ec38702b6 0x306c1548739046e 0xe1c05e8ae7064a 0xc5c4f9808b00ba) (w 0x56c33180090ff2 0xb1e616815a817b 0x20da034c06900b1 0xbba18bc1b50bba))) (q (q (w 0x126a177c2091a7a 0x8ac180438788ca 0x1c402c89368603 0x81439c878b052e) (w 0x243fc81370532 0x77a02cc15b0cc6 0x1ce4083813909fe 0x27cc3c5805d00d2)) (q (w 0x1643e9834d1b02 0x1ce202cc15b0602 0x16414a82390f7e 0x158418b87bd0602) (w 0x1660ad8655017a 0xe0c0ff860718d9 0x249c49b8d0d0182 0xa7c15482970caa)))) (q (q (q (w 0x1f4a034c32705aa 0x1a43c58299066e 0x18fc127858d0bc2 0xe414f81530aaa) (w 0x56c00487f9064e 0x16401981b5106e 0x103c3de815b040a 0x28fa01cc0591246)) (q (w 0x1092034c44b00de 0x8dc1d440bd8016 0x112c037806903f6 0x27cc60f8325017a) (w 0xe41aa87bf058e 0x56c32a80090f7a 0x230201cc059036a 0x23b405e844902aa))) (q (q (w 0x56c1aa8107058e 0x36a034c059036a 0x1be0da88370446 0xe40378e230fa5) (w 0x1a4207801d04de 0x18c433c403980b2 0x2ea430086091102 0xa9414f86550666)) (q (w 0xe43df82051246 0xe602c815b0caa 0x99c10282ef1751 0x195401c801506a6) (w 0x2e943be403982b6 0x64c278815480b3 0x124458680dd1876 0x136c09f4069821e)))))) (q (q (q (q (q (w 0x1a2037c10f00b6 0x1c94135826f0076 0x1bc3a7835512da 0x196c08788e90012) (w 0x25dc3a340698072 0x256a037c039021e 0x2f601c84dd021e 0x30602e81df0281)) (q (w 0x26c0cd803b1411 0x3654135826f0182 0x43c26e80bd05a2 0x4f205ec06f0072) (w 0x1a2060c039021e 0x1bc0cf83af07d6 0xe601c84db0182 0xe4034ca850fb5))) (q (q (w 0x220427f80588183 0x187c1cb40c18182 0x1cf42468d8481b7 0x1df402c8d0d0136) (w 0x178c0b887e280b3 0x2ccc5c181b30bca 0x192c3ed854f0a12 0x50601c84fb0e8e)) (q (w 0x63c34085e10b21 0x16a401c84290c96 0x90401b415b8caa 0x260c3eb40378846) (w 0x56c5c180af006e 0x50432a838d0c62 0x4e409f84c30f9a 0x192c1c4824f00b6)))) (q (q (q (w 0xde01c80c10e8e 0xd541c6865500d1 0x30446f80370e7a 0xe2413580590072) (w 0x27ca01bc0c111be 0x16632a88811bf6 0x16404e85c3121d 0x12b42f085030a16)) (q (w 0x1f34511842916e6 0x198c01b80f1093a 0xe426386410b42 0x93c19982a680b3) (w 0x1f5c01c87cd1b42 0xe424e8a2300ba 0x2e2c24c40af80b2 0x9ac4a986370e7a))) (q (q (w 0x2bc04d888113e6 0x42c083865500b2 0x16601c8069006e 0x232405686c90e79) (w 0x42c02c85bd00d3 0x226a01bc037020e 0x19c056873d08ca 0x1a202cc56f006e)) (q (w 0x15bc01b8067059e 0x2eca02cc0590016 0x18a443c40678e16 0xa7c17984950c6e) (w 0x50c0ef809b04d6 0x1a601b846517c2 0x3403489230935 0xdc232813f020e))))) (q (q (q (q (w 0x2b9c2ee87ae801b 0x2f84083800d0e7a 0x119402c87d7027e 0x17743eb400d806e) (w 0x233a034c7af00b2 0x8ac15a82071b5e 0x2544aa826b06a6 0x2bc44d873c815f)) (q (w 0xdc232805900d2 0x4f202cc00d00b6 0x16404d810b039a 0xdc232800d00ba) (w 0xde0ef8a0e801b 0x116a02cc41719f1 0x1a61c4838d0e92 0xda2057c34d0319))) (q (q (w 0x2541a680af00d2 0xd346b040af8216 0x5065cd87e28183 0x358a0adc54f03d1) (w 0x26920c6c34d09ba 0xd341b482350462 0x1ccc6858388831f 0x17741438845049e)) (q (w 0x6d62da881e8367 0xc2c53183af0365 0x2a9c4af87e28367 0x7a62eb84fd1b2e) (w 0x91422e88450f26 0x6d410481b30f8a 0xd343d68369031e 0x6ce0488894831f)))) (q (q (q (w 0x242201ac0351855 0x64427b41b589b2 0x10140ed83ac8323 0x17c14f42058816) (w 0x78c0058015049a 0x561c4840b1c42 0x16f4115c47b0c2d 0x1364457423988ce)) (q (w 0x102a133c113049b 0xa7e233829994b2 0x121a14cc4330531 0x2c2068c0d101f6) (w 0x11942a340b18742 0x1e9a163c1d5054b 0x5641d542cf88ca 0x1b41d542d1906a))) (q (q (w 0xd341b383e505df 0x2a7c58782d085e7 0x1f141db83eb120a 0x273c3de864105e6) (w 0xd341f2811f06ce 0x11e02387ce85a3 0x11ac38580f91765 0x13342148db30956)) (q (w 0x126c20b88c285e7 0xc5e25189f68603 0xc9650a8b0f1359 0x2c92168c2d10f29) (w 0x23ac1b44333846a 0x1e541c1c48d069a 0x19047148b41064a 0x15bc1a689cf0f7a))))))) (q (q (q (q (q (q (w 0x19ac28786fe864b 0x38a419283b7150a 0x273c3de86410ade 0xb42192c7af069a) (w 0xd341b483250512 0xbbc3e242898f5e 0x1ecc3d78ab50512 0xb462148b728513)) (q (w 0x1b41d58ab50f5d 0x1bfa177c7af0f8a 0x19a443a84e50b86 0x18f41db8a8b0cd6) (w 0x1ecc144875f05de 0x285c2d4858c8513 0x1a3441c81ed0aba 0x1e544c584f90f82))) (q (q (w 0x201a177c2bb0412 0x1c84585848d028a 0x1a345d181eb03de 0x1e54177886d0f82) (w 0x39c3bd80e101d2 0x1edc433833d06ba 0xbbe1448357074e 0xc966ad8de70535)) (q (w 0x1edc4c5875110d9 0x9c19243a78512 0x1d641ae842906b6 0x1f043db842f0996) (w 0x1d7c01c849d074e 0xcf43ca82bb05de 0xcfc5dc42ef8512 0x97a192cb511a8a)))) (q (q (q (w 0x163c36b83a985d6 0x163a1f0c6910b16 0x10ac1d4c58b0752 0x2d4434886f30dae) (w 0xaec46182250426 0x15542d184d7099e 0xfe626c8b7887db 0x1f4222ecaf91031)) (q (w 0xfac1f48a2b0612 0x2be4515869a890f 0x1ecc24383b50766 0x2c2a243c2ef0512) (w 0x1be42e3835d02be 0x1a22248c33d09fa 0x17dc49e848509ca 0x82410d820d10c2))) (q (q (w 0xcf43db835d06b6 0x12443af8c7f0f7a 0xbbc1d384870f82 0x237451842898512) (w 0x215c60284ff0ef6 0x197c33d85170a4e 0x195414483d50d0a 0x219c273817e85df)) (q (w 0xd742eb86230196 0x15541d3c33d0576 0x1a1432e8be6890b 0x1e545ed83a6890f) (w 0x121439f862d104e 0x82462643a78512 0x1f04667848590ce 0xe9e1448487074e))))) (q (q (q (q (w 0x1474248c8570c25 0x152a27dc6850ce2 0x1a142a8852794b2 0xbbe17783a68a53) (w 0x32da1d3c1c702ad 0x312c390454f86a6 0x163e31b835506a6 0x17da300c5b50f6d)) (q (w 0x143c6d8460798f6 0x132c2148b430df2 0x3a407081be8c4f 0x3c426c894b0b4e) (w 0x6142818393096e 0x199c127825304ae 0x17142e1858d0cd2 0x6fe32d84890576))) (q (q (w 0x6fc2ef8a2b0e4d 0x189c3de8be90ebe 0x180415d87b70076 0x1e542c786070ade) (w 0x6fc4f78866837f 0x1f020dfc2ef0f8a 0x8122c7c98b0ea6 0x1c944a9858f08ce)) (q (w 0x81614483570cb6 0x15bc233824f0029 0x10a43138ab10b4a 0x20b43db82050f7a) (w 0xf940df8009118e 0x1f1414482bb06ae 0x135c4b7401585de 0xcf415d8006837f)))) (q (q (q (w 0x541d787c5040b 0x11ec2a5401585de 0x140c1fa83f709fe 0xbbe1d7863d0cd6) (w 0x13fc52c84671151 0xf543e282ef07a2 0xa24604877b1132 0x3732177c0150f5e)) (q (w 0x1f046098337082e 0x236c47385bd0232 0xa7c046809511b2 0xd3417787750012) (w 0x1ebc604877b09fe 0xf944638289002a 0x1aac5f143d18512 0x35cc56c88c304ae))) (q (q (w 0x93c6f2845b0e1a 0x133c3e085b1050e 0x42c088875f0666 0x1dec104806901e2) (w 0xc0c1e887951812 0x28343de81710642 0x1ebc1a6828910ae 0x1ebc19b82ef002a)) (q (w 0x41c390458f802a 0x13fc44582cf005a 0x1ebc1448c090ef6 0x2adc3af45a5802a) (w 0x93c10481f90b4a 0xf443ca87b70b6a 0x169600a87af066e 0x13fc5b58dd3053d)))))) (q (q (q (q (q (w 0x15bc31387b68bbf 0x30243bd85df10d6 0x2b443e283890b1e 0x1ef41e8845b0c76) (w 0xbbc2d28de50cb6 0xcdc00a87af0512 0x215a00ac0150f5e 0x2ec2024289839e)) (q (w 0x101c14484048177 0x16d455b428988ce 0x190c2d588a085df 0x1a8454b860e8713) (w 0x1a142b38331127e 0x1dec57788f887a3 0x163e1a38cb08acf 0x169601080270515))) (q (q (w 0x219a2efcb5704ed 0x1ebc19d86018e6e 0x1ef2313c0150f62 0x31fc49e85030906) (w 0x1ec4321811f058e 0x932163c159002a 0x381c3de424d8ca6 0x231c2b082a08907)) (q (w 0x1ffc49e89ef0dc6 0x1f7c12781ed018a 0x82400a87b111ca 0x12bc076466d804e) (w 0x18bc5268cd513de 0x27dc33e862d0c62 0x1654048866d075e 0x1b3c3af466d8946)))) (q (q (q (w 0x1ec426c84650f7a 0x1b3c5954671802a 0x19c45268a250f7a 0x19fe00a87b10c86) (w 0x7b40f98a250905 0x9c338867f149a 0x19fe36787bc8907 0x3c4062824d127a)) (q (w 0xebc47287df03da 0x19b43db803b0906 0x56400a87b10946 0x356c1c04483804e) (w 0x190c367842912b2 0x19b601380150f62 0x178453c8a770cf1 0x16343ca85bd075e))) (q (q (w 0x7cc10687c111ca 0x1ec4321821303da 0x1632340c209002a 0x1a54410855b0b86) (w 0x190c1ad80270b1e 0x1a32350c5a90676 0x1aae01380e11316 0x9643558c7f0ebd)) (q (w 0x1ef432986810d42 0x120c0ac85a90cda 0x543d8833b06b6 0x262c3e0466d8f6e) (w 0x1a863db87ff0d03 0x18c43178cd50d01 0x23941d789f70c5a 0x19b42ca86a1049e))))) (q (q (q (q (w 0x1ec419d835b0906 0x10ba336c7b7002a 0x158433e865109be 0x1252328c4a30122) (w 0x1ef4340c4890986 0x2d0c37c46a18996 0x31fc3de864309fa 0x1aae00a87b10ade)) (q (w 0x18a420f87c314c9 0x119424a849b11a2 0x10bc355801309fe 0x7ac16346ab98fe) (w 0xd6c2338721004e 0x11943d98dad1136 0xcec226835d16ca 0xe02163c0150f62))) (q (q (w 0x120c6ad802712b2 0x17ac214898d10ca 0x1aac3bd82c70f8a 0x1ef408f86a10c86) (w 0x543d88c7f085e 0x4c6608794858f 0xccc31b89ff1712 0x226c24a88ff11a2)) (q (w 0x543d8844d08ca 0x190c4da89348667 0x16a42b780150f62 0x140c34443818852) (w 0x107c5328b130907 0x126c468847f0c52 0xe0423284a3092a 0x1ebc19987c50bd6)))) (q (q (q (w 0x10bc3de86a1058e 0xe1404d42c798fe 0x17c40d98b57173a 0x18a45c4879519be) (w 0x293424a88ff0c6e 0x543d884650946 0x1eca199cc7f0f7a 0x543d8868502ba)) (q (w 0x17c61b487ae8703 0x1aae224848b1989 0x6cc24c81f91245 0x1aac56e862d0c5e) (w 0x6ca355c59510d6 0x18d4318834f0bbe 0x542ce86ab0be2 0x2df20d9c5950f5e))) (q (q (w 0x18d456e849918a6 0x6cc076862d0c66 0x3b63d7842f0702 0x247c2e180230a09) (w 0x126420b85770872 0x96c2c587951206 0x36842148cdf04ba 0x190c19980ed0aaa)) (q (w 0x1ef435080150f62 0xb1c3e085af18fe 0x2042a140ed8f5e 0x1840fc846f03be) (w 0xbc1048923087a 0x226c4d383690082 0x2e2424d84170c52 0x337c23284950c6e))))))))) (q (q (q (q (q (q (q (q (w 0x125431b8b890f2a 0x3b43e2844d08ca 0x1a8400a87b10f5e 0x1f042d78c7f0f7a) (w 0x15c44a04081858e 0xd6c10985af0bae 0xb1c3e080810676 0x1ec43218c7f0f7a)) (q (w 0x8043ff4081802a 0xec18980d90e42 0x149432984f7091e 0x108c00a808109c2) (w 0x19ea06cc65f0916 0x382c1d787b30866 0xd0c00a87b1130a 0x13643de865f0a2e))) (q (q (w 0x1ec4040875f11a2 0x1b8c3d940ed802a 0x2ec43ca86710866 0x13643de80ed0b2a) (w 0x2043af88d101b2 0x1ec206cc0150f62 0x25a076c015130a 0x130401d803f0026)) (q (w 0x3b407885030f7a 0xd0c1e389190b26 0x543d880810ebe 0x3b624580d90f8a) (w 0x93c3ca8bd10f65 0x2944660815d0f5e 0x543d883c7040a 0xf1c3dc41b38f8a)))) (q (q (q (w 0x15b400987bd085e 0x3643e280ed0366 0x1ec4040875f199e 0x8642c140d9802a) (w 0x36424c8633091a 0x3b424287ae81db 0x377c0bf40d981b2 0x175c5a8835b0ae2)) (q (w 0x1d7c32180d90f82 0x1ec43d7833b0102 0x20cc20540ed802a 0x36d20d9c0150f62) (w 0x154430987c50bc2 0x296429e853f05b6 0x119c48184950366 0x1ec432187b3118e))) (q (q (w 0x1b8c3e241b3802a 0x12c3ca81b31382 0x2043af86a1009e 0x175c07680150f62) (w 0x6d43de80d90f82 0x540ae87b083bf 0x1fb4072825083f3 0xd0c569894f06fa)) (q (w 0x1e54100c12f025a 0x190c0ef81f90366 0x543d887bd01f6 0x3b42eb81b50d42) (w 0x3643e080810ebe 0x1dec59380308367 0x1ecc0d9809d0356 0x3ec0ef812f03f2))))) (q (q (q (q (w 0x3b41ab81b50f7a 0x1ec4040875f0d42 0x93c44840ed802a 0x1a1436788ff02ca) (w 0x3ec21784e10f8a 0x1d7c321849d089a 0x59600a87b10102 0x24643e286850acd)) (q (w 0x248a0d9c0150f62 0x77e46a836d1166 0x17643568a6d1bc1 0x13c21c8c330d62) (w 0x6cc07981df0f2a 0x71c46e885705b6 0x126420b8b5902de 0x2b4c27f877b164e))) (q (q (w 0x190c3e085af0d42 0x543d880810ebe 0x5943de848906ae 0x1f7a06cc0ed01b2) (w 0x4e609c80ed81e2 0x4c20abc00b02ad 0x9620d8029004a 0x3dc337850d030d)) (q (w 0x6ce1f38468830f 0x27da0efc4a30ee1 0x377c3ea42518cfe 0x175c1ad8a1d0ae2) (w 0xd5c313886484b7 0x1d7a163c0150f62 0x1a14040866d1986 0xb1c3e281f90f66)))) (q (q (q (w 0x1ec43db86a110ca 0x3ec63542c7802a 0x1234244811c8627 0xe0604087b68667) (w 0x1ecc42b85ef0c25 0x73c52c80d903f2 0x1edc0fc87b308ce 0x7e43d984670a86)) (q (w 0x1f1220dc2c70f5e 0x543d88743078e 0x10a41be824f01b2 0x190c42684ad06e2) (w 0x7e43d980150f62 0x3ec3de85030d42 0x106c26c84af0f7a 0x1ebc1c0875f0f6e))) (q (q (w 0xdc600a87b1058e 0x1ec429489190f89 0xdc40fc87b3002a 0x1ef400a87b101f6) (w 0x15141c0875f09b2 0x7e43d9846706e2 0x197443d825086e3 0x1edc00a87b103be)) (q (w 0x77e0fc87b308ce 0x543d8880b0f89 0x540da87bc802b 0x77c3db80810ebe) (w 0x11ec3db80810ebe 0x7e43d980d906e2 0x563db82c70f5e 0x5b40b7800b074d)))))) (q (q (q (q (q (w 0x122424c8b59084a 0x1be42b781650f7a 0x36422584550b82 0x13e427f877b15de) (w 0xb1c3d781f90f66 0x246200ac0150f6e 0xf3c0c340819026 0x122427040d9834e)) (q (w 0x61e02583cc82cb 0x126a0efc65b0a9d 0x1a4a0b2c49902ca 0xac4585839502fa) (w 0x1a4a0bec33d0886 0xd6c06684eb0442 0xe5c157866b1532 0x7e619d82bb1232))) (q (q (w 0x277a128c5030a95 0x116c44a42b1867a 0x114a163c56904e6 0x2fec667834f06a2) (w 0x12643298c7f091e 0x4f4627813e86e3 0xe060e48afe827f 0x97a1cac4d91249)) (q (w 0xbb46b5439785d2 0x33e06784aa874f 0xf3e0d481bd0d59 0x1c2a20dc4e50a71) (w 0x2fa43d24453963e 0x13643b744558072 0x1e945f4875c891f 0x13ae26c889c8983)))) (q (q (q (w 0x12b424080f90fc5 0x1a6a240c42908d6 0x4ba07fc69501fe 0x1416025843b014e) (w 0xe522a2c9c90839 0xf6446b43958912 0xdb22a7c407081a 0x9f446a88ad1afa)) (q (w 0xf5c18e84048acf 0x1a6a18ec54f11fa 0xcac00a454f8f46 0x16762ad899c8657) (w 0x1a5a2ecc5d70fc5 0x19aa277c4ef04de 0x1f322efc63d0a22 0x28b442e45ef89ae))) (q (q (w 0x1f32313c4f90be3 0x1f22336c7d70b5e 0xec547466f82ba 0x19fe0538b2e8ce3) (w 0x212434f84fd1239 0x359a349c3e9061e 0x10cc20546978a16 0x21d40da46a183c2)) (q (w 0x32043cc46ab876e 0x1b8e21487f88d63 0x2e413dc8fb04f5 0x1c7623e8815011a) (w 0x18a11dc23b0029 0xd8200fc2cd003e 0x1a6c65780638042 0xfc40d48b9b042a))))) (q (q (q (q (w 0x16d400f42cd8616 0xba41728215050e 0x2b245cd83e912ea 0x104200fc2cd0616) (w 0xb3600c800f002e 0x92a119c2330029 0x17ec2cb856d085e 0x152c28d885685cb)) (q (w 0x17ee23386150c2e 0x185621d8bc70869 0xf1c1a184f90101 0x1c8626e89088103) (w 0x1f1a393c5bd1a8d 0x18fc4bf4737801a 0x1f9c4f287a48e7f 0x162a3a1c8370fa6))) (q (q (w 0x19a22cec5910b3a 0x1bfa3a3c63d076e 0x5743b1475189ca 0x1dc618789288ebf) (w 0x6c43f185c30e8d 0x1d1e3dd84fd0346 0xefe60883bf18c1 0xedc31e888d0cd5)) (q (w 0xfc23a3c3bf0e8e 0xefc03f8989107a 0x23142e1866680ff 0xfa41f881bd0a6a) (w 0xf9c68741bd8c7a 0x13e40de87bb0c7a 0x91400a41bd8e8e 0x1dbc27f84de848b)))) (q (q (q (w 0x1d1e31e87770c82 0x13fc251848f0fd1 0x20745728c3d0e8e 0x122431d834d0c7e) (w 0x1b43ad86410ede 0x18f43bb82bb0ec2 0x1b427f875a8c77 0xaec3b0863d0eee)) (q (w 0x128c26f89c48e8f 0x18fc31d862d0e8e 0x19043b7863d0eee 0x11e623c80148c77) (w 0x28da3a3c01315e5 0x10123bdc3430762 0x6f43b247959132 0x1ddc4528b768f47))) (q (q (w 0x190c44186710f4f 0x1d9a3d7c80f0986 0x40c21180c311a6 0x1c2c1d086bf0932) (w 0x122427c84ff0eb6 0x156c5178773093a 0x190c1c4861f04b2 0x1dbc4ac87688207)) (q (w 0x2d6a081c7af0206 0x2a3c3d347af8b1e 0x1da4214876f091e 0x190c2c884270206) (w 0x1d92081c2590b56 0x24f2081c10302ba 0x1ec62d287a78b1e 0xe242d2855d1279))))))) (q (q (q (q (q (q (w 0x16ac635835d018a 0x1d843d9c33b04b2 0x156c37c47b58206 0xcec1c4888709fa) (w 0x1ed4081856f0ec2 0x40c51787728207 0xdd4170876a8207 0x48e09181210b4a)) (q (w 0x1ed66a08abd16a9 0x139454786671089 0x1ede2ad86f909f2 0x1edc343830d0a9d) (w 0x109c41b87b505c2 0x16442ae80fb01ee 0xe2451788511126 0x9642d586431946))) (q (q (w 0x21c57e454f8206 0x10f42d2832c8f6f 0x13c05280a912ba 0x1edc1f3895c865b) (w 0x16ac343832d0246 0x48e17080f704b2 0x1a7c02185a515f5 0x10ac37986f70d22)) (q (w 0x1ed417080f70246 0x244a091c5ab04b2 0x203412685030cce 0x48c26188830912) (w 0x2144078855d084e 0x328c44983890b22 0x15bc12c85ab0c86 0x48a126c1030a9e)))) (q (q (q (w 0x1574428854f0ade 0x13542c88ca30712 0x40c3218a7b049a 0x40e12c85ab1126) (w 0x136c329803b115d 0x50627c81408247 0x96444981810772 0x21440c0c3890ab6)) (q (w 0x824556424d8b56 0xcb61d08993089e 0x13fc3d9878f0fae 0x40c08f824d0ffa) (w 0x21441d78259145e 0x31bc3e5424d8b56 0x1f32227c8ad11a6 0x113c63f87d312b2))) (q (q (w 0x1f4a126c24d0206 0x113e3e6812312b2 0x48c2a7cca90f15 0x1bdc1d0844e8def) (w 0xe8466087da889f 0x1bdc66087928def 0x93427f80b5089e 0x3c432185910206)) (q (w 0x93612c85ab1126 0xd6c2c786cd1041 0x964321824d10ca 0x9361c4855b0c3e) (w 0x932227ca350a71 0x6062d588510302 0x9364cb8219092d 0x10ac37a855b1041))))) (q (q (q (q (w 0x16441c484d1098e 0x60432185ab04b2 0x8742d286b28303 0x1ace21485908b4b) (w 0x1eba37bcb9d09e5 0xcec1ad88650436 0x20ec44b82288f5f 0x78420582891982)) (q (w 0x21441d783890aa6 0x16ac12c81030302 0x8a40ae87f88453 0x1fe41de883a8453) (w 0x214411484670946 0x52114c1810b56 0x1ed60f087b39662 0x8a61148a2f106d))) (q (q (w 0x187c1be80f10279 0x78412c86430712 0x40c23281030302 0x5743f941038302) (w 0x190c2d582590d66 0xd6a081c1030452 0x8a619d87af041a 0x40a1c4c3b11215)) (q (w 0x1e2a0c0c181036a 0x292a359c75b01f6 0x147418c86b30746 0x1ebe219867d09be) (w 0x136432984df0975 0x1f063fc87bd8912 0x1f1627e85c31689 0x252420483a10ec1)))) (q (q (q (w 0x1ebc3ad801503b6 0x10cc33e851d10ae 0xc3464147d18eca 0x1ebc00a85db096a) (w 0x1f4465180fb0f82 0x253c58185e10f8a 0x21fc1e283af14a2 0x9641a1837d01e2)) (q (w 0x2cd43438014896b 0x16ac0ed8467103e 0x1a1c3e287928d0f 0x16ac25a87770712) (w 0xdf4528894f0302 0xd0c43f83af04b2 0x8343d344b58c86 0x1a1e43b88670436))) (q (q (w 0x1e9e3c9832d0fb6 0x29444a783890f8a 0x1823e0c11f075e 0x126c09d80b9005e) (w 0x7843e8c4650a86 0x128c3e847ed8866 0x9f43f6878103aa 0x1f461a1837d01e2)) (q (w 0x16ac25a87c10f8a 0x29444a78b030302 0xd0c321825910fe 0x1f2a3e0c4ff096b) (w 0x1c263848c9718b2 0xdd6024886f06e9 0x1f0458186850169 0x172c50947ed896a)))))) (q (q (q (q (q (w 0x1ab464186c70886 0xdd61e2834306ea 0xa3414586e9042d 0x6e409380870d5a) (w 0x19f42818375010f 0x178465184d50fda 0x29444a78b030302 0x21fc1e283af06fa)) (q (w 0x16ac12c84b50686 0x19e210bc7c10c86 0xdac31586310d0a 0x110e34387610742) (w 0x2c0c3b2875b0412 0x190c0c085e1075e 0x964145834310fe 0x1b1e3e082170b56))) (q (q (w 0x28434f89890f6d 0xd0c43f83c5096a 0x1b1c5818643129e 0x1784221875a8d8f) (w 0x1b1c14382090c86 0x2c0c0c082170eca 0x9641a1887f075e 0x21a10bc7c10b56)) (q (w 0x114a043c2590b56 0x106c38c871701a2 0xdd429980fb089e 0x1ddc65184d5010e) (w 0x2c0c0c087c1042e 0xf141be8a51129e 0x96425a834310fe 0x1e9a043c6430b56)))) (q (q (q (w 0x12d41d78a5109fe 0x47c32185ab04b2 0xd0c43f8389010e 0x12d458180b4842f) (w 0x1a1c3e943758f82 0xdf407881228713 0xcb41c482590686 0x9641a1887f075e)) (q (w 0x131c3c28389823e 0xf1632185ab09a2 0x48c3c589590f09 0x9641a1837d01e2) (w 0x1f3220dc3c50c86 0x25641c444438d0e 0xebc20d832d0886 0x16ac12c834310fe))) (q (q (w 0xdd41e2811f0c86 0x12d404382170f82 0x934211840e810f 0x1d8210bc8ad11a6) (w 0x8d4491424d8bde 0xdd612f8590865b 0xe263ee80390f35 0xd7a1e2c4d10fc1)) (q (w 0x23921afc2590b4a 0x43220dc2eb05da 0x7e20e5c0950396 0x8843fb41f9878e) (w 0xd6c43b88590422 0x844236891c8887 0xcec1ad84f906ba 0x110e19e844288a7))))) (q (q (q (q (w 0x176c64984e90dfd 0x12d619f8ba088db 0x13c17782cb0519 0x1260248acc8597) (w 0x521cfc39f0029 0xe8c00a43a5874a 0x8de11b80148747 0x52193c3270029)) (q (w 0x8c400a42438486 0xeb616183ac8463 0x521d5c2c30755 0xb4c00a42d985b2) (w 0x1d603a801485a7 0x5216bc2d70029 0x7ec00a42d585aa 0xaf616182bc83f7))) (q (q (w 0x5203cc2c300f1 0x1c400a43238646 0xae615c801480e3 0x5218dc31b0029) (w 0xadc00a42b5856a 0x1ae0358014856f 0x522d2c8ef0029 0x21a400a468791ee)) (q (w 0xc6618c80148d8f 0x52194c3290029 0x2cd400a46e99302 0x1f0659080148f4f) (w 0x523f6c9510029 0x325c00a47f79442 0x203e4b88014900f 0x5240ac9990029)))) (q (q (q (w 0x1d2c00a408f811e 0x206668c80148e97 0x52059c0b30029 0x23cc00a454d8a9a) (w 0xb0e161886a903b 0x523a6c74d0029 0x1c4400a46578cae 0x118623080148e23)) (q (w 0x52413c9570029 0x91c00a48339536 0x20d653f8014848f 0x52424cb4b0029) (w 0x296c00a484d952a 0xa5e14b801490a3 0x5214ec29d0029 0x1ebc00a47278e4e))) (q (q (w 0x5638480148f5f 0x248a161c2c31841 0x90c20947098462 0x2176209849490ab) (w 0x1ac4434ce0b102d 0x21a43f0486b809e 0xd4412187ca90d3 0x5c00787ca910b)) (q (w 0x207442a836a9123 0x104a449c3a510ab 0xb5244ac2430462 0x215424c489780ee) (w 0x16f453c489d9006 0x15ac15c85d49143 0x6600c88908573 0xe5e50383970b19)))))))) (q (q (q (q (q (q (q (w 0xfac5ee80a517a5 0x1b5c1cb80a587d2 0x202434886e70e56 0x15542d182bb0682) (w 0x15ae10e8213044a 0xaec2d185550149 0x1abe06586ae814b 0xa9a404c5c71615)) (q (w 0x16b45b6427b84f6 0x7e00f828e854f 0x2daa2d6c0390fcd 0x7844f888570722) (w 0x20f641e89889123 0x2e62457c15102cd 0x292430b48b3842a 0x237e34f891c91bb))) (q (q (w 0xcd40eb89f50811 0x2d445e2882e91c3 0x219c430887691d3 0x13e4476c33d11d7) (w 0x23ce073886c91df 0x4c4560804b10b5 0x23cc47bc2e112ba 0x227c1f883eb0bba)) (q (w 0xebc50f48f9903e 0x1e4c0ed83a30f4e 0x200423385dd18b6 0xe8c20647a791f2) (w 0x23e60ed832b08ce 0x23e447dcc5b0f25 0xc44192829a9213 0x2aac104897b0bee)))) (q (q (q (w 0xb845a888671c16 0x2fdc0da883b07d6 0x227c484880107e2 0x24263d38845103e) (w 0x236414f490b90a6 0x22f2492c3310b7a 0x333c2a5847b1356 0x249e2de84670a5e)) (q (w 0x8bc04d805f04c9 0x544522872d08f6 0x385424c892709e2 0x305c0ed833108ce) (w 0x27fa132c1b50b7a 0x5343968565045e 0x16f460b8265029e 0x99623b8616829f))) (q (q (w 0x53c0b3822b00f1 0x39c3c981db182e 0xcc42de8265023e 0xd7423389490f5a) (w 0x24244858801067a 0x219a0a7c7a7108a 0x20823d3c33d10c2 0x23b2430c5db177e)) (q (w 0x53c476c4f909fe 0x176c5df81f09213 0x26dc447847c83e3 0x153411d89e9083e) (w 0x211407485bd03e2 0x23a44b485310606 0x24243d683e507e2 0x7c644f814f16a2))))) (q (q (q (q (w 0xb4c23e85870c21 0x1d2c20f88a10652 0xcc42a6823b0746 0x211443083298b7a) (w 0x2184433817f0bae 0x7c44008cb909f2 0x1eb427f879316a2 0x53e44f814f1212)) (q (w 0x7c6097804f103d 0x6d441d84cf01f6 0x53c3ed88e30f5a 0x7fc41a82c48b0f) (w 0x23c217845b0aa6 0x230c2bb844b00ea 0x16c420b89d90d8e 0x227410487091c36))) (q (q (w 0x201c4498819108a 0x25f405983a50f82 0x1fbc604834d1002 0x238c3d681b50b0e) (w 0x207a047c14f0fb6 0x171442286571612 0x1a7c3e287030bae 0x2be427e86411556)) (q (w 0x2ce47187ad0612 0x207c01d804f1479 0x1f6c47187ad0cae 0x31720ffc4d9029e) (w 0x7fc42285d71556 0x13f4059883b0cb6 0x1e4c1f8830915f2 0x1f6c47187ad011e)))) (q (q (q (w 0x47c48987ef029e 0x1fba047c80102ba 0x23c1cf8587156a 0x2372047c14f0fb6) (w 0x35cc24c83030af6 0x82411a8413092a 0x3ec3f7833718de 0x238c3d681b51076)) (q (w 0x13c097881f08ce 0x200408f881f1226 0x238c3d6808f12fa 0x23c59d814f0fb6) (w 0x3d406f812a811f 0x8246b9881e8167 0x13fc04741ff8bee 0x161e1d087d88aef))) (q (q (w 0x238c3d6897d1002 0x177442285770f26 0x23a2bbc14f0fb6 0x60c29c470389f2) (w 0x2fbc0958473089e 0x60e34c871b14de 0x9c20c88c319fd 0x4bc06284ff01de)) (q (w 0x1bd40c1881f009e 0x135438187d50d76 0x238c3d685b1011e 0x23320c1c14f0fb6) (w 0x200410482e315b2 0x1fbc1a6882706d6 0x1eb407d80f501f2 0x13c23940f991c6)))))) (q (q (q (q (q (w 0x105c07c8c87025e 0x13fc3c983a5113a 0x3e647187ad0a72 0x1f6c47181f10f59) (w 0x1eb41718ac883e3 0x209c40042e391c6 0x142c07d87ef05c6 0x7c42d8818301f2)) (q (w 0x23c26a85770e06 0x53c3ed88e30f5a 0x60e1a8880e81f3 0x7c61238635101d) (w 0x60c0f8881d0e59 0x7c62bb814f0fb6 0x15dc38180f90df1 0x7c41d28d1a81f3))) (q (q (w 0x15dc047814f0fb6 0x23c2eb8844811f 0x165c6c8408f81f2 0x11d207cc01303fe) (w 0x2a0c3f7414f814e 0x238c3d6828d04aa 0x238c6fb87da83e3 0x8bc13482a283ff)) (q (w 0x59c0a6892684ab 0x125445784d90932 0x1e412a872d0826 0x119c198826500be) (w 0x196203cc5bd182e 0x956460862b12f2 0x9a450d862b0cb1 0xaf412a872d045e)))) (q (q (q (w 0x20ec08d84f101f6 0x27b426c84af0a5e 0x22c23d85430a96 0x67c08f8079011a) (w 0x305c233836f011e 0x7fc3c988f90b7a 0x12b203cc8e30fb6 0x20ec43e84290a2a)) (q (w 0x1c640da87df09c6 0x2efc0948121188e 0x8844328b511142 0x23e403c898d0412) (w 0x1f6c13281ff0f26 0x23c47183310b7a 0x190c08f8913103e 0x105c677407988ce))) (q (q (w 0x7fe26c83f90a86 0x105c21e80a70401 0x1a0c623848b0932 0x2ec4009803f01f2) (w 0x16d40ff883b01f6 0x119c03c87ad009e 0x207c047819f07ca 0x1e6321811f1226)) (q (w 0x1e4053c15d1001 0x10e4093890e80f3 0x1d642d484291686 0x6dc40f883b085e) (w 0x238c3ed82bb034a 0x6d407cc11f1226 0x30542c04255882e 0x1fbc2de808f04aa))))) (q (q (q (q (w 0x105c07c425580f2 0x104c24a84d90932 0x16f460b8255045e 0x3e604780790fde) (w 0x22bc146830b00d5 0x386c667824f0136 0x4942cd872d0826 0x116c049873b0f86)) (q (w 0x20ec2148013007e 0x108c40f85b5036a 0x16d420b8439084e 0x8cc56d4255903e) (w 0x320c3fa82d085c7 0xa3438982e904c6 0xb8c1858a630bb6 0x98e2da804f03d6))) (q (q (w 0x160c12382091575 0x18cc24682630e5a 0x9541fc883b0932 0x1e4c07c87ad009e) (w 0x67c0db81a5035a 0x47c489881f011e 0x12a207cc0790fde 0x4843108b9302f2)) (q (w 0x23e443b8887042a 0x1fbc0ac8c090fb6 0x7fc41d864100f2 0x2004233804f0b6a) (w 0x207c08f891301f2 0x247212ac08f033e 0x11ec2a5852f09c6 0x1a7c20583d31132)))) (q (q (q (w 0x1fbc0cf8303060a 0x24ba131c80108ce 0x1c4c0f842d181be 0x68403c87b304c6) (w 0x9543c982d10356 0x119c2da81ff1076 0x23c0cf80f91002 0x47c489881f009e)) (q (w 0x7c462d87da83e3 0x22620f8c2550f26 0x1eb419889250472 0x1fbc07c880103e2) (w 0x23ea03cc11f00f2 0x2a7407cc5dd0746 0x238c3ed8079108a 0xdec090887683e3))) (q (q (w 0xcec15d808f075e 0x238c3ed81f10fde 0x48407c82f08243 0x1e4422808f033e) (w 0x21b207cc8e30fb6 0x1f6c07c8801035a 0x1e4422808f11c6 0x1d44ec870881f3)) (q (w 0x540b7889d112a 0x21b43ed85dd074a 0x21140cf81ad0f26 0x282c4708030802b) (w 0x5440083a108ce 0x16ca018c08f00f2 0x20040cf87b304c6 0x3ec0b0812c8243))))))) (q (q (w 0x13c0ff883b0242 0x6840d5881f1226 0x67c08f80310f26 0x200423388450b62) (w 0x1e407c87ad002a 0x34ec3ed4015811e 0x211407c87ad002a 0x253c3f7401580f2)) (w 0x175c62e8c0912d6 0x1e4c47687db09f2 0x6e40dd8801035e 0xc600a808f034e)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,4686004453566673469484),(4,106115154387097),(6,6752319071829623316532),(7,128657491853445),(8,1153047412648452265),(9,15638241382),(10,139646433230873),(11,128657491853459),(12,15705260236),(13,9445732883617782431840),(15,257520847020800198690296111140),(18,11953886516118047424537),(21,4630945797),(24,1143983581362987033),(26,887305894957990021),(27,972870438513418336),(28,100616656592982),(29,1630311),(30,1144045712696524903),(31,15369789542),(35,32039854962506255917269001),(36,3837125451857222901777),(40,5354813653491273922465216791248900),(42,21762362033678585266511876),(43,972865490711093381),(44,7711626289117695385670),(47,83572548509828),(48,92368641532036),(49,29139474128901),(51,4649056940918242492446),(52,57430728741762265953640598),(53,86321394720812),(54,140200014946461),(55,855784545856987222),(56,86321126219820),(57,869294787264938012),(58,112710479093804),(63,69825498456109),(64,69825498374172),(65,125906229469331),(66,8449478081104519176294),(67,6912663593),(68,15772442726),(71,139646432706585),(72,17114718310),(73,9076870068534930620518),(75,9076843043631986950199),(76,4362526768),(77,11678236816),(81,3579091737044815364113),(82,91882162774890302098808869),(83,139650862661687),(86,1044961019913642147),(87,824258248886706329),(88,9445881489759289974937),(89,3247018787734594723859),(90,864744459064385564),(93,9445602264933595406487),(94,824251650809790550),(95,140753462165649),(96,9076770962402073321622),(100,824251650809847880),(103,35666558697446785790926867),(104,14647120164125271072791),(108,572010482681241625),(109,6644285466),(118,83017289097269),(127,215418191262929458797800980484),(129,963830800309477417),(134,7969961809431265280153),(139,633883637721706630220229042322),(140,963857191877664914),(141,963870386419859607),(142,963870386419851410),(145,1148536112748347495),(146,9076843043636752203878),(155,453137137139693683672202354741),(156,5903647229100996091957),(159,972869888757645444),(160,3911146628527495127070),(163,84022336846700621825507351),(164,8523358261),(167,184724396580897),(169,824251650809864295),(171,119857371897989),(173,628931574336877928096916750433),(174,532535),(178,13154582625),(185,4362485791),(189,16321753065004891730231300),(190,32340721232243820444401668),(191,3911115096732899516434),(192,60480052191273),(193,1031427680908763180),(195,118479416124025792452829193),(196,238715521544110084),(197,468429891416006692),(198,968374537346556000),(199,76773541869103832089215041),(200,9224371956382669463703),(217,292764215906017313),(218,1761376),(222,8523358232),(223,2693463348083981262873),(224,35738288906269),(225,311992930234601781033416589337),(228,88521357631584),(229,7969961819876625735833),(230,88521357598816),(231,106113677910112),(234,88521223381088),(236,88521223315552),(237,106113677893728),(239,9224403479381037998243),(240,106113677860960),(241,106113677795424),(243,9076870068534930358374),(244,55529699614749),(251,56627869065251),(252,4685909874126207950876),(253,8633922999994717143084),(254,1107989974220054691),(255,633890285780345517797259419656),(256,19608060267046251442359124962444443656),(257,1126035160867070115),(258,69823149547564),(261,3911115092334651678738),(267,125908578435253),(268,1031440325292630162),(276,35666484766339358011998232),(277,1153049059768016992),(280,99516876611628),(281,125905155678252),(283,99517145063468),(285,125905424130092),(289,99516876365868),(290,125906229436460),(291,125909249073196),(293,1071984267951915110),(294,98966247776308),(296,1153035864554340447),(301,64877964468274),(306,1153049061714428000),(307,9076766467048917327968),(308,92919941062758),(310,96218610196582),(311,100616656707686),(313,100616522457190),(314,100617059360870),(315,819750800968704162),(316,783718705347706983),(317,70124412945220525681082471),(319,4353895523839958990921),(320,3800484182882397790244),(321,360328107062009881),(324,106115624304736),(328,3246757575107446743048),(331,6752296553832225243180),(332,9408708776785371054176),(333,2089303612807477411444746507927556),(334,8560081976654650449964),(335,869299193499730016),(338,1153043561136201824),(339,35667370426252420283179049),(342,15369396357),(343,4161118243),(344,69822679785498),(346,96218744381484),(347,129204361715756),(348,1126030764498247724),(349,974901),(350,128654538793005),(351,87971199107168),(352,31435871735624143372337174),(353,1026920232118280237),(354,9076870065234516426854),(355,1071974371340607590),(357,3837251554846148182041),(358,128657491853511),(359,106113140965472),(360,3247018786085058797576),(361,846773498378747948),(362,792727003912568876),(363,846773498378551340),(364,846773497975898156),(366,35738289086489),(370,129208186880102),(375,328785315336847385),(377,2555875795949716504622485639602201),(378,8560113507351143981158),(379,69218087569438072414289984),(384,118754168840228),(393,3800421122591875735577),(395,1148555356684468320),(396,106114751643692),(397,11879702572),(398,9445881489759759835289),(401,106114751733804),(402,16322454126856882780053508),(403,11879653420),(404,76775239023602358920421420),(405,12953460780),(406,1031432628711235730),(407,8560320680630114459781),(409,116010691838103),(411,12282405028),(431,257522661737780766182893494296),(434,8449428540408032542774),(440,5172633488169754866997999613419652),(441,35667149065308140458106903),(442,48851522441807133740763136925288955938),(443,34088551759894),(447,55529901039657),(448,95668317429856),(449,116010759135401),(450,1153040262601252960),(451,13154590816),(452,7084238822330750910504),(456,77379222318075853432684640),(458,968343746792652855),(459,4081436564332337578954449468059242113125384226),(460,1955517016794571382788),(462,69822679695386),(463,106115557138476),(465,106115556941868),(466,103915996815404),(467,4353900032388126728239),(468,5963320608758734235036160794886178),(469,105565801119789),(470,103915929698349),(479,8523358255),(482,100062068416566),(486,1765480877145907216),(487,1765464384605634593),(488,9408884418819636011111),(496,19608222563471558257211526388998356996),(502,255046176753560325601213349913),(503,7969957310228610564232),(519,108312768168068),(520,109412279795844),(521,14161297540),(522,124805442584708),(525,61026586763311),(528,14497194117),(530,125358017388676),(533,179226167279687),(534,179227241136199),(535,1753287),(536,100067035111527),(537,141304358510688),(539,98531291680770756681695240),(543,10134478903),(544,1108009767845380251),(545,3557138457),(546,27179958362),(547,218256615178269),(550,69825498636343),(551,866596112242148767599620784158),(552,120407396073604),(553,436879403981840409),(554,891813341801660456),(555,128657491951820),(557,16577388646),(558,160948225071494450633163087876),(559,1108009768114151602),(560,9445602263833748176940),(561,1153027620096893081),(562,14563876960),(563,17248559200),(564,35738289102901),(565,3800452665933491224649),(566,52780115271708),(570,184724396580880),(571,14027432032),(572,1153052360249057324),(573,14026940512),(574,114912656490593),(576,19608263128289557298964183238320529424),(577,1004359347591594057),(578,15369535541),(579,140203504705719),(583,977364688466264088),(584,1153052360450777246),(585,14362771575),(591,128108406833255),(593,17249067104),(595,869299743725199456),(600,77380661420849020255346832),(601,1126024166086426726),(602,3320652652088536498194),(604,999917878962077846),(606,9076770979995400216723),(607,1153061708111528038),(608,7305734904285539663896),(610,31133418946813199529615398),(612,128108473950310),(620,14564384864),(622,119311441272928),(623,140202699579488),(624,119311374155873),(629,1108007568553853024),(630,16040058935),(631,9076829509196423823462),(633,1153040265621274720),(637,9408970003707848040544),(642,31435318265738588806365201),(643,572022030372397118),(649,12913153249393756520478),(651,140202699612256),(652,122610245099616),(653,122610244640864),(654,140202699120736),(655,122609976205408),(656,141301808504928),(657,122609573568608),(659,9445732879218729402464),(660,1148539964730384480),(661,1004422578033639521),(662,1144036915529629793),(664,141304291393633),(669,122610110832736),(670,122610110439520),(671,119311038685280),(672,141301808111712),(673,1153040265822601312),(674,477436542123024388),(675,1153043564894355552),(676,999917878492004448),(677,1153043564357484640),(678,125907236102188),(679,963856089077047324),(680,140202632290479),(683,454917994229940228),(684,6715371477258046119973),(687,8560320675133026279587),(688,15637749862),(691,846776247090642972),(692,15235047526),(693,2555846084482005364178889004703781),(694,16577650790),(707,9371977419874140135550),(711,531454995149791251),(713,8523595831),(714,17114783846),(715,16040943718),(716,140203773485158),(717,16040452198),(718,19608344260406572399388202314750042128),(719,8523726903),(722,1044934630694780972),(723,436889297707253777),(726,963863239258193974),(731,11275149415),(732,1071984266945257574),(733,1148545461281751142),(735,7121267469050499432550),(744,15301681255),(745,28715309003609168383533079),(748,454913043474923536),(751,69824827342879),(755,4989925902353725561850333835370532),(756,1648386740300103726),(757,140203102093414),(759,98962019614745),(760,436898646240714797),(761,8560113501852780265574),(763,15369273446),(764,77075773324007489383063655),(765,8560275652881788223584),(768,4685720721842145427477),(771,15368765493),(778,97926828761960641355915334),(780,35737819258921),(787,53330676473901),(797,100615515463704),(803,4685936913316762279977),(806,43827361269562908573114372),(807,3247018808627530489881),(808,1148522369926348896),(811,125906228920364),(822,125356406022196),(823,105565196312628),(824,140202161791072),(830,1153061708313116862),(831,3837319124235667644433),(832,1761369),(833,1053969871523299533),(835,125905423892524),(836,463922444504809545),(837,64683287197456102798360598),(838,30224768984008544149979140),(839,26106216538),(840,216056316706820),(841,29016618026729151119212568),(842,218255339962372),(843,35666890743346461774700575),(844,26911522906),(845,217706389553168),(846,224852409729028),(847,224853215133712),(848,9408708776785370882144),(850,3252489),(852,869295344537821337),(853,118206023344153),(854,215507366297616),(855,1801489334743490581),(856,819747494782246921),(857,7895909108656132816919),(858,19608344260406572436241149817239355408),(860,212942009174246711825828847620),(861,3252501),(864,3252503),(866,3350807),(867,11879563308),(868,8560320671284265689221),(869,3350811),(870,1787958191875989522),(871,77380660758732454326886425),(872,30225064149928122012286980),(873,3252517),(874,55313042184286451540877385),(876,3252519),(878,3350823),(879,3219755),(881,7896071211305891586112),(884,1031430429688086572),(885,140203102224486),(887,3252549),(890,3252551),(891,9445705855970422497376),(892,58280827895852),(893,499957839600238638),(894,7969961829219655204919),(895,58280559460380),(896,74357387307811907510091878),(900,887308643468460076),(901,26374651994),(902,3246811620502199779345),(903,453124441573647588874407895078),(904,869295345543512104),(905,3837138964855463813125),(910,574467352129582645901616013409),(911,968378385771675801),(912,14429659232),(913,756693807639068712),(914,1108003718585311379),(915,135805055344684),(918,1144003375592931454),(919,1026909785281298532),(921,125906363785349),(922,729668911339962396),(923,6641589058989466239028),(924,963859390498111574),(925,1044943977483362406),(926,810737003167514676),(927,60480052568134),(928,41543020062543868431182548376660664393),(929,8412679167999451922518),(930,127558718357606),(931,9445804948359854268518),(932,783718705347731559),(933,125905423613996),(934,1153052357832785964),(935,864780198695960640),(936,58280559501340),(937,125905424105618),(938,100616253915238),(939,609136625364764877852272533606),(940,1031433178601300070),(943,100065759207448),(947,729666712316706840),(949,16624427273292065200537604),(950,104465886920727),(952,2398355980250218078248),(954,855784546461098086),(957,4362526760),(961,1031423831544315944),(963,47152018080063421482762256),(964,1053962173263609884),(966,1153043564894232672),(968,9261337482330165682278),(970,9445602263833748308112),(974,9076870068531105128550),(976,463925193484681220),(977,105563317854232),(979,405353106273173525),(981,1031433178601111654),(983,42373970057032147295200804700556591127),(984,2393581841383311292993629422026773),(986,869294244153262124),(987,2361403943108284235792),(988,574464024742419781414476505113),(989,8523358240),(990,140202162176096),(991,1107986124788408467),(993,1108014716520284262),(994,69276682010653),(997,10872832132),(999,477431040806371332),(1000,5172393294250051026224996570939420),(1002,26575978586),(1009,477431041611776016),(1010,1783495275789672464),(1012,1153043564894724192),(1014,125907840032812),(1016,8412471988114417819676),(1018,26295833830209098598187012),(1019,8671001142324062609452),(1021,477429394827395076),(1023,140203101831270),(1025,1605811),(1026,64877964705827),(1028,7181082650),(1029,69824827285529),(1030,999917878962176150),(1031,1031427680909017132),(1032,10201342041),(1033,405358054679478295),(1034,106115020169260),(1038,103366241050668),(1040,26575978593),(1041,140199075274854),(1042,6778429469),(1043,106115154485292),(1044,32040260867454665727688722),(1045,3837386664484639416328),(1046,855784546326880358),(1047,26575937633),(1048,454916891765620752),(1049,824258248953348140),(1052,125905424121958),(1054,436884901070217249),(1055,571992890361061405),(1056,292759267566755869),(1057,1017922379719188582),(1059,846776789799190556),(1060,1144017671592853548),(1061,25993897577256564964868112),(1062,846776246217310236),(1063,125354526482456),(1064,1153052360450490412),(1065,35737685041177),(1066,950362887616348204),(1067,12953460894),(1068,27380850733),(1069,1807988108998335512592),(1070,14496841860),(1071,9076622340864248823952),(1072,436878303933120516),(1073,3911146642272665657389),(1074,3691421716),(1075,434212),(1076,963870380647784473),(1077,64684246720865965401382921),(1078,55531780087836),(1079,436900846807425041),(1080,53329871085593),(1081,1153047410836316305),(1082,53330676531225),(1083,434196),(1084,74355948493304303560368272),(1085,140200686117008),(1086,396351403905458184),(1087,463904850171019305),(1088,140200551833744),(1089,14362542169),(1090,815249949919035436),(1091,29140413947945),(1092,405359703879950366),(1093,106113140850784),(1094,29017724844893168734535704),(1096,9445705849373956710496),(1098,116010624786476),(1099,505132735037129857014237790252),(1100,106115691372688),(1101,1769619),(1102,107764757471276),(1104,129207985578148),(1105,9224371956382669725855),(1106,122604070289518),(1107,35737349365785),(1108,1153027620096893088),(1109,10402381874),(1110,12617949331),(1112,14497235013),(1113,238715522013962265),(1114,125908578377892),(1115,1783461189653897241),(1116,1765446791144415257),(1117,128099816112168),(1118,1071984267616395360),(1119,8412440461270913384512),(1120,97866870866067),(1121,56631627382820),(1122,4685950425765113225232),(1123,97318120980524),(1124,11879653534),(1125,108314177724548),(1127,15235481796),(1128,1794264),(1129,125906699329699),(1130,103366241099939),(1131,106114751733918),(1132,8560158545546373832856),(1133,869295345141883030),(1135,405349258250928144),(1137,139650124816510),(1138,34088551882790),(1139,7932969247040450404496),(1140,55531847196697),(1141,405353106877259804),(1142,6509994025),(1143,53329871052828),(1144,572022031244599351),(1145,454916342479527957),(1146,972883633726759057),(1147,217899512134945349225232408596),(1150,106114550341785),(1151,1859800),(1152,4685950412021083480093),(1153,14161453225),(1154,69825498636350),(1155,432390097535746064),(1158,9224480046622352777363),(1160,125906363785385),(1162,127558718234787),(1163,572022027553488918),(1164,8523276310),(1165,52782598299676),(1166,27381153837),(1167,3837319124235667931153),(1168,3578961114515022086169),(1169,108312969625746),(1170,69218124471934517995831392),(1172,292768063995314192),(1174,9371977417125360975998),(1176,609136623778254805072591372390),(1177,824254399589310608),(1178,35667149065324635481489452),(1180,1044961022799323269),(1181,1794117),(1182,1254504710997364850692),(1185,2109608302914316656910355944144920),(1186,87971199107081),(1188,3557138473),(1189,328785314464317460),(1190,564555667950086027902966046765),(1191,64874877411369),(1196,31133418919791601765507113),(1198,3246955742287815188500),(1199,4362330141),(1200,1107986125592977447),(1201,9408825884121054503059),(1202,99516138307731),(1203,35738288889881),(1204,3579064702804546494484),(1209,477434891177811984),(1210,53330676416541),(1211,118209782161511),(1213,16020075098002834229239824),(1214,35737148137504),(1218,391847256133091353),(1219,74356833937021490886369432),(1221,55531847360565),(1222,3691421732),(1223,55528894308381),(1224,1130507972357013670),(1226,14497120435),(1231,310777513762848792),(1232,16577659076),(1233,1783461189855322142),(1236,7969754636150751019153),(1239,3247018800378709966856),(1240,4353877509441516658758),(1241,213857293451268),(1242,4353868500592994476102),(1244,1153027620230996128),(1245,1153052360450777257),(1246,9076843043634604195911),(1247,1071965574308085862),(1249,30240126902313),(1251,9076667379610173989008),(1253,1026913077574344741),(1254,860244157367992361),(1255,118209782366361),(1256,477431043356925956),(1257,105009870544921),(1258,5571448186699267104850),(1259,106114751668377),(1260,125358420099219),(1261,824246703007883400),(1262,8560320698771720708229),(1264,8523276314),(1265,11073413173),(1266,55529028624425),(1267,9445602264933595226208),(1268,1153047412648313001),(1269,463904850171043881),(1275,1153061709118160998),(1276,9445777897618387419198),(1277,9224389965831564861542),(1278,125909316288644),(1279,1044961022799724708),(1280,4685950428515368550416),(1281,8043753281628209881224),(1282,38387748452091342000267285),(1283,1648386740300103743),(1287,972870438983245969),(1288,122604070289470),(1291,61029606965292),(1292,38387490427386481922007086),(1293,8449410519962276364451),(1294,218259836543013),(1298,9445881521097653338208),(1299,135805055565988),(1300,4353823444802960932889),(1302,35737819275309),(1304,1148524020133920928),(1305,100065759404086),(1308,127558718431396),(1309,69825834000439),(1312,257522661258232988006093234193),(1315,1153052358302900320),(1316,8006828286427220279392),(1318,2056408),(1319,117659959255191),(1320,8523276326),(1321,4685936917165052977193),(1322,76775608143153411220365409),(1323,127558718095462),(1324,106114550341728),(1326,14610226646838981910546),(1327,3911142141423495331870),(1328,8560050449808729768068),(1329,35738289020969),(1331,33549388792942766262992900),(1332,1053962173263904832),(1333,1053962173263806516),(1336,4685950429615417049104),(1337,8523595838),(1338,463926291654434857),(1340,129208187396260),(1342,1053962173263822902),(1344,12148162597),(1346,69825498636353),(1347,5192928266292581417799024277602345),(1348,29140078370836),(1349,69823350677529),(1350,69826907463703),(1352,1053962173263708200),(1353,69826907979841),(1356,69826908004383),(1358,869298094457823328),(1360,25993897523213369436422148),(1361,4686004467858848030740),(1362,314472437201334384956046753822),(1363,4362461225),(1364,6510092319),(1365,4362330137),(1367,3837233542096906035205),(1368,6752080344761731047497),(1369,9224480051020600803506),(1370,12617965749),(1372,69823350808617),(1374,468400752277372933),(1375,3246919713490326421521),(1376,396351403905458196),(1377,103366375415972),(1378,819750800968704165),(1380,53330676416537),(1381,3246811620502199762961),(1383,292758717542408217),(1384,1148524020133961894),(1385,64874877280281),(1386,727940178934492593807220350984),(1387,468400752277348360),(1388,3837377657284981891077),(1389,125907236061347),(1391,9445881521097921052768),(1392,3837170491702391414819),(1393,982955825293259964260374749202),(1396,99517815881782),(1397,1153043564156158048),(1398,77377156066531627114151965),(1400,31435318265738591692202009),(1402,1157550457016320096),(1403,3911115103331244294160),(1404,35736879570961),(1408,8523595841),(1410,5638727773255976118991888419274760),(1411,4362526773),(1412,4353927053985891147849),(1415,69823350825001),(1416,436884901003075609),(1418,292185285143085369019565654038),(1419,499957839600238641),(1420,499956736397221924),(1422,1787958192144424978),(1423,531485786106380338),(1425,869295345543512092),(1427,869298635421351964),(1428,70126146961678702662951015),(1430,14094114912),(1433,69826371133527),(1435,69825297129527),(1436,31435871632023757810442248),(1438,531460493849018406),(1439,14563876893),(1440,14094114845),(1441,531483586814730313),(1443,3246811622151735681029),(1446,1031442526261944453),(1447,1769651),(1448,3556974611),(1449,4685950429615417262151),(1452,15302434957),(1454,69825498456095),(1455,53330676473887),(1456,3911142141423495331863),(1457,1058473471150301353),(1458,69823350890549),(1459,4685909892270431543313),(1460,436884902143983641),(1461,869299193499557984),(1463,968374536071487634),(1464,38387232132428803246161937),(1465,33249297426088779860983830),(1466,292187098568775836954656432198),(1471,869299194304995488),(1473,7010586999660775391376),(1474,31435871735624144043712520),(1478,1720389),(1479,589329584846879257896546533478),(1480,69824827285532),(1482,77379812744499947851530336),(1484,29139474292761),(1485,53330676359185),(1486,95668317397088),(1487,8560081976655387877385),(1489,15369314437),(1494,1787947745710120981),(1496,3800421132487614603289),(1498,67401968339036117913903126),(1502,3837377660034230853640),(1503,1787958192144269316),(1509,9445602263833278390425),(1510,1787984580960362514),(1512,1031430429688012966),(1515,468429891147571236),(1516,3557007379),(1517,55531981414441),(1518,4353900032388126613551),(1524,118210789040281),(1526,8338788606713825362083),(1527,3578997135614587117588),(1533,75566940555442764048277682),(1534,1053962173935091798),(1536,7084364974254185283648),(1538,1148555360443310255),(1540,106115154485405),(1543,572022030774812719),(1544,69825901109295),(1547,127558718136453),(1550,1044931881915957381),(1552,12148048019),(1556,869294787264872476),(1561,31435650374687562141933576),(1565,999917328065290387),(1566,1053962173263577112),(1567,824257699868868660),(1569,135805257162916),(1570,2023640),(1571,1144042962843959422),(1572,3837377684774920298501),(1577,99517749076101),(1579,3557105699),(1581,3557007385),(1583,3837359656632313913361),(1587,127558718480580),(1589,463901001746030614),(1591,15369412741),(1596,688321261383786147337877004296),(1597,1351733),(1599,1761433),(1601,4649079464410648657936),(1604,69826907979823),(1605,30829600855720030204215300),(1606,3246919708542524096529),(1607,122608365330550),(1608,680091924392255496),(1609,3557138458),(1612,391847256133115929),(1614,128657491853384),(1617,531454995149824019),(1618,12818325552),(1619,463904850170945558),(1620,702618172557680668),(1625,118209782218905),(1626,999917878962077879),(1627,9224480048271284650147),(1630,571992890495311913),(1631,125908578615429),(1632,69825901027369),(1639,128658230165701),(1643,17114816741),(1644,4686004477759217975386),(1645,15301681193),(1647,3800484190580187258921),(1648,1053967671761666148),(1649,1254504712646833643524),(1661,1071984266475348105),(1664,7268485587786221010961),(1668,92370050875529),(1672,8523661377),(1675,7084364974253111541824),(1679,61029741183022),(1684,218256615219229),(1693,6778429481),(1696,3800358068347996520473),(1697,35667149065308140994945062),(1707,35667149065323534627414051),(1709,4353827965996116385811),(1721,328789163828871193),(1725,815242252061605928),(1729,534845412005996184633736527912),(1732,609130276917647760332266594374),(1734,128658230149331),(1739,35736879603729),(1740,968374536876777616),(1744,463926292795432998),(1746,9445602263833278357649),(1750,15369699461),(1753,531474789715075142),(1761,47832917008409),(1762,6973684503756694421532),(1764,9408807857626910466201),(1770,125355600224296),(1774,6107316266),(1775,64877763452978),(1778,1107989974220185766),(1781,218256615251993),(1787,30240126771225),(1791,846776246821290024),(1795,463924643527991334),(1798,1031423832282701960),(1809,100617462030469)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471332 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1eb447188e90fb5 0xca2018c0150062 0x200447187db0886 0x540d787930376) (w 0x1e60188845011e 0x1f6a07cc0870cad 0x1e43d688ed0b0e 0x20043c98031108a)) (q (w 0x23c00a81bb035e 0xc627c8a16802b 0x16ea03cc4ff0169 0x127c307408f8026) (w 0x4b643787b68243 0x1a320d3c895092d 0x381a0d5c1f30aae 0x1cac1148a070b92))) (q (q (w 0x1b340c0825913d6 0xc2441541af8c7e 0x8e634b86ac83e3 0x15b43c98b910f15) (w 0x11dc42842558b2a 0x19f432f87890a3a 0x128c04889f7097e 0x20cc3bd877e84c7)) (q (w 0x1e042b383ab04fa 0xd341d5836685c7 0x1e0453183b10efe 0x98a178c2e30ef2) (w 0x2a9c1d783b50282 0x1e1a182cd110f26 0x21421fccaa909f2 0x128c1ee888108f6)))) (q (q (q (w 0xfa418883f904c6 0x2443c785d7060a 0x5743bf8aa70cae 0x1de41788d110f26) (w 0x1dfa171c78105c6 0x2d943c9425584aa 0xedc16e42f19046 0x208c3c980390eb6)) (q (w 0xb8c3be82f10efe 0x143c48d42dd8f02 0xfe624e842e860b 0xbc43bf884305ba) (w 0x15a43c082e30efa 0x1e3c10485f685bb 0xb743bc8d3b10ce 0x24f216ec2e30efa))) (q (q (w 0xa3c01083410252 0x854544888712fa 0x9f42fb87f08043 0x4a610482e30efa) (w 0x1b645e682610b1d 0x95622d825484c3 0x9bc2b083270541 0xbc609487790412)) (q (w 0x84c1318261105d 0x1e4c3c783af0772 0xaec51d874b08d2 0x1e0443281290ef2) (w 0xbc43bf82e30efa 0x4a6171877d10ce 0x622109c8670ef9 0x132449c87350186))))) (q (q (q (q (w 0x1e3c01f82150ef2 0x84c10882210446 0xb8c3be812905ba 0x8662b80208253) (w 0xc1c4d18deb0d25 0x1e14265868a8313 0x5e43ad80bd12ee 0x1dfc0c481a502ea)) (q (w 0x1de409481b307ce 0x21620bcc7810616 0xed4183830f0d3e 0x6263c083eb07e2) (w 0x27fa0d9cdeb0d35 0x1cd42b2822f11a2 0x84e2de8dad1136 0x1d6c4a184650ef2))) (q (q (w 0x88e0c481790f02 0x88c6f583b3116d 0x1e040c4817907d2 0x6262d4878482f3) (w 0x4a20bcc12902f2 0x2c440e141898312 0xcf44b989288387 0x136c3c58ca9123e)) (q (w 0x1d6c0c487790426 0x1e14268807f0386 0x1e0409481790bb6 0x820bcc485082e) (w 0x6243c081790616 0x1e2c13f87848043 0x139427381b50c7e 0x1bfa0bcc1291236)))) (q (q (q (w 0x32a426581899b66 0x276c057815a8387 0x3bc560415b8bf2 0x1a544d9869b0d6e) (w 0x13540248b690e26 0x104061815b0eb6 0xa3c39a825704a6 0x82411a8249050e)) (q (w 0x843be81790c7e 0x1de418581290b56 0x1df448883370f02 0x176c641415b8042) (w 0xfa45af83bd0772 0x4a418581811736 0x56c3bf878102f2 0x8fc1d5836c82b7))) (q (q (w 0x843be815b0ef2 0x56e13e877a8043 0x5e63c089110efe 0x5e43be8b070f01) (w 0x381c4b1878a8427 0x9c3c9868d03da 0x30c43b88670292 0x108c2a98565082a)) (q (w 0x1e1401d857f199e 0x4a42de88a10a9a 0x8ec13e87810ade 0x1dfc0bc877d0042) (w 0x9643d841798426 0x2be43b5421390ca 0xee4106821b0f62 0x263412c846918d6)))))) (q (q (q (q (q (w 0x88e2d5863f10ca 0x1172091c10f0245 0x86c1068aa71556 0x132c255426190ce) (w 0x98e31f87851952 0x48c06280cb0f16 0x1e4c130875b127a 0x219c0a4820d0436)) (q (w 0x4a4111877f10ee 0x32e3c081790ef2 0x1de404383370efd 0x1df4122812902f2) (w 0x3232010c0210196 0x15d410e83ed116e 0x1b9c05287e5077e 0x175c2b58341179a))) (q (q (w 0x1e04432836106ba 0x32e09480210f1e 0x1d6c080826300dd 0x2941d783c10196) (w 0x1a442b586e70d7e 0xd043f88225179a 0x175c3bf8621067e 0x4a4432835d06c2)) (q (w 0x1be3c080210f1e 0x1a2424d84d90f15 0xd64461818b082e 0x18fc27284e70c46) (w 0x1e3c09485550b46 0x1bfa037c06f0042 0x1bc010878f0bae 0x28740c5406f8efa)))) (q (q (q (w 0x4a42d1898b014b 0x1bc010878f105e 0x8dc19b406f8efa 0xcdc0ae877e8197) (w 0x230a080c06f0f02 0x4041048895171a 0x1bc010878f0252 0x4066088a7080df)) (q (w 0x84091c5dd0f1d 0x123410c402180de 0xf42037c337092e 0x25643ad87790b7a) (w 0x1e4c34285eb0d9e 0xa9a094c0211722 0x13120bcc59d1362 0x17a433e82eb0a06))) (q (q (w 0x443bc81790bc2 0x32a430a846f08e2 0xf5434285eb0b52 0x1e142b780210f26) (w 0x33620bcc49d085e 0x1dfc0bc85090daa 0x111437787310252 0x1e142ed84f90faa)) (q (w 0x338a094c49d085e 0x21dc22182210422 0x32da0bcc8671926 0x15e419b4223869e) (w 0x108c39a8371121a 0x5e43be82230932 0x12c419a808f0076 0x8434286530912))))) (q (q (q (q (w 0x23e094878b19ae 0x5e64388c7f0eb5 0x88e48880810efd 0x14cc21685890ccd) (w 0x13c165843d0872 0x105c11187790b6a 0x1df463f875b0932 0x1e14047879302f2)) (q (w 0x1bd4094878b0912 0x23e27c85db0faa 0x23e04784d10f09 0x89c40486d31041) (w 0x4a60138005018e 0x163435785c30d31 0x1a3431181ed0536 0x13e401381290f42))) (q (q (w 0x16a443b8867067a 0x1df4593884c8253 0x1de43a5812902f3 0x1e14047856f0042) (w 0x2c8c07c877e8253 0x8409488ef0efa 0x335c4fd408f811e 0xfc3c5877f0912)) (q (w 0x1904321877d0f26 0x3e615d863d0c7e 0x3e404781b50dd5 0x7b631883668253) (w 0x7b4111c6070ef9 0xd44156873483db 0x2b0c3bf4225869e 0x1e2c24682191722)))) (q (q (q (w 0x88c11284b30c72 0x1e4c01f825503da 0x9d44e341ed8252 0x2fc48a89231bca) (w 0xebc2f0877f0e8a 0x164c23380130bee 0x246c2728a730cce 0x3e40478021073e)) (q (w 0x4a43c981ed04aa 0x2d0c0e141298446 0x23c3c281b50f16 0xcaa047c12901f2) (w 0x23c3c780f98bba 0x154414c41298042 0x70e094802107aa 0x8409483d50531))) (q (q (w 0x4a427d8c048253 0x145c3c484770caa 0x4a601084870386 0x2a1a091c08f0245) (w 0x4a43bf80210d0a 0x1f443d7837c8387 0xc5c08182590bc2 0xd0c09181c3144a)) (q (w 0x190c010868507ca 0x14a2081c1290efe 0x19743c4847709f6 0x3e401081030cbe) (w 0x3e6010808f0f1e 0x24439f86710a9d 0x23c3c7867d0bc2 0x1942081c0210d0a))))))) (q (q (q (q (q (q (w 0x1acc26784ad1952 0x40c28184df0f16 0x1dfc32186a10eb6 0x3e43bc83310252) (w 0x11944d441038042 0x48c3de86b28247 0x29641a1837b01e2 0x40c1d783d710f6)) (q (w 0x1dfc32180f90ef2 0x8207cc0210252 0x1e3c010c5dd02f2 0x28744174103811e) (w 0x23c3c7812390ce 0x96a07cc10301f2 0x84081c63d067a 0x23c3c780f90f26))) (q (q (w 0x3e600a87768043 0x238c0c7815d0fdd 0x21220bcc0f90253 0x76c01041c3873e) (w 0x17740e1880083b7 0xcca0bcc84502f2 0x24b20e1c0610116 0x20f20f6c179115a)) (q (w 0xdb2111c97d145a 0x2c440108245074a 0x5e4094877709fe 0x23a094c8e30f5a) (w 0x20040bc83a109fe 0x862047c1ed0252 0x17dc094c4951136 0x5e404381ed88ca)))) (q (q (q (w 0x89604788e30f5a 0x1bc19b81070659 0x8943f78465059e 0x1be07c808f02f2) (w 0x63c07c408f814e 0x1bc400808f0fde 0x257c34d406f91c6 0x1bc3ed8d971a52)) (q (w 0x1194448408f954e 0x23c40084ff08ce 0x23e3f780150eee 0x1704053c4290311) (w 0x10bc6c684cb0f56 0x6d424a889b1076 0x1bc3ed82bb08ca 0x1bc3ed88ef103e))) (q (q (w 0x16c44cf8bd682f3 0x5e4422818f843a 0x5e608f806f0fb6 0x89613882b51435) (w 0x3e404781790fdd 0x1fbc00480f8811f 0x24ca0bcc08f0f5a 0x2e740a1813d00ba)) (q (w 0x956412886c844f 0x1d4a131c06f0fb6 0x293424a81370e82 0x10bc265875908ca) (w 0x2f424e82bb103e 0x98c422806f0fb6 0x1eb43f780091002 0x20b205ec0f9011e))))) (q (q (q (q (w 0x262c40f4263875e 0x1bc3ed80bd04e3 0x2b460b872c817b 0x23c3d687ef0b7a) (w 0x2f44228759026e 0x1ddc01c849d085e 0x1fbc04787ad002a 0x1bc3ed81791002)) (q (w 0x23e27f8020802b 0xca451c8431112d 0x93c2c788610e96 0x1b2415482a100ba) (w 0xd74013836f0662 0xaec1ad82090b7a 0x1bc3ed80150676 0x295430740bd908a))) (q (q (w 0x1d2c1938a3913d2 0x14c42f888a10b7a 0xd6c10480bd1002 0x5419d884509f2) (w 0x5205ec06f0fb6 0x9c405e413782ba 0x4e205ec06f0fb6 0x3b409e413980ba)) (q (w 0xebc03787db002a 0x311a076c3310816 0x16f413288a111a2 0x4de09b880082f3) (w 0x3b605e846501da 0x5e2138c2fd0545 0x278c0e688c908ca 0x7540108825108a)))) (q (q (q (w 0x1bc3ed80ed002a 0x119c09b40ed817a 0x6ba05ec0ed017a 0x16d42fb821317b2) (w 0x834104811f0576 0x2794422833b06b6 0x1f6c05e87ad002a 0x5607c881f00de)) (q (w 0x82037c3a30041 0x155442140bd83aa 0x11343d240ed8aa6 0x4de56f801481f3) (w 0xfac4b381a30d25 0x1e0c1b44179945a 0x73642b8b6a835f 0x2620eac77b0f31))) (q (q (w 0x2661a183b10ee2 0x3714036820d8f32 0x84e01083a10f36 0x1fc3ae818d0f31) (w 0x84c00a86ab0132 0x841d0879b1b8a 0xedc1828a72831b 0x1e640368015150a)) (q (w 0xe843cd8dc50132 0x1b60c687a50042 0x63619b889b1af5 0xeac261877b0f32) (w 0x84e1f2806d02b2 0xe3213ac4ff00d9 0x216c050812f01e2 0x5641d581ad114e)))))) (q (q (q (q (q (w 0x1e6432a834d07ca 0xecc10983af0762 0xedc00a806d076a 0x1d74232818c8427) (w 0x5641d582750426 0xec43cc83e500da 0x7546c18336831b 0xfac3ae819f08ca)) (q (w 0x5641d5818d12ce 0x63613a83e500da 0x4fa109c3c11111 0x13f4444427f820e) (w 0x5e60bc83bb07e2 0x271c00b847b0bf5 0x1f0c2cd87830d06 0xfc009809306d2))) (q (q (w 0x116c1a684d9085e 0x1e6c1cf82751baa 0x1d2419b4299831a 0x14f4518429b95a2) (w 0xa6e14d83210aa2 0x184c00185e106e9 0x1f448f83fd0a8a 0x185423784750a96)) (q (w 0x1a3c36b87070dda 0x140c27285db0e16 0xa6c00a85dd0daa 0x119c14c85b70852) (w 0x19043cf839f0986 0xdbc13a84d90f4a 0x1ffa03ec18d0f36 0x246412780150d9e)))) (q (q (q (w 0xd0c3208dd506fa 0x1f43cc87a501f6 0x9d426c879f08ce 0xe7c0368b3f0eba) (w 0x2c52036c18d0f36 0x1e0c45a407d8852 0xe7c2ee87a91136 0x1b6036818d0f36)) (q (w 0x1f1a0c6c0b50f35 0x189c3f542758cde 0xaec32487c68533 0x18d401689dc8537) (w 0xaa60f0840c805b 0xb7619e855906b5 0x1faa171c4650ded 0x228a178c8371016))) (q (q (w 0x127c2cd43058a36 0x183a18bc6170c26 0xadc2ea43298b36 0xcce2ae8d56865b) (w 0x220a1acc3c70df9 0xdd608f83718d02 0x21da1d1c6430729 0x1f841dcc33b0c02)) (q (w 0x16fc01789948777 0x69a02bc0570286 0x13fc0c641438e12 0xefe23288b4834f) (w 0x1d5c3128305053d 0xf0622080dc860b 0x116c46587ab0222 0x151c26c842f060a))))) (q (q (q (q (w 0x11ec302809b0a36 0x2964667848b0bf6 0x295c01f859b0b2e 0xc1623387450846) (w 0xf0608984890781 0xa221e8cc090041 0xf9e23388a9094e 0x8ae44c83f30455)) (q (w 0xf7a0b7c16f0041 0x18c41b543ed97da 0x4ee527813a87e7 0x21521fec48b1659) (w 0x215220ac495169e 0x119c4f344418c6e 0x11a64e187d688bb 0xc3458b83cd0cd1))) (q (q (w 0x27c14644738e16 0x18c44c8409f9906 0x20dc6e487ea88eb 0x190432187d7002a) (w 0x23a243c2bb0c7a 0xc72047c0150162 0x20da058c0150d0a 0x119c18ec90518fe)) (q (w 0xcc45bf8bcb075e 0xaa2058c0b103a6 0x8427f833108ce 0x137c00a40b18162) (w 0x15c46ef86fe8553 0x23cc1ae448b8bae 0x12be47484a7867a 0x520d9c1b312f5)))) (q (q (q (w 0x31442544a38946 0x3160278bef025e 0xa72258c5350ea1 0x50225fc3270ac2) (w 0x5062eb8aa71552 0x7a1ccc39906c1 0x12c4254401f842a 0x137e1858942898b)) (q (w 0x1a0a16ac43105a9 0x2ec1c6444b8896 0x1f3a05dc34d1bca 0x19a2075c0eb01c6) (w 0x13ee31e8b190792 0x152285c9cb1319 0x2b0414280230142 0xb841b0813111ee))) (q (q (w 0x39c1ba83f112ce 0x4ba02ac853035a 0x21bc1cd86230ba6 0x6cc0f781f30142) (w 0x98443383b10d1a 0x13e402a8aa9067a 0x6ec1f8887505c2 0x13544b480e916a2)) (q (w 0x1c520d9c2bb095e 0x13a4280814b0d96 0x3a434681ef0736 0x2aac43b826110ce) (w 0x12bc0d98b51067a 0x147c25d405580aa 0x15208ac65b022a 0x145c00a405590a6)))))))) (q (q (q (q (q (q (q (w 0x6ce1c080208297 0x2ce20f7c2e714cd 0xaec11441f3809a 0xe41fc87588453) (w 0x1834464849e84c3 0xd343ba42858c26 0xe0632d872485cf 0x23621d8c563048d)) (q (w 0xc9c4f443f98012 0x14062de8b62895f 0x16da056c5bd0159 0x8cc112415382a6) (w 0x336066817a844b 0xdca0bdc4d712b9 0x12344ec43738c36 0x14562de8b2889af))) (q (q (w 0x15fa28bc4c716cd 0xfc3a3451b8466 0xa9e32582a68a3f 0x1252294c3431679) (w 0x192c584452f9206 0x153e3208b428a73 0x2492130c26109dd 0x192c03e44ef8012)) (q (w 0x15462338b9480fb 0x9fa115c3f70455 0x18a46c4400b8016 0xfde31e866684ff) (w 0x1b521e0c3550781 0x13a43e745598996 0x137e02a84de8abb 0x1c3a164c2c90565)))) (q (q (q (w 0xd4c49845678996 0x96e31e825a8ad3 0xbca2b5c63d15d9 0x134c06242f38c96) (w 0x134e32a8014818b 0x522b8c6530029 0x197c00a45778cba 0x161e2ca80148af3)) (q (w 0x522c7c6850029 0x24400a45958cea 0x16762f680148123 0x522d9c5f50029) (w 0xf5400a45bb8ce6 0x1496292801487ab 0x521eec3dd0029 0xf5c00a43db87b6))) (q (q (w 0xf661ec801487af 0x522ccc5990029 0x147400a44338866 0x16fe33e80148a3b) (w 0x522e1c6790029 0x19dc00a45c98cf6 0xf6331803c802b 0x1982296c6630a59)) (q (w 0x198c1f145d38cc6 0x14c6331853087c7 0x820a8c1510041 0x534010416382c6) (w 0x1d603a8020829b 0x821d0c3a10041 0x74401041d383a6 0x75e0eb802083a3))))) (q (q (q (q (w 0x82038c0710041 0x71c010406b80d6 0x7160e28020838f 0x820ecc1d90041) (w 0xe9401041c98392 0x5a60b48020874b 0x820b6c16d0041 0x5ac010416782ce)) (q (w 0x5560ac81548043 0xeb203bc15900ed 0x5640f2416b82b2 0x5660ac83aa83cb) (w 0xeae25180910c19 0xeb62f085390ff1 0x26a2f5c49f0121 0x155429c45ed8b66))) (q (q (w 0x185a2fac5e10122 0x14ee29d86130bd6 0x10ba2f5c1d90a95 0x166400a82c50552) (w 0x17842df42c58112 0x17e626689ae8b33 0x180621484cd0871 0x1d3a306c62f1659)) (q (w 0x17dc11986159136 0x1f542ed8465048e 0x1ff401f8d2909fa 0x63c3fe461b931e) (w 0x1e408f861b0c0e 0x312416f8c8a831f 0x187c1a08bbd05de 0xd6c02789e518ae)))) (q (q (q (w 0x8742d8818f0eca 0x8740c586070ffa 0x63e30387fd0b62 0x8216fc06b02dd) (w 0xaa4406434180d6 0x26fa303c48909b2 0xcc4416461b8122 0x18be1758d1e8c4b)) (q (w 0xca231cc1d30819 0x6640c843298642 0x1d744a487608323 0xb3616680928333) (w 0x161c31685790aee 0x22c1f1845c8c97 0xe841f3408b811a 0x134c1ea85c887c7))) (q (q (w 0x194601f89fa88bb 0x3382329c4d30029 0xa8232ac5790aee 0x194a32cc56104de) (w 0x161c16646538946 0xb36251864b026e 0x26a08ec1970239 0x10320cbc3d907ae)) (q (w 0x65a32ec1db0742 0xbfc01e827b00ba 0x9ee0c0876280bb 0xbfe154857109d5) (w 0x197e15485710029 0x19862bc85771939 0x198e26983db0b85 0x19c63f586190ff9)))))) (q (q (q (q (q (w 0x239a339c51d10ad 0x63c3cd46758672 0x19de35481cc831f 0x105233ccb5902dd) (w 0x15040b7467b874a 0x150624c849516b2 0x62a33ec6790935 0x20fc0c5c3991892)) (q (w 0xe6602a821d17b6 0x1a061ea84330815 0x1a0e048858f0b85 0x1a1619a858f0815) (w 0x1a2e3fc80550fa5 0x200c5ac88ab02cd 0x259c1f5819f055a 0x2442e1468d8672))) (q (q (w 0x105c24588c30946 0xce415688030fae 0x136424986310c56 0x14e2245c637092a) (w 0x170c3eb80910aae 0x1f1444484a3048e 0x6b427e88a70166 0x13643e687d30916)) (q (w 0x74318862b0c6a 0xedc55583b3075e 0x1542f784950d1a 0x12c619401d8c6e) (w 0x175c3e6866d0fc6 0xab440187d7082e 0xecc555801d09f2 0x7602a868d0bde)))) (q (q (q (w 0x740ae8c3f0f8d 0x2643f5401d80aa 0xf942ee86710767 0xd443e582ad069a) (w 0xdb2245c01d069e 0xd441a788031246 0xb542b04557803a 0x1b419385a5006a)) (q (w 0x21f42ec402f805e 0xc44184886b07d6 0x13fc1f884d909fa 0xbc13e81ad0986) (w 0x12541a68557074a 0x1f2c1568b590c6e 0xd441a788031246 0x1faa017c01d0916))) (q (q (w 0xd34017803582ba 0xd3c1a887cb055a 0x16742e1401d803a 0x122e15485c8805f) (w 0xa2a2abc51d11ad 0x1a5421482530666 0x74442f4105820a 0x192c3414135826a)) (q (w 0xa2e2c38091032e 0xcce1ea84d30b85 0x188a2d2c4cb0f99 0x106441487fb019e) (w 0x10a46d0891f04a6 0x17942878a010f9a 0x18fc334866b0bc6 0x16943eb85550b56))))) (q (q (q (q (w 0x1f342378a40819f 0x784233854b1402 0x24d2346c5030b56 0x19ac28786938852) (w 0x1f3431f85ab14c6 0x178c2f2868d0f92 0x18fc48286690cd6 0x33e2d280cf0ade)) (q (w 0x1afc55780f50209 0x1c2c3ea80a90a0a 0xa0c02786011402 0x179428787cd0852) (w 0x191c334866b0bc6 0x16942d5863f0bbe 0x151a067c0cf0ec2 0x1f240f080f588ce))) (q (q (w 0x280433f846507d6 0x19ac2f185e50a06 0x16a421489050cd2 0x4162d2863f0f9a) (w 0x33c23789bb0f2d 0x1ec02585130876 0x16a4233824d0ec2 0x226440587c680f7)) (q (w 0x119423d87d30ec2 0x140c2a3854b09b2 0x33e31e83af0cd6 0x161c28f864b0b85) (w 0x168433685a90122 0x3ec25645058f9a 0x2682289c7c70ec2 0x784232854300b2)))) (q (q (q (w 0xccc2c384290a26 0x132c24985030b86 0x1662df82a90fa6 0x29ac28fc4770c25) (w 0x215c0a580590aee 0x1663e685bf0a3a 0x19a22d2c4670815 0x16941d781970c7a)) (q (w 0x152a2d2c5e108f6 0x169431e8467114a 0x2a4557467f8bc2 0xa0c30085450fc6) (w 0x1f1c2778797009e 0x1f5c2ad82e9075e 0x162c2c8866901f6 0x14442878b730e7e))) (q (q (w 0x18f42d4842907ee 0x18142d242e98f9a 0xba42cd8a590a96 0x119c26184650ec2) (w 0x151a2d2c7d30bc2 0x1816233859b14b2 0x7843b0824d05d1 0x17842d2860501ea)) (q (w 0x178431e88a50fa6 0xe6c27486f881eb 0x17042ea833d0556 0x2532044c0890b2e) (w 0x30c397805b0be6 0x1543b984f910c2 0x198c11342ab8bb6 0x128c0ae87eb0f22))))))) (q (q (q (q (q (q (w 0x15843ce82ab08ca 0xd6c01382091396 0x161c048833d06ba 0x26a155c0550ee6) (w 0x198c28e8ce108f2 0x116c0448015026e 0xc6c17140898946 0x22432a84770c26)) (q (w 0x52402a87730946 0x13fc1fe4089806a 0x1cbc08388c102aa 0xcdc1d282430462) (w 0x2be1a680af156a 0xe6c0af817b1035 0x171c05986950692 0x13f434d87e3168e))) (q (q (w 0x259c1848311076a 0x6b43d484cf114e 0x2cc0da88368167 0x2ce057877309fe) (w 0x76404d86c7062d 0x5b40b7814d026f 0x135c5ac84590a82 0x90c3e58441113a)) (q (w 0xe9440e834d06d6 0x2aac062414d8166 0x12746b983090622 0xdbc3d4881b09c2) (w 0xdac10487730376 0x53405983a5069a 0xe942208495015e 0xd2057c0350166)))) (q (q (q (w 0x2be0578237066e 0x9f4057834d0765 0x2cc33887a88167 0x2ce05783e5069a) (w 0x3160578ab90f51 0x19c418580b30bcd 0x1ea466d83e5015e 0x2cb20a6c0b31502)) (q (w 0x116c41b85590a12 0x53431484d30cb6 0x2bc3d486711036 0x2ac440d414d87ca) (w 0x2bc1d9803908b6 0x18a4596814d04fa 0x5b4269829882db 0x5b631480af165a))) (q (q (w 0x304149813513b5 0x8b439781070f7e 0x1cba060c36918a6 0xeca116c23d045a) (w 0x53413e816d0182 0x2ba059c0b3015e 0x3063f5827d0132 0x2c0434485610755)) (q (w 0x176c37f84e509ce 0x126441b84591036 0xe0c05781b509ae 0x3060608337045a) (w 0xed42ed830f0fc5 0x21d427c83f105c2 0x2bc060814d8376 0x2b52060c0b30ee6))))) (q (q (q (q (w 0x206c66d812705e6 0x22dc27386d90952 0x2ae455384b10dfe 0x190426783f10bb6) (w 0x1dcc58881b5106e 0x1ea430c830b0166 0x552059c0af0182 0x5e43f540c18326)) (q (w 0x49e3b981ad09a6 0x229c27e821312cd 0x64e05780b302db 0x64c3b989031681) (w 0xe32062c0b3018a 0x112408388c10182 0x134c19b8425045a 0x119414c834d1c46))) (q (q (w 0x2bc4818499092a 0x1192060c0c50166 0x32940fe419392ea 0xb0c0c9849b1246) (w 0xc2c33884d3066e 0x2cc1f280c10f52 0x1ea2060c0c5015e 0x1dcc0d680af12fa)) (q (w 0x17220c9c0b30182 0x13fc0da41fd875e 0xa54132422d8166 0x1cbc1c584d7066e) (w 0xfac7118987075e 0x5e457a83030fd6 0x2bc27f83f1024e 0x1dcc0d6801d018a)))) (q (q (q (w 0x8b40c980b30182 0x2bc1f387fc815f 0x26141d188368167 0x2cc3f583af0686) (w 0x78c42b840c8167 0x1ff4059819707b2 0x2bc3fe8289015e 0x3060eb809a8167)) (q (w 0x71c0eb83190f29 0x134c05d40c588c2 0x204c1bd40bb87aa 0xebc1a184ff09f2) (w 0x71c42b41278c86 0x1014203819389fe 0x1ff405d87eb024e 0x2ca093c0b3015e))) (q (q (w 0x1ff420284070326 0x75c4544193815e 0x1ff43f5889909fe 0x64e0c980b3015e) (w 0x2cc0c984ff0101 0x13fc1d040b3824e 0x2bc3fe80b3024f 0x2bc33987fc8327)) (q (w 0xbf423b8526845b 0x379422e85bf0caa 0x134c05787fd07aa 0x35c29e84948463) (w 0x147411681190d02 0x64c08f82310552 0x2bc3fe83d5071a 0xaba06bc4d3069a)))))) (q (q (q (q (q (w 0x156412f8b730cca 0x3c441b807d0852 0x78c16d88db11ce 0xd34173840b053e) (w 0x1ff43d483310fd6 0x15ac44c422d815e 0x206c11683af07ea 0xe7c27e891d0dba)) (q (w 0x1fac05787fd0742 0x2bc11587fc845b 0x174417342318b42 0x2cc3d4822d0462) (w 0x8b63f580d70326 0x67c1fa876d025d 0x1f8c1e585de8463 0xb4410584fb0092))) (q (q (w 0x93c11881ff106e 0x336c40d804f0596 0x35c11684fd0bb6 0x1ff405983a1073e) (w 0xdd43f58193015e 0x12241ac82fe8093 0x140c2cc40d789b2 0xebc2568b730417)) (q (w 0x3ec4c28429045b 0xec06b883705e2 0xdbc40d83750ba2 0x64c06bc3430c86) (w 0xe8c17842318092 0x244307423d86de 0x8c42b0823d0487 0x64c05787fd0662)))) (q (q (q (w 0x28a2118c7a90092 0x1c34100425f8c86 0x190c057881b009e 0xa2641b80fb099e) (w 0x16fc32a83f515d5 0x8f404882a90cbe 0x124118828901ae 0x1ff405983a10326)) (q (w 0x119c3fe4049815e 0x35e02480af0167 0x35c27f80810b1d 0x35e02480af0ffa) (w 0x2bc3fe84ff07a1 0x12423380d70fd6 0x1502024c0af0ffa 0x1407740d78882))) (q (q (w 0x19e444e40038006 0x17840c08090800b 0x96407b837681df 0x13fc52340f7879a) (w 0x77419a840d0742 0xe8459f8a4c8327 0x1ff4024877306ce 0x65c3418631015e)) (q (w 0x21c2c380ef0326 0x1ff402487730b1e 0x13fc0e64193815e 0x134c1d0838d0216) (w 0x163c231834d07aa 0x2bc3fe80490ee6 0x163c0478b6a839b 0x1ea419880490ee6))))) (q (q (q (q (w 0x1ff40e687eb0326 0x23c3b941dd815e 0x2bc3fe858f0092 0x23c2328036811f) (w 0x64c3d481dd032e 0x1243b981cd0fd6 0xafa01bc0af0ffa 0x1243b9832111fa)) (q (w 0x245a047c0af0ffa 0x3c408587eb0686 0x101c1d084ff011e 0x23f442b8037090e) (w 0x1ff402487730642 0x1a4561408f815e 0x79a0c9c34d0216 0x18ac1a78277010e))) (q (q (w 0x64c3f583670c6a 0x23c1ff86030c12 0xcc419088570f52 0x1243b980af0ffa) (w 0x100c27f81d2811f 0x2bc3fe808f16d6 0x2dac09380490ee6 0x1dcc05787fd011e)) (q (w 0xc743b9408f8092 0x23c1d780370092 0x1243b98721006f 0x119408e813c8327) (w 0x23c1b781930586 0x1dcc01b81e10f6a 0x9f405787fd0092 0x11ec2328542823b)))) (q (q (q (w 0x23c08e87eb1132 0x1dcc01b81e108ce 0x23e05787fd0092 0x23c3d484650a5d) (w 0xde0248773006e 0x3692024c0b71a11 0x52c22e408f90ae 0x65c4558340815f)) (q (w 0xdc3eb833d00de 0xcac20440b7875e 0x64e232867c823b 0x1dcc64c8395106d) (w 0xdc3eb82bb0326 0x76c05b83af00de 0xb7c44c41cd8ffa 0x1bc0e687eb03bb))) (q (q (w 0x76c08e87fd03b6 0x5740e6c7fd00de 0x2e450181668463 0x52c1ed809b00d6) (w 0x1fac0a4819b017a 0x11942a385430462 0x73402a8773017a 0xba0cdc0370fae)) (q (w 0x5240a58ce109a6 0x11640cd82310fd6 0x126c2a38543149a 0x1543b980bd08ca) (w 0xbe01b87d7039a 0xc8c20140b38166 0x73650788788337 0x2cc0a48af5005d))))))))) (q (q (q (q (q (q (q (q (w 0x1ff2017c0370fae 0x1ff4037811d016e 0x18ac08d88c08167 0x16fc39785c30a4a) (w 0xad432a8ce10666 0x1d403882b705f2 0x82416c82d302c6 0x1f5c19e806f06b6)) (q (w 0xc640cb81d3006e 0x2cc0eb81c70136 0x1d63fe858f0ffa 0xd7450280c50fd5) (w 0x1f5c15d833d06b6 0x1d43fe806f006e 0x66c47587a88167 0x51415887eb1132))) (q (q (w 0x1bc0b7816900d6 0x13e401b87d7067a 0x2de01787fd00ea 0x285c32c85d10b19) (w 0x1fac3d483250356 0x9c50280e10f4e 0xd6c1ae84f90412 0x71c3b9809b05b6)) (q (w 0x2dc0e9840103ae 0x1f5c15d80b3067a 0x1d43fe802f006e 0x2ce659883680eb) (w 0x196440d854f0df1 0x13e410487a9064e 0xd43eb886711de 0x2cc03a8037005e)))) (q (q (q (w 0x1d402a8773006a 0xa5a059c0370fae 0x8243d48b830266 0xd41ed886711de) (w 0x7440e2809b005e 0x1d402a87730166 0x2cca01ac0370fae 0xc433340b38062)) (q (w 0x136c08784bb0a06 0x2cc41b865b0912 0xaec01a8b650fd6 0x1d402a8773005e) (w 0x170a017c0370fae 0xdc2344031832e 0xebc09c8196806b 0xd43d483310816))) (q (q (w 0xdc3eb81d30b1e 0x16c09d4035805e 0x2d6421282a902ce 0x1ea457a84f30a8e) (w 0x2f4232849b0ce2 0xa643f58035005e 0x1fac01780350ffa 0x16e2198242806b)) (q (w 0x1d601b850b0fad 0x2de2d085d100b5 0x386198856100b5 0x26142148a0716e5) (w 0xbfc41b411d81f6 0x384395803b023a 0x8445a88bbf02fa 0xdd405b898d0442))))) (q (q (q (q (w 0xbc03a83311036 0x1dcc02a87fd0676 0x1dcc22980370fae 0xdc3eb802f006a) (w 0x142c3f540358fd6 0x1ff203ac0370fae 0x2de01b87d716ca 0x1fac05b843f059d)) (q (w 0x8f43b940e1806a 0x38601a87eb01c2 0x38401b81f90fad 0xd601787eb006a) (w 0xdc3eb89490f51 0xf544dc40e1805e 0x732099c43303b6 0x11945a7822707b6))) (q (q (w 0x1ff402a8773017a 0xdc3eb80e10266 0x1572099c03509a6 0x324c6ad82210422) (w 0x206c214887710ce 0xe426385db0556 0xaec3fe80550ee6 0xd401b87d7005e)) (q (w 0x1dca099c0e10266 0x38409980090886 0xd401780370fae 0x4e643887728267) (w 0xbc01b846d0fad 0x4cc03f802e8277 0x2409c41338276 0x38409d81330ffa)))) (q (q (q (w 0xd401780370fae 0x1f5c0488088805f 0x2a9c34d4035806e 0x365c694833d02e6) (w 0x22601b87d7005e 0xc2c1f881611511 0x1ea404487fc81c3 0x11ec32a80308113)) (q (w 0xc6219854309e6 0xcac01881210b0d 0xf9445f846501de 0x1fac3d480890866) (w 0xbc6fb8773110e 0x1ea401b87d70676 0x316c3eb40318fd6 0x4863b9802f006e))) (q (q (w 0xc41ea832b16d6 0x5ac23141338112 0x4ee45987728273 0x10cc01881330272) (w 0xdc3eb87a90112 0x2260ad8031805e 0x119420588f5032d 0x1f5c0738773117e)) (q (w 0x10cc018802f006e 0xc419888650ffa 0x2243fe80370fae 0x4ce28e854a8113) (w 0x1a4a044c0890fd5 0x206c27e803502a6 0x1543b980390576 0x22401b87d7005e)))))) (q (q (q (q (q (w 0x57c64940358062 0xbc01a815390ee 0x48201ac0370fae 0xc401a87fd0012) (w 0xaa408c40318112 0xe2c23a835508ba 0x73c52c826b11b6 0xf54219800909a6)) (q (w 0x1fac1dc87d6806b 0x1dca044c0370062 0x1d404441199bee 0x1d40b580b080eb) (w 0xbc01880b70112 0x1f5c08c87eb006e 0x1d63f5802f006e 0x2dac044c3af0409))) (q (q (w 0x1ea441f87fd0656 0xdc3eb802f0062 0x2de62d87728163 0xdc3eb802f0162) (w 0x1d423381388163 0xc43d4883f0ffa 0x2c401b87d7005e 0x1f5c3d480b10276)) (q (w 0x98a058c02f006e 0x285c37c86690a9e 0x2c742234119864e 0x13f408c85db0faa) (w 0x1543b9803917b2 0xdc3eb802f0576 0x2c440d80750062 0x1ff400480b68063)))) (q (q (q (w 0x1f5c01780b10062 0xbc27f8075006e 0x52c0ab8166805f 0x151c5ac84250a3a) (w 0x126c05e84a309e6 0x15dc162403188ca 0x72409b40378b0e 0x34ec01740758a7e)) (q (w 0x105403a80048163 0x128c05887c9074a 0x1545ed818a8163 0x214205bc5b1043a) (w 0x14fc0e481d90bda 0x128c1d28415000a 0x124c4ea838e8233 0xbbc17f824f0d16))) (q (q (w 0x10f421d8575084e 0x1f3426985b1009e 0x1bfc48384e509ce 0x5745538aab0f8e) (w 0x17bc00e8af90bae 0x46401780b70ec2 0xbc2ee80310162 0x15408c87968163)) (q (w 0x2c43cd80310eba 0xc02058c02f0bba 0x2de23287c9043a 0x63c05b8b990ec9) (w 0xda05bc7c9043a 0xbec210800f10fe 0xfb41ef885d0686 0x23fc5a783fd0e12))))) (q (q (q (q (w 0xebc00a851d1136 0xe1c3ee80ef0b86 0x17742328c45149a 0x56444a400f805e) (w 0x12540078ab5066e 0xbc05880b708ca 0x13c100400f8946 0x1fcc07d84cf0c82)) (q (w 0x133c3ee80fb0e1a 0x22541b441198eca 0x4ba090c34d092a 0x1b1c29d4137894a) (w 0xf7442841398a3a 0x11dc00c413b8b7e 0x194c09d85790aee 0x1fcc09081390bea))) (q (q (w 0x2dc00787f90232 0x197a05bc0b1005e 0x79208cc5770b3a 0x15e40c885470f1a) (w 0x13643f481190032 0x46615486070912 0x2c408c85dd016d 0x3e251802f001e)) (q (w 0x1f8a05bc98f0f8d 0x7a40174121954e 0x62007c00f0162 0x176200cc5790aee) (w 0x4e61f583b509fa 0x1e5c09dc06d1569 0x2c40ae8799104a 0x3e017800f0f36)))) (q (q (q (w 0x752058c06d06cd 0x1d320abc06d156a 0x9bc30d41638122 0x1904321838882cf) (w 0x16fc5da89be82df 0xba0b9c3af049e 0x1f2441287c910da 0x7f44c2418b805e)) (q (w 0x1f7419c862b0a7a 0x35c1f987650ff2 0x136419b836b000a 0x8dc33d83a508ca) (w 0xda20c7c00f0316 0x97a0c8c465169e 0x3ec1a1898502e6 0x1fe42fa8641099e))) (q (q (w 0xcdc3ee87f3085e 0x6443b284a30232 0x3c0c58237005e 0x5ce01785dd031e) (w 0xdb20c5c5dd005d 0x6ae11b818f874a 0x59e21780c902cd 0xc20e2c3a506cd)) (q (w 0x3a018c02f104a 0x3a0e4c17302b6 0x1cda0e6c4650a5e 0x3c0e681c90062) (w 0x32c3b0403182e6 0x3c017884f04aa 0xc601881c90ec6 0x73617f80a70fa5))))))) (q (q (q (q (q (q (w 0x58c3e6863f0076 0x71412685d70946 0x15408f802f001e 0x17740b98031003a) (w 0x14e442141cf805e 0x3b42e1862d0f8a 0x134c3e6842f0bea 0xb8425181190fa6)) (q (w 0x1f1c4b383f1075e 0x7460d68055023e 0x12c0548b8502c5 0x1f9c3f085af0272) (w 0xdd41f8896705c2 0x46411b8337035a 0x177408f81d10946 0xc4017800f039e))) (q (q (w 0x1022007c1c902e6 0x1334148403194b2 0x65a054c0fb0bf2 0x4e60f08433070a) (w 0x58e2ce8c450b85 0x2daa0b9c4650271 0x1bc20441c98656 0xd4c1c641cf83b6)) (q (w 0x42e08586a904f2 0x152c23d859510a1 0xf640cb81e308f6 0x21420e8c00f0866) (w 0x102c52c85230b66 0x766219851d0632 0x16cc52c832b0815 0x10cc0e881d90b7e)))) (q (q (q (w 0x3e01785dd001e 0x74601d82ff1105 0x76601a83310d01 0x122a0f1c323039d) (w 0x155c34041e58ae2 0x3a0fcc43308ba 0x20943e441fd89fe 0x3c0fe818c8403)) (q (w 0x3c0a0802e83fb 0x22140c7414183fa 0x63e1d2881d038a 0x8c6143896107d1) (w 0x50401781230f2d 0x7f40a08157001e 0x48e09187c88283 0x7f646a8c0106d5))) (q (q (w 0xe940fe807105b1 0x231c27f8071846e 0x504007802f0246 0x8f60ae87368247) (w 0x1d8a121c3370ebd 0x262c11e42558c76 0x90a12fc4ff0356 0x262c11bc761046e)) (q (w 0x294417425f84be 0x13fc0d5823d04c7 0x98c11b423d84be 0x219a11bc25f047a) (w 0x1dec39b423d8ae6 0x13fc13e81ab047a 0xbc11b85af0ed2 0x8de0918141001e))))) (q (q (q (q (w 0x175c27c8aab15ed 0x6ec2d78c5f07d6 0x9bc12587cd084e 0x8f602a85610122) (w 0x2841cb80030261 0x1b6438587e30e52 0x20bc5558bdd0d76 0x2b241f585d709f2)) (q (w 0x8f42aa85a30c7e 0x13540e2815b0f8e 0x50413e802f09fe 0x3c0dd801d00aa) (w 0x9d2091c123046e 0x127401c4141801a 0x48a0adc7e102ce 0x1f1a091c02f0bba))) (q (q (w 0x5920b3c76300aa 0x189c0ad4237882e 0x97e1a7840e847b 0x23f4342810b0135) (w 0x16cc085c3d509a6 0xf64047819684c7 0x9de190840a811f 0x23c20289d7080d)) (q (w 0x9e61d0836c811f 0x101420681d7032d 0x15e438f852a83af 0x71c06042898c62) (w 0xe8405d88468183 0xc8c31c40bb87ca 0x1bc062429180de 0xebc32681968527)))) (q (q (q (w 0xa5e2d9860e852b 0x25419982890b7d 0xd7a04ac10b04c6 0x87610e85b10502) (w 0x163c0ebc32b03ad 0x1bc0eb426380de 0x62c131812283af 0x9e2007c00f09fe)) (q (w 0x952091c39f1bfe 0x163c04742558c86 0x12c23880aa811f 0x2fa43e9404b8372) (w 0x167c28386fa8157 0x1e6213cc3c7129e 0x1972140c06d156a 0x19aa144c4670662))) (q (q (w 0x1fe214cc649079a 0x1f22155c80b0746 0x140c1fb41418282 0xe046478c3a855f) (w 0x96e19d825a8563 0xba15ac00f005e 0xaee00782b78206 0x2a742b0822b0c49)) (q (w 0xa14291840a857f 0xb0e1d1800e850b 0x3c161880b0fa5 0x12b4332864e8587) (w 0x205416187c6858b 0xebc14242c38316 0x140c1fb866b0bc2 0x122432d84b7022a)))))) (q (q (q (q (q (w 0x3c31e846709b2 0x1ec50041158076 0x15642f082eb0cca 0x1f4c2148da105d2) (w 0x175c3858717022a 0x2a7415f806f09fa 0x20543e683270586 0x3c01783750316)) (q (w 0x62c15d88150ec2 0x1194508854680f7 0x102c1d787b50536 0x24007832703c2) (w 0x1ee03d84670316 0xba08ac7bb0f91 0xa1600787a3094e 0x304454985d71401))) (q (q (w 0x1a2c08a87c9036e 0x32c017800f0c7a 0x3c3d1818b050a 0x34443e4429b836a) (w 0xa6c4198285057f 0xa6e007807b0316 0x9d2161c3b70f91 0xaac3ee4285850a)) (q (w 0x1f7216fca8b0557 0x96e01787c904b6 0x10a429c80fb0589 0x18f43f987f90fba) (w 0xaac00742c586ea 0x96e12d800e85c3 0x740e2c2df0389 0x62c14d828505c2)))) (q (q (q (w 0xa16007807b0f46 0x247a14dc1030f91 0x9fc2f18a011162 0x18f421485590b16) (w 0xbc26585af08ca 0x166c12542e1801e 0xb6c13582e10ac2 0x3b423287f3044e)) (q (w 0xbc01c849d085e 0xbac332888c844f 0x15644128da10a72 0x47c007802f0192) (w 0x1cec42e40c98072 0x1cdc0648561097e 0xbc21780ed044e 0x32c1b7846500f6))) (q (q (w 0xa1401c849d0316 0x32605e81928073 0x119403d852f04b5 0x1cda01cc039050a) (w 0x41203dc00f1476 0xaec39b87d3077a 0xaec03d40ed801e 0xe4297872101da)) (q (w 0x1e5a01cc28508ca 0xe401787110206 0x1e6203dc18b001e 0xe4007807b0746) (w 0x64e40587a481db 0x3c03d879901da 0x105203dc0390eba 0x1e5c03680ed8316))))) (q (q (q (q (w 0xfaa113c03900aa 0xedc5808a8b0962 0x1484308424b801e 0x229c0c4425b8c1e) (w 0x96c181826b8c7a 0x14e42f085e3044e 0xdd42aa849f0852 0x1ec3cd81b50f4a)) (q (w 0x1d743cf802f001e 0x1ec3cd8d110072 0x32203dc039001e 0x1e5c412818b00de) (w 0xe40c5879b0f6a 0x3c0a4807b005e 0x1e5c03684148193 0x62c03d84650192))) (q (q (w 0x41c16740398072 0x1bc233840c80f7 0x62c064c32b03b6 0xbc01c898f0293) (w 0xe7c0ed8004844f 0x3f407f425b8316 0x202c1d1874281fb 0x3c113827d0f8e)) (q (w 0x175c37d40ff8072 0x13f4660894f0b3e 0xe4017800f0c7a 0x1f9c26c8496850b) (w 0xa0c21e84a5082e 0x19ac281854b08de 0x252c0cf840b075e 0x16c4007863d02f6)))) (q (q (q (w 0x62c1958039005e 0x58409b42cf88ce 0x180427e85d719b2 0x22743f384170872) (w 0x16c4007863d036a 0x1ac43f08375005e 0x62c1cf803904fa 0x1f843588441059e)) (q (w 0xdd407f839f050a 0x3fe01c827d0316 0xbc66f848f01d9 0x167a076c7690072) (w 0x13f409bca510c5e 0x1d8c0c5839f01da 0x3fc1138761001e 0x13ec2ba843c81db))) (q (q (w 0x13f430987e308de 0x16c4007867f0bae 0x62c1958039005e 0x2b2c0cf817508ce) (w 0xe4027817b1296 0xe6c0fa82ee81ff 0x1f3c0af820f0692 0x37c07284fd0bae)) (q (w 0xbc1ba87cd01fe 0x3b441387610072 0x1022076c2270316 0x96c1958467019e) (w 0x62c0078b2703b6 0x1052076c22701da 0x140c2c940ff873e 0x11940f0800f0a8e)))))))) (q (q (q (q (q (q (w 0x3fc05b846701da 0xbc0c580ed08ca 0x119c1c840b78072 0x3b423281e10392) (w 0x2de0a480b70316 0x33044a786fb0b3d 0x18f401785d70fba 0x53c5a340ed801e)) (q (w 0x18f41e48c0e81ff 0x2b2c55187e28293 0x37c07287ce82bf 0x13f40f480ec82c3) (w 0x62c44d8143066e 0x24040e040ed805e 0x365c27e800f0fc6 0x3b410085d7161e))) (q (q (w 0xe405b800f005e 0x1fec287868881db 0x178c12984191052 0x155429c8da10c02) (w 0x13c01785b1001e 0x39427d815e8287 0x18f401785b1043e 0x128438640e5801e)) (q (w 0x2b5c40284fb062a 0x1b9407287cf041e 0x175c27e870b19b2 0x1fcc02782d10286) (w 0x130c26c818b0ff2 0x1e8c31e802f0b62 0x2dc00780ed08ca 0x13f446240e58072)))) (q (q (q (w 0xbc4b38af90bae 0x11943d180e5001e 0x3c01c80b701da 0x1406b807481cb) (w 0x3940c5867b074a 0xbc14d803904fa 0x92a002c0b7001e 0x2dc00787a30bae)) (q (w 0x29ca002c02f000a 0x175c16181150962 0x126c0c7841706fe 0xbc072800508ca) (w 0x2dc01c818b001e 0xe62f08850800b 0xe742cf85cb04f1 0x62c0378169028a))) (q (q (w 0x1400781d30c7a 0x62c03783e5108e 0x1d8c27c813680eb 0x140078075016f) (w 0x1bc26d867c80eb 0x205a06bc18b03a6 0x113401780d71316 0x1f4a06bc00f000a)) (q (w 0x113406b80e598fe 0x62c0918005001e 0x1d403783e5108e 0xaec3b040d78316) (w 0x62c03a812301ae 0xcac0ee840280eb 0x62c06bc06f03a6 0x40e081876081db))))) (q (q (q (q (w 0x3c0c5802f104e 0x1d603a80ed81da 0xf94017821d108d 0x1ca09bc18b00de) (w 0x1d603a8137010e 0x39209bc18b1851 0x48c09b844d056a 0x3c0c5800500ea)) (q (w 0x1d4091810281cb 0x3c017818b01ca 0xad4423407581da 0x3960c5806f07ca) (w 0x29442c982eb1431 0x3b600780050b3e 0x3cc1ce80d114b9 0x246407685cb163e))) (q (q (w 0x36431e83430b3e 0x4c206cc00f000a 0x14d414c4027804e 0x3b6002800f0372) (w 0x34606886af0255 0x1d400284f901b1 0x230c011812e81b3 0x1354215802506e6)) (q (w 0x168c0078005089a 0x9c4614023805e 0x1a540118419008a 0x3443118345068e) (w 0x1c2c37786f501da 0x135431e86990faa 0xbc2aa800f089a 0xba011c00509f2)))) (q (q (q (w 0x36401180258bae 0x8e072807300ea 0x1ac01080d5071d 0x22641fd82f50e7a) (w 0x20b42b08569183a 0x3c31e845b04de 0x62c03780c50646 0xc5a983a88043)) (q (w 0x3c409585a70146 0x22640cd81c71706 0x2740dc86bd0db6 0x1bc3f18699088a) (w 0x1426a836f0316 0x1554007863d00ea 0x52454c84f9005e 0x143cb866d004a))) (q (q (w 0x1e5c010800f0c7a 0xadc011818b0e22 0x2943ea4003801e 0x13e401785d71316) (w 0x10c5824021800a 0xa0c3e640018002 0x142848533085a 0x1f5437a8cd9001e)) (q (w 0x1427c800f0c7a 0x4ba013c02f0bae 0x1f34027817b0d72 0x135434c86c30002) (w 0x3c002850d0a12 0x61b780050a6a 0x10c56c887d0259 0x142d884d50316)))))) (q (q (q (q (w 0x34c3114043805e 0x1f3c159834b0736 0x18f40c588c3041e 0x1b840178555001e) (w 0x11600284f9088a 0x21f43f1886f0095 0x19402289d1009e 0x43358c890086)) (q (w 0x13e4012868f0d4e 0x3c31e83e5004e 0x209c03a800509aa 0x8c0018d3b0316) (w 0x55c3cb4001805e 0x1f1a001c0010f36 0x6ac2f087c911e2 0x18f40c580030e9a))) (q (q (w 0x400780050a62 0x15cc4c687e08047 0x8c010802f0b5e 0x96688800e8047) (w 0x140008023016a 0x1f2446380708047 0x4002818b031a 0x1c2c1e783ea804f)) (q (w 0x1f1c1de85071822 0x62c00180270356 0x175c01180050c7a 0x168c010800f005e) (w 0x2d4a001c02f0046 0x29d45298a7103e6 0x3044002802f077a 0x63c3e34021801e)))) (q (q (q (w 0xc05a83990042 0x14007818b0bae 0xbc01185a30002 0xe01280268003) (w 0x1b04050851718f1 0x1f545648b5d1062 0x13540dd85d709f2 0x30440178005001e)) (q (w 0x3c000836f037a 0x615d8003004e 0x600084ff0009 0x43c005875516dd) (w 0x2001c00909b6 0x195c3cb40058ade 0x22f2005c0010e96 0x64a007c79701ea))) (q (q (w 0x2040da800f0512 0xa2a010c0010026 0x84048858f017e 0xfc009844b00e6) (w 0x61c3dc40218002 0x8fc3cc879f0152 0x10bc0b88aa5001e 0x151c23d84d90136)) (w 0xca42818a590aa2 0x176c3858cd90bee 0x18f427f846709fa 0x2e000800b0026)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,228),(1,968380035038912614),(2,101),(3,4686004453566673469484),(4,106115154387097),(5,477899865974881642212715896857),(6,6752319071829623316532),(8,1153047412648452265),(9,15638241382),(10,9445859000902036996222),(11,128657491853459),(12,16845996158),(13,9445732883617782431840),(14,12013019161),(15,31435650271093774254186537),(16,58337385870644439935057945),(21,4630945797),(22,1044961019644944517),(24,77378373754336014174109792),(26,7121267464103233831008),(27,9445791402919644151904),(28,1153035864420245548),(29,1630311),(30,1076488965479981159),(31,15369789542),(35,32039854962506255917269001),(36,97318054699145),(40,5354813653491273922465216791248900),(42,4362510361),(43,65289115526649130328825958),(44,5192886176331208839412424760885300),(45,8560158541694794252384),(46,39715433032384132140569281051145478247),(47,83572548509828),(48,92368641532036),(49,29139474128901),(51,4649056940918242492446),(52,57430728741762265953640598),(53,79724055724060),(54,103915996905512),(55,106115556016156),(57,869294787264938012),(59,918813498284212253),(60,105559626350633),(61,869295343665307744),(62,31435871735624143573663766),(63,69825498456109),(64,69825498374172),(65,125906229469331),(66,8449478081104519176294),(67,6912663593),(68,105011883712556),(69,7121289989247122530400),(71,106115489800318),(72,16040050790),(73,9076870068534930620518),(74,5192774760820720482031329379934305),(75,9076843043631986950199),(76,35737819258920),(77,11678236816),(79,20937592543553152504557237182979645470),(83,292185889606031205682068922396),(84,3210062261836776153096),(85,7305734910887106101300),(86,125906363687075),(87,77380476813767555505176672),(88,99517749067816),(89,572012134767714348),(90,864744459064385564),(91,6715299459799471366168),(93,9445602259981631406108),(94,88520954478620),(95,140753462165649),(96,106114550341660),(100,106109314891804),(101,100617462030380),(102,1992401497192979947524),(103,633883637832378078665460416564),(107,869295343664463900),(109,6644285466),(112,292763115857453085),(117,3911115096732228362261),(119,131400095686697),(122,72241213797731333529403444),(123,970583377994787899702952271888),(124,7895963138110584709160),(126,26296165925650568700887044),(127,831924723866438066917037252613),(128,38387305946432197030846480),(130,54407307158358651348434996),(133,58337423088455539783352423),(134,7969961809431265280153),(138,864790093024886816),(139,633883637721706630220229042322),(140,77379185420062662083739677),(141,963870386419859607),(142,498194322663380463583713958163873307967513),(144,3911115103329767899152),(146,9076843043636752203878),(147,106115557138529),(148,125908578377893),(153,9445669802433385054304),(154,74356944617484283339284508),(156,7969862739584237944928),(157,100617462022184),(159,972869888757645444),(160,864790095844286516),(163,84022336846700621825507351),(164,8523669551),(165,122610244370528),(166,53330676391961),(167,184724396580897),(168,120406926319644),(169,3557138461),(170,119857371897885),(171,99517077135400),(172,105565800210461),(173,761192458121445430),(174,532535),(175,21103888019889262785734055390322302996),(176,3911115086286532321301),(177,9445858994853246386302),(178,13154582625),(179,819754098429009974),(180,103364831690780),(181,103915928789021),(182,571992889824092185),(183,864775249081139240),(185,869299741711646816),(188,3542067626367602917405),(189,328785314934104084),(190,32340721232243820444401668),(191,3911115096732899516434),(192,60480052191273),(193,1031427680908763180),(196,35667222820769135657009180),(198,864783493941952540),(199,12147064860),(200,99516809420896),(203,106115691053182),(204,810740302104338456),(211,105564391350336),(213,99517144072220),(215,1031423832416731176),(217,95668316930076),(218,1761376),(223,2693463348083981262873),(225,7785345746606723506308),(226,475423987888901556430673641497),(229,7969961819876625735833),(230,269533544787164219619849529367851522490396),(231,77378373754329411734568988),(232,684616419505864793),(233,106113677860892),(234,100066832949288),(235,1153027615935004700),(236,869295344738877536),(237,106113677393948),(239,9224403479381037998243),(240,106113677860960),(241,77378373754325563443871772),(242,9445858983856384753760),(243,9076870068534930358374),(246,1031423830738649184),(247,4095375366388906606596),(248,3837386673830488252424),(249,31435871668058053327265809),(251,56627869065251),(252,75564984993378426585858144),(253,8633922999994717143084),(254,58035376132518367470846016),(255,633890285780345517797259419656),(257,1126035160867070115),(258,69823149547564),(261,1153025966668111967),(262,819747495520608296),(265,4685878354427045617709),(267,125908578435253),(268,1031440325292630162),(273,436884901674197033),(274,8449433042359063699500),(276,3173087707797358166040),(277,8560158549945359982688),(278,42537851740912653186480612302198923286),(280,609121814252163764874308296740),(281,125905155678252),(283,10201342021),(284,7950996747800424300402180851351568),(285,125905424130092),(286,51082761149911521949130797),(289,815241702708617240),(290,125906229436460),(291,125909249073196),(294,98966247776308),(296,1153035864554340447),(298,10201522200),(303,887308644407984260),(304,1108011414696829030),(305,106111328157724),(306,1153049061714428000),(307,9076766467048917327968),(308,92919941062758),(309,2576128491969557334019307452366873),(310,96218610196582),(312,72241877803954047448023176),(313,100616522457190),(314,105565331554356),(315,1153027620231045280),(317,6715299450453689180184),(319,63777589240665081897476166),(320,99517077045288),(321,360328107062009881),(325,8560208090637752320102),(328,9445602253386373496860),(329,1153027619760209948),(330,477902586021086792230505750532),(331,1153049059768262782),(334,8560081976654650449964),(335,869299193499730016),(338,1153043561136201824),(339,4058747620859629346857),(340,122609975935072),(341,7084369449262080589849),(342,15369396357),(343,14966317166),(344,7932991765036506538102),(348,1126030764498247724),(350,128654538793005),(351,864790093025296436),(352,31435871735624143372337174),(354,529896371968671116471589928985),(355,1071974371340607590),(356,10994736874783047458850),(357,3837251554846148182041),(358,589330189420595642534363709536),(360,3247018786085058797576),(361,846773498378747948),(362,55012618798570880331735084),(363,846773498378551340),(364,846773497975898156),(366,819747494782476333),(367,7084369449262080303129),(370,129208186880102),(372,32071276546509771973468321093922488345),(375,328785315336847385),(379,69218087569438072414289984),(383,118210788573280),(386,72241878042654723235692640),(393,3800421122591875735577),(403,11879653420),(404,1153049060909113446),(405,12953460780),(406,9224444022773874286636),(407,8560320680630114459781),(411,12282405028),(428,972895731105914935),(434,8449428540408032542774),(440,1245273),(441,3837386676579804274711),(442,729113),(452,7084238822330750910504),(463,106115557138476),(464,106115557138460),(465,118206023598135),(466,103915995889692),(467,4353900032388126728239),(470,72241213793185400758018112),(472,129207985283116),(476,69822679785516),(477,819724956002066476),(479,1031423831477264480),(480,9076816018191838273683),(482,100062068416566),(486,1765480877145907216),(488,106115154485276),(490,106115691372670),(491,106115691307134),(492,106115691176062),(496,19608222563471558257211526388998356996),(497,869295345543938076),(499,106115490046048),(503,7969957310228610564232),(507,8523726942),(508,1044941228704391337),(510,14698094688),(519,108312768168068),(520,109412279795844),(521,14161297540),(525,61026586763311),(535,1753287),(536,100067035111527),(537,141300197212256),(539,98531291680770756681695240),(545,3557138457),(549,127558718603469),(550,69825498636343),(551,866596112242148767599620784158),(552,120407396073604),(554,891813341801660456),(555,128657491951820),(557,16577388646),(558,9445858987704877244542),(559,1108009768114151602),(562,14563876960),(563,17248559200),(565,3800452665933491224649),(569,2576158205553331254519093306695721),(571,14027432032),(573,14026940512),(574,114912656490593),(576,19608263128289557298964183238320529424),(577,1004359347591594057),(578,15369535541),(583,977364688466264088),(584,1153052360450777246),(593,17248010336),(599,1153047412648255532),(601,1126024166086426726),(602,3320652652088536498194),(604,999917878962077846),(606,9076770979995400216723),(608,7305734904285539663896),(610,292185889052588347771976908822),(612,128108473950310),(617,16577388670),(620,14564384864),(622,119311441272928),(623,31435613377605626633723932),(624,119311374155873),(629,1108007568553853024),(630,16040058935),(631,8449478084952944091232),(633,1153040265621274720),(640,129207985676457),(642,9445588748632993898548),(649,3691844252222281754401416835285044),(650,8449424030210529992807),(652,122610245099616),(653,1044961022799274028),(654,122606217838688),(655,1153052360249311328),(658,122610245099646),(660,64875548565542),(662,1004422574275289185),(664,141300130111585),(668,495452590436966473),(673,1153040265822601312),(674,477436542123024388),(675,1153043564894355552),(676,999917878492004448),(677,1153043564357484640),(678,125907236102188),(679,58830785011785),(684,6752080344761529720905),(687,8560320675133026279587),(691,55313042184282602243350566),(692,74357498019798246006636646),(694,16577650790),(696,16577650814),(699,16846250110),(700,16846119038),(707,16576921702),(711,17248559230),(717,16040452198),(718,16040943742),(726,963863239258193974),(729,16040452222),(731,11275149415),(732,1071984266945257574),(733,135804652871806),(735,1153052361390276734),(737,9445859000902036734078),(740,9445859000900962992254),(745,138004414546047),(756,1648386740300103726),(757,9445732879215507537948),(760,436898646240714797),(763,15369273446),(765,8560275652881788223584),(768,31435871731112847029248008),(774,16845578336),(778,972883083501011008),(787,53330676473901),(803,4685936913316762279977),(805,9261337509270549151846),(807,3247018808627530489881),(808,9224403476630446973030),(809,9224444015624162623584),(811,125906228920364),(815,9445858996502446194784),(816,138002400526408),(823,105565196312628),(826,7932969247039846219827),(827,7121298996997542584416),(829,118759402864668),(833,9224480028478732746854),(835,125905423892524),(836,463922444504809545),(837,963875885453852697),(839,26106216538),(840,216056316706820),(842,218255339962372),(845,217706389553168),(846,224852409729028),(847,224853215133712),(850,3252489),(856,819747494782246921),(858,19608344260406572436241149817239355408),(866,3350807),(868,8560320671284265689221),(870,1787958191875989522),(872,30225064149928122012286980),(879,3219755),(881,7896071211305891586112),(884,1031430429688086572),(887,3252549),(892,58280827895852),(895,58280559460380),(896,74357387307811907510091878),(901,26374651994),(902,3246811620502199779345),(905,3837138964855463813125),(910,574467352129582645901616013409),(913,756693807639068712),(915,135805055344684),(921,125906363785349),(924,963859390498111574),(926,810737003167514676),(930,127558718357606),(932,783718705347731559),(933,125905423613996),(937,125905424105618),(947,729666712316706840),(957,4362526760),(961,1031423831544315944),(977,105563317854232),(981,1031433178601111654),(993,1108014716520284262),(997,10872832132),(999,477431040806371332),(1002,26575978586),(1009,477431041611776016),(1014,125907840032812),(1018,26295833830209098598187012),(1019,8671001142324062609452),(1021,477429394827395076),(1029,69824827285529),(1031,1031427680909017132),(1032,10201342041),(1040,26575978593),(1052,125905424121958),(1056,292759267566755869),(1059,846776789799190556),(1064,1153052360450490412),(1067,12953460894),(1070,14496841860),(1072,436878303933120516),(1073,3911146642272665657389),(1074,3691421716),(1075,434212),(1076,963870380647784473),(1080,53329871085593),(1081,1153047410836316305),(1083,434196),(1086,396351403905458184),(1089,14362542169),(1091,29140413947945),(1093,106113140850784),(1100,106115691372688),(1101,1769619),(1104,129207985578148),(1106,122604070289518),(1107,35737349365785),(1110,12617949331),(1113,238715522013962265),(1115,1783461189653897241),(1116,1765446791144415257),(1117,128099816112168),(1124,11879653534),(1125,108314177724548),(1127,15235481796),(1128,1794264),(1129,125906699329699),(1131,106114751733918),(1135,405349258250928144),(1138,34088551882790),(1139,7932969247040450404496),(1142,6509994025),(1143,53329871052828),(1151,1859800),(1154,69825498636350),(1155,432390097535746064),(1160,125906363785385),(1162,127558718234787),(1165,52782598299676),(1166,27381153837),(1167,3837319124235667931153),(1168,3578961114515022086169),(1169,108312969625746),(1178,35667149065324635481489452),(1180,1044961022799323269),(1181,1794117),(1182,1254504710997364850692),(1186,87971199107081),(1188,3557138473),(1202,99516138307731),(1203,35738288889881),(1214,35737148137504),(1222,3691421732),(1242,4353868500592994476102),(1246,9076843043634604195911),(1249,30240126902313),(1254,860244157367992361),(1255,118209782366361),(1257,105009870544921),(1264,8523276314),(1265,11073413173),(1276,9445777897618387419198),(1278,125909316288644),(1279,1044961022799724708),(1280,4685950428515368550416),(1291,61029606965292),(1299,135805055565988),(1302,35737819275309),(1305,100065759404086),(1308,127558718431396),(1309,69825834000439),(1316,8006828286427220279392),(1318,2056408),(1321,4685936917165052977193),(1323,127558718095462),(1324,106114550341728),(1327,3911142141423495331870),(1328,8560050449808729768068),(1329,35738289020969),(1332,1053962173263904832),(1333,1053962173263806516),(1340,129208187396260),(1342,1053962173263822902),(1349,69823350677529),(1350,69826907463703),(1352,1053962173263708200),(1358,869298094457823328),(1360,25993897523213369436422148),(1363,4362461225),(1365,4362330137),(1368,6752080344761731047497),(1369,9224480051020600803506),(1372,69823350808617),(1374,468400752277372933),(1375,3246919713490326421521),(1376,396351403905458196),(1378,819750800968704165),(1381,3246811620502199762961),(1383,292758717542408217),(1385,64874877280281),(1387,468400752277348360),(1389,125907236061347),(1392,3837170491702391414819),(1393,982955825293259964260374749202),(1396,99517815881782),(1397,1153043564156158048),(1400,31435318265738591692202009),(1404,35736879570961),(1411,4362526773),(1416,436884901003075609),(1430,14094114912),(1433,69826371133527),(1435,69825297129527),(1443,3246811622151735681029),(1446,1031442526261944453),(1447,1769651),(1448,3556974611),(1456,3911142141423495331863),(1458,69823350890549),(1461,869299193499557984),(1464,38387232132428803246161937),(1465,33249297426088779860983830),(1466,292187098568775836954656432198),(1471,869299194304995488),(1478,1720389),(1479,589329584846879257896546533478),(1485,53330676359185),(1486,95668317397088),(1487,8560081976655387877385),(1489,15369314437),(1494,1787947745710120981),(1496,3800421132487614603289),(1503,1787958192144269316),(1512,1031430429688012966),(1516,3557007379),(1524,118210789040281),(1533,75566940555442764048277682),(1534,1053962173935091798),(1544,69825901109295),(1552,12148048019),(1565,999917328065290387),(1566,1053962173263577112),(1569,135805257162916),(1579,3557105699),(1581,3557007385),(1583,3837359656632313913361),(1587,127558718480580),(1591,15369412741),(1597,1351733),(1599,1761433),(1608,680091924392255496),(1609,3557138458),(1614,128657491853384),(1617,531454995149824019),(1619,463904850170945558),(1626,999917878962077879),(1630,571992890495311913),(1631,125908578615429),(1639,128658230165701),(1661,1071984266475348105),(1664,7268485587786221010961),(1675,7084364974253111541824),(1684,218256615219229),(1696,3800358068347996520473),(1697,35667149065308140994945062),(1709,4353827965996116385811),(1721,328789163828871193),(1734,128658230149331),(1740,968374536876777616),(1750,15369699461),(1753,531474789715075142),(1761,47832917008409),(1774,6107316266),(1787,30240126771225),(1795,463924643527991334),(1798,1031423832282701960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2471332 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa2c19a84ff00b5 0x4c22580210016 0x25a005c001007e 0x4c22687d30ada) (w 0x27fa007c001007e 0x234562842f0a4a 0x192c0f38093002a 0x161c048858f0516)) (q (w 0x401f80130896 0x3d41908b8e802b 0x33c0da840b085e 0x54007846703b6) (w 0x9f400087c70026 0xcac182860e801f 0x8600084670026 0x2a4011c1b50fa5))) (q (q (w 0x1f1c27f87cd009e 0x195c000400f801e 0x211c0408014804b 0x9e1d0827d07ca) (w 0x76c0b4814513c1 0x211c00a802f8742 0x9c1d0827d07ca 0xca42768b8e804f)) (q (w 0x6d4217801308ce 0x10e27f800104fa 0x17ec20b846f086d 0x1c2c53e87450de6) (w 0x93c2ed84fd05ca 0x195c22585b50596 0x10c3f086b10026 0x427f827d007e)))) (q (q (q (w 0x3c013827d002a 0x741b5400b8016 0x132449c823f03fa 0x1e62007c001007e) (w 0x20e2013c79b1476 0x40138043847e 0x11658880b4804f 0x12e0228ab90555)) (q (w 0x9c02584ff05bd 0x9e0058275004a 0x1e62021c0430001 0x12e021879b1242) (w 0x132402dc0910125 0x1960008587007e 0x10bc032820d0f35 0x12e0c7804b036a))) (q (q (w 0x112c04887c30599 0x42c3803f0026 0x12c02281b5085e 0x5640074045831e) (w 0x1e640d68178801f 0x3e27f800f0f36 0x112c0488a790599 0x12e000803f0026)) (q (w 0x24416684a3006d 0xbbc12780130896 0xfc3f9804b0412 0x3c567800109fe) (w 0x9d40138045004a 0x4c53c400b8016 0x12cc217400f8002 0x112c32580278126))))) (q (q (q (q (w 0x161c01f80130122 0x1d2c00040378002 0x122426d8358808b 0x84025c44d0fa6) (w 0x29aa010c7c7008a 0x52032c5790aee 0x1c02010c021008a 0x43446b810904da)) (q (w 0x136c0e981cb027a 0x1f0a022c0010ada 0x107c535842f0026 0x126c4688c7f0c52) (w 0x12c0008465165a 0x10bc02d40718f8e 0x13242c3803f008a 0x5ac04740458002))) (q (q (w 0x840388015008a 0x2c3b087c70cde 0x9a461087668043 0x132449c823f14c2) (w 0x11a022c001007e 0x248c570828f0186 0x15f448a84730412 0x401f801314ae)) (q (w 0x16d401785db09fa 0x2dc3b480450eba 0x1ce2017c76304aa 0x234c1b684db0492) (w 0x49c00088ad042e 0x13fc0394045889a 0x2c012802f008a 0x119409440458042)))) (q (q (q (w 0x940178045077e 0xbe00080210016 0x8401780430029 0x79c1278528802b) (w 0x9542c380130122 0xfc3d187650ec6 0x97c1b4402f8002 0x432b8020808b)) (q (w 0x16e03f879a808f 0x16c0218cbd034d 0x1fc3ee40438086 0x7b400040438086) (w 0x5401780470086 0x1042021c0210016 0xd441a7842f169a 0x24401b80930c6e))) (q (q (w 0x42c3803f0026 0x8400a802f0086 0x116c130400b8016 0x93c4de40158002) (w 0x16d420b82ef0872 0x1f343a28209009e 0x9343b0803f0bee 0x1e5c22d80010026)) (q (w 0x15e40574015802a 0x4c04940218866 0xfc21783f70bc2 0x116c00087d30a12) (w 0x3d4163402f8006 0x78403d80570e7a 0xe001802f08ca 0x4c22580650d05)))))) (q (q (q (q (q (w 0xc1ea8001007e 0xe005845b002a 0x112c0488065004d 0x422d803f0026) (w 0x1f243b0801d057e 0x9e0ca852c802b 0x43c26d8cbf027d 0x244049842f0912)) (q (w 0x422d803f0026 0x1f2400a800d057e 0x215a001c00b0006 0xa7c49180690222) (w 0x17dc19487450456 0x119c009845b0ad2 0x18f427f83e70002 0x41a683d1010a))) (q (q (w 0x5611f8000801b 0x2017c5bd0001 0x159400040438ac6 0x15e2c28000808f) (w 0x202dc5830001 0x108c00040698afe 0x1d62bd800080e3 0x107203dc41f0001)) (q (w 0x8d40004085800a 0x2461248000811f 0x204bc2410001 0x1604000409d845e) (w 0x28e00288ba8143 0x2052c6870001 0x289c00040a99272 0x2d600286f8815f)))) (q (q (q (w 0x205bcc430001 0x1fb400040c598ce 0x3463fb8000819f 0x2069cbd10001) (w 0x32fc00040d5999e 0x3961b2800081b3 0x2076c2f70001 0x1e0c00040f3922a)) (q (w 0x40e6c6800081eb 0x2084cdad0001 0x1534000410d94f2 0x4464398000821f) (w 0x2091cadb0001 0xcbc000412797f6 0x4ae25780008253 0x24d2096ce0d0001))) (q (q (w 0x24440004131800a 0x4f610c8000826f 0x20a1cc6f0001 0x17dc00041458f56) (w 0x4e009800082d3 0x20b8c55f0001 0x1ccc000403f807e 0x61e156800082eb)) (q (w 0x20c5c6c90001 0x1d4c00040838106 0x6565d180008327 0x20cdc5010001) (w 0x1450b41bd93fe 0x71e28a80008383 0x15120e4c4850001 0x2b400041cb800a))))) (q (q (q (q (w 0x7761308000815b 0x20f3c0050da1 0x8cc00041e98dd2 0x7d628d800083db) (w 0x20feca390001 0x1c9c0004201848e 0x83e1228000841b 0x210bc2170001)) (q (w 0x8ec0004219901e 0x87e1128000843b 0x2112c4ef0001 0x60c00041af835e) (w 0x89e45080008307 0x2008c0110001 0x77c000402d805a 0x8be1d8800083bf))) (q (q (w 0x2ca119c44b0001 0x19440004005800a 0x64fe80008167 0x13d4228810712c9) (w 0x34001417582ea 0xd3401b400d8016 0x360058003001a 0x8d603880910141)) (q (w 0xd3422d81dd0161 0x13fc588818c83bb 0x8ee3d181dd04fa 0xbbc33483b70fe5) (w 0x494049824f0bc2 0x5a426c8209085e 0x116c20981dd092a 0xfc00982350c7a)))) (q (q (q (w 0x24e012823b0f46 0x81c007859b0579 0xfc04782730b72 0x3e0128013069a) (w 0x10bc3e180170289 0x24c05989cf02ea 0x8cc11a800f0826 0xd3422d803f0026)) (q (w 0x4e06a805a801f 0x341a6800f006d 0x5a2001c00b0006 0x13da001c00318f6) (w 0x114427081510a4a 0x2e209857911a2 0x2bc2006c9c30eb9 0xf04228400f8b6a))) (q (q (w 0xde0388164804b 0x44c61d802701b9 0x961aa8489004a 0x151a013c20f066d) (w 0xf1c003403f8296 0x1f1a003c33d0f32 0x3e43cc404b8096 0xfbc0e1813e8127)) (q (w 0x1ba059c109092a 0x3d41b640f989fe 0x1b603680f5915a 0x1e5a062c0c50931) (w 0x49600187c7010e 0x126431982010825 0x18d40218ab2828b 0x21c40cc41698c5a))))))) (q (q (q (q (q (q (w 0x215c14b809a82eb 0x42c2c782768387 0x42e00183d50012 0x7765ec84b506b9) (w 0x1dba01ac03503f1 0x17c15141f998b6 0x1c4169806b0862 0x1bc087821d05b2)) (q (w 0x1f1a100c0030662 0x2103c4ff0102 0x24f403480c3006e 0x824110821106ba) (w 0x80419e887106b6 0x30e27f8207005e 0x239412789e30541 0xf944238b7f075e))) (q (q (w 0x8ce198802f03a6 0xd6c063822110c1 0x1bc063c35d1926 0x30c103833d0466) (w 0x21c400640c389fe 0x361f288470772 0x494006817500dd 0x211a006c0c309fe)) (q (w 0x81e1f2806f0772 0x81c4438c7f0125 0x34061804b067a 0x18d4473400d89fe) (w 0xac439e81290152 0xec3e68ab10fa6 0xbc19881710c8a 0xf467d40938006)))) (q (q (q (w 0x294113807100be 0x2a6001821d021e 0x372061c8710ed1 0x103c089801702a2) (w 0xdc24c807b1196 0xd6c10482270912 0x110c3b74017867a 0x30c5588171002e)) (q (w 0xbc19883f90152 0xc00680090126 0x13c406e401789fe 0x940898c3b02d2) (w 0x5943e5807b1196 0x196c244803b006e 0x11c0fa40258006 0x26c6cc819c8127))) (q (q (w 0x1ac27a845f1132 0x87c16c85d30182 0xd4c0f681df01a2 0x196c0128047808e) (w 0x1202054c06f0912 0x2ccc2848c5f0bc6 0x52405487d30852 0x19143e6824d0ec2)) (q (w 0x2a627f832b0006 0x10f42c4853307ed 0x8dc001804f001e 0x1e5c2db80a90596) (w 0xc3e68761049a 0x122419580468153 0x9607c80250cb6 0x33c06888d108ad))))) (q (q (q (q (w 0x3e4195803710ba 0x13fc006802509c2 0x9400b8174804b 0x9600b800d0152) (w 0xc3e68ab10fa5 0x2a627f80d6808f 0x18844828b710471 0x176c2f2835b0e16)) (q (w 0x85459984c709f2 0x16dc322879f102e 0x252422a40c38006 0x30c001803b1562) (w 0xc01d8be9008e 0x5c00680250152 0x11ac30e82a6801b 0x21c00140178006))) (q (q (w 0x13fc0068262804b 0xf0c12e8378808f 0x47422781b90fc6 0x4438b872908de) (w 0x2b4c27c85db0e16 0x1f342d487610686 0x494001863f0b1e 0x11c408800d0f8e)) (q (w 0x30e19e80c68153 0x302054c0a9008e 0xbc198840b07f2 0xe4c29b8c908183) (w 0xdc20b88cb087a 0x13c165824f02ca 0x16a42c780c10f2e 0x11c40887cd0ec2)))) (q (q (q (w 0x3405484d307aa 0x3040ba40378006 0xdc00683d50b1e 0xde27f80a9008e) (w 0x102c307859d00b9 0xc2c7802f0662 0x722023c1d3024a 0x7ec2e780bf00ea)) (q (w 0xf5c03582d905ae 0x163c1958409032e 0x11c061806f03a6 0x106c2f4404789fe) (w 0xc36681810e56 0x34023803680d7 0x242c78094808f 0xdc023800307aa))) (q (q (w 0x2264100400d801a 0x11ec017829103c6 0x13aa01bc4670256 0x89c02e40478a06) (w 0x2a604e81bc812b 0x73a011c00d0045 0xcac00684670112 0x11ec33a87e08113)) (q (w 0x39c095886506ba 0x2fe23387690f3e 0x11bc21e80410149 0x119c087812b082e) (w 0x13641578cb48183 0x37dc27e87990382 0x2fc2d480c10eba 0xc044800d0076)))))) (q (q (q (q (q (w 0x3062d480c0817f 0x3405f88170f4a 0x30f205fc0030046 0x99427582270a32) (w 0x1d74017820d043a 0xec05f83751106 0xc195800d08ce 0x12242e68202817f)) (q (w 0x102c150805d081e 0x24307818b097a 0xbc087820d043a 0x176001832b0076) (w 0x137402e84c1000d 0x47c233863f0076 0x102a003c00303c2 0x874004860f012a))) (q (q (w 0x78400387a5005e 0x119c011832b017e 0x297a003c003001a 0xfdc33484e5030a) (w 0x18fc2ed860f0bc2 0x8ac54e40238006 0x340da405d844a 0xbc1988022812b)) (q (w 0x3423380950f4a 0x3043cb4007800e 0xf2011c0030f9a 0x1c4113805f04e2) (w 0x183c23d80958006 0xbc087812b043a 0x2fe195800d08ce 0x1e7c2a784fd0169)))) (q (q (q (w 0x220c0118089017e 0xc0068007093a 0x14e430f835c8047 0xc3b187e101ce) (w 0x2fe62d87688113 0x193c289866505d1 0x1f343b087c70852 0xc24e88830c7e)) (q (w 0x84407586fe8183 0x31e2ed898d10ca 0x143c06380890dfd 0x176c30785e10cce) (w 0xc233863f0182 0x34017833100ba 0x1bfc07381dc80bb 0x10a42ed80899b66))) (q (q (w 0x1743cb879f0eba 0x1274441863f001a 0x8e0018023000e 0x11ec150807705a9) (w 0x2410e829d04ca 0x119c017812b006e 0x4c2004c0030656 0x132c2db863f1b66)) (q (w 0xc004879f0852 0x2dac1d781048013 0xde00187970662 0xebc001863f13f1) (w 0x119c017833116d6 0x19dc3a4805680bb 0x2264190860b082e 0x11bc23d8a49086a))))) (q (q (q (q (w 0x156428185470a96 0x10a46d980c70f32 0x1742db879f0996 0x119c00481e10c7e) (w 0x1c0118003006e 0x11c3354007801a 0x2632d863f0076 0x229427540238006)) (q (w 0xc31f84fd0382 0x196c01183af039e 0x9f401d832b024a 0xc0068467000e) (w 0x96400487c6806f 0x16ac0ff40098006 0x37c55040478006 0x76c5a3817b025e))) (q (q (w 0x2443e8047033e 0xdc165825904a6 0x9343b0804f08ce 0x16ac00687cd0fa6) (w 0x1ad2004c003000e 0x2b0456581c10c3e 0x73c07384fd06ba 0xcac1dd8023075e)) (q (w 0x343b4881708ce 0x2400385ab0c7e 0x70413d40238006 0x102c27e819f037e) (w 0xcac10283af039e 0x1c006800308ce 0x28ca01bc0230012 0xde00480370772)))) (q (q (q (w 0x2264334847b0071 0xe623383af07a6 0x39c0bd819f008d 0x140c65a4047809e) (w 0x11c0e0848f0cce 0xe40e784fd03f2 0x18fc01d84670656 0x1c00680230006)) (q (w 0x220a011c0370012 0x25240068023036a 0xba2004c0070012 0x119c19586130bc2) (w 0x36cc48d40238006 0xa0c2378023006f 0x1f342148761001a 0x127444180070c7e))) (q (q (w 0x53a023c0030012 0x1f3c3858b470e0e 0x36cc02382d10bb6 0x11bc01182cb04a6) (w 0x1d84214804f0506 0x16ac31f800d0f9a 0x2424e8883000e 0xe40e740238006)) (q (w 0x32201cc4670656 0x1c3434d4047801a 0xe9c6948511094a 0x171433486670ed2) (w 0x2d409881c10a9e 0x16ac31f804709fa 0x2424e8883000e 0x8c4a480030046)))))))) (q (q (q (q (q (q (q (w 0xa4c0924009800e 0x211a011c27d08ce 0xe40e7833d139a 0x1bc1f284670656) (w 0xc31f80230006 0xe613e81248047 0x170423281030929 0x8e01184fd016a)) (q (w 0x159c1d7824f0ced 0xe463f87d3020a 0xa3201cc0030f9a 0x9641e6830d009a) (w 0x252401c40478006 0x24003800d0046 0x65c23d85ea800f 0x19421982a903ca))) (q (q (w 0xc01d82fe8013 0x2dcc1d7820a8047 0x10a407d864f0a26 0xd43e380230fa6) (w 0xbc198826500ca 0x1e5c12687610b52 0x1c219863f0f9a 0x1a201ac003001a)) (q (w 0x70c28e85c90c5a 0x83410e847b032e 0xe6219802f0256 0xd41318df70f31) (w 0x3400380390eba 0xf5462d81ce809b 0xcac01c875d009a 0xd400680070866)))) (q (q (q (w 0x13605b85c88073 0xa541138c9d0296 0x19844c682090442 0xcec198843304ca) (w 0x11ec008405d8006 0x1743f04011832e 0x17600680070ed2 0x2ff40a585790099)) (q (w 0x24f2026c023044e 0x2efc395817d023a 0x18fc02684291ab6 0x844110835d0b52) (w 0xd6c10480231106 0x10cc017833104ca 0x5f40c4404d8006 0x1d8c2148b5100df))) (q (q (w 0x8c441804d0fce 0xd6c10882210c7e 0x42026c003067a 0x74400140118866) (w 0x136008804c816f 0x1a8c61e893b00a1 0x38c2148691044e 0x82411082110ede)) (q (w 0x16a44c68df710ca 0x8841f040c18006 0xd741b0861f067e 0x1f9c5a880e70852) (w 0x18fc2d480c10ec6 0x17402682ff0006 0xe401a80b70076 0x1c219802f04ca))))) (q (q (q (q (w 0x7640018331001a 0x1ba026c007001a 0x21dc43380e90422 0x8c3d2842916a2) (w 0x1e7c3ae80b70c7e 0x1343ae8c5b0006 0x3400380350072 0xc0c28f80648047)) (q (w 0x3bc6a087d30cbe 0x1d843e382591762 0x7e201ac0030f9a 0xbfc12c855b1c0e) (w 0x38c3b4876300d6 0xcf4433835d01ce 0xc219803b03ae 0x8c21980351292))) (q (q (w 0x94201ac00d000e 0x17842d9801714b2 0xa0c23786130073 0xcac17f87d30852) (w 0xc3e684330076 0xaa45758008809b 0x5a004c1db0866 0x1642a585e10a06)) (q (w 0x1f4c0ed87cd0866 0x10a4141846f0012 0x2dc2d580090fa6 0x1d843e6800d000e) (w 0x5ac01840098006 0xf5421985bf0b66 0x5c2f086128063 0x1f3421980310a06)))) (q (q (q (w 0x1a7437880848063 0xc4181871315ae 0xb44300828308de 0x2417f87d30852) (w 0x1f343b0804f009a 0x2dc01185ab0076 0x1c006803507aa 0xcac0e740098006)) (q (w 0x8c1ea84331292 0x240038035001a 0x7e42a7817e8063 0x2d441b082ff09fa) (w 0x4a026c00301ce 0x16fc22e859d0c5a 0x3341cd401387aa 0x140c00b84ad03de))) (q (q (w 0x86c07184290026 0x219c43b81f90412 0x2fc02682ff067a 0x841b784330076) (w 0xc05b8c570c7e 0x9f445981988027 0xd400480310026 0x2600680070046)) (q (w 0x4e198801116d5 0xebc30e84830b7d 0xb041b983791c0e 0x16a431f84290996) (w 0x4e42df40218006 0x843e982a909ba 0x4c3cb825901de 0xc3e387cd0866)))))) (q (q (q (q (q (w 0xae444d87228047 0x2a442ce8577045e 0x10cc232803f09e6 0xcb2018c01303c2) (w 0xd63308c9d0086 0x10e02185770659 0x26c01a802117fa 0x1474428847b08ee)) (q (w 0x17842df814b0552 0xd600182590302 0x11dc53e80430135 0x184c0a5851d08f6) (w 0x132c00b40438b7e 0xa9428182a90fce 0x1f8419580430bc2 0x7842198031006a))) (q (q (w 0x340407e403182e6 0x140c12e80af095a 0x170c10482210422 0x15dc4c685bf0042) (w 0x2a4421484cb0b3a 0x1194279803f0f4a 0x10cc31f803b05fe 0x16dc4e1879f03c2)) (q (w 0x4c01881730006 0x4c01882dd0046 0x3400480070046 0x4c0f0810a8027) (w 0x1e00680070012 0x3d2004cb750005 0x3627f80070742 0x71c00080450141)))) (q (q (q (w 0x1b40418015005e 0x211a009c003000e 0x1c1d083e5004a 0x8e27f800d0043) (w 0xc640583a30f49 0x444307809500ad 0xcc40038015006b 0x8c233803f805e)) (q (w 0x10c018875c8087 0xcc401a40318046 0xc43cc8015005e 0x4c0118467000e) (w 0x294c3238b608063 0xc201ac047194e 0x18d410c40218042 0x11dc03b803300b6))) (q (q (w 0x22c195861305b2 0x1c107839f08ce 0xc40c085e10046 0x3dc34f40338006) (w 0x1da46518ae3061a 0xd400182590c8a 0x13f448e87d50e16 0x6042f285e30066)) (q (w 0x8401885ab0046 0x136425c40338006 0x199c3f381170a06 0x4c40e084290306) (w 0xec1cf832b09fa 0xc42d58645000e 0xcc23387e10042 0x1a7a01ac0030046))))) (q (q (q (q (w 0x5840bd8acb0342 0x13f412b8253123a 0x1d8c01a82cb0bb6 0x840198a330fc2) (w 0x8600180310b56 0x11940a1808f10b9 0x84018c0070322 0x79440b40218046)) (q (w 0xde41be83af01f6 0x9941a1824f0cc2 0x1da405180d30662 0x163c31f80070f3e) (w 0xb41b440338006 0x4414f808d00be 0x540178331025a 0x3ec1164011800e))) (q (q (w 0x16a431f84291b86 0xbfc3d2402d8006 0xcc008875d005a 0xec2c7800d016e) (w 0xc04380030042 0x1e6427f8010801b 0x84003835700e6 0x13fc05d4033801a)) (q (w 0xd601080070b1e 0x1a3c0e5870501fd 0x170a021c5db09fa 0xe43f04045815e) (w 0xec17f87e70b1e 0x16a01cc0030042 0x1242022c0450c5a 0x11e010858f07b2)))) (q (q (q (w 0x46c2098ae901b9 0x23c04880e502aa 0x16fc022814b0a3a 0x105c2378039008e) (w 0x1f9c21486010506 0x163c05d803505fe 0x16a401080070076 0x1f845198763009e)) (q (w 0x360018033001a 0x16ec09340138026 0xd8c205801b092e 0x12403080b90826) (w 0xff40478091042e 0x18340c884651116 0x9f421981e1000e 0x84011800d0026))) (q (q (w 0x4e00383d1001b 0x2eb40af401b89fe 0x1f540fb81490043 0xfc3cf84fd0bb6) (w 0x1da41ba83e308ce 0x1c006834d03d2 0x8e00186450036 0x6d2019c01b08cd)) (q (w 0x51c06d40358036 0x159c70386c5151a 0xb2c3b7891d00fa 0xd427e813b06de) (w 0xd340f48645007e 0x1c01185a9001a 0xe600180130066 0x19143b780210fa9))))))) (q (q (q (q (q (q (w 0x2e3448f40218006 0x10a42ac827f1402 0x93c12b82530042 0x13f42ed80350072) (w 0x7a401f813b0c8a 0x8c2d48013069a 0xc0068033000e 0x1d430b401386e2)) (q (w 0x6c24a84991492 0xc840068007066e 0xcdc04787490826 0xf541c5801b0866) (w 0x1c006834d09a6 0x50c003400d8006 0x4c00d8011001a 0x1c00d8030800f))) (q (q (w 0xc9c22c871c800f 0xc017812b021e 0x1c4388274801b 0x1f3402a87f28023) (w 0x178c0804013800e 0x2cdc3cb818103e6 0x4c2db805502ce 0x6e00380030f46)) (q (w 0x1c3ee80250f35 0x14c4008800d0036 0x6d4006c0070f46 0x105c02086008023) (w 0x6e001810f014a 0x176c3ee8df70311 0x10a400d827500aa 0x16a432280110d16)))) (q (q (q (w 0x1e8c00683750026 0x1f22008c003000e 0xc3ee879b0626 0xef43274021800e) (w 0x1a2c214802102ce 0xdd40098011036a 0x1c00187a3001a 0x11f4046803c801b)) (q (w 0xc9c03d82270c1e 0xbc095810f043a 0x21c43e440118006 0x8e03f8021800e) (w 0x452018c007034d 0x4401880550376 0x1c3d185310046 0x18045cf8e068047))) (q (q (w 0x103c2a982670d16 0x24c20b807100d2 0x43c106821d064e 0xbc00985a90076) (w 0x222019c0070006 0x176c0da868b0852 0x191400980330f92 0xd6003800306ea)) (q (w 0x9ac1878a010901 0x176c0da868b0852 0x3401980351822 0x8c1ba86450026) (w 0xce00380030f46 0x246a01ac1310005 0x143c01a80398086 0x10a42ac86010506))))) (q (q (q (q (w 0x1e6c02781b50d16 0xdd432280130b52 0x79a01ac0070006 0xa41478ad712fa) (w 0x2afc18881b71ab6 0x18041418511120e 0x6d434584290ab2 0x1546088797009e)) (q (w 0x4c2d48033006a 0x1e8c322802306ea 0x360038003001a 0x1c09b80810fb9) (w 0x1c00681a709fe 0x13fc03f818e8047 0xb12011c00d0046 0x1a42a98137036a))) (q (q (w 0xbc0018007002a 0x1c011800d0f46 0x6d42a787f88053 0x340c784fd016a) (w 0xc00380230fe6 0xa0c6d980388067 0x6d43fc84290c02 0xa43cd804f0066)) (q (w 0xdd432287f30b52 0x1c00187a30046 0x3406581c48053 0x1e8c014801d0046) (w 0x84c1f84033800e 0x138c37f81ad12ce 0xcc2ed805701aa 0x5401487a30046)))) (q (q (q (w 0x1c006819b005e 0x34545818e8067 0x3600380290f46 0xc3cf80a70f49) (w 0x19140da8ab9006b 0xc3d183750bb6 0xcc006816d000e 0x1c01487a30046)) (q (w 0x5440a584f6801b 0x18b431980010016 0x24c034807101aa 0xbc10e810f021a) (w 0x105c0e44023801a 0xbfc027868b0c02 0x16ac3e4803b0026 0x8c3cd818f031a))) (q (q (w 0xc0038765001a 0xbfc1d6860e8047 0x1fcc2a984ff0946 0x8c00680690076) (w 0xc193821d005e 0xc60188029800e 0x1c3b28c5b0f91 0x83c09181448067)) (q (w 0x10a400784170066 0x4641ba87f30ff2 0x1d9400680310946 0x1c014879b0046) (w 0x2c06a40238006 0x3cc02b800b80e2 0x66c00a8029801a 0xbc00387650042)))))) (q (q (q (q (q (w 0x13fc0038023031a 0x23240d981328043 0x10d42378617063e 0x16a425180c5082e) (w 0xec17f87f90852 0xbc00380030fe6 0x1c006876506ea 0x1e6c4a487c88063)) (q (w 0x4f402d4033800e 0xcc24c8633091a 0xc43cd800f082e 0xec17f87f90852) (w 0x8c01083750fe6 0x1c001800d0eca 0x1c0ac836c8063 0x24420984988067))) (q (q (w 0x3c20b8033011e 0x316c3e481370f36 0x10a401687dd0062 0xdd43f982ff0ff2) (w 0x3401084a30076 0xc00380230eca 0x16742bb8652801f 0x434049800a8043)) (q (w 0x34017821d021e 0x134c4e9838c8017 0x13c09780f1024a 0x6ec00587970026) (w 0x3402a801d09aa 0x23bc3ae4023801e 0x2e01187610016 0x6e00185a90035)))) (q (q (q (w 0x7c457c8aab120d 0x6c3cb804f0506 0x10a42d4800f00aa 0x3401d82ff0d16) (w 0x1c001800b0026 0x18fc2a781888027 0x1da43b780030852 0xec05b82ff0026)) (q (w 0x2e001800d0016 0x10a4098401389fe 0x1f3408c87d30037 0x18fc00684a30a0a) (w 0x259c1d784fd0026 0xc007800b00aa 0x13f40984023800e 0x16a4016c76f0852))) (q (q (w 0x3425187690232 0x8c00580130c7e 0x3a005c0070006 0x1d82009c00b029a) (w 0x4e009800b0186 0x176c01d81cd0f99 0x4c31f800d049a 0xda011c0030016)) (q (w 0x1da417f876f0852 0x8c02a803b016e 0x2c31f800f001a 0x22011c0030026) (w 0x172421485e10a06 0x16a43e980190b86 0x1f3408c8265075e 0x1e5c01784a312ce))))) (q (q (q (q (w 0x9d44be830309a6 0x1540d688a7049a 0x2c009863f001a 0x1c0018023001e) (w 0x240a987608013 0x63c004c00b0046 0xbc0cd80288017 0x25f40588009002a)) (q (w 0x3c00e81bb0016 0x5412140138012 0x48200cc009001e 0x25f45cd800f0352) (w 0x13e42ed80190eba 0x13fc009800b001e 0x6604c87e08027 0x1f9a00ec099001d))) (q (q (w 0x8e001863f014e 0x64011827d0039 0x176c0da827d026e 0x2c009800d016e) (w 0xd200cc00f0012 0x131200ec0030c7e 0x2a9c0fb87fb0fea 0x2be44be85db102e)) (q (w 0x2472011c0030c7e 0x1b7c1a582c91bba 0x22dc45c869f0d2a 0x13c6b981f115ae) (w 0x1c4c57c81a50046 0x16dc00e830b12fa 0x2dc0da85db0032 0x3c0058013001a)))) (q (q (q (w 0x153c05a40198006 0xcdc434815d0fce 0x13f401d82ff041e 0x64009800d0012) (w 0x237a00ec003001e 0xc1c18784fd1556 0x6400e81ad07e2 0xbfc0164019801e)) (q (w 0x1da42d4800d0076 0x64009863f0016 0x18fc01b400b8006 0xec17f876f0852) (w 0x4c0058769001a 0x1f8a00ec0030032 0x5e451681a30362 0x22011c4fd0bb6))) (q (q (w 0xbb400b4009826e 0x298c0d1884100ce 0x1d8c004875d12fa 0x1dbc00e84fd0046) (w 0x176c01d876905fe 0x64009800d0016 0x4c05b8003001e 0x2e08f8009801a)) (q (w 0x113428485590fb9 0x243f98c7f0ff2 0x1e62006c0070006 0x1e5c5b2800508aa) (w 0xc00480110076 0x1c298800d00fe 0x31fc3718130800b 0x7f453484e30fe6))))))))) (q (q (q (q (q (q (w 0xc10e802f021a 0x1fcc2d48009000e 0x6f2006c0070006 0x23444c680010412) (w 0x136c1c480d9097a 0xec24e85710912 0x3e00180070012 0x21941108d5b10c1)) (q (w 0x251421c4011931a 0x105c4658135020e 0x3140ca885d0326 0x443ee84d3015a) (w 0x5bc00787f90852 0x243cd87f30b52 0x3427f8003000e 0x1f243cd816f005e))) (q (q (w 0x360048007000a 0x3542ce85770571 0x12f44688497081e 0x15c424484db01b2) (w 0x3e00180090076 0x11543e98b070fcd 0x4600480030076 0x243cf877b02b5)) (q (w 0x10a44da81308027 0x18fc00880130b52 0x340028003001e 0x4054840e8023) (w 0x36425e88d1092e 0xec2b8848909b6 0x22009c0030012 0x17c42d64017847a)))) (q (q (q (w 0x88403140198012 0x76005843900a2 0x1a9400e802b0109 0x10a4410801d8dde) (w 0x4c00b85a90032 0x176c27c8141005e 0x4e00380090006 0x1e6400e84290981)) (q (w 0x16dc3cf88631042 0x13e42ed80130f2e 0x1400580030076 0x205a002c00d0022) (w 0x2426884c718fe 0x1c03c4005800a 0x4647687cc801b 0x1f4c5f4804b001d))) (q (q (w 0x23bc00180090076 0x18fc098400f800a 0x26d400184290b56 0x4431f800f0852) (w 0x3e27f8003000a 0x1c00480ab04e9 0x4e185801e8023 0x1f8c21482571a85)) (q (w 0x6a400987cd0022 0x298c5cd84f90bb6 0x9f40c6803b12fa 0x1c001863f0b56) (w 0x3e002800f09fe 0x2fa41e282590451 0x131c01d88170f9a 0x24001800b09a2))))) (q (q (q (q (w 0x6ba002c00f000a 0x1e6c04181c71a2e 0x3e0018009000e 0x3c01381ab03a9) (w 0x6bc12f80a08023 0x71c00a802f0002 0x600180090106 0x3c14086270021)) (q (w 0x1400084ff000a 0x2ba2006c00d001f 0xe9410c8087030e 0x31fc3f340118006) (w 0x82402983370852 0xbb41438abd0b22 0x243f181f104ae 0x88c352800b0006))) (q (q (w 0x176c5cd8a631042 0xc2c4be81a909f2 0xc2d5863f0022 0x14007800d09fe) (w 0x6f406a88ce800b 0x141fe8465044e 0x25c30a400d8012 0x14232879b013a)) (q (w 0x32007c0070012 0x1e6c007800d805e 0x1234059400f800e 0x142328c7f165a) (w 0x4e1b780118012 0x77200ac025001d 0x143c05e813101d6 0x11bc28180210a92)))) (q (q (q (w 0x11fc21a85c10d12 0x126c24a841701aa 0x141fe863f08ca 0x2400184290996) (w 0x2fa43fc8c57002f 0xec3f980150fba 0x1c3e4800f0b56 0x2172007c0030012)) (q (w 0x1194006809d012e 0x1f2a006c009000a 0x119444d801703d6 0x11940848009000a) (w 0x1e642608009000a 0x1e5c2db879f0026 0xc005803b001a 0x12ac078813e8017))) (q (q (w 0x1f343e984cb0852 0x6d4005827d0c7e 0x119424a847f0212 0x360018009000a) (w 0x2e742fe85ff0a85 0x119410f81f50572 0x137a009c009000a 0x4c00185ab01c2)) (q (w 0x1f2c06a800d0022 0x293424d8b4f11fe 0x3c232889b0212 0x14005827d07fa) (w 0x6c3f3400b8012 0x55c3cd400d8006 0x6003800b0002 0x2c01380870fb9)))))) (q (q (q (w 0x622007c0070006 0x3b4265842902b2 0x31fc44d8b4f0ff2 0x2c31f84650bb6) (w 0xc003800f000a 0x400387f30012 0x19a427e81c0800f 0x18fc00284650cf6)) (q (w 0xedc00180090016 0x40038ab9000e 0x9400687e0801f 0x42d5863f09fa) (w 0xbfc232867b004e 0x3c002800b0076 0x27a006c0090006 0x5dc0c08259145a))) (q (q (w 0xc18585ab07d2 0x13cc0b18a7c8023 0x18341fe84650946 0x241d7819f000a) (w 0x134c1048230800b 0x44002834d066e 0x2c4be83e90bb6 0xc000830b0b56)) (w 0x3800f001a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h28 h29 h30 h33 h56 h58 h60 h62 h64 h74 h92 h93 h100 h106 h120 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u61 := (R u62 (R u57 (R u29 Z3112 29) 57) 62)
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
  have u54 := (R (R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u46 := (R (R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u38 := (R u54 (R u46 (R u37 Z1913 37) 46) 54)
  have u110 := (R u46 Z2329 46)
  have u118 := (R u54 Z2753 54)
  have good : Claims4 f s2471332 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4078,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u65 Z851 65),Z1652,(R u120 Z2892 120)⟩,⟨(R u7 Z314 7),Z973,(R u57 Z2076 57),Z3263⟩,⟨(R Z514 u3 3),Z1177,(R u46 (R (R Z2351 u38 38) u42 42) 46),Z3668⟩,⟨(R u7 Z722 7),Z1381,(R Z2591 u122 122),Z3965⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4116,(R u1 Z37 1),(R u1 Z37 1)⟩,Z881,(R u106 Z1756 106),(R u57 Z2928 57)⟩,⟨(R u7 Z340 7),(R Z1018 u92 92),Z2183,Z3351⟩,⟨Z547,(R u120 Z1217 120),Z2415,Z3769⟩,⟨Z759,Z1538,Z2647,Z3988⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,Z906,(R u37 Z1880 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨Z386,(R (R Z1075 u69 69) u93 93),Z2222,Z3425⟩,⟨(R Z597 u92 92),(R u57 Z1245 57),Z2478,Z3902⟩,⟨Z780,Z1563,Z2700,Z4011⟩⟩,⟨⟨(R Z190 u100 100),(R Z940 u3 3),(R u37 (R u7 Z1971 7) 37),(R (R Z3155 u93 93) u126 126)⟩,⟨Z443,(R u7 Z1137 7),(R (R Z2274 u100 100) u124 124),Z3524⟩,⟨(R u46 Z665 46),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u121 Z2516 121),Z3942⟩,⟨Z803,(R Z1603 u93 93),Z2806,(R Z4038 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4088,(R u65 Z19 65),(R u65 Z19 65)⟩,Z864,Z1656,(R u120 Z2903 120)⟩,⟨(R u71 Z319 71),(R Z993 u148 148),(R u121 (R u106 Z2093 106) 121),(R u120 Z3310 120)⟩,⟨Z523,Z1187,Z2388,Z3697⟩,⟨(R u71 Z733 71),(R Z1388 u92 92),Z2613,Z3970⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4120,(R u1 Z44 1),(R u1 Z44 1)⟩,Z889,Z1773,(R u121 Z2937 121)⟩,⟨(R u7 Z344 7),(R Z1022 u92 92),(R Z2193 u171 171),Z3373⟩,⟨Z557,Z1222,Z2427,Z3820⟩,⟨Z768,(R (R Z1549 u93 93) u126 126),(R u60 Z2655 60),Z3993⟩⟩,⟨⟨Z158,Z910,(R u101 Z1891 101),(R u57 Z3012 57)⟩,⟨(R u1 Z395 1),(R u54 Z1083 54),Z2230,Z3445⟩,⟨(R u29 Z609 29),(R u57 (R u29 Z1253 29) 57),(R Z2483 u110 110),Z3914⟩,⟨Z788,(R u29 Z1568 29),(R u37 Z2712 37),Z4019⟩⟩,⟨⟨Z285,Z947,(R u101 (R u71 Z1997 71) 101),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨Z454,(R u7 Z1146 7),(R u46 (R u37 Z2285 37) 46),Z3550⟩,⟨(R (R Z701 u74 74) u110 110),(R (R (R Z1338 u74 74) u92 92) u122 122),(R u121 Z2529 121),(R Z3948 u100 100)⟩,⟨Z808,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2830 u56 56),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4102,(R u65 Z25 65),(R u65 Z25 65)⟩,Z869,(R u101 (R u65 Z1698 65) 101),(R u120 (R Z2908 u118 118) 120)⟩,⟨(R u71 Z327 71),Z997,(R u121 Z2106 121),Z3319⟩,⟨Z531,Z1199,Z2401,Z3742⟩,⟨(R u71 Z742 71),(R Z1392 u92 92),(R Z2619 u179 179),Z3975⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4130,(R u65 Z67 65),(R u65 Z67 65)⟩,Z895,(R Z1814 u100 100),(R u121 Z2941 121)⟩,⟨(R u71 Z363 71),(R u29 Z1032 29),Z2203,Z3386⟩,⟨(R (R Z572 u28 28) u140 140),(R u120 Z1226 120),Z2435,Z3824⟩,⟨Z772,(R u29 Z1554 29),(R u60 Z2662 60),Z4000⟩⟩,⟨⟨(R Z162 u3 3),Z919,(R u101 Z1898 101),(R u121 Z3036 121)⟩,⟨(R u1 Z402 1),Z1113,(R u60 Z2240 60),Z3488⟩,⟨Z632,(R u121 Z1271 121),(R Z2487 u110 110),Z3924⟩,⟨Z795,Z1584,(R u101 Z2745 101),Z4024⟩⟩,⟨⟨Z290,Z954,Z2029,Z3251⟩,⟨Z493,(R u71 Z1161 71),(R u101 Z2317 101),Z3641⟩,⟨Z705,Z1353,(R u54 Z2548 54),Z3953⟩,⟨(R u1 Z819 1),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2837 120),Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4107 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,Z877,Z1728,(R u57 Z2920 57)⟩,⟨(R u71 Z332 71),Z1008,(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),Z3324⟩,⟨Z541,Z1210,Z2409,Z3753⟩,⟨(R u71 Z749 71),(R (R (R (R u29 Z1471 29) u30 30) u61 61) u157 157),Z2643,Z3982⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4142,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z902,(R Z1842 u164 164),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u71 Z367 71),Z1056,Z2218,Z3413⟩,⟨(R (R Z593 u74 74) u92 92),Z1235,(R (R Z2460 u64 64) u176 176),Z3868⟩,⟨Z776,Z1558,Z2677,Z4006⟩⟩,⟨⟨Z179,Z926,(R u101 Z1932 101),(R u121 Z3040 121)⟩,⟨(R u65 Z430 65),(R Z1128 u118 118),(R u106 Z2250 106),Z3501⟩,⟨Z652,Z1296,(R u57 Z2497 57),Z3938⟩,⟨Z799,Z1589,(R u54 Z2760 54),Z4029⟩⟩,⟨⟨(R Z296 u69 69),Z966,(R u120 Z2053 120),Z3259⟩,⟨Z500,(R u71 Z1171 71),(R u62 (R u46 Z2332 46) 62),Z3661⟩,⟨(R u7 Z714 7),(R (R Z1363 u28 28) u155 155),Z2577,Z3960⟩,⟨(R u65 Z840 65),Z1641,Z2850,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4080 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u65 Z853 65),(R Z1653 u92 92),(R u120 Z2894 120)⟩,⟨(R u7 Z315 7),Z976,(R u57 Z2080 57),(R u120 Z3298 120)⟩,⟨(R Z515 u3 3),Z1182,Z2382,Z3670⟩,⟨(R u7 Z723 7),Z1384,(R (R Z2592 u118 118) u122 122),Z3967⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4117,(R u1 Z38 1),(R u1 Z38 1)⟩,Z882,(R u106 Z1758 106),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185)⟩,⟨(R u7 Z341 7),Z1019,Z2185,Z3352⟩,⟨Z548,Z1219,Z2418,Z3773⟩,⟨Z761,Z1540,(R u60 Z2649 60),Z3989⟩⟩,⟨⟨⟨Z155,Z4153,Z155,Z155⟩,Z907,(R u37 Z1885 37),(R u60 (R u57 Z3003 57) 60)⟩,⟨Z387,Z1076,Z2223,Z3427⟩,⟨(R (R Z598 u74 74) u92 92),(R u57 (R u29 Z1248 29) 57),Z2479,Z3904⟩,⟨Z782,(R u29 Z1564 29),(R u54 (R u37 Z2703 37) 54),Z4012⟩⟩,⟨⟨(R (R Z269 u5 5) u38 38),(R Z943 u3 3),(R u37 (R u7 Z1973 7) 37),Z3211⟩,⟨Z446,(R u7 Z1139 7),Z2276,Z3545⟩,⟨Z680,Z1319,(R u121 Z2519 121),Z3943⟩,⟨Z804,(R Z1605 u93 93),Z2817,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4090,(R u65 Z21 65),(R u65 Z21 65)⟩,Z865,(R Z1657 u92 92),(R u120 Z2904 120)⟩,⟨(R u71 Z320 71),(R (R Z994 u28 28) u148 148),(R u121 (R u106 Z2096 106) 121),(R (R Z3313 u124 124) u126 126)⟩,⟨Z525,Z1193,Z2389,Z3701⟩,⟨(R u71 Z736 71),(R Z1389 u92 92),(R Z2615 u179 179),Z3972⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4121,(R u1 Z45 1),(R u1 Z45 1)⟩,Z891,(R (R Z1787 u3 3) u33 33),(R u121 Z2938 121)⟩,⟨(R Z360 u136 136),Z1023,(R Z2194 u171 171),Z3382⟩,⟨(R (R Z569 u28 28) u140 140),(R u120 Z1223 120),Z2430,Z3821⟩,⟨Z769,(R (R Z1550 u93 93) u126 126),(R u60 Z2656 60),Z3994⟩⟩,⟨⟨Z159,Z913,(R u101 Z1892 101),(R u57 Z3013 57)⟩,⟨(R u1 Z396 1),(R u54 Z1089 54),(R u60 Z2231 60),Z3449⟩,⟨(R Z621 u5 5),(R u57 (R u29 Z1254 29) 57),(R Z2484 u110 110),(R Z3916 u100 100)⟩,⟨Z790,(R u29 Z1569 29),(R u37 Z2716 37),Z4021⟩⟩,⟨⟨Z287,Z948,(R u101 (R u71 Z1999 71) 101),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨Z457,(R u7 Z1148 7),(R u37 Z2291 37),Z3613⟩,⟨(R Z702 u110 110),(R (R Z1339 u74 74) u122 122),(R u121 Z2532 121),Z3949⟩,⟨Z811,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u120 Z2833 120),Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4103 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,Z873,(R u101 (R u65 Z1703 65) 101),(R u120 (R Z2909 u118 118) 120)⟩,⟨(R u71 Z328 71),Z999,(R (R (R u106 Z2164 106) u110 110) u122 122),Z3321⟩,⟨Z535,(R Z1205 u56 56),Z2404,Z3746⟩,⟨(R u71 Z745 71),Z1393,(R Z2620 u179 179),Z3979⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4131,(R u65 Z68 65),(R u65 Z68 65)⟩,Z897,Z1822,(R u121 Z2942 121)⟩,⟨(R u71 Z364 71),(R Z1046 u5 5),Z2205,Z3388⟩,⟨Z577,(R u120 Z1227 120),(R u46 Z2437 46),Z3825⟩,⟨Z773,(R u29 Z1555 29),Z2663,Z4002⟩⟩,⟨⟨(R Z163 u3 3),Z921,(R u101 Z1899 101),(R u121 Z3037 121)⟩,⟨(R u1 Z405 1),(R Z1124 u118 118),Z2241,Z3491⟩,⟨Z638,(R u121 Z1276 121),Z2488,Z3926⟩,⟨Z796,Z1585,(R u101 Z2746 101),Z4026⟩⟩,⟨⟨Z291,Z958,(R (R Z2034 u38 38) u56 56),Z3256⟩,⟨Z496,(R u71 Z1163 71),(R u101 Z2320 101),Z3644⟩,⟨(R u7 Z707 7),Z1355,(R u54 Z2554 54),Z3954⟩,⟨(R u1 Z821 1),Z1634,(R u120 Z2839 120),(R Z4067 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4108 u100 100),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z878,(R (R (R Z1734 u33 33) u38 38) u42 42),(R u57 Z2922 57)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1009,(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),Z3325⟩,⟨Z544,(R u120 Z1212 120),Z2411,Z3754⟩,⟨(R u71 Z751 71),(R (R (R (R u29 Z1472 29) u30 30) u61 61) u157 157),Z2644,Z3984⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4146,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z903,(R Z1843 u164 164),Z2999⟩,⟨(R u71 Z368 71),(R (R Z1070 u69 69) u93 93),Z2219,Z3415⟩,⟨(R Z594 u74 74),(R u57 Z1239 57),Z2466,Z3896⟩,⟨Z777,Z1559,(R u120 Z2680 120),Z4007⟩⟩,⟨⟨Z181,Z932,(R u101 Z1938 101),(R u121 Z3041 121)⟩,⟨(R u65 Z431 65),Z1129,(R u106 Z2253 106),Z3505⟩,⟨Z653,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u57 Z2499 57),Z3939⟩,⟨Z800,Z1597,(R u62 (R u54 Z2762 54) 62),Z4033⟩⟩,⟨⟨(R u7 Z304 7),Z969,(R u120 Z2057 120),Z3260⟩,⟨Z503,(R u71 Z1172 71),(R u46 Z2333 46),Z3663⟩,⟨(R u7 Z716 7),(R (R Z1364 u28 28) u155 155),Z2583,Z3961⟩,⟨(R u65 Z843 65),Z1642,Z2858,Z4072⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4083,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u65 Z856 65),(R Z1654 u92 92),(R u120 Z2895 120)⟩,⟨(R u7 Z316 7),Z982,(R u57 Z2083 57),(R u120 Z3299 120)⟩,⟨(R Z519 u3 3),Z1183,Z2383,Z3689⟩,⟨(R u7 Z725 7),Z1386,(R (R Z2593 u118 118) u122 122),(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4118,(R u1 Z39 1),(R u1 Z39 1)⟩,Z884,(R Z1761 u100 100),(R u121 Z2935 121)⟩,⟨(R u7 Z342 7),(R Z1020 u92 92),Z2188,Z3353⟩,⟨Z550,Z1220,Z2420,Z3810⟩,⟨Z764,Z1543,Z2650,Z3991⟩⟩,⟨⟨⟨Z156,Z4157,Z156,Z156⟩,Z908,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38),(R u57 Z3010 57)⟩,⟨(R u1 Z389 1),Z1077,Z2228,Z3430⟩,⟨Z599,(R u57 Z1250 57),Z2480,Z3906⟩,⟨Z785,(R u29 Z1565 29),(R u54 (R u37 Z2706 37) 54),Z4016⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z944,(R u37 (R u7 Z1974 7) 37),Z3231⟩,⟨Z451,(R u7 Z1143 7),(R u46 (R u37 Z2278 37) 46),Z3546⟩,⟨Z681,(R (R Z1336 u92 92) u122 122),(R u121 Z2523 121),Z3945⟩,⟨Z805,Z1606,Z2824,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4092,(R u65 Z22 65),(R u65 Z22 65)⟩,Z866,(R Z1658 u92 92),(R u120 (R Z2906 u118 118) 120)⟩,⟨(R u71 Z321 71),(R (R Z995 u28 28) u148 148),(R u121 (R u106 Z2100 106) 121),Z3317⟩,⟨Z526,Z1194,Z2392,Z3703⟩,⟨(R u71 Z739 71),(R Z1390 u92 92),(R Z2616 u179 179),Z3973⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4122,(R u65 Z64 65),(R u65 Z64 65)⟩,Z892,(R (R Z1791 u3 3) u33 33),(R u121 Z2939 121)⟩,⟨(R u71 Z361 71),(R u29 Z1025 29),(R Z2195 u171 171),Z3384⟩,⟨(R (R Z570 u28 28) u140 140),(R u120 Z1224 120),Z2432,Z3822⟩,⟨Z770,(R (R Z1551 u93 93) u126 126),Z2657,Z3998⟩⟩,⟨⟨Z160,Z915,(R u101 Z1895 101),(R u57 Z3014 57)⟩,⟨(R u1 Z398 1),(R (R Z1097 u30 30) u150 150),Z2232,Z3469⟩,⟨Z626,(R u121 Z1265 121),(R Z2485 u110 110),Z3919⟩,⟨Z791,Z1571,(R u101 Z2740 101),(R Z4022 u100 100)⟩⟩,⟨⟨Z288,Z950,(R u101 (R u71 Z2000 71) 101),Z3246⟩,⟨(R Z462 u42 42),(R u7 Z1149 7),(R u101 Z2313 101),Z3632⟩,⟨(R (R Z703 u74 74) u110 110),(R (R (R Z1340 u74 74) u92 92) u122 122),Z2537,Z3950⟩,⟨(R u1 Z814 1),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u120 Z2834 120),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4104 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,Z875,(R u101 (R u65 Z1704 65) 101),(R u120 Z2910 120)⟩,⟨(R u71 Z330 71),Z1000,(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),Z3322⟩,⟨Z538,(R Z1206 u56 56),Z2406,Z3749⟩,⟨(R u71 Z746 71),(R (R (R (R u29 Z1469 29) u30 30) u61 61) u157 157),Z2641,Z3980⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4140,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,(R Z1839 u164 164),(R u121 Z2943 121)⟩,⟨(R u71 Z365 71),Z1050,Z2214,Z3390⟩,⟨Z579,(R u120 Z1228 120),(R u46 Z2439 46),Z3854⟩,⟨Z774,(R u29 Z1556 29),(R u60 Z2667 60),Z4004⟩⟩,⟨⟨(R Z164 u3 3),Z922,(R u101 Z1901 101),(R u121 Z3038 121)⟩,⟨(R u65 Z424 65),(R Z1125 u118 118),(R u60 Z2242 60),Z3496⟩,⟨(R (R Z649 u69 69) u93 93),(R u121 Z1277 121),(R u57 Z2490 57),Z3928⟩,⟨Z797,Z1586,(R Z2748 u118 118),Z4027⟩⟩,⟨⟨Z293,Z961,(R (R Z2035 u38 38) u56 56),Z3257⟩,⟨Z497,(R u71 Z1167 71),(R u101 Z2322 101),Z3645⟩,⟨(R u7 Z710 7),Z1358,(R u54 Z2560 54),Z3955⟩,⟨(R u1 Z823 1),Z1635,(R u120 Z2841 120),Z4068⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z4109 u100 100),Z35,Z35⟩,Z879,(R (R (R Z1737 u33 33) u38 38) u42 42),(R u57 Z2926 57)⟩,⟨Z334,Z1012,Z2170,Z3327⟩,⟨Z545,Z1213,Z2412,Z3756⟩,⟨Z754,(R (R (R u29 Z1473 29) u61 61) u157 157),Z2645,Z3986⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4147,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z904,(R Z1844 u164 164),(R u60 (R u57 Z3000 57) 60)⟩,⟨(R u71 Z369 71),(R (R Z1073 u69 69) u93 93),Z2220,Z3417⟩,⟨(R (R Z595 u74 74) u92 92),(R u57 (R u29 Z1242 29) 57),Z2468,Z3898⟩,⟨Z778,Z1560,(R u120 Z2686 120),Z4009⟩⟩,⟨⟨Z184,Z935,Z1958,(R u121 Z3142 121)⟩,⟨(R Z436 u74 74),(R u7 Z1132 7),Z2256,Z3506⟩,⟨(R u46 Z656 46),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u57 Z2503 57),Z3940⟩,⟨Z801,Z1598,(R u62 (R u54 Z2771 54) 62),Z4035⟩⟩,⟨⟨(R u7 Z305 7),Z970,(R Z2059 u100 100),Z3261⟩,⟨Z509,(R u71 Z1174 71),(R u62 (R u46 Z2339 46) 62),Z3665⟩,⟨(R u7 Z719 7),(R (R Z1365 u28 28) u155 155),(R (R Z2588 u118 118) u122 122),Z3962⟩,⟨(R u65 Z845 65),Z1646,(R u120 Z2890 120),Z4073⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z4084,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,Z859,(R Z1655 u92 92),(R u120 Z2902 120)⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z992 u28 28) u148 148),(R (R Z2086 u33 33) u42 42),Z3300⟩,⟨Z522,Z1184,Z2385,Z3690⟩,⟨(R Z728 u143 143),Z1387,Z2594,Z3969⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4119,(R u1 Z43 1),(R u1 Z43 1)⟩,Z887,Z1765,(R u121 Z2936 121)⟩,⟨(R u7 Z343 7),(R Z1021 u92 92),(R Z2191 u171 171),Z3372⟩,⟨Z551,(R u120 Z1221 120),Z2424,Z3813⟩,⟨Z765,(R (R Z1548 u93 93) u126 126),Z2651,Z3992⟩⟩,⟨⟨⟨Z157,Z4161,Z157,Z157⟩,Z909,(R u101 Z1889 101),(R u57 Z3011 57)⟩,⟨(R u1 Z392 1),(R u54 Z1080 54),(R u60 Z2229 60),Z3443⟩,⟨(R u29 Z605 29),(R u57 Z1251 57),(R Z2482 u110 110),Z3910⟩,⟨Z787,(R u29 Z1566 29),(R u54 (R u37 Z2710 37) 54),Z4017⟩⟩,⟨⟨Z284,Z945,(R u101 (R u71 Z1988 71) 101),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨Z452,(R u7 Z1145 7),(R u46 (R u37 Z2281 37) 46),Z3547⟩,⟨(R (R Z700 u74 74) u110 110),(R (R (R Z1337 u74 74) u92 92) u122 122),(R u121 Z2525 121),Z3947⟩,⟨Z806,Z1614,(R Z2829 u56 56),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4094,(R u65 Z23 65),(R u65 Z23 65)⟩,Z868,(R u101 (R u65 Z1692 65) 101),(R u120 (R Z2907 u118 118) 120)⟩,⟨(R u71 Z322 71),(R (R Z996 u28 28) u148 148),(R u121 Z2102 121),Z3318⟩,⟨Z529,Z1196,Z2394,Z3706⟩,⟨(R u71 Z740 71),(R Z1391 u92 92),(R Z2618 u179 179),Z3974⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4123,(R u65 Z65 65),(R u65 Z65 65)⟩,Z894,(R Z1813 u100 100),(R u121 Z2940 121)⟩,⟨(R u71 Z362 71),(R u29 Z1028 29),Z2201,Z3385⟩,⟨(R (R Z571 u28 28) u140 140),Z1225,Z2434,Z3823⟩,⟨Z771,Z1553,(R u60 Z2661 60),Z3999⟩⟩,⟨⟨Z161,Z917,(R u101 Z1896 101),(R u57 Z3015 57)⟩,⟨(R u1 Z401 1),Z1107,(R u60 Z2233 60),Z3471⟩,⟨Z629,(R u121 Z1270 121),Z2486,Z3920⟩,⟨Z794,Z1572,(R u101 Z2742 101),Z4023⟩⟩,⟨⟨Z289,Z952,Z2011,Z3247⟩,⟨(R Z465 u42 42),(R u71 Z1158 71),(R u101 Z2316 101),Z3635⟩,⟨(R (R Z704 u74 74) u110 110),Z1341,Z2541,Z3952⟩,⟨(R u1 Z817 1),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2836 120),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4106 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,Z876,Z1712,(R u120 (R Z2911 u118 118) 120)⟩,⟨(R u71 Z331 71),Z1002,(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3323⟩,⟨Z540,Z1209,Z2408,Z3752⟩,⟨(R u71 Z748 71),(R (R (R (R u29 Z1470 29) u30 30) u61 61) u157 157),Z2642,Z3981⟩⟩,⟨⟨⟨(R Z87 u74 74),Z4141,(R Z87 u74 74),(R Z87 u74 74)⟩,Z901,(R Z1841 u164 164),(R u121 Z2944 121)⟩,⟨(R u71 Z366 71),Z1053,Z2217,Z3412⟩,⟨Z581,Z1229,(R u46 Z2450 46),Z3866⟩,⟨Z775,(R u29 Z1557 29),(R u120 Z2674 120),(R Z4005 u100 100)⟩⟩,⟨⟨Z178,Z924,(R u101 (R Z1904 u69 69) 101),(R u121 Z3039 121)⟩,⟨(R u65 Z428 65),(R Z1126 u118 118),(R u60 Z2243 60),Z3500⟩,⟨(R (R Z651 u69 69) u93 93),Z1288,(R u57 Z2493 57),Z3930⟩,⟨Z798,Z1588,(R u62 (R u54 Z2758 54) 62),Z4028⟩⟩,⟨⟨(R Z295 u69 69),Z964,(R u120 Z2051 120),Z3258⟩,⟨Z499,(R u71 Z1169 71),(R Z2325 u110 110),Z3651⟩,⟨(R u7 Z713 7),(R (R Z1362 u28 28) u155 155),(R (R Z2565 u58 58) u178 178),Z3959⟩,⟨(R Z833 u145 145),Z1636,Z2843,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4113 u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,Z880,(R u106 Z1755 106),(R u57 Z2927 57)⟩,⟨(R u7 Z339 7),(R Z1017 u92 92),Z2181,Z3328⟩,⟨Z546,(R u120 Z1215 120),Z2414,Z3757⟩,⟨Z758,Z1537,Z2646,(R Z3987 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4148,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z905,(R u37 Z1879 37),(R u60 (R u57 Z3001 57) 60)⟩,⟨(R u71 Z370 71),(R (R Z1074 u69 69) u93 93),Z2221,Z3424⟩,⟨(R (R Z596 u74 74) u92 92),(R u57 Z1244 57),Z2470,Z3900⟩,⟨Z779,Z1562,(R (R Z2697 u100 100) u124 124),Z4010⟩⟩,⟨⟨(R Z189 u100 100),(R Z938 u3 3),(R u37 (R u7 Z1962 7) 37),(R u121 Z3143 121)⟩,⟨Z441,(R u7 Z1135 7),(R u106 Z2262 106),Z3519⟩,⟨(R u46 Z659 46),(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z2511 u33 33),Z3941⟩,⟨Z802,(R Z1600 u93 93),(R (R u54 (R Z2776 u38 38) 54) u56 56),Z4037⟩⟩,⟨⟨(R u7 Z306 7),Z971,Z2064,Z3262⟩,⟨Z512,(R u71 Z1175 71),(R u62 (R u46 Z2345 46) 62),Z3666⟩,⟨(R u7 Z720 7),(R (R Z1366 u28 28) u155 155),(R (R Z2589 u118 118) u122 122),Z3963⟩,⟨(R u65 Z849 65),Z1647,(R u120 Z2891 120),Z4074⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
