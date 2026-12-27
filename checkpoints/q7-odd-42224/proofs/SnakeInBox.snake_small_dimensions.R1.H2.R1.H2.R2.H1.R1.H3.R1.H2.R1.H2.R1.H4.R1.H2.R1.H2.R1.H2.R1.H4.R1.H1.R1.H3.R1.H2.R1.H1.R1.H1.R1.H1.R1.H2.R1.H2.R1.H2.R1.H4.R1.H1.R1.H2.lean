import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2287748 : Store4 := (node (node (node (node (node (lf 286739) (lf 1053937981860438178) (lf 51682885550102) (lf 3260747)) (node (lf 5570224147) (lf 434227) (lf 69825498701855) (lf 116558702215196)) (node (lf 119857371906203) (lf 8523309103) (lf 893005) (lf 139651399532616)) (node (lf 1368227) (lf 1925339) (lf 17047617728) (lf 1368227))) (node (node (lf 22541666164741) (lf 8707709976289488486540) (lf 119311307448473) (lf 3318163)) (node (lf 46731190509573) (lf 101716973625493) (lf 53332555735073) (lf 131952670539816)) (node (lf 253975) (lf 5704851525) (lf 110621361574202983892762670) (lf 131955623329876)) (node (lf 3557138469) (lf 778319) (lf 3326217) (lf 3557138469))) (node (node (lf 112710479126669) (lf 35737416622125) (lf 122060556427418) (lf 12483354682)) (node (lf 2080579607) (lf 105565532881048) (lf 7248314404) (lf 109963242962996)) (node (lf 35736342732817) (lf 1035945575865442438) (lf 16175194345) (lf 35736342732817)) (node (lf 6912548903) (lf 132506252353741) (lf 3277079) (lf 6912548903))) (node (node (lf 1433735) (lf 91882494582086001678942224) (lf 105180088500219139439820828) (lf 105563317338136)) (node (lf 17593863946248) (lf 106115557138605) (lf 8255299691) (lf 126456320278586)) (node (lf 123705863938201) (lf 8560226109437932765320) (lf 8188166236) (lf 123705863938201)) (node (lf 128105521160329) (lf 50583239802948) (lf 3211569) (lf 128105521160329)))) (node (node (node (lf 1409359877) (lf 26941055082509) (lf 999917878962077846) (lf 3211601)) (node (lf 29138736029715) (lf 483379) (lf 105785658223678075989245982) (lf 131951865233436)) (node (lf 414348759850500116) (lf 11732696719620588290078) (lf 132507057627309) (lf 14362992726)) (node (lf 29139809902627) (lf 7315529805) (lf 3187075) (lf 29139809902627))) (node (node (lf 40133852274697) (lf 3288719399) (lf 1008925627771322520) (lf 3260783)) (node (lf 83418980732527781374738436) (lf 101167217803412) (lf 53332488618016) (lf 105564659515436)) (node (lf 14966579355) (lf 11953868503918762827780) (lf 132507192058031) (lf 131955757547606)) (node (lf 95119098552483) (lf 1827023) (lf 3162383) (lf 95119098552483))) (node (node (lf 112161729937549) (lf 62126769446959) (lf 53332555816989) (lf 1695879)) (node (lf 5838725143) (lf 549471593488007194) (lf 7382818854) (lf 117659824472116)) (node (lf 53328528744465) (lf 44535120453641) (lf 1007699) (lf 53328528744465)) (node (lf 127005338443943) (lf 132505178546321) (lf 3178785) (lf 127005338443943))) (node (node (lf 1187857) (lf 132503030849709) (lf 123709890928845) (lf 123155503644696)) (node (lf 6789122479188201341064) (lf 532539) (lf 1925291) (lf 12885549120)) (node (lf 106113677861009) (lf 647245) (lf 884828) (lf 106113677861009)) (node (lf 8560118005452542083208) (lf 120960776315076) (lf 3277119) (lf 8560118005452542083208)))) (node (node (node (lf 2483200005) (lf 486415151055323148) (lf 123709622509781) (lf 3227987)) (node (lf 46732801122323) (lf 3959840787) (lf 140202833862815) (lf 102265856147496)) (node (lf 121508719763613) (lf 12953559225) (lf 69826572574827) (lf 15436734566)) (node (lf 3557072931) (lf 7315628109) (lf 3260675) (lf 3557072931))) (node (node (lf 9740205152083120300036) (lf 385063) (lf 8255152219) (lf 3252619)) (node (lf 117110136316053) (lf 3422871575) (lf 1925351) (lf 116559775957036)) (node (lf 35736342749213) (lf 1630279) (lf 62129856946257) (lf 139653010145376)) (node (lf 94569275629730) (lf 62128917192781) (lf 3293455) (lf 94569275629730))) (node (node (lf 385055) (lf 35737416605713) (lf 6510321749) (lf 15436144742)) (node (lf 117658348609670) (lf 103366643761306) (lf 132506789404841) (lf 139650057355316)) (node (lf 87046200935750735069642768) (lf 43985364631560) (lf 1040507) (lf 87046200935750735069642768)) (node (lf 26940786663461) (lf 6107619411) (lf 3326245) (lf 26940786663461))) (node (node (lf 5435957257) (lf 97318390276241) (lf 1008927827197329564) (lf 92369446043676)) (node (lf 7969822190145161576584) (lf 532527) (lf 893035) (lf 123158187999296)) (node (lf 1335331) (lf 876623) (lf 8523735135) (lf 1335331)) (node (lf 32438747488291) (lf 120960574849172) (lf 3195205) (lf 32438747488291)))) (node (node (node (lf 1237127) (lf 95119232770189) (lf 123709622509721) (lf 3342685)) (node (lf 29138736029701) (lf 3557179412) (lf 9371954918371161129118) (lf 116559507521576)) (node (lf 1302559) (lf 12953460897) (lf 69826572574767) (lf 17047347326)) (node (lf 29139809902597) (lf 8707854109071898083468) (lf 3350935) (lf 29139809902597))) (node (node (lf 110512261243017) (lf 16040468655) (lf 4501428942933745877018) (lf 10470088732)) (node (lf 116560313417877) (lf 106115288703129) (lf 884804) (lf 131952938975276)) (node (lf 53330676293663) (lf 1468229559387799623) (lf 62129789829168) (lf 53330676293663)) (node (lf 2751782947) (lf 62128917192721) (lf 3227925) (lf 2751782947))) (node (node (lf 1187975) (lf 62126769446953) (lf 6510321693) (lf 92369177608216)) (node (lf 18143619768329) (lf 106115557187741) (lf 131957033582760) (lf 13893058618)) (node (lf 123705863954589) (lf 128107132035269) (lf 8523833451) (lf 123705863954589)) (node (lf 22542538801160) (lf 51132995625029) (lf 3195179) (lf 22542538801160))) (node (node (lf 10805715085) (lf 132503030833297) (lf 69825498701915) (lf 105563585773596)) (node (lf 10404369013426501156891) (lf 8523358239) (lf 7584194637) (lf 13893173320)) (node (lf 2886000675) (lf 1794253) (lf 17114734785) (lf 2886000675)) (node (lf 102815948431523) (lf 47834326425623) (lf 3342663) (lf 102815948431523))))) (node (node (node (node (lf 141839281831940) (lf 1053944579064422562) (lf 122610110881991) (lf 3293515)) (node (lf 3025491222364862709779) (lf 3959857203) (lf 69825364451415) (lf 117658213859356)) (node (lf 119859250970779) (lf 8523309087) (lf 892973) (lf 14227767375)) (node (lf 1400995) (lf 128657491869900) (lf 17047486656) (lf 1400995))) (node (node (lf 40133852209157) (lf 8707709976289488437388) (lf 123709622395033) (lf 3342687)) (node (lf 46732801187861) (lf 846777897163456660) (lf 53332622934096) (lf 139649252048936)) (node (lf 6375596055) (lf 4899512325) (lf 132507192090855) (lf 139652204838996)) (node (lf 3020201989) (lf 909391) (lf 3178765) (lf 3020201989))) (node (node (lf 112711552868493) (lf 62125695688749) (lf 1810525) (lf 12886007872)) (node (lf 5838675991) (lf 101716906541208) (lf 1892455) (lf 12080242740)) (node (lf 53328528777233) (lf 1646665) (lf 16175194321) (lf 53328528777233)) (node (lf 6912532515) (lf 132505178579089) (lf 3326231) (lf 6912532515))) (node (node (lf 1695903) (lf 91882494649641645491191824) (lf 123709890978005) (lf 109961363914776)) (node (lf 17593863929864) (lf 106115557138589) (lf 7449960491) (lf 131953878499386)) (node (lf 106113677893777) (lf 8560262138234951729288) (lf 999532) (lf 106113677893777)) (node (lf 6789194545579406164104) (lf 50583239802900) (lf 3309873) (lf 6789194545579406164104)))) (node (node (node (lf 2483101701) (lf 59926672416805) (lf 122060287959190) (lf 3244369)) (node (lf 46730922074131) (lf 417827) (lf 123710025195735) (lf 139648446742556)) (node (lf 414348759850500108) (lf 1581121) (lf 130307833036972) (lf 15033172047)) (node (lf 2751766563) (lf 5436448781) (lf 3195139) (lf 2751766563))) (node (node (lf 40134926016521) (lf 401455) (lf 1794139) (lf 3285391)) (node (lf 83418980840616371454885892) (lf 103366241058964) (lf 15101321377) (lf 109962706092076)) (node (lf 14966579351) (lf 117111747322053) (lf 140203907735727) (lf 139652339056726)) (node (lf 99517145063587) (lf 1958095) (lf 3211535) (lf 99517145063587))) (node (node (lf 253969) (lf 35737416605737) (lf 6241869909) (lf 14228185172)) (node (lf 10256777031044749778962) (lf 12617998506) (lf 6912786470) (lf 123157382692916)) (node (lf 53330676293657) (lf 44535120437257) (lf 1007667) (lf 53330676293657)) (node (lf 127005338427555) (lf 5839167571) (lf 3211553) (lf 127005338427555))) (node (node (lf 2214731789) (lf 106114751783081) (lf 123709890928797) (lf 126454038577176)) (node (lf 7969714099905612644488) (lf 4362559535) (lf 1941613) (lf 13893107776)) (node (lf 123708011454617) (lf 745549) (lf 2089087) (lf 123708011454617)) (node (lf 8560118009301034123400) (lf 990910679573102740) (lf 3326271) (lf 8560118009301034123400)))) (node (node (node (lf 4630683653) (lf 486413501586505740) (lf 119311441764553) (lf 3277139)) (node (lf 15944596496389) (lf 1482805) (lf 140202699612375) (lf 105564391079976)) (node (lf 8117414157133615939732) (lf 12953559217) (lf 62129856929839) (lf 16107044943)) (node (lf 29140078370853) (lf 6241755149) (lf 3285391) (lf 29140078370853))) (node (node (lf 92919001391241) (lf 7449468967) (lf 6241869851) (lf 3187075)) (node (lf 117110136348821) (lf 319511) (lf 1892515) (lf 117659287601196)) (node (lf 53328528793629) (lf 56630687899719) (lf 62129856946225) (lf 131956831289446)) (node (lf 98967322140834) (lf 53331750395921) (lf 3326223) (lf 98967322140834))) (node (node (lf 647199) (lf 62126769446957) (lf 53332555767837) (lf 16107233392)) (node (lf 1253401) (lf 12550750362) (lf 128108608430249) (lf 105565599039546)) (node (lf 87046201075363972919820304) (lf 43985364615176) (lf 1007723) (lf 87046201075363972919820304)) (node (lf 22542605918217) (lf 5839151123) (lf 3227943) (lf 22542605918217))) (node (node (lf 3288604689) (lf 132503030833321) (lf 1008927826794610844) (lf 94568469331996)) (node (lf 7969822190145161560200) (lf 532511) (lf 7315742765) (lf 126456722931776)) (node (lf 2617548835) (lf 876635) (lf 69827176546398) (lf 2617548835)) (node (lf 10994736881380318609451) (lf 990910679573102740) (lf 3227973) (lf 10994736881380318609451)))) (node (node (node (lf 1368199) (lf 130303739125901) (lf 119311441666201) (lf 3211615)) (node (lf 46730922074117) (lf 29140413874196) (lf 1843297) (lf 117659019165736)) (node (lf 270367) (lf 869298094524989600) (lf 69826438324327) (lf 117661971955796)) (node (lf 3557105701) (lf 1695823) (lf 3178761) (lf 3557105701))) (node (node (lf 42334217805837) (lf 16040452263) (lf 14967087323) (lf 11275395112)) (node (lf 1237015) (lf 101716973658265) (lf 884772) (lf 139649520484396)) (node (lf 18143888220177) (lf 127008023060679) (lf 508967238280806448) (lf 18143888220177)) (node (lf 56627600613411) (lf 101553310987325458780586000) (lf 3277077) (lf 56627600613411))) (node (node (lf 1302673) (lf 62125695639569) (lf 6241820749) (lf 94568200896536)) (node (lf 18143619751945) (lf 103916399665325) (lf 131957033337000) (lf 116560715481146)) (node (lf 106113677910169) (lf 128107668906181) (lf 8523833435) (lf 106113677910169)) (node (lf 26391030841352) (lf 51132995624981) (lf 3309867) (lf 26391030841352))) (node (node (lf 7674638256168252833928) (lf 106114751733905) (lf 53332690034719) (lf 109961632350236)) (node (lf 10404369013426501148690) (lf 483375) (lf 7584194605) (lf 116561655005256)) (node (lf 225203073663139875) (lf 1925325) (lf 17114603713) (lf 225203073663139875)) (node (lf 129205167038635) (lf 51682885648454) (lf 3162443) (lf 129205167038635))))) (node (node (node (node (lf 1335431) (lf 1417261) (lf 122610110881943) (lf 3342667)) (node (lf 1220629) (lf 3557187619) (lf 69825364418591) (lf 123155772080156)) (node (lf 1286173) (lf 1040431) (lf 7315497005) (lf 14228774996)) (node (lf 1351717) (lf 5436448837) (lf 16107962560) (lf 1351717))) (node (node (lf 40134925950981) (lf 1433647) (lf 1008925627905638552) (lf 3211631)) (node (lf 46732801122309) (lf 103366442524836) (lf 53332622934048) (lf 98967589650476)) (node (lf 778271) (lf 5704884293) (lf 140203907735787) (lf 123159664394326)) (node (lf 3557072901) (lf 1712335) (lf 3195149) (lf 3557072901))) (node (node (lf 112711552966797) (lf 35737416622121) (lf 53332555817045) (lf 13422878792)) (node (lf 2080563219) (lf 105565532782744) (lf 61029808136231) (lf 13893009460)) (node (lf 53330676293661) (lf 44535120453701) (lf 16175177961) (lf 53330676293661)) (node (lf 6912598055) (lf 132506252353737) (lf 3195163) (lf 6912598055))) (node (node (lf 1695919) (lf 97318524526761) (lf 123709890977949) (lf 13892780056)) (node (lf 88520954929301) (lf 106115557073053) (lf 16040960235) (lf 139650460008506)) (node (lf 123705863938193) (lf 8560262142083443769480) (lf 999516) (lf 123705863938193)) (node (lf 8560118009301034123428) (lf 46734747664404) (lf 3211583) (lf 8560118009301034123428)))) (node (node (node (lf 4630585349) (lf 216197523944275980) (lf 118761685827734) (lf 3293521)) (node (lf 29139004465171) (lf 417811) (lf 140202833862875) (lf 94569274638376)) (node (lf 414348759850450956) (lf 4362477601) (lf 1957999) (lf 15034081376)) (node (lf 29140078338083) (lf 6241755205) (lf 3227907) (lf 29140078338083))) (node (node (lf 40134926082057) (lf 7449485359) (lf 6376104027) (lf 3309935)) (node (lf 99516339658901) (lf 417831) (lf 15101272225) (lf 11543371820)) (node (lf 1318945) (lf 13691846853) (lf 9372026984762365821102) (lf 126458870415456)) (node (lf 99517413499043) (lf 1712209) (lf 3244303) (lf 99517413499043))) (node (node (lf 385041) (lf 26941055115281) (lf 6241869853) (lf 14362402902)) (node (lf 118208171548823) (lf 12617998490) (lf 1071984270166769830) (lf 126455917625396)) (node (lf 53330676293649) (lf 43985364631620) (lf 679987) (lf 53330676293649)) (node (lf 783718705347707014) (lf 6107603027) (lf 3227941) (lf 783718705347707014))) (node (node (lf 2214731785) (lf 132503030849705) (lf 123709890863261) (lf 131951596797976)) (node (lf 7969822190145161576596) (lf 4362559519) (lf 7584194667) (lf 116561118134336)) (node (lf 8265006124671624773776) (lf 876621) (lf 8523833455) (lf 8265006124671624773776)) (node (lf 8560118009301034107016) (lf 120960776315028) (lf 3350935) (lf 8560118009301034107016)))) (node (node (node (lf 4630814725) (lf 486415151055273996) (lf 119311441764505) (lf 3244381)) (node (lf 29139004497941) (lf 29140480991253) (lf 140202699579551) (lf 109962437656616)) (node (lf 8117414157133615939724) (lf 12953526449) (lf 69826572574823) (lf 16107823216)) (node (lf 24741763391493) (lf 14832738501) (lf 3293443) (lf 24741763391493))) (node (node (lf 110511187435657) (lf 909359) (lf 6376087635) (lf 3219847)) (node (lf 116558702772373) (lf 3355754518) (lf 1925283) (lf 123156845821996)) (node (lf 35736342749209) (lf 1468220762757857351) (lf 62129856716849) (lf 139653412798566)) (node (lf 1368103) (lf 62128917192777) (lf 3178773) (lf 1368103))) (node (node (lf 647215) (lf 62125695672337) (lf 6510321741) (lf 17046757502)) (node (lf 18143619768341) (lf 106115557187765) (lf 132506789159081) (lf 109963645616186)) (node (lf 88521357631641) (lf 119310502125765) (lf 1007707) (lf 88521357631641)) (node (lf 26940786647049) (lf 12470404365078758055954) (lf 3309863) (lf 26940786647049))) (node (node (lf 5436088337) (lf 106114751766673) (lf 1826911) (lf 98966515908636)) (node (lf 1269787) (lf 1040449) (lf 7315742765) (lf 131954281152576)) (node (lf 2885984291) (lf 1486246157188972620) (lf 17114710238) (lf 2885984291)) (node (lf 10994736881380318601250) (lf 1761367) (lf 3211591) (lf 10994736881380318601250)))) (node (node (node (lf 1630343) (lf 8707709976289488486564) (lf 123709622493385) (lf 3244383)) (node (lf 46732801155093) (lf 29140413874196) (lf 53332690051153) (lf 123156577386536)) (node (lf 6375612447) (lf 1613893) (lf 110620845065368920025317422) (lf 123159530176596)) (node (lf 2751766533) (lf 663631) (lf 3211529) (lf 2751766533))) (node (node (lf 9887797121270329483268) (lf 1071953480082866342) (lf 14832853147) (lf 11543830572)) (node (lf 1677910035) (lf 106115288604825) (lf 7248314404) (lf 102266661453876)) (node (lf 35736342732825) (lf 963883583378350214) (lf 62129789599792) (lf 35736342732825)) (node (lf 3154452519) (lf 101553901283135817486237712) (lf 3326229) (lf 3154452519))) (node (node (lf 1695889) (lf 62126769446929) (lf 6241820701) (lf 98966247473176)) (node (lf 17593863946260) (lf 103916399665309) (lf 1925227) (lf 117660227125306)) (node (lf 88521223381137) (lf 8560262142083443769540) (lf 8255266875) (lf 88521223381137)) (node (lf 26391030824968) (lf 46734814781461) (lf 3326251) (lf 26391030824968))) (node (node (lf 1543675923) (lf 132504104607913) (lf 69825498701911) (lf 10469629980)) (node (lf 102815008792731) (lf 483359) (lf 7584194637) (lf 123158724870216)) (node (lf 11208532131) (lf 1794255) (lf 16175079617) (lf 11208532131)) (node (lf 102816082649251) (lf 51682885648406) (lf 3195211) (lf 102816082649251))))) (node (node (node (node (lf 1327238) (lf 59926403964965) (lf 122060287959238) (lf 3178833)) (node (lf 15944596496403) (lf 3557187603) (lf 105785658228184424664121374) (lf 126454307012636)) (node (lf 51129505521685) (lf 1040415) (lf 132507057873069) (lf 14362001487)) (node (lf 24741763391523) (lf 6241787981) (lf 3162371) (lf 24741763391523))) (node (node (lf 22541666230281) (lf 3288719403) (lf 1008925627905540248) (lf 3244399)) (node (lf 83417800140907063963435012) (lf 103366442524820) (lf 53332622835744) (lf 102266124582956)) (node (lf 10671579287) (lf 5704818693) (lf 140203907735783) (lf 126458199326806)) (node (lf 88253503491431971867082756) (lf 1695943) (lf 3326221) (lf 88253503491431971867082756))) (node (node (lf 112160656195725) (lf 62125695688745) (lf 6510321755) (lf 1105999)) (node (lf 5838659603) (lf 1531963) (lf 7382818886) (lf 116560312827956)) (node (lf 35736342700049) (lf 40136939708425) (lf 8892402629997261095088) (lf 35736342700049)) (node (lf 10847144907794660253730) (lf 123709085524113) (lf 3277083) (lf 10847144907794660253730))) (node (node (lf 927837191354318982) (lf 106114751783085) (lf 121510733455517) (lf 116558433779736)) (node (lf 119309428072601) (lf 103915996946589) (lf 16040943787) (lf 109964048269376)) (node (lf 123708011454621) (lf 8560262142083443753096) (lf 8188166236) (lf 123708011454621)) (node (lf 8560081976655523119240) (lf 50583239688212) (lf 3244351) (lf 8560081976655523119240)))) (node (node (node (lf 1409392645) (lf 486415151055323172) (lf 122060220711062) (lf 3342673)) (node (lf 46731190509587) (lf 3959840803) (lf 140202833862871) (lf 98967321215016)) (node (lf 121506840682651) (lf 4362469408) (lf 62129856929895) (lf 15435874383)) (node (lf 3020202019) (lf 7315497029) (lf 3252619) (lf 3020202019))) (node (node (lf 9740205143287027277828) (lf 385067) (lf 6241869907) (lf 3342703)) (node (lf 117108525703317) (lf 417815) (lf 8302034753247350751392) (lf 13892943916)) (node (lf 18144022470681) (lf 14228717765) (lf 1974385) (lf 131956428636256)) (node (lf 99517413531813) (lf 53331750395977) (lf 3260687) (lf 99517413531813))) (node (node (lf 647185) (lf 62125695672361) (lf 53332555767885) (lf 15033491552)) (node (lf 86871620378758) (lf 103366643761306) (lf 132506789404873) (lf 131953475846196)) (node (lf 87045020344130017658339344) (lf 40136872591368) (lf 8187953202) (lf 87045020344130017658339344)) (node (lf 1384489) (lf 5704933395) (lf 3309861) (lf 1384489))) (node (node (lf 3288473609) (lf 106114751766697) (lf 121510330736797) (lf 139648178307096)) (node (lf 7969822186296669536392) (lf 8523358267) (lf 7584194667) (lf 117660629778496)) (node (lf 8265006124671624741008) (lf 745551) (lf 8523833439) (lf 8265006124671624741008)) (node (lf 1400875) (lf 118761551593620) (lf 3178821) (lf 1400875)))) (node (node (node (lf 1122439) (lf 97318390292621) (lf 123709622509769) (lf 3277149)) (node (lf 46731190542357) (lf 3557179428) (lf 8265145767599913156766) (lf 13892911144)) (node (lf 8117414157133615890572) (lf 12953526433) (lf 62129856897071) (lf 17046683727)) (node (lf 3020234789) (lf 13758931085) (lf 3326211) (lf 3020234789))) (node (node (lf 110512261177481) (lf 11879702695) (lf 8255168603) (lf 10201653272)) (node (lf 116560313385109) (lf 106115288703145) (lf 7315431461) (lf 126455380754476)) (node (lf 53328528793625) (lf 1468229558850879559) (lf 62129789829200) (lf 139654083887216)) (node (lf 25841275035683) (lf 53331750363153) (lf 3195157) (lf 25841275035683))) (node (node (lf 1216014783430770704) (lf 35737416572945) (lf 53332555702301) (lf 85772107743256)) (node (lf 13745439023113) (lf 106115557187757) (lf 131957033582792) (lf 12482895930)) (node (lf 106113677910173) (lf 110514274869385) (lf 1007675) (lf 106113677910173)) (node (lf 26391030841380) (lf 1744981) (lf 3326247) (lf 26391030841380))) (node (node (lf 5436219409) (lf 132504104607917) (lf 53332690034775) (lf 102265050841116)) (node (lf 10404368998033204142098) (lf 8523358255) (lf 925805) (lf 139650862661696)) (node (lf 3422855203) (lf 1695949) (lf 17114734817) (lf 3422855203)) (node (lf 102816082665643) (lf 52232641470535) (lf 3227975) (lf 102816082665643)))) (node (node (node (lf 1122313) (lf 8707655931444491223180) (lf 123709622493337) (lf 3277151)) (node (lf 29139004465157) (lf 3557064724) (lf 53332690051105) (lf 126455112319016)) (node (lf 253979) (lf 5167980613) (lf 110621361578709332567638062) (lf 126458065109076)) (node (lf 29140078338053) (lf 647239) (lf 3227913) (lf 29140078338053))) (node (node (lf 95118293082253) (lf 1450033) (lf 14967070875) (lf 12080701492)) (node (lf 47830433718291) (lf 105565532881064) (lf 557092) (lf 105565196386356)) (node (lf 53328528777241) (lf 1035941177416278150) (lf 62129655382064) (lf 53328528777241)) (node (lf 56628003282983) (lf 101553901350691461298487312) (lf 3227927) (lf 56628003282983))) (node (node (lf 1302663) (lf 91880723694654925561987088) (lf 6241755165) (lf 102264782405656)) (node (lf 13745371906056) (lf 103916399599773) (lf 7449976939) (lf 123157785346106)) (node (lf 106113677893785) (lf 7969930299079227113608) (lf 8255283293) (lf 106113677893785)) (node (lf 101716168335497) (lf 51132995510293) (lf 3178801) (lf 101716168335497))) (node (node (lf 5570207763) (lf 132503030800529) (lf 53332690001951) (lf 13892812828)) (node (lf 120409073885339) (lf 1040443) (lf 7584194605) (lf 126457259802696)) (node (lf 1351843) (lf 1925327) (lf 17047617760) (lf 1351843)) (node (lf 129205167022243) (lf 47834259308566) (lf 3244363) (lf 129205167022243))))))
set_option maxRecDepth 524288 in
private def p2287748 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf521bac60306e9015e2d880568b5316a402b45958b5a015a001c595000516462c880028b130e742c445fd874617f228fc3a30a3d0ef61ce83bc8a3b0e8c28e452187461482244c3a10911121e1d0848687770e741dd43bf873a0efa068c01901a1033e00c80ce839b006c0e6449987521262296c3ab0a59125e1d484968fbf0ea43ef477580321dd2460c83b0ac922de140889c90630f2c06183fc816f02dc3a6885f050223022d7c5af00ad02de05b88b710fa1a2c2bd87690d091e562288564816f02dc3ca88b70af6231417f82811062227432f477f86ea1dfc30d458b8b16000a05bc831116e0b9443a80b68f2b20c445b88750f2a22d432f86df11730274228821b107a0f9c2a484b711751e5617280b785260c6c16183d705261e5405b4831916e0b9418d82bd117215ec2be88ad050223142a8883111871ea445887589063230c0cd88310539231645a86e4918722d434848c18aa222c245fc5370a7e144412d8780917322b43b488b8917b11d42ba48bb88a2159a45cc8b50dbd20c637286e309ee22841ef84c08ed31144439421b88a220c205bc769043602da45bc8b710fa19e210dc2df043502de16f80b7022d09a613c826900cd03de07b82c8916f22bc36988b58f52155c459c281053222c61ed854e915f190c456c2df0f8122ae321817f000d086e10d82ca915311443d445fd86ea14742fe86350c49229e1bd82008c831b6432048a5807203ca451c5570fd922862a88566913f066c32c489d813a0a6244dc101059922660c284ba912f217c32a489589d620d2449c3dd07c12246198840c911f14342ba45c98b92015a446c4a3068a0fea445c64d08ea10220a7c057029e17262d486330b911da616f8769043922261f18549110507860f0835e910f028c14c488585fe1cda441c4f70ac11fbe18487ef00ad16be31585ae91030b0c18d487f8032005c31c87d90c6d21f6051874c90f70a043ae487983f60b2a43bc4f70ad121d62218873850215a443184b7052d0f761ee84be90e3110c42f486f87560e9c266486d8ca2001a435c32110c521a621d840684f7006c00e84cc84d709ec1354867806601ea432c2810ec1218e2b2854907c121861e583fe88e70ed429f44718faa1d8a1bcc47306f211c242fc5510ac91906320806690bb1f5414c485b87a211dc1fd45878c66161c00145f38c6217ca42cc0c301bd215e01c81ea8b3f18c42cf4855814620bc14c48538aae214622c8564909f0adc15146058c0a0dd2426c2db0555212e14082b49093104c1f64847876e0d42422c08501c5210e17486e490830b8c151483f813a038a41ec45107c520ee2a483e29073030405e858e906f066c14e4835864212e2419c3b506a520c614d882f8a9a0f8a416c475081d20ae19984ca8e8709d4133806684bf097c3a18056905304fc254482781661a2a412c253061d16ae2d5805690470ccc263482184960c3a40fc0b1054d207605982a6820704a4081481b828a0c3a40cc3cb07c5205e15b82a4902b025c4014813876a12a22ffc5ff06e920461e583e0901f127c06e480d86421302405c4531009202627d84ba900f0964187480586420f9a401c13f100300b40714617832a0772300c6170b270dd42c986008fff070426547fd805a037a3fdc3b506a11fe60e081d68fef07040ec47f5813a0a7a3f9c43d02011fc616a82a48b1301d40eb81dd0462015c2d485890b92181c0a8802d07751fbe2d7862b0bd11fb627b85628b6b000c05485870c6616d2136c26d00cd1fae25980068fd30cec20345fb8b1217ec1ba47e7877214fa3f2c5510ac51f8e28a873c8fc3137c25c47df825210fc24c47dd87960ff21a6c34f00e20d323edc54d07c91d5e3ab82aa8fb3108c3e147d783f20b2a3eac54b0ac91f4e22183f08fa307bc16547cf801a002c25f47cd8bfa0dd23e5c2db05991f2615d82a68f8f0bfc37b47c581fa0b423e1c16101d51f063b482ca8f7f140c2b447bd884202bc07547bb80de0c3a0bec1eb02fa07b23dcc45109511ede0fc821c8f6b06b415547b3835e09cc0f647b1867610323d7c5510f5b140c2b147ab88ba1ea62ab856484d709ac03347a783560a923d2c16b01d5171631a85c48f47194c00347a18c861cfa3cfc44307d91e7613781af056e078a3cdc79b04de09cc37a479b8d5209f435c47998c7e001a3cbc63d000d1e560d480068bb318d42ec4793857a09bc0f1479185760af435f478f8c961c14033478d8c86001a3c5c641000d0fce05883f28f1302c421080ee8f0f0ae415d86928f0b04a40804395872a0cb23c1c5170a1e1e0602b83750b561dfe31a85fc8efb0c741f7477b88d60fb23bcc41f07d91dde229814509491dd609380ce8ee711f4252477188ba15923b7c057006216a4319859a8edb02cc155476b85ba0aaa3b4c1f9000d1d9e22185688b6717e42ccc0570b3216ca3b2c45909491d8e0c982968ec3068414b475f85061d760cd82968eb7140c25d475985060a623abc1ad000d1d560cb84ba8b1f000c02b858b0c6a16aa14ec28105391636001858f0b191d4e0d084ba8ea30a0c14b474f85020a5a3a6c28105311d2e00183750b1a18c42ff474985760aa23a3c5570ac5165e00185990b2d1d1602b82610e8716a431985de8e8305940ac80668e7f06ac003473d8382132239dc0c307fd1ce60e285170991) (q (ReplayFast.packedGroup 6 0x278a4f4c19b0d7913e61e583fa89db13b427c49e7864623424f2c14d061d278e2ad878091e30ee447849e1866210024efc549138127760cd84be93b71ce441c49d9827e03724ebc0c301c10e561ca83ec93ab00b41a949d388420fba080c2d305960b6408045c1856a164409085c1019509fe0d2829a84db09fc13649d1835e0b6c15245a5863a0d7a086c109021a047c01e85a50b55273e010809301c513ce2798754939b0f441e9874a93970a2c146858a93930ca42db859c938f02c442649c585c619da4e1c1c103b5270623e8572937f140c3aa49bd835a192a4ddc67505ca1a923dcc3b902921ee23c1c53f0a720ee41d88782937306b43d149b785fa0bec2ca49b588ba217a4d9c70b0f0126c628186a6935f0a342a749ad8aae1eb24d5c601135310bc2a749a78026004425f49a5879a153a4d1c233045a075a147c5210a7907c6147818b036e07c40bd49a1830a12fa4cfc949097d25a616282a492c309dc05b493992721b6c4b089690dc615f42bc86df13261b924b4c4f712d1267615981da932b17c44aa49698fca15a437284510af61b7a4b0c96112721b4c32f86db13221b5c27b84f10a021b8c4ce885f0aca218c37285550aee17c436f8609029625a44ca499d93221b5c228844b0dbe15dc372899985ee0be43c0496192721b6c4b086e30fca15a437284510aee1b7a4b0c6d30cbe1b5c12c85391322158c2b4830f0aa6155422d8135046a1e0249cc9390cce26644b0499b864e067425f4999914619b42be85790cd219bc4c9c45110bd258633085570aca114433488a30cda15dc177866e9273228c49c8721132615e44b049938e06155c37682eb05da26442b185650b320e444c98605088e1c742bb82ef0e45264e2ab896b89e2158a49cc55712721d1c2b284510722112c278896b0116026c4cc857d0e16264a4ccc713132718144908596931b015c4b7c5e304c525ae4b5857d0af61c4c4b7873692d71c2c39785ff0af225ac39849398aae263437a86e90ac61594228839108961bc42bb86f709e218144b7808b01360f6c49c496f8bfe25ae4c9802701c601cc4b5896e932f0f341f04995922a206447f88050be2182430d83bd0952128c09b848892df25bc148858c93270c0c1808780931b155c17585630aca11441c8844b09e20bb44c687811323095c4c7c147061d2636385871305de15dc38b498b8d120b9c35c4989826e03040704987805a0d3a497c247125d18063008460930b0b8c17086729307116c4c0c4fd0ac125fe1ce83a10945035e06b81d892fb0e741d1853692f71ab43c049798a1e131a4bbc25d061d25d60c3858d0c2f008430b4187830e06e40eb4973828e16524b8c5f7066a132a4b7c02112db06740ee496b83ba05cc0ed4969864a0c841ef894492cf0c2c1624965808a0e624b1c6250a41258617f872292bf1c141c1492b8b5624ac3aa495d804e04ec071495b8e2a0e0a4acc14b061d255e12782590d51255618383050b55254e46885fe92a3062c25d49098a7e24241dc85aa929f075c00581da929b162c2c685ab0a2617fa4a5c02d03b1111622284a492930614155494788f612924a2c3bd0951250e1ce83a30a7925061c3838507cd24fe0a58934927b04dc49dc12101b924e62cb8937851e153a49ac39d0742129a499c38f07cd24c611881d6925f06f40ed492d87c60e341f2492b89e617c2494c23f03ad249e1e6842d07c50a46148891e924b17240a9492387460e842b94921851e062c1eec3dd0a9d242629f85390762242248fc3cf0a9d247634b838289f313e42ff491b834a12fa48cc5150ae5245e27684ba922b0f3422283e292271bac1c14911833612ea2fdc3bd0bf6181a487c6c5070524360a5813d0d09242e18e84be889f11142278604921314442f849078b2a24162fb833692070c8425f490188f212043c048ff804e052407148fd805a077247dc0e301ba009c41c48f98042076247bc3cf017a020a47ac3cf07c523ce0d682a491e30ec43c048ef830a0a92476c2e90db51fee01687fa91d706f40dc883891d313ec3aa48e7849e14fa472c1b9030e07622d9c39f0b660ce2471c2530a7d2386174867691bf0ba434848dd85d2197a46dc19703b9236622c81450211049e09380d091af1c2c2c748d5849213bc3c041df836a0ad405d80eb03be03b2246c6130b1d1106246844091a709bc15e831a91a30a14143858c8f8b0e5c1f8426785ae099c13a87c4919f11e423e85930b5a153a466c4f70d411f163e28066919715a42b1844d08be154c2ff48c981e603a420a80d0918f07dc0fc85ed00cd23162c685010bfd1f360fc878c8b13046c2c4464b8c9e001a31cc637000d18d632580068c67193400346318c72001a315c655000d18a631d80068c4319241c146138c8e001a308c01d000d0d061d38340867b0e9c19e433f874e0cfa2f6c649000d0ce61cf8338866f0e7c19b4335873e0cd22f5c5ed0bd517762f685dc8baf17b42eb45d18bda17422e1c5ed0b8516f62f685bc8b4f17b42d345a18bda16821bac62106e9015e310805680071884001460d8c4218322c8c62b0b21180e315862887ab18c41ea45d38c62174a2e6c6310b9916fe31885be8b7318c42dc45f78c6217da2f8c6350f99162e31a858a8b6f18d42f845b18c6a16da2d2c6350b4916a631985a887ab18441ea45ad8c26) (ReplayFast.packedGroup 6 0xad4012802b00fa25542d880a895e3070457f4a6984ee26fc3574a1385fe15e438c46d983261b64437c099053d1b661cd84710ec62954223845512a507360c08af10635060623e8a130949019643781cf00ca06040e6450b83360762101c50b040613ac580839b06fa0dfc1bb86d90d8a12ec2b18191034a155c2aa855315821d3425c856905be0e3433f8a690bfd1b6616d87470db12c06275837d06fe0ddc2b1855705962b0257fc711096617b257ec07d05692bee12887808a170dfc1bb850a95f317c412082510b552bce1ae86f895df2bbc2f6420380ca0dfc10181830401080e57982028ab316442ac4af7851a2bd605e82b495e707e42f64af186fa0dfc1bb816b02be1c3422c867e840701941bf818304052bbe15b87a695db060c1654aeb83361b32574c19d064e1302573c1ad14fd2b9616f87d6898313dc2604ae3838220aa570c09f11a10b2604588f4840f0a0c1648297040e158a56fc50311752b7622883e695b70ae41534ad9846a15ca56bc02701c12b5602b862c95a703fc1664ad181660fc2567c50108aa15a2505c29f052e282c5564a9b815a2a6a2e4c199031216320a8c5c902a128c60e0802d1461285650a84be932b0b7c1664943804e292a47bc08b11ed233e1d088ce8493097412449239246265245fc97d117d1e0e4a18782929b0e8c4a64a6f926a29ba28cc3a30a3123c61ce88f094230e84508490187422402566c7170f012b2e3898780959319f43c048f7851a23da220c463088126ee4c289ba958f02cc31a4ac5815a18e2561c6af07052b0636c8382868300741a0433f803a0cfa51dc027004228ea168c1fb05a1276606189d8957f06b43154abd8a92158a48dc32312352aee38c838295731e9c315424389f6090c29c4ab780320074206433d803a0cf255ac32d07e12ace0d5886c95630edc0a684a8955f0edc2534aad92d6285a555c3b706a52aa618f83230e952a9e2a88572954b11642b44aa38ece0fb21cac39507dd2a860c282a8953f06ac31c4a9d83561e5a54dc2dd054d2a660d5862a952f06ac3d14a958356192a549c6ef04a61aca548c6ed04a61ac2547c6f304a61ada546c4f709752a2e17382a2951300e40f64a87815e10841f54a8588ba2062541c55110a119fe33f83829503134c19d84cc8c23001c31986110032103a523c1c1148d074e0e982b4907720ec2b04a7f85ce1db214dc19b050e022414d496b8aa625aa224c44908f212922acc5ff0b5a15642a74a7d876a128a4f7c9ef07d127fe4ff84be8ea713ec3a94107820e1b7c22c86d70ad215943ea855509e20a5c53dc85d0322069404688c494f3116404a885c94ef0c8422e88629437113450d4a01853e0a5c046809f0a960a143ea858d0ac6113422f8a00945b28b414b4a75889211e42514a73871e161a538c77d097d161e2c385ef8bde0ca2083c1070da615f42bd86e313e61b92083c10710fa1b6a42ac45310a929ae04a874c820f041c0d2819114d61b7c36b828105e60bd417882990dca02342c6859502820c3c12e85770dc529ae08381a5032229aa536c1b503cd29ae0a2830f0dae29ac0a2830f04560a04179859514d20a62535c14500ee116425447d38a4e15d2083c10706860a5c14f8285050e027c2c385ef07ae12fc25d838f0651041e5368107052e0a7c25f8285050e02140518095013e0c742c686db0cbe1b5c53586df028a1f4c537c22b0952129403b81250b2929b6083881b0dbe0a5c14f84bf010a028c04a831d0db6197c535c41f07d6110c3ea4a69811a1632533c22d04521322083c1a50322041c3a6808d0b1a08ac36a86d705e6165403b806f06a612dc46541078e9a06940c886d7011a163418788cb020e13c450d88c48fb71f6c14c4a6583220694468858b14c7023414c4a618322163252fc16302ae019a52ec413080d296e03780710a7d28a652a8a5b0aca15a42a985051451296e223845513c92966038806d094d295e0c68a0891ab05cc14b426185e20bcc2cc85a90bbe23542238455049218141308a558aa613d42b148d58b52177c2b285690aa6155446a87810a0a0982529c5930c3e1222528c25d11ab13f446a4a4f8182046c0704a4d8c36121a525c14901c1163e0de81b90b1d292622189fe83a7074c06f4a0f8532283c2b24891856a132c05d8890948f030c19983ff0a9a0ad2522c1b90569290e1e5873a94830c7451fc4f7097128f622884a49477272c2d54a3989e2062c3a54a378116026c2c5499d933a038251ac4f7106928ce059877a94630bcc17881d903b606740c58257107216ac517c9cb056928b62a5856294570e143c04a2994362792513c0af07d528962238568944713dc510c4510ad1049e0938112943f057c05780ec943b111c50dc5550ac9286627e8568942f15942b18391088e17fa50ac1c10fee0d1c2654a13825a0c6a4f2c30f05e60bc40a687808257095c4f240d182560342508c47f08ee1e02507c0850f3d283614f8297141702644684a098b5616542c588d101120a62503c4f71221281627b853e940713fc2b44a0189e217fa4ffc31d07e127f627789fc8493092446a878113fb154c2b145198a3214443c049fb903a1b6a4fcc13f0ec927de04283ec93eb13842a749f389ee1f924f8c0b1055127be18e84b893db0ed425340cf881a101c09580ce93d702c41f649e38ab2))) (q (ReplayFast.packedGroup 6 0x17e4580856f066a1ffc2a888bb154e13c4298851c8adf2c2c4088337064a1f8c1de43dd85ea1bb434986e9049a034c183830508a22bcc23a847d0ae215bc37783dd100a1b9c39e87e90de50f76140819b07ba20da3dbc1ad0f6d09365a0824d05ea2c6e541867892571ba458d814312552c6e376867908a61ba425483b712572c042ca4471827211c2126cb41168a105408280d305ea1ba434986ef08fa154456c8b1d05fe0c1c22a84470da621ec35f82dd0eda06143c68ae70d52093449547158e2a1a32579c4a51636128a402c32115e620141f0818b033a0f3c2c885bb014d2d1659e8b40968701d40a84b4185ea1bc2593c073164d2cfe19086aa8adb153c2b684c8967b0bd44c986ec933f0c844cf4a73853e0a5c25f84bb050a0a1c0098a7296770a7c48d8285050e16d259cc43b07d92cde37c86e48e7f1cfc01c8b308e7f02c407782a900321cfa59ac79f10bd2cce00b80ee966302c41ca4b2f94b2076a596c6b716332b944364b0d94c62c32126c24d16312cae1668b298fe60fb2593c077094d2c9617786bc888b11e42224b238c4a147a590c3d300fa0ffa0bec17d0c692c7e199834e963b2b6425284a302362c6e03a814e963329640ee4b1780da054258ac3330cf52c4e128830e9583005c5604b11943629544108605026205042cc4b0f868a1f82557c143155d03e607c8082961b17241014a63850e298a585c47d09f1241e1cf89069613195437288ad0d752c1e36d8b0595fe1ac2101c203052d2c06229880b15e6023c050818b0b192bfe572863495e70c84449880495e32b642fe85728083010408b4aef95ca192a0b4c4b10705056e0b4815b00cd00d601a80f295c301b40ed4adf911e14ea560c03500cd29a637984b30f19297e57286388d5f1abc3964a578fda1c82514c7ed0e5d0d561f6835507e1287e1ae832b86560e0a509c3bd0945231e247840e80c7123c03148af8da6221e45786a88e870c7422183ea8e8306840cd868c8e3312a421684888e2b2b94314426b833e295a02ec05d04d51c4602e8a5e84db0174136470d80ba1d0a133c05d04cd0e0e02e838284d30174134406780ba019a384c05d0e811c1634586f995ca18aa375c31d07d51b6604485968d8b12cc3d14363863a0d8a357c4b30c951a5e2528387094d19fe0a588248ccb05344bb464982be234a30cc0890132165a2f6c26f016d173e27b88ba8007000c2e781a687572a8425d43a980da0d4a1d3c33307f50e960b982b48737155c18c437f89fa0dde22f856880bb01741bb437d8b1e0ad21bbc5ed0fca1c6218cc4ff0ac50c5615c881e8627057c18d420395c20a7a02ec4f700b9049e056884080cb10b42b2405d80ca0eac1d282030e2a01742a3812714261c34332837d06fe0ddc35783190dd609f418983150af21a5c38c86d90d8a1544541867f103a2b7c3824319847e2562093c0650cca0eac1d282030e2a01742a3823f073615f42bb86eb0e3215441d386af024e217c187813d028e04d43f28a5505ee14143c08599089618643178318874f080c38a83a5075601742a382730d2e15dc38c85510afa1bac0328665047e0e6c093885f061e0bdc3f28991072204f408d85990b5618643178319089613c42f8431989361c142308649083a0dcc217842d0e121be42b983fb06661472032c71500ca15f42bb88c70dd5049e1d283a910be0c3c221812d095d01961d583a504061c5402e854714d228a4375827d06260c6418a85790d2e1c642a8870d024e221c20a84210e121be457180650e21049e1be837f06ee2b04384847d074e1c1442f844308b219fc0578127143d0e9e1d383a508a20f2c408831d111a2bca560c3a70752101a514c6af0e1a08fc1cd8a2894d31c5402e8203074a0eac2a38a1384ee17b42c1498d805e167c2ca4649874e0ea4031c411080d017602e80630e1a1924463c2f50e3119262bb871480c7018c38c85ed87520eac2ba455981661daa238c14d0b310396228886a80c7126c02e830b0ad6160a02ec2030e2a1bac072869709aa09f437c85790afa1c6438686970dd60df41bf837708e2156436288650eb21abc56082d70c92018c02e85ed118e06a410e455995de0b843d786ae88e3154434b86eb06fa0dfc1bb885f08b219fc23886c505c62bba238c4470736246c556896b0ac6234414b854f032201fc46241cd835e213a072c6eb0e2a03942be870c81cb1bac38a85790e322bc40728665039a030c07286650dd61c541bf837d06ee284c56085790e320734060839b060a11c40ec81d7004e16a42ef875b04c511c638a86eb0af21c640e682af060a02f4060839b030a11c44c688ff0292009c042899d049a01dc35784a9109a111c22a84510d8a06242e48558931b0e6c0c5883888e30e6c008894f032a23fc4c641cd87360ad44a18305060e255451d89cb03b2004406f40e58e2a1bac1bf837d06ee284c5608a690af21c642a881cd0e1211c436282d505722bfc18d80e5054d2bfe1d383a908121054443c7950e0911c63758649074e0df41bf83a906ee0a0415a80bb081210543828451110e11c458041cd8dd629a42bc87190aa207343628281056a2bfc388854f16070fe42654aff81a61bac324839b06fa0dfc1bb84cf0df2066c4328a0115fe2c06357867f02be02da0e6c2d50572073257fc39b050220dc285819b1402) (q (ReplayFast.packedGroup 6 0xbcc45b86c306d21b2a086c04f05e20bcc45b86c3021a15dc36741098aaa154c084437196fe16aa136c7ad0d19013e02782f504da210a1b7c06f108909b6174826d009e1b5c36f82f105e60da60a58451095225642ee856510c601dc2a98a2a80ab295457d805484db15dc174804f0dc61b5c17882f3021b226c2ee89fd0213092402ac98f0f01014e1368bb8809f0434027893f0e15013e17a871706e20dbc1b4805500a6013c1d1839d0aee1c4c29d897b0c261f2c33e80f5027a025c22e81088c270b743eb86128a77094c27f853a8f0b10fc3c247098fae192a319c709003a18cc24784ad0811043608682f1028e04d45e34bcd88b623da5e5c2350a7128662818a2091ef14142b443db81ea23da086ca19061e0f6c08649b385ba1a2c34485770d090f6e17985dd14aa0f6c4318569071e2bea1edc25104a60bd4228845b136504361ed810d143308ac187410d88ba025c179830f1432095c431883b071e273c08643db85e20f6a5e4c18515192f1e2ee896b17861e021edc3db12762f1c1ed82c7061e095c06e80e3163a015c15982af03aa20e42ed896b03e605ea5e3c3db14330c3c07185dd00de2862565c5dd0faa05ec3a549b3959a26cc2bb8aca978b14042b443db85e60f6a5e1c45b17830c944314bbf8d762e8635a85770d710f6e1ed808517420c2c069830f177e073c5094bbf8bba28663a282491137116c50c43db861e01bc07083db0bbb155444d43db92d617744318569071e0f6a2eec96b08b60f6e04d808b058e18142ee859703e60acc14583db10c615a425b817a87b70f7c1ed84b90abe153a5dec1710f2d2eee3eb87a2977300dc03d44b5958612d43cb4bb796a60aaa51cc903097e28e425c4bb5968a02940cf829e968b2d142c647b3857613543d94bb3870a12e25afc2bb16bd265e15d89d09207112c4cb420b906a082c48147b380721eca59dcb3b052d2ec60d782c4975f0b6c3eb49a3896e268a5d6c17f10d92eae573864a97532b9c0034ba78a0226ca5d2c67105ce1a325d1cba10cea0b7c3524ba185ba0b6c3394b9f882228ca5cec44717312e6e3f2885f14aa0e443004b998a0a13d43024b97830a1db25cac39707e10efe2d48607077d2e4e16e881c972302cc1ca4b8d971a1b3a5c7c3d107f92e36519868892cb0f0428489648057095c5b94025804a00aa375c0850dd51b16362873297171ac457f868094bf297c32f4b898a0212e25c3c86101c200b40138906970b2b041af4b8396a60a8a5c0c2bb16f92dfe4e5854e96fb1e9c318497f8d6e12cc3cb42078aae081a07dc22b01f5183e4bf860e87670e8c1d94b5d839e2d725a1c39d16851ede16d87b696f702b43cc41cd85c20732093c2b9024d0e5e1cb832c96f302445bbc28705312dd612e8b7382820c3a5afc42316bd1cfe15d873e96e30aec54d89d10ce52d7e01c8b5e96d72dac3704b5196a21af25b7c84505551c5638a869096db116c28085608fd30a943f4867296af04d45ab4b6b965a1a1a4b9c13512e52da62b7868896a32d443524b67805a076a5b2cb190d0d2d8e5a982a4937326e4152495393fa254a5b0c9b90d712d7e0b080ad01e52d760c28b5310122a5a39fc1af0e7d2d6e1e583a69137112c2b243818702226a3e8c7d1041d2d6634882dd0ce12d4e5a98a9d835e2a725a9cb530d192bee1208afa96af051c2d54b558306087205ac3d701692d4e0d68628963b026c58e4b5187ba19d25a7c2dd05452d3627d88988e2b1c543384b4189be12ea509c2c5054d183e2cc89010c1e284a2d0c23109910f9e1f384a901c601c44a0834b077a00c42d0860e95f7295457d4b3d94b2038259bca5512a52c7601080e292a7217414c844b12a52c6e2f9832895f32bbc3424abf8b1616740184a8b80de002c50445c785e6171a537cabf05491cfe0568a8a8df3095c39f45c795f227920a1c1430e621bdc38b86f90da22c7422c8455088e1a2c179896b13ca2c6c35185c705ce29bc35d4b1d82861bdc37c86d10e621c5c179896b0aca15a42ab85550a02140c37289e50d760b6c2e386a3163704ac39f4a6f8482299237cc1430dee1cc437c84590d160a043b0838b87161aea37cc7310e2e0bcc2b2856912d6155428086f894cb0bcc52a8afb13c91cfe1228acc8df317c44f282f1061a2d242d545c785762ae2147c625051d00ae015858e8b471be435d438b85d22cda0a1cb4102860bd41c582bb05fe1b4c54d8b1a87172cf417a86bf07160a041d4c551141d0e2e59a85510dd2034c20a842115061bbc373847d163a2a9c56c844308aa111c183838b07e21ba418e87e107661e041d484a687170ccc20082b30995082615d873e840716ac2ca8a65040503ee2548a6f00ee080c2d785a90b8e168c07d81090216027c1c5820900792d2e27d83b511c52d2603b84a8968f1e9c31a4b4591a2063414b414382862d0259ac0850e992c2e17f86d2960311f453e414385ea050c58d4af395e61aa2126c0850531050e0a1824d16010ece478851d0bfa18bc1d98598960302bc59a4af38fae1e32495c3cb079e032a47ac09111e91fa60d68630819b0334204456f95ca1e8a1eecae50f31050e12682f50d260f741838305028611d423e85710dde1cf4379856f0fd21b9a2b7c10512561bb20a1c305060e1bb422986e9094a128c0a180570b5216642ca862d0c0e) (ReplayFast.packedGroup 6 0x27743ea808514910e96140874d141203541d2467f96321b82032c04f06161c3c35b8a8f09fe19fc0fa88250ac615a430a89730aaa08bc0328460910f04f404a8299061e0be417b8285053e2a2c0714805955a11b450546e988da2832306c1ab0ed906de52886ed08a215a40db85030d5106de52886ed01ca06da113c451020a034c40241b789ee13c41138501036d089e528899b0dd906de0db878d110e1afc17380ad0f6906de498856b040a294437686e90cc211441648a39096e2e340db822704c6077430683bd0bf6181c48a85a901b6251a306c4a9026e294a113c5df0bc616a43068137128906de22882c9036e089c1148aca94a7128c25480db122a206452941b7971a0b240eb81dd036e1d2c2c689150c16036c4a2493194a21bb4228849b0dd21bdc2a881430cc20b244cd8b6d145613dc5308a39096e2e345d8822b12612ec6228860f120204dc51e4b8d8292009c254807703b929865b683211471294644386bf14a229843544b77897a29244504a51839e294256ac08916ed0da65bc8368910f066c56a8865110d2276141889d0723155c14187a912d6158c1c889aa94f715a42b28553143629ea5bfca55179a17742ff4103887e040a5b9c4591405246e2a7891b06bb0f4c1e889cd15522e22065c2b50242032a0f0c1e106b92cde17882f3166727f450d837f0f0209245b9435986b20fa2504c01114112c5e12d81da9627070415a4a4b8052292a56fc09513b12b563a886d295a30a2417e837c957b221c33c4a9183821cf415a823514752986573878c94bf0b7433c4a51937e1a4a1c9c185109a0e4a0e8c1d1056928ce12d82470f0128ae2a984f10ac126ce2f9860a936311f420049598cb6297c32b493b82362c5a49ac2e30166045a46bc5590cad234652a87d38ad211542ff471185be1c440fb82ce83ff07fc16547c989ee28b21fdc3fd07f6032448347498ae608ac4f14707871a0d4a36bca55142d1b0e0a584a5024a24d425485690aca0e242a987808d5b052c22c89590456286c2b4856513f212a449a83890aa6049403b8780836306c405987490d5906c60d8864f01661f240d886ad839e00ec31c467d88420fb2327c2dd0bb30ba43c544ab839e00ea201c019166509b6059826d05510e4e354836b832e1a4a136cad1063a2682135c4ab0ae9084e0cb88fc84231a442ab826c82eb15942b48557136104d621d83f0821302c420f80f280cb0e4c108403b8076019435980c30d5a15ac0ba82f3093615dc35c86c305e227f42d7861f06d6158c2b284fd127625ea032c03b0e0615ac55e849b0aee019409a403b8e060c2c01d86ad0212161435a852f02960c3c59b826101762c9c23a840b081e104c0bc41098aee123c20886b9081602ec35686c305e60bc42d581090ce628cc352828105321d3c15a8099011205cc2c5410993fa1b0c356813d14360c3c468897a80771c0c185803b0b0a042454982f105e62a445898a60821300ec084814b121a2944421410994aa0bcc1788a930a5e00ec2b58055021105e620187d3067d04261788b1305d21b5c297856b0c9e04243f587068213132415981c301c20374004808511ae021c54a89b3055501561d18ad50a3d00ee2bb8411091e102c05d8a9305e20bcc01d8055025a042427f8569088612bc1d6830d15bd0426389826b0d9d0156412871314561b3a01dc2f305e22a4c519803b027a1a2433e85ab0bb20ba4129810880770a4c17982f11526209407080dd0e262e3400480870b56166450d89cb0b1601545cc82b502f205cc01d821282eb2af45bf86ad02ea1ad25bfcabd0d5a1acc35a80c302962cda55ec2f305e22a4c55e814b162724d44e84abd8e4a030c1d04a93828e2c4a548c14b0d961c2c1354a618d961c2c5154a51952a1562383c72d0e1e2742169c1830f0a0b4a36bc6df0dae274209acabd026a051c530830b0e522a4c3838a510d9107d60fa819f1419298606182f107432a441cf83a1080128ae187825104820bcc1354065893615ac55e8147026a04f424d856b05d228ac1788a6100c92af6178830f04a609441798713157a1ca2515c6e30dae094c5154b3781c20c3c03782f105e61d1255ec0c3152316bc2cc861f06d615942b18b9912770f4421683fc86d715242aa848707f9019652a806506d6141455e893a80cb1a0c56480c30aaa0f4403283fc92771a0c33e80c30b5e24ec1fe4a618ab206143ad4703809e1ac4381830b13a21c742bb8721152228aa528c2f1061e0bcc0a3826a94570ba418782f105e62d5c2ec810893a3052c187825104c1234652883768ccb17fc2aa8a1683eb23440fa4215870e18020fac29901122d120bac9590cca0982084ca5509fe15a42b181090726084410a817503e909ae135874e88db0694530446588da1194310498f905a28f24bbc9d10d75241648285fe92cb152c3f64953812e2a1249fc18b02f518460028610873b1a9433a8557073924ee30f84868f4f1e9c3d148b9979a177457d48458aba153a421c2e90dbd1fd61558bb1054d1c5e3c285748d87051c4bb4613879a0f8a086c18511f9013e17482f5021a013c36886e505ea22e4398809d0e2e217444e84430896116c22e8285050e1a2c3fa87db002a0c744a98b370e961cdc35d84dd12ca0b7c5698aba8a77046c49d439d87ba1af21b4c5dd0e950436027810d05e2)))) (q (q (ReplayFast.packedGroup 6 0x1a1c43686b709fb13f433f486d81f61cb4402873309fe20363f28bb0900b03ec5d44285812a13c42808ad505320a7c14281a50e961f6e226885c89fb0434366866b0506155c3ed809507ae03ec38785630aca27f427e89aa8fb7043414c86cc8f8b19ac08688b70d991f0622188768eaf0ee412d853e8e4f0bf447f82fb0b661fea07dc10d0d9a03ec39987270d0e219435b87ed0aae19fa3a4c451111104ce1da8a75160211f422b84a7155e04cc28c87490a791c9e07d87330dff13dc55246e1944a27f43f2856908aa17c44b146d7814a1f6c00a829e89df2d145bf443988da17fa0c3c5190e9214e207dc10d0d9a0a0407d86f30af21cd43b086b705fe1b840c38b6486232b54402428f882a0fb20fac1f50dad061e07d86f30af2061a07dc2f3051e1a1c40d870f021a1b341748687028a11645318a1b01f50a3e17486e1021a1b344328b2c821b0a3c277868705ba04343798a0d055610e438f872709de1a1c188872d030a2a2c5af873f0dfe1adc281880c88731c9c277868706221cb4147843915161562393c28f09de1a1c16e810d0de62834335804f0e3e20743fa82c509561a7e17a873489df043437984ef0ead18be22e88c08b970bc458844ef821a1bcc277871f009e117433582bb118215a40428acb055113be0e7810d0de60c44396828f087219ac17a873500760b6c5e34439883e082218cc21510410c4608686f30e1e0c64277871f08721adc188866b058a073c4e84311863213bc38f84390d6e0434379828f0e1e0aec34f824b06221a1c16e8559030a083e12582f305e204ac2cc82cb128e07bc2aa8b99041d13be18c810d0de61c3c02784510f2a19ac2a9855510c60aec34f82f3025615a41c784ef13c910e614782db021a1bcc21c866b0fea1ab4506868688730a3c43689c686330434379870f063210e435b824b0d3e274433585cb0e3e02c453045cb85e622e221cc439051d13be122878086330a3c18c86b708730b6c5054319851e0c4434382dd103a140c510871e8623043440d86f2851f0434528411f85d21b82086c11f0e6615e439a8bad14a6043439682b70d3e0a3c22884590e3e1a1c4988558851f047c399857910be1cd208fca53057219ac086872d056e1a7c297870f0afe15ac14786b7063213641d883b9049e13fc29c8553046a047a147c10d0e5a1c9c52982b70d3e0a3c1238968851f10e4297810d14a615fc2b582b90cd61cb415b869f0e1e0c4447885cb09fa17c4519828e88730434396855309de158445d8459128a1c7a188ca530622194417e87c10dc1047e27f824f0a72148431386250c5e25d42f885990a76047c03f8555088e11ec21c47278aaa111c44145cb8a6e14fc290825b0c4a18bc2f8859908aa04dc25444d989fe239a1b1c7c51269061e5418734821b0434097c57d0e650436097868714a60adc34f849b057219ac3878363021a030c3938b9f0e3e136458e857b0e6a0bfc1828b6b09fe093c0c3853f133a01c441c44d994a60ae433582b70d3e0c2c38780d909b224bc49244d994a60adc34f82b904b601d429f84ff0d6e2d9449c410d86c613642e58a53056e1a7c15c866b01ba0384042802d004e00245178b210219172e26c8363025e1a1c1718a53056e1a7c24d82b90cd60c2c38781530e3e172c118892504b6009c5cb81dc8b971a1c1718a53056e1a7c15a82890eda2dac0c2824f03ad054e4188923056a0a2c502804d048e054c4a789cb0b95248e11881b9140913661b1812f0d0e294c15b869f09360ae4335830b0e1e1c9c5cf871f12460ad411884d901ba038458e80270116163a502c92504b6009c03a80df0a7e14f451b84ef0ae2258a491c49b06161c3c156857b0e6a0c1451d81db01c201cc49244d9924a096c03a8a0486c715ec1838734825f294c15b869f0a5e0ae4335870f12460d0439380c312a61c7c1be8085010e024c56b8ad1021a1b8409782d501c20aac00f802d030a1bfc20e84d906c6130256bc13b15ad043652982b90cd6030c15b869f0e1e163c56882b50dc215344e582d507fe16ac1558a2f048e04321bec0c312ba2f3c3fe80df004228bc1ff854d07a60df2517c337120e17d40de8a2e92472f3437082d51246280c5e386b6924715ec39a8bb914a60adc34f82b90cd6110c22f845d089a1c7c20883ed010a25744fe8922979f030409780dc979b2ee452982b70d3e0ae4335870f05fa0bec3d589fd06fe286c2b2871f0f02110c20889f712b92f1e32887c0977315445d8c57b0e692eb617f86e0975315f43964a5394a60b8435b850305aa1d1c3704b9d845216ca575c3270b192b2e0d785030d6d2ace28184b88eaf1d5c34f4a8b92621a7a530cab3055124c6436893094a72eb41524a518dc20ba43794a0d816602b438f804f0cd521b60d6886c941723cc43647118f0a102a08ac2df0e220452504c8b10ac9085627f89fd0ac615a429f8555094208524b9c3b70945251e2b28b9d0ac51d5e3ab8931937e1ada3abc931028204c44a387570e3d25a627b8bca928f1c3c1788bc69263286c4b582050e1e1d5c38f845d0ad2140430285a700560c3c4cd822b007a1e0408f810a8eaf24c44a281cf061600ac50d89470dc20b6c3ab80b110da06b44b4475785b619443ab494792d61c3c2ab82eb0ac614041768780928b19445d4868692631b345758297053e) (q (ReplayFast.packedGroup 6 0x8c409a842904fe18fc1af80db0e990d7e002864b0c720ad409a810f046203e4214827f0c7e04dc0a480df0132022446a848c84ff19341eb8645000a192c09f86310296190c09b8149025a017c00e8019158e1a1c113863b038216cc3fd840f0ca615e41af4227800a0f5c56382b7054d04d6002864b0c72043c32680f9082618d445481370c8e0524118814b13261fba087c0050c7203e432583f5084a0f5c087808513b218c45638402821f0014325863901f20fd4213810f084a030c09a83fd044e09fc070436181860ad411881c1120d09fe24f814908fe030c3ea843b0569089e002864b0c72030c07c83f5084e109409a83fd08ee11d439d810f0c560f5c1a182270ca20cdc2fa85f70aea16dc28685270ca60d0c32384ed0f9e12e429b83850651089e002864b0c72030c07c83f5084e109409a83fd08fe11d439d810f0c56191c54887cf044e0ad4264828b051a0a244e58235091a09fc5ab87ba844f18ec1a1864704620ab4262876f0a9e05240378071095214f432984d5044e0c742af84b8844f007400b83610a8615d209ac0050c96043c315834301860fd42a683d3056a089c23a847f07ee10f40a480e100de01c409a8065111e131a09ac0f9026a1434293853d0ca510f611886470b52166c21d80dd01c200242c780308877191c11885af0bd2052c24f87a90611089e2a680c3056a08c41e883d3000a192c087862b06860fd420082270382070c1b8843b091a1f3c4d380de887714ec5278009157d0dc60a48b3c86b712ec00a84b8844f08c41a180f9000a192c3238651066e17e42fb85d7026a149c3298227038e05cc27684ba844f17dc2fc82310c8e250c0dc85950b2e0084527413580be15d413d849706b604d2087c343018611f44d883fd060a0c1c2a68549056a2704262850d0ca2241c13d894309a618ea07cc0f9044e001408786390c960dc421d864d003a033a21dc085000a276440c8ac70c610dc6042840281f303e455b864c86bf1f7c24c843b022503e61138005021e18e432580c301f2052c07084a5095211dc03882f10d8503e6002810f0c72030c113864b0c860dc431f8281056a08c421e835f00ca070c56f87a901f20f4c13f8125026e129213fc6470fde0c240a485e701ba0384004858c81f3030c14082b5038608c41fe847f08ee03e404c827e86bf0014325810f0c72089c32183710c7e10f431580c305020ad4118805900c2017c1af878f07ea191c34f85270ca61adc2a483fd08fe11dc3d485530fde23c40a484a88d6f0014325810f0c72089c1b8863f087a18ac1fa805900c2017c1af878f0d3e149c44186528d3f017c2ba8b39092d10f60618281056a08c423e89b1060e1dcc25183fd029215241e889c1098a0ecc587890686e30164030805f06be1e3c002810f0c72030c113864b0d0e0dc432a847d05fe26c418383050ee6128c1fe8641027e15342a483d1059a18c41f682b5138210f423784c50c4213741d94687800a0b54171878b10a618c21b8c05900c2017c1af878f000a043c31c80c3044e192c1b8863107da11bc23386210962019415382ab056e061431d81c1056a075c26485790a96194c29985608cff0ccc032437180c2017c02c810510a62cac320435f800a043c31c80c3044e192c40c8831079611f423f80050c56013c32186470faa0ad411885790ca61ee43f7809b0c8e0bec2ab8370844f0014325810f0c722adc3268227010a110c1f684510c69089e221806100be016400280c313b214ec11380df01ba18c43c7806d093e0ff42a683d3056a08c41f68ac70c7e0a7400581730919089e41880c3101d043e00b8019044e18fc0878b3501d5043e002810f0c6a192c00e8017003204b433f84a5095211d41d684090c9a204418e835f0642191233fc005021e18d4228864a89df194c412863c88071d3431f4227800a043c31a864b002e006411382b901e2100c096815f010a18c4229801d0032206444584a4844f0a4c002810f0c6a192c00e801700321e3411380eb010a2dec318877708a611d440c84090c99089e002864b021e18d402f8059025a05b4002829316f6100c15d863b003a005c00c8451044e1294254864508ea0eb41af8409063a2044326410f80c2017c02c8017000a006427780b101f6100c075863b057204b43c6816d07da11bc0888467021e19fc31082e905a2190233fc8210c7913be31f82810532005c00c808501d6100c31f805f00b213bc0b685e5857a13f643d863a89df005c00c808501d604b420180050c96191c0af878d057e0c3c0e783ed08862d24130412f80fa0ff207dc0b10576100a07cc3090bce17942c685c5011202f407c406580ca1bcc07d872d025e13dc07d872d00ca2034379411f96f213ba032c065023d043614c80a5012213ba032c69f00ca03ec2bb872c80cb1ccc27e86b706162a3c07d8065021a041406984ff0cd70c3c29c853f023608d45a144fd963204321c8c96b14361d343a7809f011a29ec0c8845f0e950436343869f01f61cb43878577166e1cca032c10d100a1bcc366866b01f61cb438780650e660e443438577110e1cd21c8c4fd0d6e19fc082810d0d9a1f1407d870f072113f608688650d9901963e2871f021a1b34335886d012a1a1c40286f309fa0192436c10d0d9a259414c4805900a1ccc08686cd0f8a1c7c335874d012a) (ReplayFast.packedGroup 6 0x1e2c31e863105fe155c17e8a5514361594243845f0efd06c610781b082d7026c2bb88a30ca504260b582b90211083e2bd809a8363050c326805900c2017c06a878f0136006c00b80050caa0bfc2a886410ae60c1c16a82cd059605bc31883810f0a1fcc100879d0c7606c404d8005025a05ac31c80c307fa100456b80e10a9a00b41b041b18a1a15f432985150ca209ec26d841d06b212ba0b7c06100b2001423581670ab224d410c88a70091050e02c806100be03543c7809b08222ada06ac09b003a006406a864d0286013c31b84190812123c0a9c2f50ca9050e002809b01aa193400e80190286231c31541438c860354326801d0032103c04d855101aa193423a85730286191420b80190afa194c28a87b10ca1050e04d857d146a194a06ac00501aa050c32182d505c61e2c3d5863082870354002816f0136050c322845d0642204206ac00501aa1e3402781530c622b1404d8143133e19120a9c09b028629dc3224143809e18dc00e80170c8e001421181430c622cdc22e865310c60f142d241438c6e005c0028019158a1f6206ac09b000a035407cc57b0c55035604d857d0ca628d404d800501aa18c414981b10c72030c2a8857d0ca6260c418848307960ffc07c81530ca6018400e801b0c8e15ac2a88143041e194419b84cd0bea14b426e85f082a720c421686450afa194c1e580c307fe0c2c24d86470af6195422d8551090a050c182820f0ca2134c31d8153170d083e26482ad0a9d050e32385110a2a241207cc09b0af6225a06ac9530c6e026c0b5801700320ae407480851509026e00280d50c6a050c04d887d0c7d026e002864b01aa18d40a18453013603e410780851032193420d880b0c89083e002864b041e1a1c56d809a8287001406a8635013618c410781b10c96114447a82810c8e1b5c3ca88630bba15a414b811f0aa60e3c0c287970bfe050c2e4863a841f001432580d50c6a1144323878d05e20bcc10787950bba15a42a9838f13ca1e04113c30d1691083e002864b01aa18d40f4c45110c506c60af8017000a006431f8b7b057203a20b6c1d700de07620a1c01b002e1e4a088c111021f045c089804501fe188206ac10f01aa18fc140809b000a017c00b8299010a050c318815f0bca23220a1c0d50c7e0a0414b80050c96064414082970532004450d8a6308b215a42b285530c8e2312087c0d50c7e13f4002864b01aa18fc07c809b082a19343c682f30502108432283d701a6191c0e78299052e061400882f1021e0c3c40d814d0b5616542d885d30152000403e8b21056a0ccc0e3410f839e006c00b8647047e09840f3825d076e01bc329835109a219fa06ac09b00be016400b8005003202c406a878d0286043c0f482bb01d20a8c0b681af036107a608780d5000a192c3c6809b016203e420a864d08421914030805f00b218ec5718651096207a432082a70556039c0c2820f097e0c741f887f30599083e15581850c76191c0888117022603fc3108045041e18f20f4c00505d21e32087c0d5000a192c3c6809b021e0aec31d814b028a05be32786308297018402f8059000a2084174879705b61902088c46708de1882087c0b100be016400b801901d205b4088826c81ab00143258687062a026e002864b00c2017c02c801d003218e4087864d01aa153414082890c7e190404d862b044e20f43c7840f08ea124c4fc863105ba15640a582cb06be13a409681e90c41052e02f805900c203541448641050218fc002864b0c721534113883d0f1e0074087864d0032103c23a89f90c620b743c6814b02dd089e06a8005021e193407c864b044e104c31a854b0f29089e06a8005021e1934140828d051618e407c864b003a006421483d7081e11d44d385910b7627e4055409b80be016403080d505121904140863f051a0a2c2a6854b021e1934002863901f2192c1138ad9060e0abc1b8848d04fe026c04980130f1e18c44d0855884ff018402f805901be008c006864507ca104c3c74227821e09fa06ac0050c96089c31a80d5021e193400e8019131d09fe23a8610844f03540028639021e193413f863f0c960a5c1b18311003a006411343118c8e157c188436395aa191c51285630ad2154c22a843884ff035400286390c96018402f805906c61e340b782e90c820b74201416f80be01640b7810f0c9a03e420980050c72192c00e801904fe103c23a89f90c6202cc5ca811688071ab43184363821e193406a80050c72192c343835f000a192c00e8019081e11d44fc876d0c610d7e1af80050c9618e4087864d003a00640c2840f08ea27e431880b313fd0d7e002864b021e193413fc01d0032110c113c82d094907ae01688fd0fee2e740ec413584fa0c6a06ac0050c7203e4325812d029604fc3218631026a036413f863f01aa10a405981eb08ce2e5449a41eb825a001431c864b0296190c09f863101f210a40f48687044e18ec310876d030a1fdc258865083d302cc237836281ab09fc31f80050c7204d406c80d5017a192c0a58643026e0524087864d01f2191c209863503d218ec0f5899b0316163c41c822b03b507ae32381d9133623aa0f4c01b002e0adc0f481e303d613545ae41e9802e006c3ce863d056e245411f827d0ca60d7c5a681e886bf134c03284fb0f0509fe0028639026a03543a64135800a18e408780f9056a))) (q (ReplayFast.packedGroup 6 0x1ebc398401780d619a400b86f10d6a140c25d819700761a72135c5790e61099e22e883a84270b8c3b6401784da15e400b4051870a0ca44d983ba802f192c13386cb0e5e1ad427f80170dfa084c34e8a9500a21a1413d88350e39014613386cb04261a7454a86b509fe01ac334810504d61bc440b82d500a1084e35a806b0cd2093c109427b8ab201463a386de802f1cbc35a84ff11320d0c397827b002e1a74035866904ce1b2c342870b0d6a09fc37882e30eda1c7412784ff0a72136430b8171055602144a080a3055a23ec06e804d00a202f44a642ad8c2e01d41dd860b0c1225d44e580bd03a6162213fc24f009e0c6200bc27b0d0a1cbc13386cb039e05c435a84ff00d619a438587e50ac61cc42ab85530aaa1b7c25c84bb0ad2156400a838d0e3a1c0c3a586f107b6005a13dc3430d6a1cbc27f870b041b12e425d856906fe232c00a845d163501ae35a850304ce1b2c03580b10e3a02b40a3868480d71ad428182670d9601ac15d83aa80d7099c365806b0d0a083437882b90d6a140c2b185570dbe092e16a82a6841b1a7435a870b0b96054622f88f680d7099c365869d01a61ad4385810504f61bc4125884305ba208417882f302a20b2c03581ef1292083213dc2670d9609b435a82e3024e15e40c2872f09fe093c2b185570fa21b7a136c7310aa21eb435a4217846a147a0b4c2bd10ad04560b4816b042e03f408a417f82fe001a135c90d10490426209810884d303e4067426790ca1ad212ec0e301be04ec41c423185fe1b7a107c1a90c95081e023832a84030c6c16680fd00b902fe05f80de83a300a442341cb952e1fc2090c1c105020ad409087f90a1608ac037898c8297052c37141c98d7206c63eb80068297052c1654005800a258208ac0050229060e00285ec80a70014029416f800a22b2088c0050221056e002815a80bb001402e416b800a1c320b4c00504cd02de00280b682a700141344067800a019a0a5c1830f45051e22e85688287155c2b187a9040e10cc5cc411f89ee1c8208ec48102361292003c005000d01960b4806482231fac032410f95020192084c7b100c904060e5806481f7072403240f98676019206ac52900c9026e2918064812712cc032406389a20192030c4d300c9017e267806480b3133403240498a4e0192023c4b100c9007626183408037130c26b401989860cfa00bc2d505990016002809b012618fc14080f90092011c00e846505320a5c17a8085002218ac00b8019050218f43b1863b00c2017c02c86470076047c31b81090f1d006616f810e802f0014049863f0092026c02382f50c560a0414b81850616018400d8017003204b40b0830f0c720b0411f863303c6030c0e8863a803b01240a980930c7e026c00e8005003203543268063091e18d420488b7083218da06ac4b100ca011c02480930c7e0a0404d806100be01643238005052e03ec080878f01aa18e4179814705e20e92080c0930c7e0a0414c8085008e0414024809b0936191c45b887f0c8a2d6c199811d05e224ec5a1835081f7024c31f828105320a5c0c28085008e0414024830b01360014187823f01f618d445b887f0c8a0ccc43082b3105503ee00d8017000a03543bd8639058210740f18645148e18ea023c049012618fc140809b00c2017c02c8017000a0064318829905ea21f404280950c561e3c31b841f01d609ac02c80fb06f6011c02480930c7e001431882810532025431b80170032021404d806100be21f43c7841f01d604b4187823f05ea18ac14b818509ce1394292821f09dd03ee04d80930c7e0a0402480050c620a6404282f50c560164030805f10fa1e3c04a8637083e050c220862108d20fb206ac41f015e0352051c44b0c25012632180930c7e0a0404d8017000a006414c8085014618c40b3804901f618d2024c0f90c86001404d80930c7e0a0414c80a30c620b640b3808500c2017c02c846b0226045c07f811100920dec10081008223024c31f800501360a0414c80850c86028c31880f905b2059c235811301fe017c08881fb0201042620f80d481470214030805f00b2005c00c80a3012a1e3c31b841f0f4903ee45b86370bca03a207cc09b000a1e2c17482ff01f2190a06ac01700321f0a049c0050126176402c806100be03543c7809b021218dc20f80b1002e006407581610286001407d863b012604b4410879702960b440b5846308d218820b5c05900c2017c06a878f021218dc05887790135050e02f8b288213024c0a1864d00b2018402f809b0936030c174864102120b6c179863d05e22a4c17a83a08213026c06a80930286193406180d30616126c00281090c6204f418780dd01c20bcc115808500de0bd43fa83a10c790426069830b00b2018402f878f000a2b1c40e87f5058a18f40e7803b0f5e1952049c0050136190c04982ff01f1024e04d805900c2017c06a878f0126190c24d81b1041e19040b782ca8127190c0d881430c9a001400b809b00b2018402f80d50f1e042431c80c3093605ac049854b0aa210dc15a81250462121c18485eb0c45024e002863100be016403081430c9a001400b809b01aa1e3c08486390186006c3238a1b0aca158c22f85030f2e1e7431d896b04ba021c049874b0516291212ec0c30c8e0df410cc0df0a762a420b5c00505fe05ac315420f8c8e001416a82e105c6) (q (ReplayFast.packedGroup 6 0x16122bbc0ad0aed16162bf85850e010d9e26a835906cd114e2bf84530e01160e2bf870106c2114e1ed87230b061a2c22985858ad2140c27b86bb0f661cda2c1c3db0e460aec05685831176155c25d86e5030a2d3a2c1c73f0a061aea2bfc3db0e460c84431845d0d161cfc55986ba87b72a641ed457d887a2c8a2bdcb79176915de0b080f28ae70c8c25f44bd8666140c25c856312d615242aa8497018e0ffa1a5c35d14220e9a028c4fb032e093c0ee84bd0a7e296c006834b00a1150e4b5843a8a7b0bc4231452d86b20d92294c5090a0e257a1d1c46d050e153c03f8298823f14bc08f87e4872310fc1d1433b86760e4455d439f81f2297402f839e89b30ca42f9841e80632724018446b81621ed210ac30f023613fc29c8215046a1362132c06d08d506fe13281be8a4f0994332443984ca10e2156c265055909ee132827a841b0994106410d84ca043212ec26504b9048613281208a4b09944a3413384ca04ca291c265166d142e13286e0828709940a1421584ca08521aec26506b90da6132836889fb099446844ef84ca2dfa276c265146513a6132891a89cf099456844e584ca227226dc2650bf513661328b3289af099451c44d384ca2e62268c2650e95133e1328b9a877f09941df44cd84ca2662012c2650049130e1328b568407099410144b384ca2bea258c2650e8912be13285c6895b0994532449b84ca278a238c26508e1053e132814e84bf099412f449984ca2ab224bc265155112461328a00889f0994227424984ca0922247c265142d1236132858e891709944f2426184ca0982243c2651399121613287ee890309944ed447f84ca242223bc265136d11ae132892488d309944aa446584ca1802231c2650f010dd61328374888309942c9443d84ca17c221dc2650c0910ce1328598885309942d7442784ca16aa02bc26500ad109613285a888470994475441f84ca17fa20ec2650b29106e13288fa88330994462441784ca232a208c26510710ac6132876e835b0ac42654003815a1024208800307ae1a4c3c68ae5015a24e2001c411015a102400184eb09ee0b9c3c681ad0f362d52001c0ad082210243c68ae50da6155c0e78171052612ec25c8291002a000a208c0ad081202b40278639009e2b9446e44098cb6013c354432f80be0cba201c0f9008e21a4195439f86b209ac1cf80f9008e287a1edc2bb13e109961328110830f25f40c3420d89ee08320c1c22b17950016185800480b70c2c0c1405380b6014a0b4c4d502d10f1e24d857e878b126c2c143c18936109a1d2c49b0b090e8e24d84988743126c24b437989360de200bc4af002d05660ac8016873f122c00b439188c6005a1c0c411002d0df6256801686f7106400b4363882e005a1b0c423002d0d7e1e3801686b30f1400b43518922005a1a0c48f002d0cfe1e08016867711a400b43198aee005a188c46b002d05860b0801682cb059400b42d18afa005a13fc41f002d09b62bd801682cf059c00b426b883a005a0b4c27d02d109961cf83a3098d07d638981f4843312a42528077142106fe4b587d2814303fc4ca403b8e0a1aea010c3af08aa12a200bc6af04da1b2c050801700422eac3424021804209b43658017097606fc27589bd04ca1cbc01d86df05a21bc42bc82ff0e6100ee13686cb04ca1cbc00b884d0c960c443db82770de10086050826d0d96008400b818500761b7c42689c7010a086201dc03b0d3a25ac0c5819d14360084392870b0aae159422f874b051a031c58941bf80761a740df82350991008601d869d0382008437e82650e5e005c102870b142a06140cd86cb04d619a40168b67063228c453385e10de2098c2bc80730e62038c17f8085109a1b7a135c0a1082a2cc4010c0a100761a74385834308260084069826b0d9602c413f402180761a74050834307ea0f5c33481c10ffe0cd42fa85b7063212fc25d81d9071e00841944319833a062c2c589cb15e90c4601d869d0142005c05980b10c961a14334813d061e09141688baf0dbd0b4601d869d12d6286c015855705da2e9c2b142ad8336280213fc77d0142005c25f8185138e0aac42182e10de109ae0cd84bf053a004c09042198cd200ec34e870b0e4a030c10c426584ca228c36f426584ca09ac378426d807621ec34e42658e162cdc13f868481431c7413286df002e028422e8af88143028443b872e84d70ab400b42658aae28a4050c0a10d0a1c7401d869d0e1609b436f85570aca177422d829112d6266c3a5818b126e0f6425f40a18e3a1174050885f0e61028638e826508ba09ac1a1803b0d3a1c2c46088630ad217742b280a1011e0e3c2a985f10e9612dc2ce85790de200ac01781b903b109ae43586fc84cb117402786f110be09aa118c27104ca019a01dc2d10dbe155c5148231007615e437842318e6208c4168c01700761bc4156c2d70e110a1617286488077210c136803b0e5e1c2c59b868484ff09b4421420f89ee11b451641af88ba21da01dc843007619a400b820f0d9606bc4e3873f0f661c743428a770df909ee3a78191002225ac1c885b50ad2116c1b4420f90861c2c1c8826d0d0901ae26a8a888077005c107804f0e3a00ec03586cb020a1c2c136889d0dbd09b6577801680d729fc00b403b8d0a00ec365870b012a0a642a582850ac500ee421801705b61c2200bc6b5002e) (ReplayFast.packedGroup 6 0x14e1e4805286a70e04203423789aa08da035c27300d50cde17486e28567140423142af8256118a13dc92d124e098e21e8a4c846f00e41b0852c81e300e41b080f083cf159422a856309e210741d1848e82e712440d2819102e5077e2bd84ee83ab15bc22e86888303219435c828105d21b8c14b8191034a15bc344817384f6114a09ac1df03cd04be15b8b7c823f0d8445240618aa2009417a86790fda0b44344402588fa0094140806101a6037c1eb8aa715060bd41838305023e1154223812e822b1a2435c81150dc504ce1e980c707f904be14b82990fca004426f843b0b7a02a403f812e823f01d40a784a481f714bc1e340df80c2009417f82f51506264c37686810db60b640af8aff0d621d3c0c98699023e0af409a872080c30094182830708fa2a9c54180611326199c061837106a6212c1fe840100ae037c1d783d1098a175431681cf08aa071c28c81730a390186541847d154e0fd40ea826308fa2a9c26e847d004a07541578663154e2a0c099807508860bd433082ff0cbe195c0348355088e1544182830700c20b64286829300b20604253812d022603f4033823701f622020c0c59b076504ce182830705ea11f40c0814f10b61a5c2d54061866e0acc1578305060e0bd4030805f0cb219b42cc8132866f0abc012847d154e143442583fd080206d41e88331098a01641de8181066e198c03a85f700be115420f85110cd90ef623e8aa703aa2a0c1fa8262855f075423e8aa715060fd41a9826386860ebc1e0879e83ab2cd4012c47d004a0abc27c402583aa098c17f82f5004a0f141de80c3055e26c21e2c3dd078a207c34043c5953627ea1dec6670cbe2e4c32b402588fa0bd41838263004a07541828aa706a60abc4d8885b0566115c2d484550b3216aa0dbc1b70cf10db646b8666855f11f455382af0aa2098c012818100ea1154223836d07f2153a1b6c2b5098a0cdc2fa859b08790d4e23e80c306e2060420041d588b211f40ea8aa684fb0b5418a41d5860e11f4131830500ea109430384a5027e128c01282f5030226c442d82b303aa0ef41b684cb0765060623e82af060a0c1c48384c50ad9009654182ff05ea0f741a9818116fa00920c0c35305fe0bd41ee881d06a60f142ca82ff05ea0f741e5827d030211445a343cb86a616542d2852f05fe0c141d78451088e11542d786db07f62bfc2fe84f30d610d4e1e285a5060a11f415c82b7004a16c406f8b5b08a20f2a012c0250ce1037e23e82af060e1a6433383af005a030c06f80e106e20ff415a84a107a60d4c009848c8b630d0c1fa83c505720f045c843c58ad60f122d7c6910ce22e4c34c45a588fa2a9a189c2b9062516562b583c687bb0f7416a8a5e87bb2714369426385ea1afc17f86bd150619d416c82630d8215444e08307060a2a0c1d78455088e11f41ee84a7076e16ba1eec2630d8215444e08a83075e1154223867508fa0bd435f82ff0d7a15ac09685b114b216540a4865d0b4a0f7434788db0d4916c62a88305060e16be2cd8462875f0c1418382f508fa228425280750946137c0a783af01862e3c23142638686264c3638551060a0c1c17a847d138216a42218459088e115433a85ab0b2a137413184f708fd098e18286cf04c617f226ec47d055e15b415984c50801098e17f86bd05ea1afc16c850d055e137428d805f04c60ad4061865d150e2b4c19545ab88fa1094219851908c6181c2fc851b077a0cdc25389b10186053a2d4ca2b114201d427b85010c1d16963c8831b04fa0f1a1fdc47d0b490f2e03a83cb07c222341fd44578f0e198415b865880eb01d42524263836a0acc4f08058826711f4099890707f6216c4ef81d58a22146447886970946115c0a7413388fa04cc0a789ec832b0754131819511ca162a28ecb410a3916960e0856d055f153415783fc8adb0ad4581856c8b3b00e421080f289371834003407580ea128a012cae308fa0bd4183830509360ff42a6854907a60f4415a89c1037200942ce83b70b2a25cc1a981dd071a00542cd84d08b3b00942128057091a177c31685a50a3a13cc2ce45a5876a29f438385188b3b098c4b6449b85ea0c141838ae308fa030c1598599029e015c4f686970c5a126c4e0851d0b37137c2b1459988fa2cbc2cac47d164d164e13f83ec8b23095c4e1426581ba099406f458f863a0c84391827f0622289a20eca2d09e20a5c25f89e70a4d0cee0cc886e845f0cec1f441f3818603044b8841c82f728ac2c4850106ea107c2ed817b045e07ca0bdc58d03160a2c0dc817a8b1328ac4a884b913360c942684587833a23e22c2cae7000d160e53786ba8aef009c58b44538ac6152c2a98555053212e42b48147011a0e3424b858684f714042788a1b14c610e204fc09f14d619ba04fc0d314361d343a7809f011a06444b5841904f50f6e2b2855304310dbe1b786f7056e114c55c868b05c20b5435d86e50736214c1bbc2d10e6d0dbe18582e90dca0dbc16d82dd0d760ddc345436f8aee1c8c1b7868b153215621b7c3db0cde1bdc0e7813d06ee148c18782f305e21aec258836f0fe915fe188868a86ef0f6c337813d061e0bcc17882510866295450d84d306ee2b322bbc3db0cde013c37b82b708a61a2c04b845d0f5620ec372850312ed114e17182b715710f6e2bf870100720f6c39182bb0b06114c2bb868b08ba))))) (q (q (q (ReplayFast.packedGroup 6 0xd9c35440c58fda155c35380c70d56022c1da824d0d4a031432d81790ce62f242ac417988b220a2062c0590d5205e4339885304fa1a9a045c0590d52031404589f30d71022e02c808a818f016435480c70d720b4412686a5051e0d0c02c86a904961acc15983150cb605fc3398329056e1a34134813f139e05b60e0873d0ffe2bdc19a85f50b16272c11a818b056a05b40f9432980b21aa418a865b027e0a9c152879716a60214134818502e207040eb873d045a273c20d42b38d4a016435489bb05aa214c353417f8d4a0f5c0bf876c851f09ac20986b30497009435d824b018f031c45186a6818f0d0c12680c7041a19ca08ec24d0d4a016435488510ce6261408e4257887e04a41d0424d84ae1f0412b8281147e0c74126425783861aec125c05907d21aa20e2c58b08d1070e14081698aa21f942788501052e217c1d189a9083d01664b58059038a05a422a8447091505a60e2805912d6020c0e1810502d21ae43f684f70aaa14fc1c38464838b01644b582f50d7615942b485550a0213dc2458ba080b3020c35881c3061a092c03b8059088612a4188405981061ac40e182f50d76092c12b868d0956196c05780590389092e4b582f105e6092c3f684f70aaa15a425c838d12f5092e4b582f505e20bcc25880550e7a04420e1c24b0ce6148c35c828f0d56148c17982f10632116440d8ab103850a3e339896b1436148c35c8343063211640a284a90ad20c3c1c4807709b5070e0e184b082d30bd40b4424b85ea1aea101c32900260034071420196ea0bc41798202838b19f435541c3805615a44b58a1b056505fe35886a501660614538417982f202bc1f6846708de12d20bcc15f0842105435580590886119c2378ac302fe1ea435382d9040205e20bfc2bd02f31acc3468ae3008d05d60948390821f155c0f340cb8a6e08b412f40c782fe1a92052c3051201024651585610a0210ea045c2d10d51018e4d4846480b3016435c8063011609fc52083ea8117022c35980590d72018c04884f7076a14dc239822d0a1502464158333147e070c4bc831d06460fac1ae827f07fe216c063849680b3022c35980d307ae0244140874d052e00440c880a50d76032c0da810f03ce25ac2aa81750ce616d42bc807d0d520bc402c417580222a94046c08d0831043e04883bd0e9902960c8855112d613a2048c6a50162022c359809112fe20ac19981c50386131c1f8831d097e12e41a7834d0fc21404005834a812302c42c9408b851e018e04280b1021d01663a083430116012403180590e9a0cf404281790729022e0c8819b01161acc19983ff07a60292045c343003206440cd82810af20c643a681e70d520294042808b00fe154c32d8415080e11d4048831d096e1d9c1f540cb86320a0414c8011043225ac0c881e708da155420c81be814b0a0414c80110106041404585b48123153c2aa84b90a02157c21d84710949022e34684ab0af21aa2041cbbd01161a94041845b10e5020e041808b0d4a0244052858d05020f2c458808b10e61a92045c17501961a34041824b030a00440c583c107be0c9425b808b0b1a159c1e5c5530aaa107a045c08b011e0fe432d43c18106092c008818501961a340ba822507c2116c22e84d70ce6022c093865a844b0f3c112424b897e092c25d43678aa215e435d424b89ee1ae404183df02ea15e442f86ba844b2e2426b4009801200440ec4219851a2bf20bac0cb0d1a020c0ba83df01bf116c25c899b0abe037c26b417581961a3435482f50d7628ac2ee856910c613dc1c786b908760bc4179843302560c62065c08301961aa420481750a4611743b886b9143615a44318553071e0c7459f803904320d841b342198882187c17a877710360bcc0a282f1043212220bac4090576073c149808517062e8c35382890aae2822065c2b7039e020c04280cb0ce62d4c42040cb856e020c042824b08ba05d2041c0cb0106114441d40ed8a720f0429b4083821e032c04180ed0d720a4c2ee81cf0f2e05c44b5889b147e107c25d83270b9a069a041c0830d72032c41d845101db03b40b4c3190d7503b606587e48107020c20480cb107611443f280c584da1aea041c0cb0d1a20ec22e867308a2116c22180a302c220d45748a3f1222254435583d906c225ac20f84d107ca020c3a386a681070dd4316841f0bee19cc35280ad0d562e8c08980f501fa020c05d80c5018e03b407584ed066a0ae456085390ffe1aa411282f50a41032e27b80ca821f1d3435240cb89e2032a06fc28d123d032e35c810f05ea1aa4065868d05a2266c0518451107a0f3c17f817a8197043c1eb83d101460f2c17a86a9083e0f942df86b90cb60fec168816901be20f40da83cf01950fee08782f50d521ae459f8add05a1043e5df84510d761ae41e880a307962b7441e8819083e0c84193854d079e1acc2df86ab0b1a032c0da81b903861a34024810e87cb1534145828d15d60f921fcc1270ce50f46069840909ee1ae4168899307a10fa62bc86b887a31aec1e884f70d710f46069857908110f2e22d8932878b10942f743c180ee097a1dec27f13ed0dfe1bf8a1b161a27f420f424d849a0fc21d9c38107d10ebe14b81910532159430c8455088e150a1b8c67302ff05fc2ac411d82fe1db203ac4790ab6111456c8075023a053a1aac1c11095020604080c307a9) (q (ReplayFast.packedGroup 6 0x1b8c3a887a9143a2b5422a8198829b053437a81d785c6067e3d38041832a0adc367806f0cda010445b8720831b0a0414b8a1d05320634044861909a60312020c19f032a0b6418b87a305962b4c16681d703fe07f44ad80fd010a019c237804083af065415b874d0d9d067e0eb86e282870a5c3ac8143031a067c36c41d7832a075c0fbc2ff03e709b439b41d7832a0adc3678557050201bc1d7866c833325ac21c41958dea0604367814d80de19b4027872109360604367806f0cda0b9c25582f50e6d01be03782bb057a049e36781810de901be03780ad166a1b3a07bc2ff0dc501be03786f501ee0436142805881ef03dc07dc8650d9d03de03786f5152e049a037c1810d9e0ba437182dd00dd03be08680eb80b60162046c0590f360b9418d406f952e0a8a036c05d0635015e0fb8058809b013402584890c3a187c2fb8603066a147c26340098382002441b405588b21244515885d0ad2286c0c881a50119009e07588a901d6009c02a835300ae034c0e0873d01de0c4c07d806d029a2b8c07b841500dd05360cc86c080db070414482b50626057c17482fb05fa034c03680bb05fe1ef400f81db029a034c0cc414d8aae15e4367825b06e503be06981c105120ad405d8681033219d415c80b101de1a0c571867b0f12007c55081d881df105420680ef07de0d5c00c40f781a6070418980f700dd03ee0cc86c681ef0704144889080df0664364405786a603ac17481b680ab0e1c01380d3038203ac17f83bd10a60e42013c1c101d60a2417e82b505fe0bec174873d06a601bc3378af70aae015c07b80d9093a075c2b084df00aa009c03b899c81b3030c1d084a9029a187430d845508a2020411940578382052406c8057084e076c0ec85e301f606520ebc1c10aee0ed40f9406f86a6070407582fd05f60ba439e824f0cc201b4163806f03ae061417f82fb0aae084c3338451117612a426f853100e20152109c2130cad01be16381c105d20bec17e8353049e01b407582ff0e7a01bc219855706e614941ca43738852187c287853505ae0e8450884a6858f070417482fb05120bf41a9824f00da198407582b505fe1cf40ed82c708ee10cc2df83730cce24ac4fa8055089e14d4254437386a6093c0e081d905d2198432b818504270f5c0cc82130cb90b1e12d85790cd901b60a7806d00e6076a07bc2fd05120f441bb842700aa17141b9855d09c603da127c73d0a1a22f407581c115ee0d4c14482fd056a0bec17482c7049e1294228828901d60f4434b84a503820ad40618af705f61cf422383cc87a3009c593899c879b0bf4144847708c60f544fa424f836e1cf40e0812d0292036402b842703b607642f18195047e073c287824f0a6a14cc02c84a312720f04172858511010f06512845515910dde0e0857713da07ca1a9c85301d7070417f82fb05d21cf42ab837706a60f341e080d305120ad405d819904da1afc3768679015a09fc0b080eb0632007c00386f503b62b9c4ab43cd81a60bfc17d8387079a0e4634583130da206663ac8751033206241c843cd8aae0f063f683d086a70ddc14481c1056a0bfc1e0866f070e0b441a987368783070414482b501760ba41e083cc87a3155c50d85630aca137c22f857c879b09b433043c1818609b437686ef07020d0420543778aae0a2417e82ff05f60ba40e787ab07820ddc45a8983073601641e6826d058a19e435f82e700060a9a1e6c73d0a1e07043378577134a2b321bbc3cd06ee0e1a1e6c26d06321bd21e0c3bd04da1cf414482e905fa155c1de80d303820ad418c86f50a1e260c2a783cd1256170c21d43bd8f56155c14481c105fe0e1c345831311861b421c3c2e90f8d0486140812103120a5a090c281052e1d340cc83868013066c004812087431c64253431385c6049c189818512510e5602b896e872308642da4387843217020d8c1b100b10dc617a866086cf05fc0d08a7286bb1fd402c42a591560a92116c53f045a14da0b7c16f00b10d4e0e085870aee13dc4a88411048e145c29c434d830a0db21a5c2db03610d1617884ff04a6148c41282150a7e0bcc0278b4286531efc35f8329069a0d1422d845f071a133c51f86d10d7e0ca41a5434d88621eb21a2c6bf06520bd4368834506970c64367434594aa10f4178832909fe094c291830f05e6130c5a188e2867b288428284f5143a12ba194ca1d05e212b422a88f685af11544c042b380e60382147c321133608941f0427784ee016213ec2d700b100f601e85a7087509562b085550b11094622882c9144a1622126cb8d09b5092e17f868a8417082c28184bb031e12f2105c24b04160c3a125c821061e094c1258729049a1ebc395424d82fe0c62125c25302fe0d0c00c824b06820d4c18c87208497092c3d786a28497219417a836f0da108ce4fa843c82ff04740bf8139061e0bcc1288426829b0534254417f95660c7c0bf84c7068a08cc19189cb0a9e092c52a843c846708cc2a9843c849710d421784a2846710dc21884a282ff2d2c559831f02fd053621684a6827304e40a6842682ff140c3d78a2512d615f208ec2350b41031e26584c70466240428f80550c4a11ec21e40c589fa158c5a2854b033e0a5a045c2550fcd020e3aa868e80b3016404186b080b301643538557023a022a02cc0c50d72022c12686a500b221441b8405980b2) (ReplayFast.packedGroup 6 0x11440f48291064e01d2046c0eb0d1609b422880050cea15e443b808c81d71a2c1368a1901d619c4002867513762a7440b40eb8d1609b4048868909ee0942002c1df000a03ac09088b70cad048645a867704fa03be0ad80c980ae0b2a002c0c90ce21f8c39e86890ae200140968a3d05a1036e0698120819322d45bc88b70ce20c2c14080c9052e17242f340c98e7a07041aa82350242032418440c585ea1a2a055c3dd16f901d603a84d081370a841f740998faa1d72048c579005300a404d813f0d160244351836f0da22b54432834b0b4611b43a886e48123026c0148137029204fc34580990da202442aa8a250a06168c37280ab0e46028c48180db124212dc0ec8a3703ba08a421340ab827e02aa048c0990da226fc2d186e50aae0164391845113360b245b68a2b0122165c0f88acc813700a407786a30136013c09e87230d16031436889bf00b103be014836f0da20b4437b813d018b1a2c27280bf8dca21942d14087810e02fa026c36f0d4612340ed402980520134062845509520e245d9402980521b440778723018a13c425c8a2b063a110c22c882707e103be06284511455013629780290da203141b786a3040e013458e845109520b242688451051e062c126404d8a5e00a406280ef040e08bc061804c845f1b44391836f0d46250c070802d09b605e4055c68b046618aa026c0290da20dbc35187230a5e031410384410c3e107c2dc822f010a013401680e100fa0b043b280ab002215ca160c12309110136395852f0e02104c42483ef0886100c25484a5009a136a117c4410c3e23fc40080dd09b60e8409184a6840f28740624193858a08420b6c16d0382161a077c50300521b441b787550d45031601486d106de1a8c4df82d100521b441b780d30dee0ba416282df0dc900a61a980288133287456a8a790d16064c04c875f0dca168c0628a55168a03bc2474193853e1d640c98b08805300a445b8722805300a404dc2d10ded00a604d8701061e21942978029012a0d5c345402984562004071853b005212c204dc3d70526034c1a1820701360fd41cf8ad514e606140cd8191034a0684351858b032a17d419a84cb036a079416882c0840f0d0c26a86a30143066c539409b81361d3404a868b09ca219405086e48137026c395826b06b200741b2801f13ad026e103826b013608bc14f81a10356072c55d422f810a02542bf83ea813709ac1ac822f0136151c168823f061e1bda1abc4e516110d4e56a86e90695006600c80ce8697126456783ca866f25ac1798acf0df2122a18bc663009e1bea189c07f0b590b9e02086a085cb0f3c04783e284e709cc56d878c85c306a40a186d285bf06a410842db829211a2108c211000d0b1e1398006855302c431c428783f2001a001c0030cf101662c28058850b0d2c02c406b80d6016213cc52900b109d623580588143028402c423184620162108c8f300b100160028058840b081410842738f6a0162138c73f00b109be3d98058849f2b9402c41cd839a0162119cae700b1088e3eb805884431f2c02c421f938e016210ec7cd00b1086e469805882d705ac02c40b7816e01620a9c15300b1084e43c80588417213402c403f807e01620fec27900b107ee0fd805883f307e402c41f784de01620fac21f00b107ce1108058808b011402c4043808601620ebc21d00b1075611180588397141c02c41ab8a1201620d4c2db00b1067e0d48058833309c402c419584e601620c0c27500b105ee1728058829b0b7c02c414785ce01620a1c2e100b103962818aa480ab1c8402a80e50dea010435089bf00b20ba437181d516d204e64cd862f011e17740bd40e58cda010435089bf00d9023604686f50cda11442b4850300db0164170806c813b11444498adc811b0104350802f88a228ac5e080e50ad2218c09585dd0a4e136c25b8327087a167c2548139005e09140ee406d857226e202dc28f0642037a02ac0410d42034c02a8689127215bc02c8041137e1a8202ac721012e18ba020c6c50082015436740418f46023433682bb03560aa402d808d0cda010434480b1028e1c8202dc08d0cda0154367806d132e016a02ac1810dea0104344809d0e6e015413640ef8a0a2d141e5409d811a19b402086890e9a21f4042872110be2a0c2218592811b0104344808d0d9e025404e81690fca1244143850109e21f6c21c409d811a1b3c0c086f500821a2453c81f2811b016c0208689011a1bd4027813d013a0b6c02c875b0416140c0d184b9082e15a41c68b1a813b016c17a8737177612aa046c05b056e072a037c7b700b1016e02d86e30082214c344406d8a06016202dc6e303ee0cdc37a4041820a01bc336804100b61bd40c0804f0d9e1c840cf8b93131626b4371405b80b6075c367405b80b61c840468041078e0c440b3874d010a027437182d9022603f4036409d811a221202dc08d078e059c02d81df00b10236037866d03320234390804f0dea0534367809d04da114441780ee811b0654020806f0cda02343718b9304da1b3c0c6816e811b02340fa82e300de050c33641f5811a01bc336819f02871b3c1418142811b0c2c0cc804101190666037866d029a1b3c0c086f502ce07f4371855703ea06620fec1fd02dd07fe04e821b08a220fc00583e683fb01bc336814d0d9e060437a818d02cd0666037866d02de))) (q (ReplayFast.packedGroup 6 0x1c8c0c9807d143a0cda03ec36f0d4626fc13f807c80770dbc351804d0dee0ba437289bf013a117401d409d86de1a8c02686f705d21b944df8139007501de228809d07c20674112404d80ee1c040268723064202ac27b873703d20b42055c0770e0220d4391404d86de1a8c05580cf0e6e19bc51f80cf06de1a8c03b8701005a1cdc27b8951063a0c8c097808501661ff44008005018202f409d825d048e0132097c4f70ece0fc2067c36f0d4600a433780ab937e033a03bc36f0d4601dc4df80ab0ded033e0a180ce8157050c05580cf0e460dbc351866f00521cdc09785a3000a11740adc2e500c104be1b789390d4503be0b38004815702ac0a1862b07ae0dbc3518343046609d4002866f00521cdc27b80ef04d627ba077c4f708b205e409f8a3f144a28ac1d889cf09b102ae221834301560014077820d0e6d03be0a180ee8157050c2d186e50aae02ac077c0290cde033e15c85828157220c39b40898716001203bc0770111026e0b7800481130ba414286e480b30164002407d81620ba4372821f03520a9c0c2890b013501de1b789bf0d45018627b845d04a9004e18582bd0f0e1a3a002c01300c21a2c03b8671000a09b203bc0890cea01dc34480130616228c15b80aa800b01dc34484f700fa1d5c002407d833a2a32002c013011201dc34488e9137601f400980890cea01dc344800511d226ec3f482b90cae033c21181bd09ee28942ab828905fa139c2b083c10852245c42281d307a60c4a067c013011219d403b868911d226ec3f482b90cae13dc4a88af70b0e16341a54061800a1a040448675002603bc4dd87e900c21a0c097867100ee1a243f182b90cae13dc450844302b60ecc1c0831d019e09a419889870cf5056e1828a25060e115423f88bf04b612740c340ef80ee1a2427d87e48113022443d8670811301dc3448013114619dc044865710ca09f4077821a81b708ec0f1408982b6022406d415b80ee1d4c34440db802601dc34488a30cee09f4166408981a61dd404480050d02036c34580610d060e0438840db84da004a044c0770d12036c34584f710ca28940c1815b127a022410781be82b701dc344801309ee073c18580ed0a1a1c5a06dc0d30eea01dc3448013039e0c2c00286810ad6018418381750d06103c2058331082619ec1da875303a213dc182825f0a7d01de0b480db0ce204bc33a80770d161544002868100c21a0c0ad81710826079c33d417180ee1a2c0b480db0ce204bc33a8281000a0ea4340415b800a1a0403b868b00c21a0c0b480db0ce204bc33a82810aa20e0450740db81b605c40b487e910f619d206dc111000a1a0403b868b00c21a0c0e781c10ffe0cc406d82c302b61dd4207840d02ea0e020adc17102b6088433b40db80ee1a2c03080130572036c33a417182d2219433a812f137e19c20b4c15b0cee01dc34580130f5e09f2097c12f0025056e03b824a82470a0c0b4411d8ea2155c062c3a3069501de2bc801380ee1efc0094077818a01dc0918443002604440028681097612e41ad818f063a0e3408e83b308ca118434186151046163427083d3135d048e00981110cf200140bf84bb097204860d1811d871a295426c40c58862158c03bc503002719e400980770352238203bc077018a13dc34484eb00261fa433c82e9058a19dc0ca80df80de001a062c74700fb06c433b4077802600143408111016201dc5c081850ce212fc50a831d13a619ea03bc013000a1a0433c821f11c1004e08886790cea2cd44b58013143a2b3c21d807d0faa0a5c0cd811d08e2122c254807704c101f61a98657159e28741a58005088601f42af81e7074629ca03ec96b0e9a0444002868109760d6c25c856308da0c7426c854900fa0fac1a18415018a1a0a009c67512d62cd400280df002603c625c856901d70e3423240138cea2cd406f896b000a13dc280868908ca217c00940df8e9a044400286810aaa1594221842d085e153c14a84bf14e60c741d383eb07021a0a062cb1507fd02d6129821480eb01d41ff40a7943a0aba046c08507be0a8c02dc1850981010e0ff812d016d00be0d581fd0786010c2a3832f07310076027802e800b0014088401386321a2a002c0050026158c2a5829716f215a422d846d0795001600280131441001633a8013000a19e4027865700b61a0c00e8061011a15a42b185dd08b6154c179843d04c61f7405d80a70ce20aec11b80f10d1204b4124830e814f189439e81c105e2085c213825915c2201a046c0050cf20bd4009867b162a2d6c43085690ac61774091845b0aa6098a02dc675000a19e400987470cee013c32b80a700b619c45b88345011a1a22053c3410189016e39e850d05ea15d4345401380b6004c43986748027016c0028679009e195c14985030aca218c2a585550aa623041c78441002616ec27b80a70d1201f415a886b038219ec1378670811b001433c82f50d160cf418c405b8a06016a03ac12304c5016e02d8677000a0ba433c405b8abe001433c804f0cae016c33888b316e219d202dc2f50e7a116c22584df087a189427b80df1346147a002c0050cea023403a82b7057219c432b806100b605b203ac08d0fca01d400286750a06050a03ac07509ee1a2203ac0050cea01d405a82a680eb13ac0468551000a19d418580d30a0613c428082770c6205c4037867705a2) (q (ReplayFast.packedGroup 6 0x76c25d818503ba237a0edc68f037f1f240c881a50ad2158c22d855306d1040e06783d7022e059c0df810303b5078e0a381d8820702fc1b080ad151a06140a3834309ee096429f83ad03ba078c22181030009078e12c84f70a7e14e425c8a2b0ac20c942aa82f1087a182431283bb0a42296c2c841dd815a082a0edc11707ae059c43d8a8d0f320ba405e89e8837f06fc0568a8d030a28d4174820b0da9076606481b500cd06fe43d8a350d81045e34989bf037e057405f86bf028e02b427b85630ad2155c22186d30217045c06481b5021506fe3498a0702bb033c37a415582ba05540338063019101960b0806482d7058c0ab80c900cd03f60af8089063605ac07e8287059d040e0818016831b01f413f8095031906f6183802502861f9427581bd037e021440180b2837f0c1c0a183f108860aac0c28b8d11fa0c141ca41bd805a0c741cb8aab069e07540c281ea8093143402441b9822a011408b4193816605c403e826b032506de06182b4803b177422887951442218c2a9838f003a122a0dac06301fa0b32085c03f00cd03361bd810b019906c605682a283570c3c4f68b27096106860168832829b053418d418d831a02aa0cfc38509b1028635e80a10d21064e1f883ed072e0df408b40df89d6037a0b8c0b302e106361cb81168313033c2758443114101d62a485530aaa0ccc18f8075074d061e04b826682ff1b4c2ab856680931cf4024417180fa0fb2055c09500fa0faa03dc7390156246201bc03706be00fc03d4113866203e452186ee820b04141bc4005822600120a3c147000905660ac800482cb0594002415582aa00120abc157000900fe01f800482c7058c002415d82ba00120afc15f0009053616c800482430b8c00240ad815a0012022c04500090456237800481ff03fc00240fd81fa0012014c5750051042e1a8802881eb09b40144049809200a2078c5790051035e0a183148063003401840d184ee0452007c00f0dd902e613f83f2816b092424540a792d60bcc5678a1d02e101e617486bc80d7003c22885650aa628745108863071e10ec17982f1091611c45a48432803b096400e4063829a0012019c2dd0009003e0078111006605fc01ec503156612ec3df8a1d024100ce1858063016a003e06b830b001e148c0b3400f80661a6417a802900d6001415686c70632116400787a90db5003e22c81450056088407a88d90216003c50d896b159e00f2035c0330d320bd40148319160a1b6c3a3850109e20bac17680a6806703c43338111030e00cc15d86c705d21b6c5828173000900ce185816705ea00a431a819f00d61bec05c88ed01a21c6c019852b00f10346411850d00f30b4c2ba4033833e0654019850d099206d42a081e4806707e417a802900f200cc0c440b9849e23b203cc195033e07b403c80b90a8a0ba403786da80f30bd40148195031215d4068849300f209e40fa418980ce12542ba418781e2199c0c386c705d208040bd418784e2148c002417b960e0012078c30b01e2059c0bd88a30db505ee18581670a462e2a078c2f500520c6435680d7800a0ba4583406381ae059a026c35305020a64026896b020a013c18580630aa2155401480f1052613dc18c812680c725ac2b285630a02018a0bac3410051045e08b800482e3122c122846282df050c108416990fa1d7c08a416780aa049a0b0c467000904e643286be826b277435f40f38d26013c34c40e980aa1b3c43a872081a303cc074840501a104360db869280b70fc4155831d00b502ce059800480e319640868029026a04bc0b0813f13f205e422c8449114228ac27b85010272136c0388b6e82c3154409780050eda1a6445d850305fe1c5209ac13516a504e61db80a4826b0a840c280290aa2140c45d8b770d3104364b38693021a04d434889670d26214c0028557027222ec34c82330c5104e62bc88cc826b04bc16581f90c51043609c8005026a1a6422888a90d2215e417384ff10760214086413996e615e41734135816615e4173839b0d220436086876a825f04bc34982d50d22155c3d68142825f04d4097869905d21a440d4813902c2196413f8415028a116434d881b154a090428283da82c304f409d415189b212e209dc2f3061e286c0a884b282730ba434881a9026a04e432c86ad068a035c173413985d21a440d4812f0d3202c428184b90e861efa09ac00505c61a4c1748b58825f04d45d281a9025d04d609a800505ba081209ac45d0f7d04be3d58690821b06144048b5281af0bd4067c319005102fe0b08004815f22bc00240ab824a03b204ec44308b20fac04ac0af000902260bd80048077296c1584029811219bc0148737013a00ec368828105320224337803b0da200a439b8095000a06342d188a30dc9027e0c481b9053a035c425408980761b44044887b0d45022601d86d10156073c04f8005017e1c042c78a3f05ce0b4404486f6817f02ac01d86d1013e00140b081cf00720d8405f82e709aa0a0414b874d0ec206140428195026902fe01d86d1013e001429787c90b02068408640bd849e0012055c03b0da2027c00287690e4602bc04486f7057a057c2ce8701021e02fa044c0ab00761b4404f8088815700ec43286d0813b00ec368809f0f92001427281a1161101f61888004809b0254002403b86de1a8c02686f7137e0ba437281a90076) (ReplayFast.packedGroup 6 0x1bc07184eb004212ec0058068804300841db8349018d017e2af81e680b305c400b801d001b014435f800d00e5005627b8a25097212ec515801509b201a41d88149026e010e065853e801b1afc53c8abc8007005c00e81cf001e288c001813f012e114407183e7001a2b72001c1cf001e1e6c02186bf028e2a7400182aa80a3073c3308059001e014454e813080a31afc0b980510d7e198402c800f00e61e6c020806300be04540b08913043a072c03bc1f3007f00fc06d4073823a1b4a02fc063012a011a028c66100b2003c02884f70cc21d1c369809500ea1b9c239805f00e6060c08d814e80eb02542108aa280bf018c4098443008d01662288a2300820164137886b0dcd01663b486be808f0554085401d802e007406980470d2603cc026868f025e01c415386ad0165011e00e805f008e1ab400b4047803a017c027800f137e01644df809b008d01a651284a91456067c25c405f803a034c00b810d14f21afc4df8853017100a622c813f095228ac04b881502062f0c051895d09b5007600e805f0cb200a409780b1055606143ad812f01622eda014c029002e017c32c801d0d1e05cc34782bf10ca0ba434880350d2a079c03485550aa6157c17882f30a022ac42314035812a10840aa803501b501a62b4856305e20bcc22a84470aa601a423140618fda21dc2aa855308aa0bcc05a405f8052018400b4049828e02c41f6842107e2207c07381b90659011e43d8078806f0bcc29e4029803a005c08680290cc100be0b986be8053005c349817310a61afc36989bf016206a4139401d803a005c0358692803b00740078017005200da00ec00f003a005a014c00f002e043434983a508ba0414024852f137e1eac36982e1178601dc172899b14560c8437380290e7a070410b86270c4a0b2c2c689cb03de24fa014c0c9005e00a40948220805f054c03383c9005e011c02f89130a8e10ac275895109a100de01b86be80c304ac053403790aa043200bc0f5002d00ae08386bc802f005c03080370056033c075813d00e903ae01b80170056033c1eb85030ac615543df8a5501d62aca067c0cf009a014e069808d00a5018608b8037002e047c43283290272140c2b4808f0ac604ec22685530282018209cc3d70a060ba425d834d0cbd047e00b8117006e00ac08f865d153a033c096c3d706da237208fc173022e005c1748958822f005c0158117019f033c2918040822f045c01b408d828e02cc1ae4037806e02340074075904a01d2089c8650651023600b802b00ea140c0278253035e19aa03ac0cf008100de0158037002d014e1748b50806f003c067804100a6148c01b4053835e03040464037809e2f0c03a865d153a00dc02082e9032a197c03181e302ca00fc02981d5112a0c5a03ac74f16f225ac2ee8438806f013c27b807505d220d432e865f062e078c0b28199006d01a603480db80c60762060ca9d057602be0a381b0811b13dc3a380750d7a20d43608063017e06d4064823100ce00fc1af886680eb13dc0df4051823e1afa00bc0af0cc2014401581cf002e023406780410a06083451f87ed011e15a418e854b09760f2c22183b3031e174c3778075036e060c0e3408d80a2140c00b802b10ca1afc05980338e8e0f743d082aa802f01440578661001e140c0c380510a06030401580af0cc2003c0b386e7019e1d1c0ef80410da61afc2b480330886023451f83d9002e1bbc06188310a7609ec0898264802f05d41b1817f002e04b40ac816501c6019c00f87a101b5030600780af0cc2014406080970a06099a060c0af00560144330800f02ce033c0208503178604e4221844b147e0c7419383df01821bbc06188310a76099413181138a26090a060c6e7039e05d41b1817f002e0784096811301ba038c39c80c1007505fe0ba83ad02bb14dc286802882732f0c28182c9097212ec5158561064e063c2aa84d0815f02bc028802b04fe082409c40db805208e406d40af801e00ac02880cf008228d443286e70d7e02bc22e8a0280a301440ae817189ee1d1c36982e115e504c63c389f080a31afc0b98050823f13dc3e48191034a114a081c4f7030d03e604b888880a300ac0678051008103360568787054502be0e780bf015a1e1c08f405189ee1d1c057402b80561a4c08180cf0a460b9a015c10300a20bcc047802b143625ac29e408f88be2f12030c1310a7901460818061019e1bd427b8661011e05c4028874701730b8416282a4811f117404b888902b90186081817100c202c406786f5011e110c52080b8811f2a3427b839302fd01860818171001e033c37a8a8d09ee28d41b586e700c203341d6835f09ee11743d586d305c2032425c8561145614fc03383250aaa0464276406188ba20640478060819b1bbc373836108ba1eac36982e1019212e42b0831d064a0f2c2fb83350ffe03e40668b8482e31afc1bf815c820705c434981030cb2013434780f3016604bc5094171937e033c0b841dd8336013459d8a7282e3040c0b881dd001e016443d812709ee1d1c5a841dd809e0774067866c83bb013c27b81db8e8e25620b8c0cf02061bd450386bf028e05c4007807d00b702cc02d417187ae2af449c4103820621944df868f015a04bc4a4875a82cf0c8455941038206003c08bc27f015605c418e80cf147e049a081c11707ae040c0678167119a)))) (q (q (ReplayFast.packedGroup 6 0x57c006401b85fe000a00bca830005004e3f28002800b027c19d81c48007005c0018013000a006c014801d08b204fc4e7802b09ee040c00f402b88b21ea40a1809103921b8a00ec01b002e00a40018013000a00ac0a1801d12922a3200ec085016624f43a48635017a1b6c013801d005a2164393402b8036000c00980050286024402a80b30556004c001801b01222d8400240298036034c0018013000a050c00b8b63056e01c200dc003002600140a1801700521164015801b0f52197c11180f10cda13dc01e84bb0cce061415482aa803703c400d82b9028623bc546402b80260014001830b08ae05ba014c017002600140018143005213dc01588770886114402d866680570ae444c80ae8053004c002800301e2006e036866c802b005432c86670166073200acb53006500160018017000a00ac00d8459027e00544e7802901221b3c27b801f902601a200ac017003600ac002801300060c2c01f86cf027e116440980f90029006e00b802b000a004c001801b0069007627b855705ae1d5c1288a8d033a00741238bca803700c427b8a2512a2007c2ab802705120bec17e801b05ae11cc0d083b50ff6096c27683230a6e16cc422894d07ee04ca00fc1cf01a60b0c00f86bc80371b0427b82510d8e28942ab802705120bec17e82d700362a344a182b5033a074c231848d00fe211201ac0170006004c002802b00620c2c5a884f70aae0a2417e8561006a00dc23983b5045a14dc06c8a4b04bd00de27b82fd0aae158401a85cf0d8e0b5c51286c1151a00dc00d80dd01c20bec008803a806f1ce41ad84b901da143c26c403582921284021403181e21b3a015c005005629e400b402b800a004c0018017006e00c40cd87510f9203c4371802b006900c6078803105cd00de0028003006e281c00b80050006004c01b8031861613dc51188a30502060c020804b024a04dc4c4869713da00c451f404181da12140a483b914b60364070403781a600dc0e782c28057060413b80db0dc5007e0208034800b007c0e78013000a197444f81730ea22562002c01f002e004c001800508b2214c015827d044602643cc403d88b2056a002c0170006004c044815f007a00fc36784f7008e110c22886c7012a001425c831d013a108420a86c104ae0ed40ae404789ee0e742b0403d90f6007a004c19b0011007e00f8017000603c437f82e6803f004c0018017007a011c07882e7003e19640fb80351146197a01ac08900a20c6a00fc2e709ee228c0af82e70112013c00f8691006a0c6c34a823f08e5013e10d8698808f005c0018013007a022402386670cba013c08e865f00a206e416682cb01fe07ec1c14051811205aa027c0850eb22562023c01300060af407888cd0e8e1c52020c18101b500f6001801708a203c443b82e680132854004401f82be022410d401b8176030c08486c8802704444df8003002e03c417386ff002e000c009801f01e20b9c27d875b135a06140c781a30116005c1738003007a288c00d80710b5d00f609086591442199c0598a9f109d007e0098003002e219432e85030eb626b40c28197031e068c34780f105ce022c00dc2e70972005c001830b0e7212045118485023204dc4c4805d007a007c1a18347003629b4265403d80d2038422a8030802726fc0094033861604840664013802e00fc17384fb00260394001830b0079004e0198003002e010427d87530d8211cc1cd88e901ca08fc35e801302be0532020c9bf006f03c41734033808e13ec3aa801701ca00cc020812f008e13ec001830b006d011e020801701ca000c0788121062a0152020c033008213ec3a98082808300fc07d4033802e000c0728032807f03c40014033857a073c185815f01e20b9c27d800d006600f6090803791320332019c75314461b1a006c0950b39000e00b800d01ca000a010caed000d00761e284b8801b000c00b8021003a140c0898033068600341eb803c806700cc05980330f7e29245594033801e059c18b401d803a005c0018021006602b415d8503075500ce03583d706520d9c0884021803a000c00b88650d7e0084059850300650086281800c8007000c01080170d5a01340278053001d0086001801d002e01440358041032a073c01b8021008e01641eb807309d629cc0c2834b0746155c01f865e808f010401b81cf008e01660a2830f045611641798b490961011e01084eb0182011c02c855f018a1d3a02cc0210a0213c40e78a1d0916089c130402187ae0164010865d153a2a94096402187ae0164552802080b328b42b48563034a1154223855302a100de0208195039e016402f803700c201ce32e8a9d02590186280805f09d6043c20e865f030a00fa01bc1cf00be030401b405f88b2051440d8765156208ac09284b0806f01642758041008e017c01b4047832a0ba435e804700c604540b0890f03f601da01bcab10a0213c401b403f80c600fc0ea4037943a00da02cc059154a076a02ccaa501821d1c1eb85690886011c4b58455039e0162023c0950d7a018c0234059944a0dd431684410c3e107c2e985b9145a1d340c8848b05e60694054830d043208ac10b81ab038e208c24440518006018400b4021818201d4360400d9442003a001c01d002e01440018059001a2a743cd83d701a6023422c813f10a627e40bc8a2b0da6082c3c680850126) (q (ReplayFast.packedGroup 5 0x44400f8111012a0074044830b0012009c1398020805707ec11181b303ad007e00e800f0cce007c00480270d8e1b6c15c80fc803f0014001801f005500a6044831a804300745a8400f805200160078005004200be00e801b02f50086007802d001e03bc0108003000a0bd400e803f05a203a40178169016d00be02a86ce8043000c17a802f001e0074010402f807e00d2016c01d00060bd4010cabd1615003e0018021000a154400782d114ad00860078005004206bc16880548043003c0d7887d008d006642f8002801f000c00289b5001d00160218019003a000c010807d005a09fc0558049063a001403189dd006d001600e802100fa00b40248019000600140e783d70076026c1a182ef014100b600c8003000a00841eb801d03ba00bc17786bd00c60064010800507ae077401f8043024e000c1b8807d003a1f9417b885f12d62644275850108ca00f421586bd05f2084c1df8383008a0cfc1cc831d065627543604005804201f40218019003a001413f80ab00920c7409a40058086000c00c8371005e1afc0cd829b00720e0413586ef0dce00b447e80c30566001201cc0210086006401786bf00fa066c4ee86eb053d00be010801d028e064a010c0390032000c021802104fe0dc41c086ef04d61b9c016808714d200b4001882310562c7c28d81bb0646125c18f848709060e9a010c0030086008443889eb005d0086001887100060bd41f680190086000c1b8802f003a008417083011436023c4b580850095008600c804300060dc4010896b011e286c4c884cc80430064021800306e20fb404280210da625ac0478a1b0602012e4ae830308c500be00182f5005d010e01f8019003a010c06b887b008d010e01f8043003a012c16880f70005012e16881430391010e01f8043008f0b4436740438032073c156807d03361d4400e804301a203bc04482931101010e50380188083000c27b8551003a145403d4019803200fe4f98002803300e400c82e705a21a4a01ec2ef0005006601c8018807702fc0c64019806a006413f82090006070c35f4019806a0b9c00c8039000609ac00e819500661afc17f86d30f1a01bc275818913dd00ce0e18002803300d400e82e7032a0064088800306e20074019804d007600f406f87e48033006408840338dce1bbc1998823018600ca01ec2f5161500ee35f803985ea000a01bcb250d7d00d616882e6806715c420040318246256200cc381003100ae173801d0052003c34c80030aa2034c01586c710a20052015c0030aa200ac0f386fa8057003c15e801d04ee135401c817c8053264c001401f8a5e1652006c2bd001900763d78002801b) (ReplayFast.packedGroup 3 0x1e0018009000a009400381c10e7a05b42c38af71296146c00c818b088e1154268400790f6007400d800701662d42003c30b001221ec01f8003000a009400e80070dc61af436e82770032110c42481bd0da9001e00480d3007e073c00e8007022a0192003c08901a200540ab816300ce052c06a8057047a04040034015811200a416382c2801b003c0174009800600740078009001a0054018865c801b0024088801d004e2562004c111003e00740078009002a000c00e815f011202540dc830b05fe01041738021156a003438a4021803a09dc001815f011202540dc844302c22284275821b003a1a44015891c8013))) (q (ReplayFast.packedGroup 2 0xcd410181ad097e002c07040018012001c0198000802b020418980dc8027001416d8002800300fc0028019088e115400180250aa2003c00984f115e2107c24f85f30bee0ce4000820303a20292000c43b0ba2000c2a88af1000212fc00580118022038a000c003000a1544007801d097e069c0008177119d) (q (ReplayFast.packedGroup 1 0x24000896b0032001422a8447000600942a8800f0882107c21e85f30bee004c00a854f05160a342c680070646008c00884be800f000c0028025001e) (ReplayFast.packedGroup 0 0x1002e0012000c02d001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287748 : (runProg 6 (evenMask 217) (s2287748,get4 s2287748 0) p2287748).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h3 h27 h28 h30 h31 h33 h44 h50 h52 h58 h59 h60 h62 h64 h66 h73 h113 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u91 := (R u27 Z1341 27)
  have u95 := (R u31 Z1553 31)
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
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
  have u126 := (R u62 Z3158 62)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2287748 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z1072 u69 69),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3666⟩,⟨(R u1 Z402 1),(R u57 (R u27 Z1239 27) 57),Z2392,Z3971⟩,⟨(R (R Z647 u69 69) u73 73),(R u31 Z1568 31),(R u62 (R u50 Z2770 50) 62),Z4113⟩,⟨(R u113 (R u65 Z853 65) 113),(R u101 Z1901 101),(R u128 (R (R Z3312 u124 124) u126 126) 128),(R u113 (R u65 Z853 65) 113)⟩⟩,⟨⟨Z155,Z1126,Z2264,Z3756⟩,⟨Z458,Z1328,Z2450,Z3995⟩,⟨(R u31 (R u7 Z722 7) 31),(R u50 Z1726 50),Z2832,Z4136⟩,⟨(R u50 Z882 50),(R u37 (R u7 Z1973 7) 37),Z3359,(R u50 Z882 50)⟩⟩,⟨⟨Z288,Z1184,(R (R Z2325 u105 105) u125 125),Z3908⟩,⟨(R u27 Z499 27),(R (R Z1443 u91 91) u124 124),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z4022⟩,⟨Z772,(R Z1817 u97 97),(R u128 Z2890 128),Z772⟩,⟨(R u27 Z926 27),Z2051,Z3427,(R u27 Z926 27)⟩⟩,⟨⟨(R u71 Z328 71),Z1205,Z2351,Z3945⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1537,(R u37 Z2714 37),Z4060⟩,⟨Z797,Z1867,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),Z797⟩,⟨Z1016,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3546,Z1016⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1088,(R Z2218 u105 105),Z3690⟩,⟨Z443,(R u57 (R u27 Z1248 27) 57),Z2408,Z3976⟩,⟨(R (R Z675 u30 30) u142 142),(R u31 Z1577 31),Z2795,Z4117⟩,⟨Z866,(R u37 Z1908 37),Z3318,Z866⟩⟩,⟨⟨Z159,(R u7 Z1135 7),(R Z2275 u124 124),Z3822⟩,⟨Z462,(R (R Z1338 u89 89) u122 122),(R (R (R Z2461 u44 44) u64 64) u176 176),Z4002⟩,⟨(R u71 Z746 71),(R Z1734 u33 33),Z2839,Z4143⟩,⟨Z891,(R u101 (R u71 Z1999 71) 101),Z3382,Z891⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1191,Z2333,Z3920⟩,⟨(R u27 Z512 27),(R (R Z1472 u30 30) u157 157),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z4026⟩,⟨Z776,Z1825,(R u57 Z2924 57),Z776⟩,⟨Z950,Z2056,Z3469,Z950⟩⟩,⟨⟨Z334,Z1212,Z2366,Z3953⟩,⟨Z593,(R u31 (R u27 Z1554 27) 31),(R u113 (R u101 Z2745 101) 113),Z4068⟩,⟨Z801,(R u37 Z1873 37),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),Z801⟩,⟨Z1020,(R (R Z2164 u105 105) u122 122),Z3610,Z1020⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1100 u30 30) u150 150),Z2250,Z3701⟩,⟨Z450,(R u57 Z1254 57),Z2418,Z3983⟩,⟨Z694,(R u128 Z1645 128),Z2808,Z4123⟩,⟨(R u50 Z873 50),(R u37 Z1913 37),Z3323,(R u50 Z873 50)⟩⟩,⟨⟨(R Z164 u3 3),(R u31 (R u7 Z1146 7) 31),(R u37 Z2284 37),Z3854⟩,⟨Z482,(R u27 Z1355 27),(R u121 (R u113 Z2525 113) 121),Z4008⟩,⟨Z761,Z1765,Z2862,Z4152⟩,⟨(R (R Z913 u66 66) u114 114),Z2025,Z3388,(R (R Z913 u66 66) u114 114)⟩⟩,⟨⟨(R u7 Z314 7),Z1196,(R u62 Z2341 62),Z3930⟩,⟨(R (R Z545 u73 73) u91 91),(R (R Z1498 u89 89) u125 125),Z2680,Z4033⟩,⟨Z780,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u62 (R u57 Z3106 57) 62),Z780⟩,⟨Z971,(R u57 Z2076 57),Z3496,Z971⟩⟩,⟨⟨(R u7 Z341 7),Z1220,(R Z2378 u126 126),Z3960⟩,⟨Z597,(R u31 (R u27 Z1558 27) 31),(R u62 (R u50 Z2758 50) 62),Z4072⟩,⟨Z811,(R u37 Z1880 37),(R u31 Z3231 31),Z811⟩,⟨Z1034,(R (R Z2168 u105 105) u122 122),Z3633,Z1034⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z1108,Z2256,Z3749⟩,⟨Z454,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2432,Z3990⟩,⟨Z705,(R u128 Z1652 128),Z2815,Z4131⟩,⟨Z878,Z1957,Z3328,Z878⟩⟩,⟨⟨Z187,(R u71 Z1165 71),(R Z2299 u173 173),Z3898⟩,⟨(R (R Z491 u66 66) u73 73),Z1432,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z4013⟩,⟨Z768,(R (R Z1791 u3 3) u33 33),(R (R (R Z2881 u52 52) u64 64) u184 184),Z768⟩,⟨(R u27 Z919 27),Z2031,Z3415,(R u27 Z919 27)⟩⟩,⟨⟨(R u71 Z319 71),Z1200,(R u62 Z2345 62),Z3940⟩,⟨Z551,Z1529,(R (R Z2695 u114 114) u124 124),Z4055⟩,⟨Z788,Z1856,(R u57 Z3116 57),Z788⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2122,Z3519,(R (R (R Z994 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u71 Z362 71),Z1224,Z2385,Z3965⟩,⟨(R Z623 u5 5),(R u31 Z1563 31),(R u50 Z2765 50),Z4104⟩,⟨(R u1 Z823 1),(R u101 Z1891 101),(R u128 Z3299 128),(R u1 Z823 1)⟩,⟨Z1054,Z2185,Z3651,Z1054⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R Z1075 u69 69),Z2201,Z3668⟩,⟨(R Z410 u137 137),(R u57 Z1242 57),Z2394,Z3972⟩,⟨(R (R Z651 u69 69) u73 73),(R u31 Z1569 31),(R u62 (R u50 Z2771 50) 62),Z4114⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 (R (R Z3313 u124 124) u126 126) 128),(R u113 (R u65 Z856 65) 113)⟩⟩,⟨⟨Z156,Z1128,Z2267,Z3757⟩,⟨Z459,(R Z1335 u89 89),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3998⟩,⟨(R u7 Z723 7),(R u50 Z1728 50),Z2833,Z4139⟩,⟨(R u50 Z883 50),(R u37 (R u7 Z1974 7) 37),Z3372,(R u50 Z883 50)⟩⟩,⟨⟨Z289,Z1186,Z2329,Z3910⟩,⟨(R u27 Z503 27),(R (R Z1444 u91 91) u124 124),Z2594,Z4023⟩,⟨Z773,Z1818,(R u128 Z2893 128),Z773⟩,⟨(R u27 Z932 27),Z2053,Z3430,(R u27 Z932 27)⟩⟩,⟨⟨(R u71 Z331 71),Z1206,Z2356,Z3948⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1538,(R u37 Z2716 37),Z4061⟩,⟨Z798,Z1868,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z798⟩,⟨Z1017,(R (R (R Z2140 u44 44) u58 58) u170 170),Z3550,Z1017⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1089,(R (R Z2219 u105 105) u123 123),Z3691⟩,⟨Z444,(R u57 (R u27 Z1250 27) 57),Z2409,Z3979⟩,⟨(R (R Z676 u30 30) u142 142),Z1606,(R (R Z2804 u114 114) u126 126),Z4118⟩,⟨(R u50 Z868 50),(R u37 Z1909 37),Z3319,(R u50 Z868 50)⟩⟩,⟨⟨Z160,(R u31 (R u7 Z1137 7) 31),Z2276,Z3823⟩,⟨Z465,(R (R Z1339 u89 89) u122 122),(R u128 Z2471 128),Z4005⟩,⟨(R u71 Z749 71),Z1749,Z2841,Z4146⟩,⟨Z892,(R u101 (R u71 Z2000 71) 101),Z3384,Z892⟩⟩,⟨⟨(R u7 Z304 7),Z1193,(R u62 Z2335 62),Z3922⟩,⟨(R Z515 u3 3),(R (R (R Z1495 u89 89) u95 95) u125 125),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z4027⟩,⟨Z777,Z1831,(R u57 Z2925 57),Z777⟩,⟨Z956,(R u57 Z2067 57),Z3470,Z956⟩⟩,⟨⟨(R u7 Z336 7),Z1213,Z2368,Z3955⟩,⟨Z594,(R u31 Z1555 31),Z2753,Z4069⟩,⟨Z803,(R u37 Z1875 37),Z3211,Z803⟩,⟨Z1021,(R Z2165 u105 105),Z3612,Z1021⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1101 u30 30) u150 150),Z2251,Z3703⟩,⟨Z451,Z1288,Z2420,Z3984⟩,⟨Z701,(R u128 Z1647 128),Z2810,Z4124⟩,⟨Z875,(R u37 Z1914 37),Z3324,Z875⟩⟩,⟨⟨Z184,(R u7 Z1148 7),(R u37 Z2285 37),Z3866⟩,⟨Z485,(R u31 (R u27 Z1358 27) 31),(R u121 (R u113 Z2529 113) 121),Z4009⟩,⟨Z762,Z1773,Z2863,Z4158⟩,⟨(R (R Z914 u66 66) u114 114),Z2026,Z3390,(R (R Z914 u66 66) u114 114)⟩⟩,⟨⟨(R u7 Z315 7),Z1197,Z2342,Z3932⟩,⟨Z546,(R (R (R Z1499 u89 89) u95 95) u125 125),Z2683,Z4050⟩,⟨Z782,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u62 (R u57 Z3110 57) 62),Z782⟩,⟨Z973,(R u57 Z2080 57),Z3501,Z973⟩⟩,⟨⟨(R u7 Z342 7),Z1221,(R Z2381 u126 126),Z3961⟩,⟨Z598,(R u31 (R u27 Z1559 27) 31),(R u50 Z2760 50),Z4074⟩,⟨(R u1 Z814 1),(R u37 Z1885 37),(R (R (R Z3232 u59 59) u64 64) u191 191),(R u1 Z814 1)⟩,⟨(R Z1047 u5 5),(R Z2169 u122 122),Z3635,(R Z1047 u5 5)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z1112,Z2258,Z3752⟩,⟨Z455,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2435,Z3991⟩,⟨(R u31 (R u7 Z713 7) 31),(R Z1653 u95 95),Z2817,Z4132⟩,⟨(R u50 Z879 50),Z1958,Z3351,(R u50 Z879 50)⟩⟩,⟨⟨Z267,(R u71 Z1174 71),(R u101 Z2304 101),Z3900⟩,⟨Z493,Z1434,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z4016⟩,⟨Z769,Z1799,(R (R Z2883 u64 64) u184 184),Z769⟩,⟨Z921,Z2033,Z3417,Z921⟩⟩,⟨⟨(R u71 Z320 71),Z1201,(R u62 Z2346 62),Z3941⟩,⟨Z557,Z1531,(R (R Z2699 u114 114) u124 124),Z4056⟩,⟨Z790,Z1858,(R u57 Z3117 57),Z790⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2124,Z3524,(R (R (R Z995 u28 28) u52 52) u148 148)⟩⟩,⟨⟨Z386,Z1225,Z2386,Z3968⟩,⟨(R Z625 u5 5),(R u31 (R u27 Z1564 27) 31),(R u50 Z2766 50),Z4105⟩,⟨(R (R Z833 u49 49) u145 145),(R u101 Z1892 101),(R u128 Z3300 128),(R (R Z833 u49 49) u145 145)⟩,⟨Z1058,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3661,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1076,Z2203,Z3670⟩,⟨Z440,(R u57 Z1244 57),Z2401,Z3973⟩,⟨Z652,(R u31 (R u27 Z1571 27) 31),(R u62 Z2773 62),Z4115⟩,⟨Z864,(R u37 Z1906 37),(R u128 (R (R Z3316 u124 124) u126 126) 128),Z864⟩⟩,⟨⟨Z157,Z1129,(R Z2272 u124 124),Z3820⟩,⟨Z460,(R (R Z1336 u89 89) u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3999⟩,⟨(R u31 (R u7 Z725 7) 31),(R u50 Z1729 50),Z2834,Z4140⟩,⟨(R u50 Z884 50),(R u101 (R u71 Z1988 71) 101),Z3373,(R u50 Z884 50)⟩⟩,⟨⟨Z293,Z1187,Z2330,Z3916⟩,⟨(R u27 Z505 27),(R (R Z1445 u91 91) u124 124),Z2613,Z4024⟩,⟨Z774,Z1819,(R u128 Z2896 128),Z774⟩,⟨(R u27 Z935 27),Z2054,Z3443,(R u27 Z935 27)⟩⟩,⟨⟨(R u71 Z332 71),Z1209,Z2359,Z3950⟩,⟨Z573,Z1540,(R u101 Z2729 101),Z4064⟩,⟨Z799,Z1869,(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z799⟩,⟨Z1018,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3608,Z1018⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1097 u30 30) u150 150),(R (R Z2220 u105 105) u123 123),Z3694⟩,⟨Z446,(R u57 (R u27 Z1251 27) 57),Z2411,Z3980⟩,⟨(R (R Z678 u30 30) u142 142),(R u31 Z1614 31),Z2806,Z4119⟩,⟨Z869,(R u37 Z1910 37),Z3321,Z869⟩⟩,⟨⟨Z161,(R u7 Z1139 7),(R u37 Z2278 37),Z3824⟩,⟨Z478,(R u31 (R u27 Z1352 27) 31),(R u128 Z2480 128),Z4006⟩,⟨Z758,(R (R (R Z1761 u66 66) u97 97) u114 114),Z2856,Z4148⟩,⟨Z895,Z2011,Z3385,Z895⟩⟩,⟨⟨(R u7 Z305 7),Z1194,(R u62 Z2339 62),Z3924⟩,⟨Z526,(R (R (R Z1496 u89 89) u95 95) u125 125),(R Z2645 u123 123),Z4029⟩,⟨Z778,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z2928 57),Z778⟩,⟨(R Z964 u91 91),(R u57 Z2070 57),Z3491,(R Z964 u91 91)⟩⟩,⟨⟨(R u7 Z339 7),Z1215,Z2370,Z3956⟩,⟨Z595,(R u31 Z1556 31),(R u50 Z2754 50),Z4070⟩,⟨Z808,(R u37 Z1876 37),(R u31 Z3226 31),Z808⟩,⟨Z1022,(R (R Z2166 u105 105) u122 122),Z3613,Z1022⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1102 u30 30) u150 150),Z2253,Z3745⟩,⟨Z452,Z1296,Z2427,Z3987⟩,⟨Z702,(R u128 Z1650 128),Z2811,Z4125⟩,⟨Z876,(R u101 Z1936 101),Z3325,Z876⟩⟩,⟨⟨Z185,(R u31 (R u7 Z1149 7) 31),(R u37 Z2287 37),Z3868⟩,⟨(R (R Z488 u66 66) u73 73),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R u121 (R u113 Z2532 113) 121),Z4010⟩,⟨Z764,(R (R Z1787 u3 3) u33 33),Z2869,Z4161⟩,⟨Z917,Z2028,Z3412,Z917⟩⟩,⟨⟨(R u7 Z316 7),Z1198,(R u62 Z2343 62),Z3938⟩,⟨Z547,Z1527,Z2692,Z4053⟩,⟨Z785,Z1846,(R u62 (R u57 Z3111 57) 62),Z785⟩,⟨Z982,(R Z2086 u33 33),Z3505,Z982⟩⟩,⟨⟨(R u7 Z343 7),Z1222,Z2382,Z3962⟩,⟨Z599,(R u31 (R u27 Z1560 27) 31),(R u62 Z2762 62),Z4075⟩,⟨(R u1 Z817 1),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R (R (R Z3263 u95 95) u123 123) u125 125),(R u1 Z817 1)⟩,⟨(R Z1049 u5 5),Z2170,Z3644,(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z1124,Z2260,Z3753⟩,⟨Z456,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2437,Z3992⟩,⟨(R u7 Z714 7),Z1712,Z2829,Z4133⟩,⟨(R u50 Z880 50),(R u37 (R u7 Z1962 7) 37),Z3352,(R u50 Z880 50)⟩⟩,⟨⟨(R Z270 u5 5),(R Z1177 u95 95),(R u101 Z2311 101),Z3902⟩,⟨(R u27 Z496 27),Z1437,(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z4018⟩,⟨Z770,(R Z1813 u97 97),(R (R (R Z2884 u52 52) u64 64) u184 184),Z770⟩,⟨(R u27 Z922 27),Z2034,Z3420,(R u27 Z922 27)⟩⟩,⟨⟨(R u71 Z322 71),Z1202,(R u62 Z2348 62),Z3942⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1532,Z2700,Z4057⟩,⟨Z795,Z1865,(R u57 Z3123 57),Z795⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2126,Z3525,(R (R (R Z996 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u1 Z389 1),Z1226,Z2388,Z3969⟩,⟨Z628,(R u31 (R u27 Z1565 27) 31),(R u62 Z2767 62),Z4107⟩,⟨(R u65 Z840 65),(R u101 Z1895 101),(R u128 Z3310 128),(R u65 Z840 65)⟩,⟨Z1060,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3663,Z1060⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1083,(R (R Z2217 u105 105) u123 123),Z3689⟩,⟨Z441,(R u57 Z1245 57),Z2406,Z3975⟩,⟨Z665,(R u31 (R u27 Z1572 27) 31),Z2783,Z4116⟩,⟨Z865,(R u37 Z1907 37),Z3317,Z865⟩⟩,⟨⟨Z158,(R u7 Z1132 7),(R Z2274 u124 124),Z3821⟩,⟨Z461,(R (R Z1337 u89 89) u122 122),(R (R (R Z2460 u44 44) u64 64) u176 176),Z4001⟩,⟨(R u71 Z742 71),(R u50 Z1732 50),Z2837,Z4142⟩,⟨Z885,(R u101 (R u71 Z1997 71) 101),Z3380,Z885⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z1189,(R u62 Z2332 62),Z3919⟩,⟨(R u27 Z509 27),Z1447,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z4025⟩,⟨Z775,Z1822,Z2908,Z775⟩,⟨(R Z940 u3 3),Z2055,Z3446,(R Z940 u3 3)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1210,Z2362,Z3951⟩,⟨Z591,Z1543,(R u101 Z2742 101),Z4067⟩,⟨Z800,Z1870,(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z800⟩,⟨Z1019,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3609,Z1019⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z1098 u30 30) u150 150),(R (R Z2222 u105 105) u123 123),Z3696⟩,⟨Z447,(R u57 Z1253 57),Z2414,Z3981⟩,⟨Z682,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2807,Z4122⟩,⟨(R u50 Z871 50),(R u37 Z1911 37),Z3322,(R u50 Z871 50)⟩⟩,⟨⟨(R Z163 u3 3),(R u31 (R u7 Z1143 7) 31),(R u37 Z2281 37),Z3825⟩,⟨Z479,(R u31 (R u27 Z1353 27) 31),Z2483,Z4007⟩,⟨Z759,(R (R (R Z1762 u66 66) u97 97) u114 114),Z2859,Z4149⟩,⟨Z901,Z2022,Z3386,Z901⟩⟩,⟨⟨(R u7 Z306 7),Z1195,Z2340,Z3926⟩,⟨(R (R Z540 u73 73) u91 91),(R (R Z1497 u95 95) u125 125),Z2679,Z4030⟩,⟨Z779,(R (R (R Z1842 u44 44) u52 52) u164 164),(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z779⟩,⟨Z970,(R u57 Z2074 57),Z3495,Z970⟩⟩,⟨⟨(R u7 Z340 7),Z1219,Z2373,Z3959⟩,⟨Z596,(R u31 Z1557 31),(R u62 Z2755 62),Z4071⟩,⟨Z809,(R u37 Z1879 37),(R u31 Z3227 31),Z809⟩,⟨Z1023,(R (R Z2167 u105 105) u122 122),Z3632,Z1023⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z1105,Z2254,Z3746⟩,⟨Z453,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2430,Z3989⟩,⟨Z704,(R u128 Z1651 128),Z2813,Z4130⟩,⟨(R u50 Z877 50),(R u101 Z1938 101),Z3327,(R u50 Z877 50)⟩⟩,⟨⟨Z186,(R u71 Z1161 71),(R u37 Z2290 37),Z3896⟩,⟨(R (R Z490 u66 66) u73 73),Z1431,(R u50 Z2560 50),Z4012⟩,⟨Z765,(R (R Z1788 u3 3) u33 33),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4164⟩,⟨Z918,Z2029,Z3413,Z918⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1199,Z2344,Z3939⟩,⟨Z548,Z1528,(R (R Z2694 u114 114) u124 124),Z4054⟩,⟨Z787,Z1848,(R u62 (R u57 Z3112 57) 62),Z787⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2117,Z3506,(R (R (R Z992 u28 28) u52 52) u148 148)⟩⟩,⟨⟨(R u7 Z344 7),Z1223,Z2383,Z3964⟩,⟨(R Z621 u5 5),(R u31 Z1562 31),(R u62 (R u50 Z2764 50) 62),Z4078⟩,⟨(R u1 Z819 1),(R u101 Z1889 101),(R u128 Z3298 128),(R u1 Z819 1)⟩,⟨Z1051,Z2181,Z3645,Z1051⟩⟩⟩,⟨⟨⟨Z141,Z1125,Z2262,Z3754⟩,⟨Z457,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2439,Z3994⟩,⟨(R u31 (R u7 Z719 7) 31),(R u50 Z1724 50),Z2830,Z4135⟩,⟨Z881,(R u37 (R u7 Z1971 7) 37),Z3353,Z881⟩⟩,⟨⟨Z287,Z1182,(R u101 Z2317 101),Z3904⟩,⟨Z497,(R (R Z1442 u91 91) u124 124),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z4019⟩,⟨Z771,(R Z1814 u97 97),(R (R (R Z2885 u52 52) u64 64) u184 184),Z771⟩,⟨Z924,Z2035,Z3425,Z924⟩⟩,⟨⟨(R u71 Z327 71),Z1203,(R u62 Z2349 62),Z3944⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1534,(R u37 Z2703 37),Z4058⟩,⟨Z796,Z1866,(R u62 Z3166 62),Z796⟩,⟨Z1004,Z2135,Z3545,Z1004⟩⟩,⟨⟨(R u1 Z396 1),Z1227,Z2389,Z3970⟩,⟨Z635,(R u31 (R u27 Z1566 27) 31),(R u62 Z2768 62),Z4109⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 Z1896 101),(R u128 (R (R Z3311 u124 124) u126 126) 128),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1067,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3665,Z1067⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287748 ok2287748)
