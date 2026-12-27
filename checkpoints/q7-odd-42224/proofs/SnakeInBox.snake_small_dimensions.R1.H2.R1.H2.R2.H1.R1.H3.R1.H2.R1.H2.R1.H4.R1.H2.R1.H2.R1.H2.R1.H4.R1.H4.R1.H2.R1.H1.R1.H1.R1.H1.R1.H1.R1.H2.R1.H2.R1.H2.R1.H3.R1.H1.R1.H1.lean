import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2076739 : Store4 := (node (node (node (node (node (lf 286725) (lf 128104447385737) (lf 990910679573217476) (lf 3178789)) (node (lf 11879587985) (lf 35737416605737) (lf 23623090208) (lf 3318163)) (node (lf 7969822190145161576596) (lf 11585104751532957909034) (lf 202317388120112) (lf 139648446742556)) (node (lf 4362346513) (lf 106115691389089) (lf 2089087) (lf 4362346513))) (node (node (lf 4630814725) (lf 102815948431523) (lf 8255168603) (lf 3391797)) (node (lf 1220629) (lf 797232803100295312) (lf 130857454854310) (lf 3408241)) (node (lf 18143888236557) (lf 139100906021037) (lf 1728691) (lf 102266795671606)) (node (lf 6644129827) (lf 13691822212) (lf 17249050817) (lf 6644129827))) (node (node (lf 92918464454789) (lf 130304812916909) (lf 68725718605853) (lf 3350935)) (node (lf 86321931657349) (lf 20669939732) (lf 16040960235) (lf 3416479)) (node (lf 1302559) (lf 69823350956063) (lf 8523849851) (lf 139650862661696)) (node (lf 95119098552453) (lf 7315628109) (lf 3383707) (lf 95119098552453))) (node (node (lf 112711552966797) (lf 11879702699) (lf 139103053717661) (lf 3162443)) (node (lf 100066162565266) (lf 828762948696850582) (lf 1957999) (lf 102264782405656)) (node (lf 12819095703) (lf 140200686117023) (lf 17114816699) (lf 12819095703)) (node (lf 127005875298467) (lf 679955) (lf 3211543) (lf 127005875298467)))) (node (node (node (lf 1335429) (lf 8560118009301034123400) (lf 990910679573102740) (lf 3408169)) (node (lf 3422724115) (lf 4362477613) (lf 15772475619) (lf 3490145)) (node (lf 1269787) (lf 105015911276715) (lf 1007715) (lf 116559507521576)) (node (lf 106113677910169) (lf 7121298999747529801888) (lf 14093884496544902398014) (lf 106113677910169))) (node (node (lf 13221666949) (lf 1053937981860438178) (lf 14832853203) (lf 3522869)) (node (lf 1946361877) (lf 483379) (lf 7047274537) (lf 3506545)) (node (lf 88521223397517) (lf 139101174472861) (lf 8523800631) (lf 126456051843126)) (node (lf 15235063971) (lf 1477237857080344584) (lf 3195139) (lf 15235063971))) (node (node (lf 92368641532036) (lf 6936768500368374268044) (lf 8389369933) (lf 3473729)) (node (lf 1237015) (lf 1499191) (lf 9224444023324234498218) (lf 3539325)) (node (lf 2080595991) (lf 69823216705583) (lf 8523833451) (lf 139652204838996)) (node (lf 30239321546787) (lf 14832738501) (lf 3244301) (lf 30239321546787))) (node (node (lf 1302673) (lf 11745452199) (lf 1826911) (lf 3342667)) (node (lf 1261025489527685128) (lf 106115288719513) (lf 8523735143) (lf 126454038577176)) (node (lf 2214846493) (lf 140200551866543) (lf 1711436586065690716) (lf 2214846493)) (node (lf 1035927981531652258) (lf 14698569875) (lf 3473689) (lf 1035927981531652258)))) (node (node (node (lf 872488965) (lf 32438613270563) (lf 1540295950055653446) (lf 3195179)) (node (lf 10403094675) (lf 4362477585) (lf 61029808136231) (lf 3424615)) (node (lf 10404368998033204142098) (lf 9224227824150620029082) (lf 811059) (lf 139649252048936)) (node (lf 106113677861009) (lf 9445602264933327044768) (lf 1153061709118554334) (lf 106113677861009))) (node (node (lf 1677795333) (lf 11068532859376786292748) (lf 14967070875) (lf 3473719)) (node (lf 5704458261) (lf 3959840803) (lf 15638249640) (lf 3539315)) (node (lf 88521223348365) (lf 35738356244535) (lf 17248887001) (lf 116560715481146)) (node (lf 1351717) (lf 876635) (lf 3293443) (lf 1351717))) (node (node (lf 24740957888517) (lf 1433647) (lf 68725718556701) (lf 3178821)) (node (lf 2080579607) (lf 11437512780695877238806) (lf 68726792478765) (lf 3441023)) (node (lf 6375858207) (lf 106115691405495) (lf 8255135803) (lf 138553901154406)) (node (lf 56628540203047) (lf 14832738445) (lf 3244303) (lf 56628540203047))) (node (node (lf 1187857) (lf 16040452263) (lf 778271) (lf 3359063)) (node (lf 88520954929289) (lf 12416639129) (lf 139654017663206) (lf 94568469331996)) (node (lf 35736342732825) (lf 9371810785588483047582) (lf 1711436586065690716) (lf 35736342732825)) (node (lf 10920940892388331929636) (lf 51132995510293) (lf 3244315) (lf 10920940892388331929636)))) (node (node (node (lf 1409392645) (lf 10994736881380318601250) (lf 14564368537) (lf 3440941)) (node (lf 14161207443) (lf 106114751766697) (lf 128108608643239) (lf 3391851)) (node (lf 120409073868947) (lf 106115557187757) (lf 2056403) (lf 1409068)) (node (lf 1335331) (lf 5704818693) (lf 1148555359906676926) (lf 1335331))) (node (node (lf 2751602697) (lf 103915460059301) (lf 6241869909) (lf 3391803)) (node (lf 83418980732527781374738436) (lf 12550824099) (lf 8255299691) (lf 3219847)) (node (lf 8117414157133615939732) (lf 35738356211759) (lf 17181769912) (lf 116561118134336)) (node (lf 2751766533) (lf 1925339) (lf 3449251) (lf 2751766533))) (node (node (lf 9887797121271134789636) (lf 4228243499) (lf 121510733455517) (lf 3424585)) (node (lf 10256632915856673923090) (lf 100617327796375) (lf 68726792233005) (lf 85772107743256)) (node (lf 14966595743) (lf 106115691372719) (lf 16980599003) (lf 14966595743)) (node (lf 127004935774371) (lf 696403) (lf 3490065) (lf 127004935774371))) (node (node (lf 10805715085) (lf 35737416622125) (lf 6376103969) (lf 3490135)) (node (lf 101715094446217) (lf 12416524441) (lf 202317522370664) (lf 116558702215196)) (node (lf 4362346525) (lf 175926223028256) (lf 1153060609606910140) (lf 4362346525)) (node (lf 92919941079177) (lf 12544200348022960848916) (lf 3522845) (lf 92919941079177))))) (node (node (node (node (lf 286739) (lf 6789194545579406164104) (lf 990910679573217428) (lf 3227941)) (node (lf 7674638256168252833928) (lf 26941055115281) (lf 23623073824) (lf 3375457)) (node (lf 7969822186296669536392) (lf 11585104751532957909018) (lf 1007735) (lf 94569274638376)) (node (lf 87045020344130017658339344) (lf 141300197744801) (lf 69826438225983) (lf 87045020344130017658339344))) (node (node (lf 11074084997) (lf 129205167038635) (lf 6376087579) (lf 3424565)) (node (lf 1677893651) (lf 864788446912512144) (lf 130857387704486) (lf 3441009)) (node (lf 10478164982626875818004) (lf 139100906021021) (lf 137454121795762) (lf 105565330604086)) (node (lf 87650737709102135901454371) (lf 843847) (lf 141304291885248) (lf 87650737709102135901454371))) (node (node (lf 92919001325701) (lf 130304812884133) (lf 6241820749) (lf 3375425)) (node (lf 117108525703317) (lf 169328146415636) (lf 15906726059) (lf 3441021)) (node (lf 2214846491) (lf 34638576148527) (lf 8389615723) (lf 1736788)) (node (lf 94569275629730) (lf 7315496973) (lf 3227913) (lf 94569275629730))) (node (node (lf 918828891648401540) (lf 11879702695) (lf 139103053652125) (lf 3195211)) (node (lf 1253401) (lf 855785096552431766) (lf 7449960551) (lf 105563317338136)) (node (lf 14966579351) (lf 105015911309487) (lf 16846250171) (lf 14966579351)) (node (lf 127005875364007) (lf 6107586579) (lf 3375385) (lf 127005875364007)))) (node (node (node (lf 1335443) (lf 8560118009301034107016) (lf 7986733127) (lf 3424553)) (node (lf 1812127763) (lf 35737416572945) (lf 15504007331) (lf 3514795)) (node (lf 32437673631771) (lf 138001528610971) (lf 1007699) (lf 1376296)) (node (lf 88521223381137) (lf 9445602264933595545776) (lf 14093884496544365527102) (lf 88521223381137))) (node (node (lf 13221798021) (lf 1417261) (lf 16846135515) (lf 3359031)) (node (lf 46731190542357) (lf 417827) (lf 7047274537) (lf 3539313)) (node (lf 121506840682651) (lf 139100905906333) (lf 974951) (lf 138550679928886)) (node (lf 11476983971) (lf 180326886850568) (lf 3227907) (lf 11476983971))) (node (node (lf 92369178402948) (lf 8707709976289488486540) (lf 6241755165) (lf 3506497)) (node (lf 30238247673875) (lf 34638307581975) (lf 1941613) (lf 3359103)) (node (lf 4228112411) (lf 69823216705567) (lf 8523833435) (lf 1884262)) (node (lf 30239724216359) (lf 15906480325) (lf 3326221) (lf 30239724216359))) (node (node (lf 1433745) (lf 12819226795) (lf 778331) (lf 3391829)) (node (lf 1261025489527668744) (lf 12953526455) (lf 8523735087) (lf 138548666662936)) (node (lf 35736342749209) (lf 140200551866527) (lf 208915598884972) (lf 35736342749209)) (node (lf 1384489) (lf 119860996235410) (lf 3490073) (lf 1384489)))) (node (node (node (lf 1409359877) (lf 58826892337187) (lf 1540295950055653398) (lf 3260715)) (node (lf 12013707411) (lf 97318524526761) (lf 108203214782563847118798918) (lf 3457383)) (node (lf 102815008792731) (lf 9224227824150619963546) (lf 679987) (lf 100067101294636)) (node (lf 864779649745649816) (lf 9445602263833815416992) (lf 1153061709118554302) (lf 864779649745649816))) (node (node (lf 2751537157) (lf 11068532859376786243596) (lf 14698569883) (lf 3506487)) (node (lf 1946329093) (lf 12550856883) (lf 1925227) (lf 3252619)) (node (lf 121506840682637) (lf 35738356244527) (lf 17248755897) (lf 1523770)) (node (lf 2751766563) (lf 181426532859980) (lf 3326211) (lf 2751766563))) (node (node (lf 42334217674757) (lf 3288719403) (lf 68725718491165) (lf 3227973)) (node (lf 3691192343) (lf 105015777091751) (lf 8389501005) (lf 3473791)) (node (lf 10805829787) (lf 106115691405487) (lf 114248139091603012690067514) (lf 139653412798566)) (node (lf 10847144907794660253730) (lf 15906480269) (lf 3260687) (lf 10847144907794660253730))) (node (node (lf 2214731785) (lf 16040583343) (lf 8523603999) (lf 3408215)) (node (lf 101715631349911) (lf 106115288604825) (lf 131407344877742) (lf 100066027552796)) (node (lf 2214830105) (lf 1581121) (lf 208915598770268) (lf 2214830105)) (node (lf 10920940888539839889416) (lf 1531274456545771588) (lf 3277083) (lf 10920940888539839889416)))) (node (node (node (lf 2483134469) (lf 96218878664867) (lf 14564360344) (lf 3457325)) (node (lf 12013756563) (lf 97318390276241) (lf 131407277777063) (lf 3539307)) (node (lf 981871590655615122) (lf 106115557187741) (lf 2056371) (lf 126455380754476)) (node (lf 2617548835) (lf 1459212463857246212) (lf 17249067261) (lf 2617548835))) (node (node (lf 2751668233) (lf 130303739125925) (lf 8389369947) (lf 3522875)) (node (lf 86321931657363) (lf 12550824083) (lf 7449960491) (lf 3277179)) (node (lf 8117414157133615939724) (lf 35738356211743) (lf 17181638840) (lf 1572928)) (node (lf 3020201989) (lf 15705260236) (lf 3482023) (lf 3020201989))) (node (node (lf 95117487743109) (lf 7449468971) (lf 139103053766813) (lf 3457353)) (node (lf 100615582834835) (lf 105015642742935) (lf 139104127639725) (lf 92369177608216)) (node (lf 10671579287) (lf 106115691372703) (lf 16980598971) (lf 10671579287)) (node (lf 100617059377319) (lf 6107603027) (lf 3358995) (lf 100617059377319))) (node (node (lf 11879456909) (lf 35737416622121) (lf 23623090268) (lf 3539287)) (node (lf 119309428072601) (lf 864792845495894168) (lf 1657385143260479536) (lf 1277980)) (node (lf 35736342700049) (lf 1441187619047604256) (lf 1153060609606779068) (lf 35736342700049)) (node (lf 128104984289447) (lf 1531274456545656852) (lf 3178785) (lf 128104984289447))))) (node (node (node (node (lf 141839281831940) (lf 8560118009301034123428) (lf 972894631594852500) (lf 3309861)) (node (lf 1543675923) (lf 3288703017) (lf 7181492323) (lf 3408225)) (node (lf 7969822190145161576584) (lf 11585104751532957843482) (lf 974931) (lf 100066832859176)) (node (lf 88521357631641) (lf 141300197695649) (lf 14093884496544902529118) (lf 88521357631641))) (node (node (lf 13221568645) (lf 102816082649251) (lf 104576584825608357357961242) (lf 3473717)) (node (lf 1946329107) (lf 1466419) (lf 1908841) (lf 3457393)) (node (lf 10478164982626875768844) (lf 106115557073053) (lf 8523800679) (lf 116560447045686)) (node (lf 11208532131) (lf 4765294601) (lf 3162371) (lf 11208532131))) (node (node (lf 92919001391241) (lf 130303739076749) (lf 8389369941) (lf 3408193)) (node (lf 117108525670533) (lf 169328146415636) (lf 16846282987) (lf 3473789)) (node (lf 4228128799) (lf 34638576148511) (lf 8389615707) (lf 126458065109076)) (node (lf 94569275629700) (lf 14832771277) (lf 3178765) (lf 94569275629700))) (node (node (lf 385055) (lf 12819243183) (lf 1135028616763703500) (lf 3244363)) (node (lf 1261025489527685140) (lf 855784546461073558) (lf 8523735147) (lf 116558433779736)) (node (lf 1318945) (lf 105015911309471) (lf 16846119099) (lf 1318945)) (node (lf 1035923583082487970) (lf 14698586323) (lf 3408153) (lf 1035923583082487970)))) (node (node (node (lf 10872832132) (lf 1400875) (lf 7986733079) (lf 3457321)) (node (lf 82814444134824463330082835) (lf 4362477609) (lf 15772442787) (lf 3539297)) (node (lf 32437539397651) (lf 7010609527555859234970) (lf 1007667) (lf 126455112319016)) (node (lf 106113677893785) (lf 9445602264933595545760) (lf 14093884494345342271550) (lf 106113677893785))) (node (node (lf 7231862348606289805445) (lf 11068262641749675245580) (lf 14832853147) (lf 3408183)) (node (lf 1677893637) (lf 417811) (lf 860201) (lf 3359091)) (node (lf 121506572230805) (lf 1135011022429847708) (lf 7986798647) (lf 139650191573046)) (node (lf 15235080355) (lf 180326886834184) (lf 3252619) (lf 15235080355))) (node (node (lf 1155085) (lf 8707709974640019669132) (lf 8389369885) (lf 3522881)) (node (lf 1677910035) (lf 11437512784544503578662) (lf 8389501035) (lf 3383707)) (node (lf 6375596059) (lf 96114251527134608856825886) (lf 8523833403) (lf 2064508)) (node (lf 56628540153895) (lf 13758931085) (lf 3162383) (lf 56628540153895))) (node (node (lf 1433759) (lf 16040452267) (lf 8523604059) (lf 3424597)) (node (lf 101715094462613) (lf 101717107875993) (lf 140203773485287) (lf 139648178307096)) (node (lf 2214846489) (lf 140200551833775) (lf 208915598884956) (lf 2214846489)) (node (lf 26940786663461) (lf 1744981) (lf 3522841) (lf 26940786663461)))) (node (node (node (lf 2483101701) (lf 58827831877675) (lf 1540295949250248726) (lf 3309867)) (node (lf 10403111059) (lf 106114751783085) (lf 108203214782563847118798886) (lf 3506535)) (node (lf 102814874558611) (lf 9224218816401005428890) (lf 13651140118577370775602) (lf 102266124582956)) (node (lf 864779649745617040) (lf 1613893) (lf 1153061709118423230) (lf 864779649745617040))) (node (node (lf 22541666230281) (lf 97318390292645) (lf 9224371956933029675162) (lf 3522871)) (node (lf 5704491029) (lf 12282388643) (lf 7315742763) (lf 3449251)) (node (lf 6936696433977169445004) (lf 35738356244511) (lf 15638143161) (lf 138550948364346)) (node (lf 3020202019) (lf 1794253) (lf 3350935) (lf 3020202019))) (node (node (lf 42334217805837) (lf 4228259887) (lf 105181121517887267174711324) (lf 3342661)) (node (lf 3691175955) (lf 105015777091735) (lf 8389500973) (lf 3506559)) (node (lf 10805829783) (lf 106115691405471) (lf 17114833147) (lf 139654889193596)) (node (lf 96218610196643) (lf 8707854109071898083468) (lf 3326223) (lf 96218610196643))) (node (node (lf 10035244966473436856328) (lf 8781505959783715651750) (lf 140202699612319) (lf 3424599)) (node (lf 119307817394327) (lf 12953526441) (lf 139654017663150) (lf 102265050841116)) (node (lf 35736342732817) (lf 35738356162593) (lf 139105067180221) (lf 35736342732817)) (node (lf 10920940892388331929608) (lf 1531274456545771540) (lf 3326235) (lf 10920940892388331929608)))) (node (node (node (lf 4630618117) (lf 102816082665643) (lf 6376104027) (lf 3522861)) (node (lf 14161240211) (lf 106114751766673) (lf 131407143526567) (lf 3285391)) (node (lf 981886983952621714) (lf 139101174472891) (lf 1859795) (lf 138550008840236)) (node (lf 2885984291) (lf 117111747289221) (lf 141304359002305) (lf 2885984291))) (node (node (lf 9740061028098951421956) (lf 103915460059277) (lf 6241869853) (lf 3244351)) (node (lf 117108257235091) (lf 169328146415636) (lf 7181459499) (lf 3375485)) (node (lf 8117414155484147122316) (lf 69823350956087) (lf 15571026104) (lf 126456722931776)) (node (lf 10773096719422698307588) (lf 1679437) (lf 3514795) (lf 10773096719422698307588))) (node (node (lf 95118293082253) (lf 4228243495) (lf 139103053717709) (lf 3490121)) (node (lf 100615985504407) (lf 855785096552530086) (lf 139104127393965) (lf 94568200896536)) (node (lf 12819095707) (lf 140200686117047) (lf 17114816747) (lf 12819095707)) (node (lf 127005875314855) (lf 5704933395) (lf 3178773) (lf 127005875314855))) (node (node (lf 10805715081) (lf 3288719401) (lf 193520355475488) (lf 3490139)) (node (lf 6789122479188201341064) (lf 34638576050203) (lf 202317522370608) (lf 126454307012636)) (node (lf 2214797329) (lf 1441187619047604256) (lf 1139548160517701820) (lf 2214797329)) (node (lf 101716168335497) (lf 121510599237843) (lf 3277089) (lf 101716168335497))))) (node (node (node (node (lf 1204357) (lf 8560081976655523119240) (lf 990909030104334484) (lf 3211559)) (node (lf 1812111379) (lf 35737416605713) (lf 6913024035) (lf 3440993)) (node (lf 7969822190145161560200) (lf 11585104749883086422042) (lf 974899) (lf 105564391079976)) (node (lf 106113677910173) (lf 141300197630113) (lf 14093884496544902529086) (lf 106113677910173))) (node (node (lf 13221601413) (lf 129205167022243) (lf 14967087323) (lf 3506485)) (node (lf 5704425491) (lf 450611) (lf 860263) (lf 3482023)) (node (lf 88521223397525) (lf 139101174472877) (lf 1040503) (lf 1490998)) (node (lf 11476967587) (lf 180326886850628) (lf 3187075) (lf 11476967587))) (node (node (lf 83572548509828) (lf 130304812884109) (lf 6241820701) (lf 3440961)) (node (lf 954846693886673028) (lf 20669825044) (lf 16040943787) (lf 3506557)) (node (lf 6375612447) (lf 69823216705591) (lf 8389615675) (lf 138552693194836)) (node (lf 1368103) (lf 15906513101) (lf 3195149) (lf 1368103))) (node (node (lf 148437157003280) (lf 16040468655) (lf 995415378645057692) (lf 3260747)) (node (lf 1261021641035644936) (lf 106115288719529) (lf 7449960495) (lf 1245208)) (node (lf 35736342749213) (lf 140200551866551) (lf 2072701) (lf 35736342749213)) (node (lf 1035927981531660455) (lf 14295916691) (lf 3424537) (lf 1035927981531660455)))) (node (node (node (lf 1089541) (lf 32438747504683) (lf 7986536471) (lf 3522857)) (node (lf 10134659219) (lf 3288670225) (lf 1892455) (lf 3359079)) (node (lf 50031738724379) (lf 9224227824150620029098) (lf 811091) (lf 138549740404776)) (node (lf 106113677893777) (lf 9445602264933595480224) (lf 141304358887615) (lf 106113677893777))) (node (node (lf 1122313) (lf 11068532859376786292772) (lf 14967070931) (lf 3424567)) (node (lf 46730922074117) (lf 3959873587) (lf 15638257833) (lf 3391859)) (node (lf 121506572230797) (lf 1564735) (lf 974903) (lf 105565599039546)) (node (lf 8338730055520019054755) (lf 876621) (lf 3285391) (lf 8338730055520019054755))) (node (node (lf 24740957921293) (lf 8707709976289488437388) (lf 68725718556749) (lf 3547567)) (node (lf 30238650343447) (lf 11437512784544503578646) (lf 7315742765) (lf 3408255)) (node (lf 4228112407) (lf 96114251522628260181950494) (lf 8255266875) (lf 2080894)) (node (lf 56628540137507) (lf 15906611405) (lf 3211535) (lf 56628540137507))) (node (node (lf 11678236816) (lf 12819226791) (lf 1040479) (lf 3490133)) (node (lf 119307280507029) (lf 12416639145) (lf 140203773452463) (lf 92369446043676)) (node (lf 4362346527) (lf 140200551833759) (lf 1711436586065690716) (lf 4362346527)) (node (lf 10920688686960707141640) (lf 51132995624981) (lf 3195163) (lf 10920688686960707141640)))) (node (node (node (lf 4630585349) (lf 10994736874783114616866) (lf 1540295950055555094) (lf 3375405)) (node (lf 12013723795) (lf 106114751783081) (lf 108203214755541699262988326) (lf 3539303)) (node (lf 120409073885339) (lf 9224227823600260169882) (lf 2056419) (lf 116559775957036)) (node (lf 864779649611399312) (lf 5704884293) (lf 1153061708313116862) (lf 864779649611399312))) (node (node (lf 1677860873) (lf 103915728511147) (lf 1810525) (lf 3359035)) (node (lf 5704425477) (lf 12282388627) (lf 7449960547) (lf 3187075)) (node (lf 8117288054694580748428) (lf 69823350956091) (lf 17181769944) (lf 139650460008506)) (node (lf 3020234789) (lf 1925325) (lf 3416479) (lf 3020234789))) (node (node (lf 9887797112474236461060) (lf 3154468903) (lf 139103053766869) (lf 3408201)) (node (lf 3691241495) (lf 105015642841255) (lf 7315497005) (lf 3539327)) (node (lf 12819112095) (lf 140200686117051) (lf 16980599019) (lf 12819112095)) (node (lf 100616656707747) (lf 1712332) (lf 3457297) (lf 100616656707747))) (node (node (lf 9731940489) (lf 1450033) (lf 14967062686) (lf 3473751)) (node (lf 119307280507017) (lf 12953526425) (lf 139654017630382) (lf 105563585773596)) (node (lf 2214830097) (lf 175926223028272) (lf 1153060609606910172) (lf 2214830097)) (node (lf 10920940892388331913224) (lf 1531270608053633044) (lf 3490077) (lf 10920940892388331913224)))) (node (node (node (lf 2483200005) (lf 129204361732267) (lf 6241869851) (lf 3375413)) (node (lf 7748434236364146507923) (lf 106114751733905) (lf 127558852821158) (lf 3375473)) (node (lf 1286173) (lf 103916399599773) (lf 1859763) (lf 139649520484396)) (node (lf 6644080675) (lf 14228750533) (lf 17249067201) (lf 6644080675))) (node (node (lf 84122371432581) (lf 130304007577765) (lf 68725718605909) (lf 3277119)) (node (lf 117108525670547) (lf 20669939748) (lf 109412288176133265261609002) (lf 3391869)) (node (lf 8117414157133615890572) (lf 69823350956079) (lf 2056315) (lf 138551351017536)) (node (lf 95119098552483) (lf 6241755205) (lf 3547567) (lf 95119098552483))) (node (node (lf 95118293049477) (lf 7449600047) (lf 121510330736797) (lf 3539273)) (node (lf 86871620378770) (lf 855785096552530070) (lf 130307833036972) (lf 100065759117336)) (node (lf 14966579355) (lf 140200686117039) (lf 17114816731) (lf 14966579355)) (node (lf 127005338427555) (lf 745555) (lf 3227925) (lf 127005338427555))) (node (node (lf 11879456905) (lf 4362477615) (lf 193520355475488) (lf 3277149)) (node (lf 7969714099905612644488) (lf 11584834533905444192282) (lf 202317522337840) (lf 138548935098396)) (node (lf 4362346521) (lf 175926222913568) (lf 1153060608667254972) (lf 4362346521)) (node (lf 128104984289445) (lf 119311307530389) (lf 3359011) (lf 128104984289445))))))
set_option maxRecDepth 524288 in
private def p2076739 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x204a45ac2b305bd20f626d883c90170acc4054817855e205a458c367116107a613481e8898f09b4263482387b2034c20943138626019a2f0c0051046178231fc4510c7d22ce2708598916315842cc48af855a0aac0dc85ac8b5316a400248ad814204e23e6c0f9010518ee327863a8c6f1b3431b460181021f32079c2dd01e60b922d2c005037a169435b86008bab1b342ea48ab814e1dba454c221061d229e2b1830e8b57044400285ab0be1229628d8594885710ac213859490db21b416043d1879e0f4412548a38f0a0b1a450c2b3103f158c111830e8d3b158c26085928bf7019c0c185cd0d6e17ea31fc0b5103d174e27084fe869b15042b6427d84fa0a3c1a6863f00cd0c4e34e85d2861b0c4c28d830c913f0a9c41c489d885610b4188489b85be0b7406e87e68c471504311489981920b8a44bc35b06b201ba44ac1b70e15224e15387888f8f0a7c3e3436f86da0dbc037489187b2105240fc2c10c47188c40f856c898f131c114488f837e0884124488d844206ba162c2a90589222e1ef846b082122262a08588906b01740c5813e8ceb1adc2d280048ca71acc32945c38d66170a2dcc5b90ce910a628c857b0af210a441a4887827204d421483d108c91f4617387d0910b0a641c5488385821e363c683f48cd311342b643b38cd20eca440c5a30a7521fe074877106fd21f6075887b8f1e0b0243cc2a705a121de230840283fb0b7c0fe82e48f970b8416f826f0f95206643a88190ad921d622283f490d700bc4354873854e0afa438c0cf01961dba437c2c310db144c1fa47c98ce218363e4860c90d7071c0fa48698ad6219e3d2850090cb034c29782ce90c70e8c24b45ed853a0a5403745e78d6a179a2dfc5bf0bd9173e2e780668c570abc19880d30a5e0b3c2e0c62b0b82190c1bc486185ee1dda42fc2f90eed217620c840290b7191c317883890b3018412645bb8b761832421c4dd1085215e0ee82dc8c171ad43054855865e0b7a3d7c7af0905199633283b290a705fc146803b03ee03ac30686a70bd1214623c80e4909f0bbc16f484d816220fe0bf80e48cdf025441f45bd857e02d431385bd0cde111c1ec83f4909705cc424c03b01d5211e0bc837e908b15543a7466781620fda078c0f1040516be1d985af0ccd210e030824e9083072c1a182cc907f056c08e45eb8d1617aa3b8c7710bcd20f61908223049920ee1548788907314b40e682cc8efb151c198856b0efa0dda3dfc50d0a0e1efa0f9c1cd095607ca41bc17f0f6215aa338c0b1058d071636686708387070c00481c4906b0f3c26183ba9067064414f82f3072120c6033834f0c7f174c34e863e905f020403745dd800a02e42d286b70bb920b606e806e90570cf41bb48298ee61af2262c4c50a451986040826700dd169e2d386610765209e274846f0b15209615482be90471ae42d448218a8215aa40fc6b50d85125626084f504e609b418741978a520cf427484a90929064e0c98069032d16361ec84128b171634281858a903b1534180481b8a0e14342c448198d8619b635a866c902f14a41a382ce902b14342b64813901601bc408c11306ca0c42405c21d1015203e27484f88cc7198c1d9480d855e0cc4181480b86c60c3a2fbc5bd0bed20262cd857a900f0da41b5806e900b170431b83029007088418a480185660d9416f435586a60d523ffc46f0b111f7e0a98311062a055c3ef47fd852601ba3fdc3230af51fe61b382de8fef08b411984b504311fd628e84028fe70ca42bd47f18846107c23f47ef86be0d8403747ed888a120a3f5c5a10a711fa61a882de8fcf076c03747e388321f8a3f2c78d07ed1f8e06181028fc30aec15c800c8fbf09ac037462186fe184c16345b78c4216dc3d347dd8aaa15da18bc561062d1f6e2a3856c8fb3109c2bb4207837e0a4c0ea82068faf075c15a82e08fab168429d47d386ba164a1aac35500dd1f460ed87cf86b20b8a3e6c2650f97055c03747c98b7618922fcc5bf0bf1186e353861a8f8f0a5c03747c587ca100a2dcc5b90d0d1f0e22681248f830f641fb45ef8d7217ba3d4c4830cd71ea433546138ebe1912308c6b90c2117ce2f9869d0c251efe3c983768f7b0d1c2c447bb81ca1ee631586cd0bc51ede03383b30b9e1ae433147b585ba0b840b080de8f6711842bd47b18efa0dfa3d7c64b0d131a2c34447ad883214f23d5c47d0d7f1afc3d4c6c10d091e9e322837e8f4b1dec35047a38f421a7a3c9c5870d971e4c36546918d6a1a4231ac5bf0c691e8636686ca8f3f156c291479d82e20dfa3cdc4610af91e66368862f8d6a18ba3cbc6d10f2b1ad433a47938d9a190a3c8c2c10c5316fc314478f8c421b042f246ad8a2a15b435686cd0d791e363c186268f1702f41f384028bab1ab428a45b580ce16d42ea4789836e0afa0f4c1ab03d11e1e0bf83788f0b1d8c36147838b7a19ba3c0c2a905811dfe1bc877d8c8a1dee36086be8ef30bc43bbc4190a751a3e366868e8eeb190c3b9c6cd0c551dc635a8646821b04940918051021a042c3b7c00500ce16a435c85ce8b5b00142d5c5ad0b551db615382c08c9b16fc326476b88ae1da622e83ba8ecf1b043354765800a0ecc2d586b30cc91d8e2dc86228ec3151c2b5475f8d82188224ac1cd092a1444166475d88b6118c1dd475b8896120a3acc43d08d611f23abc28906ed) (q (ReplayFast.packedGroup 6 0x226615485f28e7f1bac3a380b10e6a22643aa859f0cc71cfc146866291331cd415486eb0e8e02c41608515855202c430f86270c521e842f58783011a21442a683d90a4e0af423783f50a2a16141a58349088612dc3db48718bfe1892292c4e90a4a1612428c3db08720fd2425c7a309f5182630487428fff184c15f47b9865e13842c94797815205c438a46e185d61b761c9838d06b617b2304c6e70dba1b8430482850e31182637380b10dba1b8438f80510c121d7c16347378c4a16ec028473185d614e2370c6e1118e0c9c39d472f8f1e212237ac781066e1bd238fc1b70e311c562db87808deb184c1bc46e18dba1b82372c1c711311b862d0873a8dbb02c414686630e651b660db86208d530cfc1a085b08cc71e043af86450bc705fc1bf44238a9a0cdc0f743e3898213ca047c08f01bd0f4e1ec883f08260bf60e285e285971a2435442c98156111c1fa42bd8a9a07ba141c5850f2e104213ec43908860eca108c181036606e445541ef8a4e1ffa0b4c52509d2161a027c04f0e99032e06983d90c3e189c0e285eb0f06198c42883f4809f032c027872f0e621b842d0827d0e2a0a9c05881b70586189c31285eb0b7605a42d0827d0e2a0a1446082cb007607ba0b4c5a104fa1c540db82a701621b74161410d88da11cc3db408d806a05f4075405180761b92027c2af01960434141834702d221142bd857709960b2439c827d0e2e0ca40db86f901520af430f86250c36013c1428345068616d42d882af046608bc02a805105fa084410a83b30b5a21c41f1808c85930d1c0b488450aee15ec19782af0be6189c31286890bfe0b24193832908460f4a0d1c211090e068a211c4cb068e0cbc14286d90e02164c27084fc87a71c7c378859508d205cc223847c8593132c16482fb0e82164c29c84e1094a13e2141c42307a61cea027c283009e08ca372c4ad03ed0f4e15786e504fa1c5c0db83d30c5a219231cc0a910950f4e3af8639057a0f4c05486f88dcb0abc2f986dd8c3e1dcc43246d982e622fa211c5a102d2108c39c45f787ba0fd2211c0b10076034c3dc41698b42166c3a041258c1e197a091c4ad0a0104862218482821f14a40e584eb059a1e642c3410d8dc6168413e86dd055e1e2431285ff021a0cbc1a386ed108a15dc2c984cb09c20a1425684fa821b168413e86dd055e1b943c4861f0c6e1dcc45d83d30db202d409084470c4e17dc30f863702460494085810f009e01542da810d076608442a783008243168413e86dd036e0abc3c4861f0ee60abc31b85a104fa1b7445d87a102ee05a42da8423108a15dc26582850c4a186c30f8637045e08cc10a812100aa0c0c2a883b2884714a42a687fe87a70ca42bf857b0a7e155c2ac8303021204ec1e983ba84fb0c9c46340cb81961d1c375873501620cc446987808197032c39886e101621cdc13e8715050206dc0bf862084fb0a9c463832b0be61bd43af81710c8a0de41bf833d067609f2065c2a70662032c46684230be61e2438b48cd8dba22b646486450ebe1e22065c2a7115a032c21185f30df202a416045f381620b02211c33111a5032e456822b06620a9c08f832b118e166c46e8749119a14a42a686430ee618dc3d088170d02207418185890b0e032c06781cb039212ec21181110be6085a46ec33111b70a9c46cc0b111af0b043af88d58c8a1e1a456c331054e1b9445686d9016a0b04469c75f0c8a233e1468376915b0cc4153832b118e166c376854d051a20ac32186450c6e1d7c18182c1021222b239bc59b0e6e05fc19e828d119d234625d8615800a185410b43f18c8e192c0bf83f0919f0df4323864b07e3179c32c8689007612b442483ad07e2120a466c17f11970a341be48c985020dda463c57b0afe155c2ac88c589ba0eea461c4690b291ee607387b9102d0e661cc83fa918300ec07348bf888e120a3b8c77101d50a8603482a0917b14a416648bb855e072c10782cd0a060c0245cc15b012a038245bc31f00ba092244ec5190805208e13f84cd0f6d207e27684890991075e15981bf03ae0b8416e80dd06c601bc022829b0405204e14c82f307111b3611088a707751b0615d881f07751aee15d889d08be04541dd8563062110d62b28434862f0acc1b383168d730aac15685ac8d6f1ad41e8824b079a101a35ac3cf0796101a359c11306ca0c32358c2b306ce1abe2b0830e8d4f0c6414a829d0d4b0d54216c06f02260c3208cc42d0aca046434dc2b906291a6628c84048d271484203468b854e0b3a340c2a7059904662b2800d02320aec18a41198232003233ec223077519e618f88128cc714bc411464184e622da2d9c6410b6517d632085f48b9719042e540058d020012301c6b30c05177e35985de8c9f1ae433145a98d7216a22e3c6b90b8d019e35b80668c1f193c307461d8c9e187232cc6b50cb1175e36085d68ba31b042e846398d8218e2212c68b0849173634585cc8cbb1a2c33c465b8d16197203ac6a700e917fe35386a48bb71a9c34945d98d4e196a0d1c6cd03450236366808c8aa71aec2a945158d6214522ebc6af0a2912fe34d84be8ba31a6425f44258cfa10920d1c5ff034502362ed808c80eb175c03a45cd8bb201d2033c5cd00cd16c62e88066800b16c400245b38b66001245bc58f098213d213ec28d04f9226e176889a90a712b442948138566) (ReplayFast.packedGroup 6 0xb724c3c09505bd2216193888484df129c274826e930b1dec2b949838302120a4c0c31f022a04f22dcc5b9082d25fe1f5852291fb05fc47e497d856e037a4bdc5030ad524ee2268179127525e622f8459077525de202840307920e824bac173089a24ee49d848292e70774287c4a1093e13bc2874971836a16b20adc4d51041025604a815a8f5705e422387aa8d0f1a1c23d496f8e720a2438b49378e760a2438c4907871209d44524849838a1632417c59b0a711eae483847c86eb24dc36a425383020dd4180819d04a61dba348c17f1091056e0ad80de8cd302b401880ea8ae30774257857105ba161628f849e8ae312bc2b881dd04e6127c287c92903ba143a2b8c1dd123113d622687aa898b15043344099856e0b74139858f05c2026428784c509e9143e28f848905ba163c27a45098ebe1dec15f850d0ae10a0e285858484df0e8c293846f0d221424287828282a7054c417426b84d609bc0d7495d85e60a7c14b889700de037417144418882257221ec43d08da11ea4b6c4ef06be164a4b5c16308ed25a608381550205259e05282c0914b063c4524965856e0b72452c18700dd19861ae838d0716229433048898c5a1dcc3bd864306f219de19d8677087611244a148238a8613442b546778ada15cc2a286768d97222436587868cf70a4433bc4d3104518c621d84490c9d072e0e581c90edd14b60e684ab092f14b406983a30cee1054289850f05a218c424b46778a5a19ec33b86350bb60b442888496909705a4274884a83db0a9c32686290c6a07b41bb495181861022445c545111625442b64963895e14f24b0c18d018604024afc43b12bb15142b6495b88921b462698572878315b42b583c1087619920f6c2cd03da0afa23cc5290a820a9c36882cd03da0afc30f87630f421b0c23c46d18a8218b4317877b0da211e62b6847911112566280886710d21aac21d84490a8619344aa4957851a07c24aac37706fe240419c81810f6d20ae145818106fd1efe19e882b09d20a343df47778b3e1dda4a9c16301c125463bd8672929f11c423587b6929b0a14433494b858e0afc05686b89293173c2d885a90d72028c16048a582aa0564452478d888a1e32433c8670ae5251e26a8572928b0bbc494478d81621e3436486c30c5219b4436478d816220542b685f30a161e324a0c4cd1281250e13f88230f6e25062a1856a927f11bc37a493d87b2111440c47ab8f5615b235fc6bf0ad9203e253880e923312bc250490792321a12457c2c1115e0b1a3e4c7c9120d24ee35f857281b3021406c4939894e0e8c1d549378d1211ea2f4c6bf08f5176607485d90bd1229645282de925b0ad40f082e48f771eec34548f989c21e8e2c587a31245234e32386870d461b441be858b03de05bc0c084eb09ca152c3db8501078211ea319c6330c5e1974368892c8b8b23cc1bf406780ce171402b466b86fa23e427e43f7867e13ac13f88d30b150fce221839707ee19ac1f949338a9224ca49ac3d9082124ce2a587b692630a3436b864d06ed24be2448522925b104c28581ee925702a443dc87b01c9032e15380b1019617ca494c4af0a71249e1be87750d1524962c8859308d20cbc47a4923895a13fa490c179016a0dfc48fc613058124762ac84570af5246e3d7837c92331d9c1fa49118a022444355469189261a54348865d0da2104428588e2922f1ad41dd45d98bb20eaa48ac3d907ea10443b3867292271d7c2f949118c1e0142415c28d067a216c415490f89b61daa2c1c17f051a00ec25680eb0bd2179c2ff86470d0e13fc1be858309010bf620982fd01c924360b980e48d2f0e8c34b490b8b36164a3ccc79902d124262cd853a920f0a34028490591f20dfa3d2c521080515be2b787a509f9240e39085470e55240619d88ff82de0de247ec37b11f7140447cc5ff0c9123c61bc861311311dc613782710b250056056862106fe00543b847e584d223c200bc015002e1f92454c2b9115123de15d8115062123d61be88f38dea192a478c1ab045123be472848091db0bac29d48eb854e0cf416747e985661fa2460c1b911811f963f282c291d3123c25846318bb618c204bc09701c11a6634c83c91139239e1748897105b0b7416f81e31059237611381ae90730ad415b800c819b0344066876e8d2f14b425586970a22143c41c88dd08211a5e29681cd092e1a5c34a86350cba20e428984108f631ec42b944fb8f4a13ea472c5e70d0d238e293846f0b0923862b58785057d237e1fd8851072e1eda2fac7850fb512d6181808b06020c0c25a81110bea0eca46ec65d0c65234e3d184fe8f3b0a343ce42bd868e0abc15e879910c923362cf853890830cd41bc814306050d161578840819f0abc0678344918f09ec19f83769183173c0d985a88293052418148bf85121c0a1a2c345059d22ee19b88ce915716b4354417b806a05ec075417782ee120a39fc17906f1139e2d485ad0b9e139c3324439887211f237ac68909010fde221847a877f0fd41df83f68dcb05ac19a83788cc709ec19983768b9b05f401a828f0b9918262a6834909d6161a027c04f0e15145605886f481cf0c9c36e404f809e182407343f1851a05fc1f8837e81cf1cac39a86eb0e8e02c439f86630dd602c417588990c4e18942f585bb0a2a1d541ae839104ee1cc4252803b03ea1b9407345158a2a))) (q (q (ReplayFast.packedGroup 6 0xd4c454853f049206c412584cb0dce1d0c34cc0b1088a15a436486c30c5219b443745e18f1e039227cc009001604fc4028388892b0884122831f0496002440183bb0562207c34c41a98012200c0d486e90e99101e175898a87fb0f4423242d5879e04ea0d4c74d063e0884122855b049a0ae40d480470012200c005897e81b302dc05385e101b109160048803063e018412282b083af07644464169911e04b614d87fc811f023c0358740824b156c3d9408f8a82212c146873a80d7233c32187a10e9e01462a08168808f216415c82210012200c18f804701861064096851d0a320c3c18a832f048a0574028806b0496092426581b1034a023c45c81d7100e0d5c41a818b086e117c07f83bb005e09cc11f87230e0e1cf41d18124847f08fc16a828d0e1d0b562b986c90c520b4e15f82a70e4d08fe3a683770a1219120ebc41906fa12c429b853d05ee168a047c7790d620d442d1406b82ba1804132806f00fe03fc08382d5117101461228221063e223c0eb829b100e1a62023c31f0012200c02382b111520ae4110830d012a1464089812d00a201842b0853f10b21cec035808f0e9e26ac1bb864303bf1e840f7408f85be24b417282ef034a093426586b50142023c4298754811f12a428086ab0d4216fc3bd8821080d01ae023831f115208841868519025a002440182b10226014439d806104ee223c146870a80a317b435b8127071e14cc1c440478442011c353873b063e0914110806b049a06a40d880470c02023c0ae826500de0a6c18586a704ee0cbc42c82b90012200c0ef836706ee191c30586450ebe0afc153870500a21b7a0efc523065e168c1bb81df0c9202842ff813f08be0ff41dd8537099212942e9406b808e0914300808f02ba0994037829b061608843538277065e216415c800910060c7c265823f00d61ac42d184f9096214e41ff82d3092a06bc46e80a10a3a245a27cc2b9091607841be449586ee1914323877b0bce101c410870f0d221baa203c7110d221bb21c0c54103dd01ae2658047048a1804047815d04ca01bc14d82210d4e09dc197806b040f12b4385408f84420024401831f02761a6c22f83ba80d7140434f86ab0ee619341bb86e30e46012e1538864808f09141978859057208840048803063e011c25282070096092c12484cb034a06a425882730776117c1e58381078e01ac0348083114a023c1be8367094613840b28071080e13e435585bf092a1b8c39180d313451256146866a880f1c3c38286db0e0e0a9c432888911f9023e15c85190ac204b420383710a6a023c170438186aa201c1be830b0276055c0ca437d892a128a139c4c109450916110800910060c7c15c806100ba0eec1aa8807091a1a6c2b1815d0cf20dc41358273048a1322103c2210012200c18f82b9037e223c45b80610776123434d826b0701011e110800910060c7c1be81bf111e22dc03080470776081c34d838182ba01ba1bec32f0442002418f804b07021ac4359835106c601bc02e88b7049606940d4849f0e1a209c1e3837c90a709bc3a8482780ba0f5c1bec08302ca0ffc3a5828d06fa190c3d088270e9d0ffe3a0826f0e790e06004804b10b2088418f83ff05f60e0442948598012200c18f855b08c215f4374c4dd09b60eea1ffc5390a7a0024025832f0572088418f88590b461584403807100ba22dc12581a50352132c24f84a90a460ff41ff813f02ca1ba438787050db61c1c153852f01a6219444489268dd3017409f816513761ba44e1873c937726ec39186df13870a3447e49bb8a5614b40e685c10dc5216618f838310a70d5402e808304960f1c1eb470d93761c323dfc7270e961efc39d469984ca1a62254c70b09521d2a34cc6a706e104b634c82210012200c18f897710a6100422f812d0d360eea429c221063e0ae400483a107960f241e68859049606a4300813b0616148a34cc2210012200c18f88a905620c3434c845f00c2044c05080c308020f2c42c824b036206fc2f6873b0e16214c37341df8c4205fc37341ab834a06ac0ef88b70d49270605481710c4126fe2cd8555137b15e41e7857a937709bc38849b9868e22f24dbc75f0ef6205416049b581661ae2401c31f022e15943f088028d5f0d5c357480585ee031a084c109100926ce3b3886e8d37158c34d49b1843a0922453c4c3114d26be1cf802c935b116c2bd49ab8e9e0cf439349a78ec6191c4d349a9889215ca4d3c28d0bc5269621d87b6934700ec07449a1837206cc2d6499f865e0cc42ca85610e65223615c848b037e2232475c52911d5267608b813c9337111c05a83d9110510d608b84349287115c2bb45d9806e176246ec48d11b9234e22285410ada17a623785e88d9b11bc46944ab8522250a092c4ab0249005e05b801683af0bb40eb46a586361a92158c2b90d99068e15881a293330bbc4b1499785de15c246ec2b911b91f7e03487de8eef0bdc3bb481f8aba207a4cac37706fe0ccc0c085b092af06ac0f2460d8952255a0f9c60d057d04960f981250755264e2da827c8bb305f42ec499192d203824c7c2230629263626d8578921b034c4864985894e0e9a2e0c5c10d010f563c28572847313544c2423580b6001c0158023047208d411d831101060f54095811a93170d4415982dc8f6b18a43464099893e128428f80990f69262615981db06c6) (ReplayFast.packedGroup 6 0x21d434f80b10a0e17cc31387830a0a220c21b80e300760bec32786010592160c2db85550fe500ee38582eb0e761a7c1d485050a0e02c4441843f0be6189c2f5817b0f060efc3b186c30c8e18942dd828d06fe0ddc4a0816b095a00ea1d4c3a90c9e180425686548d3f0ea43a141f58512178a01dc7b704ba00ec0fa4655851a00ec0f980e30a0a141c353874d03561d0c2aa887d110605c421b86fb065615ea1d4c3a90e760bac31943a98c821a7c1f6870b095a05fc1d4440f89e20ea6281828d06fe0ff401d86450c8e06e40d986db10fe1dec32c80a3081e15ac2d983a909a619541cd46e38c4a1d8c2ff864709fe1ee41bb46df8a561d2a36dc507007621f235ac17f11e60de234fc52f0d3d1ace270866a8d3f193c30085070d3e0b0415f80a90d620bbc39346b18df61a9c3a686af8aaa0cac3d946a7912a1c7c381469f82fe193c30086270ec61a24323837f06f20a34197869e8d4b11a4240469f8d4a0bbc34f872a8d4b1c3c34fc5550d37230c240469988d210dc23f464f8c46190617786338a5e1c9a311c6010b3e1cec38586010b361d344d385030a0e0b0415f80ad014606cc2d6828d106e178c26686450ef60f02306c52b0ea51806293874e8b6f14bc37945838a5e1caa29fc0c5073a102228bc8a1077513e6230876b04461bc2092c323024900a62008029080502660ee84af013214e227bc2890b6e17ca278c4af0e1512a631182be83e7141c0f981f6892b141c054891f0f3912363d7837e88a71cac39284610de50ff628383c78ffe0dfa1dec55b0af90d4e19b837885c30acc17042d5895e0be43d642d388de18ca158c5a1063a15e2157c31d080e0d443f581fb07150a8e0c0829106fd09d60c6881284e70e8c2084217842e0c1a131c4d308a615ca122c4d50ad5013602685cc840b0ba40c6838883fb26d416341e78162160a0f0c17f03b30a342e241d7934219920dfc1b7058d06960c085b482d30abc4dc40f986a20e32074c02f01d203240fe40f3854e0cf445e40ed865e0e02063c64f04f20a1c2e7408f850206dc117408185de0812035c45b07750146028806b00e709bc3a5406b8e9a1d3c2ad83230572002c2cd89bf024a15ec22d83bb091a25fa028c4af0916076424f400983ae06a418f822100a21ac4122808f0d660edc27880f901da01ac19788a90a7e0c340b483bd008e0ae40048073086e0f3c12681a505ba0bc42b686c90c5206ac163400984420c7c004824500a21ac43598169011e03b402383b709e203e4035832f1152145c15c800b0362093413983cf010204fc06382f1116a03bc258853c80e712a438582770e760cbc0df80f3027e028431082c7028a18943b185bb0d8607dc0f8856d128201cc12e87b7087e1d0a079c15304c603ca0dfc0090016031c0df8165027d06fe39d862103571d0c05886e681db0c7c1108245011e0144359806b065e22a429f83b70d6213c407c81690352011c15c824907a2069438582dd05ca09d403780ed027e20d40b28221049206c412584cb03561ce434c86e28357088412584cb051a1a7c3d840ed8012002c07680c680d70c7c122822100a21acc0b486b1011e0edc0d484f101f21c2c035873a81f30d4407c4051811e0edc0d4831f0442091415c81ab0d4e1abc447824907a206c427880f9065e0d540c7813f01421c9c385874b054e0b0c028861e81f3088418f82450d4e09240d2808f04960f1c1e880470012002c48382750d4a2294041813f01f2031a0d5c08f063e088412281ab03c2079c30082a3037e05a4126811305a90a8e0d5870a847f184c3b641e7911e1c2a0f0c1ab063e0884122830d0226079a0d5c31f0442091415c81e103561d2c3df87270e9e1584187832f119e1dd444f41e18e761c9c3a581cd054e07cc306408f863e00244018221048a0eec158848d0ac60cbc047824d049613240d886a704ca08fc0f084f70d621cec46786450ebe0b4a0f0c08f04420c7c004880307761a6c08981e1092908fe110831f0012200c1dd869b022609140f3c1690e15023e18f82450442002440183bb0d36044c0b4808f0e1506ae18f81b104921a9c39d408f811e1cec0048803063e0884158832f03520ae435781ab06a21c9c3a5874f113e15043cc40518f421dcc44f80510e59023e004880307760c7c12282210d36044c0b4870b0352002440183bb09960c7c12282210d36044c0b482b1065e123415c81d7095208fc0d7826b03ce1ac4047406b80d61d2a047c373011e1d2a11fc31f048a0884004880307761a6c089816903ae12a40d4837309960ac41978567008e06c43a5808f0d621a7c11f4273849206bc13182a283af07840d5848b03520c7c11082450572075c0d8824d0e761c9c26582a707fa09ca0ebc1d703c20c7c1a98727054e0afc3b18647119e0ff619789ab0ac222a21a9c1ab0e75075e0eb870a84e709240d78277038e0ddc32186450ee61dec4bd82cc83c30c7c11082b9091607840d7804703621ac40d581d703521c2c3a1873b0e9e1f2437382f105ba0cbc251852709c215043c988ce83570d4c02380090016088418f82450d4e200c0d4856707fa04fc063824b0356122c13983c70d6a13e432084a28d6b0e3c1c987cd06a909ce0048221063e09143538803049606ac245827307751a7e222874286a70c7c11086a7048a011c0d4818d114a)) (q (ReplayFast.packedGroup 6 0x4314861d00320b1a145c28b03fb07f415689668517231c29d837905160dfa2ebc44d136d146e15981030202175c03e806e88db1184195889d0af9006600c87f68423108c36b864d0c520d4c463851b0422209221cc46d08710fd61ec8179016a111c3d483f48caf120c30986848947128c3a1465580860032328c6510ca9177600f85dc8cab06140374651808a062c07e45078fce0b8a228c4510a0d0226044874e8817156c205463384de1bf2309c75f0ece21b2044c08900e51836140860c84d30acc18782dd04d2255a2ebc36305c609a418744f582f213d22d3c28106fd0bee19582fa8ae302142ee428b85161aa229dc16702ea16c20fec9a103f9146e1a088fe897b11bc49a41fd83fa0afa108c2110f01094e129837686cb0d94037803f00ee146c00641d98ab615e2044c08905da15c2044c089083207643a087390dee11bc1ec80b5088e0fd4336868683b31d3c20c837b09461be4237817903b1128e06d86fa86f71c2437780db88de14ea044c41905e2036c39d874f0b061c2c25a82b306460c7c044871c81b7036c3a741439176184c41240db8e76106406d87090286234c38741438e120f6423782f1040e0fdc1bd87330a9a0aa419b84230dae1b3c36a863b0bae1a241808303097a120423d81430302264a1bdc46f07ee1c241ec83f30566156c408846b0e061804144832f06c601bc03884a306f605bc2da893303de1b5436986890bfe11ec27f84e504f9128e23786430c961e8434481ef0b1612042a4854b09d6128a06dc0db096b1ccc21186d70c9a22ea06dc2f1056610642d3846f0c66036c2ad881108d61c5c30083d9065e0d8c0378071051a12b41f988cf0f460fdc321864b09ca1e8434481ef0902152c251c16f0f6d11ae2ad82b3001219e41d3805d031620d409a845b08c604541f5846b0775036e23782b30e8e1c7400483a701b600343288643038a163406484b5094603f4400803f00dd194600483a701b6003402f874708de0acc467832f05be032407a858d027e071421b868308f518ce23782b304560a040448601065e18361bb86430c8a1e843af881b0f11022623787470112190c32281c50f421d7c2c687890192215440d4089850211bc1bb837f065e060416f808901922122300c55b056623dc24a82dd061e045c3f283eb08d5169e20c858391a61d0a1d3c0bb074d036e15980db022a027c25188868adf06dc14088c706ee0dfc1a081810b621ae415f87630d86056a29dc3d9084d146e08a8134811306dc140861f0c861e24163837701120aac05b88aa8a1f0a0436c4507816a150431f85131031141609f802d08c60e7a25ac1e306c60b92251c0fb03161f2a24dc8250e6505260a484b488d7155c4974427816a1eaa203c4dd049d08ce24584a284130ba404c81e30f9d070e0ee895c80ab135c02a823281ef07744ae820881df138413b856e813306440c4806e807700ec23586df0c02183407b81c30a0a18cc17b835d0a0e25b43e985950936101c17180ef01ea037404c839100de11dc2f6807b084e10c409b832c8a0f146c2af858305ba01a424d84770b2d1416306850385ee14ea0e1c60d05ee233430040f78c1a0bdc30087770fd6242449486330aaa25b41ae87d30b2a126c17182dd01b603bc07b80f501ba0ad4073839100de11dc0e1807b076a26bc006446b88d600ea273c405004a25da235c59f0c01109619c827f06ed00ee01d863288170c842bc42c98df60b2438c43fd8aaa242a1d6c46112a10e9e060800c83e722cc27e403b8c0207cc01d439586de226a0f9c6df03ba12bc177850e80771cec34f860d00761de4273403b80761a7c30682f109ce1c2c29884a50a06141c14681f3037206cc3a6886909a6133432a82c101420e541d3865f0cae1964326877b0d460ff21cac0a107da14142818395073610243288653086e169c33a83c108d6021c21286c6874f0e9c1d6840b005e041c0b285c48cab0a3428186250ec617fc32386c307fb198446782a306fe15b412f8145134907ce146865503e60ff40178165020e1ac606186fa8d3f00ec25286010b3618343bc870b0aaa141c34f86a70e86266c37d86af865615ec2bc89bd05911a7e15f828d0dc500ee01d873a8b070dbc416425382de094a01dc6010076183417887ad09cf1d34103870b0a06141c146874310d2111449e84d30ada160c05b80a70d921b14363816f030218a42ff8689057e198423d81b308d6139a27dc4fb0ad519861468922807700ec2cd853905e21b9a32ac17907f9193e32688ce881b1d7c206460d80761b9a293c5270c19190605389a08b3b16742aa80988c47147c0ee849e8b6f0d9c15982e48b07140c35f84828a7f04e409e815500f2065224ac3230621103e22f853e87530acc3fc417b8ac20acc29140998cc21f4a01dc6df0076026429c817b01c60ea4300440d8d4e0afa1d4c73b0c660ea41ae851b0abe0b7c16e849b12d6165a1d4c73b0c660d743e9859509360b8c16e816312f90bee42287b28593136c035417b8dbe00ec04c853b01c6106c01d809907da14e40bf84a5081e00ec04c8539095e18040bf817b0e1e0b2405486b10dde0ff435788be8593141c16086270bd61a24072840d090105ee14684950d620ff204cc63301c600ec31180990dbd05ae04a83108077190428285070d3e02c42f986270f06) (ReplayFast.packedGroup 6 0x16d4159830f03ce1c0c02882ef131208a4259827d11bd055e087817f01620de446b86430a1a077a040c4af03ba0202035c06b01d5043e00c86e681ff118c07dc4dd0af903ce3af89b2818f0ab40e440898d720afa035c5130cce0e9425e40479202031c4aa401980321d3a01cc03903950066035804700320b541ff406b8032011c42f85a3008e006404482d50a360cf4153806b01e605e439f893f0c9503ce16a863280d70be420c80c305c20eb4230806b07ce22e40708069030a25a409c81370086055a035c2f90832030c17087e30202147429083e70086059432887ad001a0de40ea8201035e190c10682250c6e2074399404781e61ce40448725067a01ac3a380e3054e0b4c1c086d70c5218d43b682bf059a011c47540f391a61d34035c7430e76163419e84b500d6163400c833d01f61ccc19183210de203cc08740fb867a0a9c0f7406b8b1a0cf425a858d0032022407d801905f2258c2c6833d054e18cc12980190b1a02240ae85670e3206a4035800d038203fa07dc33d054e03ec129c73303df065c21180d50dae1934314863b0f0202dc0f740fb82ba03ec25140f3867a11bc3b981c50f4203cc25e858b038e1384248821192321d2a0aec33d02ba190c3ab415d867a065c06b846f0f421d5c0ae864b03021bd207dc33d032e03242b38719035201ac00680c101f5043e30f86430eda2404053810e83df15341a982531049072605383dc83730a2448d40fb8382010c02f802d096203ec328839f0526210a087c61f0c861db44398377016e06d414382790edd03fe19582f90086030402f8969020e00b40c5806f0526101c1cf408b852626c200cc73b01120064382833d01161c3c07f82d30ddd03fe04480190e0a0cf4045870f021e0fb4071811f07021b5c3148635054e0afc47580f30eda011e0cd80d50bb90066045828b0116043c108808903720cbc19e833706820cfc236872b0a82011c38980190c8a1dec122404781860c7c02381c9080610144bc86bb044600341868025117204ac07f41c9808e0c7c290851907ca0f9c006830f081e19f200cc713003215ba0dcc10f023e022c1f6808901c607bc1b186430c8a1dcc3af88eb01e6072415382bf0eda06e42b843638e9a0ddc23c837883df1cac4988380817b193c364408b8112022c087821108de1c1419e80bd0dde05e439f85c10c86191432587730f421d7c34488eb03de03542a4854b10e61db40cd801f0b5a1994225847e817b1c1419e80bc82af0cac1e68062817b1c1415383630e061d5c20686448117043c108858d017a1ccc2a6833d011502f61bd82a7067a22b41f980bd02f21cfc0f686450d1a1d7c3b680a102ae100c21b846f08f9055e190855b0a420f941f3811b04460fdc1f28768817b0cf4237828d02ae1bf423583710916100c01480bd0019122e2ad876b09f2122426d853c88d70c842ad852107ca0f9c08d84f904460fde462857c82370c3c08d831487e70a9c19e88ad0de205e423786a708d50dee153833d06c622b438c436385c20d8c1f286e886e3122c15c879e85a705e42268370821f043c39d419785a61a2a087c10f0e1505762c5858909d6142c1f989328287029c2fb411b82ba046a087c74308de065a045c1ed0dae161c2a6833d054e22b445d8143021e139432181b303721dcc31b881706060c040458614832f0dec2c64157867a13a42c586d70da618d42ed819680d7156c19180bb0576045447b8315044608740ab813502720184035437b851a0a9c19e84ad06f61e8c1ec86cd02de06041fb84e507e618bc33685050f6e02dc42845c5857604544c783ba8b1b022439343dd87ba220a29ec8f9099108fe11f837884231064108437b851a23d2108c73b04220dec10880890df614f419e80db0e4914f60bc846f11e605e446544b58e7e19143af83a1816a1db20d2c16f03490dc63bf834c842310641084027804e0e82108c70b01121cec393821104d21632108c7270e86084408f84ad067a11bc34b874b0a7a14c414686cd0f4618bc27084b50d01055e0ab83708b1b0cf43a381ed0dae0e02108c32304221cca29ec46f04d20844399855b0af626f42bc860d0591146e13787288a0b0b3416780d5039512d60e384a08963017c282446d867a0cdc39043bd92ee00ac202437d8c62173a044c0890e9d0d96154899a8467198c4604089811208cc4cc807285c3030c43b42db84de1c6a119c73b04661de416d85a285171d3414586fa85b708cc16d82e105e213c43d642e18e1a0b6e25a823306ca022416d846f051a0b8437d42db86460bc4159855b018611841d6881108061fd41de851b07ca0f2c1be82db114e0eea235c3790c8619143d0875f10360afa1b2c2f109621eb21b1c0c308d90b860bc85c484d3234c3a64233811208cc178888084670bc4044853d046613c43864233811209a425a84a305e20c8c23586a70c020cbc11986d70c9a232438c4233851a11bc19782f10a7a12942c5881b09c208cc05082c30ec61b32119c2f10566156c191881106c601bc0c58101020e0b6c119836484d30bc429e84a504de1d1410883d9051a11bc39984270566156c37e8323102209a419783630d9a01bc30587950316163406482e110d6041229dc14f082510ce21983ea85171314364864d0c520a2a00cc1b70502169c0c085cf0c220064364815a8033)))) (q (q (q (ReplayFast.packedGroup 6 0x15dc26582890bc605fc32485ff015506e60bd859b03721184092873302fe166c2aa85770662132c14486b3124906e60bd859b047205fc2cd8555000a0dcc4b781b9124a10dc2708577099619aa11cc555065e0cc4399820d864602344de857908b61a741dd417b82f61cac389801582fe07d426a82890c8a1ec441b80150ebe112421d850d0a86199416080a302b905ee0bd871883e7178c151867682f705ec3a641e58ec6191c0fa417b82f6012e0bf804b06f105ee069852f06621ccc2b0832f03ea190c322864909aa0a240e2877b0bfe15ac285841308d207ca0a8c1f504721912072c2db0ed9032e1bc877503cd0276069820c808301040e0802c800b0014007c0210e9d0016007809d0b36008404e8845000a03940bf87870196192c1b386890d3505161b381e481cb027400280e511b61bca072c0e5086e02c4002861311a90396002808d11b2033615382a90e41032e00288f10e6502ae27e84e112490276002878d02fe0274395837911e2191c39985e7109a03241d482ef07e21c3a04ec00511b501ae16980f30955003e22380ab02e2195a002c0210e9e0cbc01083ed01c600ec0588005108a166c2ca846907b205fc04e800f00d50276010832f000a21142cd859508d200ec058817f07b201ac010832f000a21142cd859508d200ec05883d301a60f641fe80cd0982027406540cd804221142ca8469007602c41e980d307b215e419180cb884e1bca04ec75d0119003e2cd859507fa003c0f2809502c60c8418b80df0016131a035c73311320aa430f862710fa07143c18411074a1f02007c59b0b2a0ff415983a90b6e07941778151064205ec263849d013900160bf80050f1a032c39582b5056e0034159873501620a942f986270bd6187c347887d01ca01ac06483330f1a0cbc38782ef05c6071c0ee87510e1e00bc00780b1007613dc38a871d04ee0a440e0820b019a1294243886280d702c4397400582fe02c43c6803b07b20514065872b00d60b9412f825504b2188400a837f0c8a19343af8767039617cc42883bf0a1a14441558765000a12fc30284cf07e206f2172c02110620d3c15182910c7a191400a86b9122501ae058878d065e226438a8627051a17ac035870e85c30bbc20d890882f716540bd82e483cb164c2bd842b035b26f42bc84c1077505ee3b881e502a3002c0d68523085e0faa0a2c1510289027618b809d02f5053e36184aa828b05140a782fc85b7034c2f04231889e0b6a02bc231045e006c02b42db89b215ca169c44f0da103ce2a280f284a705740f0c0b703760b1a0aec5ad0d7206d415f410b898a02a445140eb855616a2039c54d021611cc40d830280430084129846f0d6900860398253066e1ccc197833d0042038c075815d0e4d03ae197833d03c20cfc169817f01c603ac393855b05de0acc4cb82df012a0c4419082da81d70a241bf80150c8e179c07542d38de6265c31940eb8152270407580e5036a00dc06641ef851a05fc1bf86470df6179c054869083c311bc0f0870a82bb0574159855b08c20c8c0f7857d061e025445387e505c90b0e21d82b189b213441d9428b890a124a143c94b1342028c45740518076014211fc171015208fa039c0730e9900a6014840284f3031409f407384a61604143828b04a61c2c1778279065e0cdc39982b310ae01ca149c3e712ed0a2e4d58279807609e2143c25308de0782014c029017e003213cc46f0d9500862c083730076008201cc02b001900ce019803884a70dcc2c086e7003300ec00c4157817e0314006409f813e117c22c8156813b02742194235876a01a411a42298876222a07bc2e701ed089601d85c083db00ec0f6420d80761eea0aec32302b903fe19580fe821f14ac0874157863e055a0f7c55b0929079e01d868a83bf00ec34041d58ab60ac2013c3cd004d072e05381c9855a0b020bac17506fd06a61f7876c832f0a9c2f941958eda190443941578b8a158c1dd4121808a041a087c3d904e503ce21f856c813f045429f8981013e018428c83e90b89036e22381730162195a010c0210e7502362ad87fa80431d0c010810f0f1a1d32035c2ef05be0324072402180421d0a028c0d3032d012e321877300950086087817f0a2a1ccc0ab802106420c8c19f8341067a0cbc028864503ea036c378405181621d7c30985f30ce2111c15282ab0de61bc40fa81bb0c8e25242f3808c8043055c19e832f021e05fc28a87330162014401086450bca178c41f828d0192036c37986ef0566213a010c55b01621d7c3b386130be619c4428843708860a9428685110a2615f418786670996083401086b903921992028c157067e0d0419e832f021e05fc28a87330ab602c402886450bca1a140fa883f01d610e406481a901e50146087817f01621d7c3b380510be607d43218647038a179c03540f38e260acc16f82e5061e0bbc3f28703096600d409087b6811b20fc04680c9109e1bba028c10f02fe14543998157065e156c47b8019016201440388719001203fc006800f00be03cc0d8883d0eba0eec08b8495027614840ca8159086903ce3b388510ebe156c07982c3086e110c152850d0a221ae42be830f0cca132c10681c989ca1742028c17f0a2a1ccc197833f06820cf402881a9935605762ad80ff0566125408b851680a305fc28a87330ab61d9c05885670e26) (ReplayFast.packedGroup 6 0xa8603682a086a711bc29240cb8a9a032a0a6c54d029903c617980f084e714ac139419185d60642090c2f30241076629481d883930b9c0e4435189961d821a7c82f0fd6003a172c51f05c9003e007873a80170c6400541fd8ef607f20ebc75f0ef6072c43980f305a625040eb4089915e268405b80888323167c1ae839081e302640ed80f10fa10216154854700761f6c0f984a90d7a1dcc31b87a1010904860c88120855f254c07e423385ce0aba0a9c29702a5062618e823282d30bd419e411b836e0a1439b81be806f00dc1d5400b847e05a40c485ec8013002c110800902350d2e24783e28117022c3a5409f813e1d2a040c0810e95070e0e1874a8693188c3a54341891e149a104c2090e9503de07b874a85ab0b543a5433f89e21d2a19ec9290e950cde4a2874a8667239c3a541e383c61d2a18bc4ef0e950c0e276874a83bb07743a542fd895e1d2a0f4c48f03d10bee250874a85cb127c3a542e189321d2a16dc4890e9506761ab856103390a7e179831d02d20e3414f835481f30ba407c41fd88822504131875f03f909162a3824483fb07f433242c38662233a0a8c54d02a10a761a882b3061d0a2e0b9848311ca18e20fac32713190796054817303c901ae480806b03e909e622287da84b70cac3cd4247866a0ccc1be87da8487026407a87d084830a34423423f87260e3414e8354847b13544a642378ab60c742d0857a84670bcc0b4420586360d44102423185520c1a113c82b046507d64a082d301e62552041c023010507662a687bc83930e4c1c6835b0f8d01ce1a580728373017c13c419d8b3e16520c9c56d058615aa0bac0a3039105c6411823101e619920b5c44d128d05a61c9838b03220d520b3c89f02c720a43ed41578aaa20220a8c0cb003e20741818587097606740438614810b032c00f8347102e05a440e8587010a066c468414f9282110413187b7095605d2057c0af073102460488310829b0d2c181814d0b11051618e81d8824b138c14540e988820ddc1bc816709550396113830e819b106448440cb86920c0412d858681570ed41dc84de80eb0a9c31f404b9322040a020c15501bd00be1f383e5023900562c08005002a01042aa859b005e1c2417d86ef02e2012c190873301520aa4065404b8b3615544df85790af6136c22b83ba805f01042cd8581002a0dcc071804b05f601d44cb819302fe02ac39982a90df602a4017843709061e44346402f85de166c2aa857b0fba13741208243048e0f5c43e802f0406020c0ed836f07c60ff2055c5550642051203ac041002a012c2c0859b05f601d40bf80cd0e66155405580a901970b0431387630d12191c3c3832f0d3502ae0bf862b0de501d62cd85550642102c487857a8097038c17080050aaa166c357804b0e661be43928331047d012e00285550b361abc37c8321081626fc2bd84db077610ac1978367047e1c92020c70b0082012c3a68733002a08ac0bf8075015a028c05480ab065e0ccc19a809f02fe151c09287db0ad62504224843b0cf61d2c3db837f094e0e8c01b86470cb20eaa04fc2ef095e022e0ee858510ad01d60bf87150f0207cc3b184490876191c36186e50955012e02082ef002a0dcc071856105660d9c4c483a910ae053c04a819302fe0c5c1888223046e08f427988b108d2058c0378477076a0f5c04188ef01d1010600a822b00821ccc066804b0e56240c0bf80cb015602a405680a306660cd409287db128215ac224843b076619ec3db85cb06fe0164324803700e90106020817f02a2039439340418ac20b6c00a837301c6002418f8157013e00340e0805f011605ac02083bb0446092414d88070859010618f81c100be022c1ce845f00821a4c09f87df00dd027e18f82bb013d05ae22c899c819705fc16087630c8e0de4372833101961caa0a8c0a90df5053e2b082b306ce0ea418f816a824b0aa401d86bd0d9218dc326862906fe0afc14885cf129217bc0cf819d0baa0c1c1ef811081971e040f987150ec6112421d814e81570aa42a383790c86191431b875f06020c0c3c08825033a021c05685a4802b02ac092859b002a1bbc38181510e1d0056055812502fe166c0658997002a06e438e844d0152079624189b70d0906e6002828906fe191c32585e70cb21a240a881b90eb61d442678759074619a433289850ca60e6a092c0ab024a1bbc38180a90d4e0794163412581960bbc29c84a503ea155438c817f024907d605580150e3205443a64125851207d432485ff02490b6e002874282a311340a841f38fb61e143c041258ba62492065c0cb0e4e05c409240cb83e6166c05586f10de605fc06981f50196192c4cf86890d490956069887a83e702ac00a81f30e3a1cac0fa86470bce08e6054890c83e711340a88713089a0a9c054823f058226dc3b186450d8607ca00ac6ff002a1bc2092c0d3054e24aa055c005024a08e412a87090e061184055425585de1c6441784a50b361554002874308c215dc265828911f607d211cc71904720054387423984aa047c26a81f5099e135c32586890471095609282ef037212bc4b941b9851207d432485ff002a06e43a8423982fe00142408483083a16bc33f84548373129c280417b8cca15141e04125800a05ec2cd81b90e2e1c4c092873300970cc402541b9800a05ec2b3811f0372114c055c5550b36)) (q (ReplayFast.packedGroup 6 0x4c047837680d304b40e0818280c71c9c3a68743051a075c3d3404b912a0afa014c5810031002e17b800a8033012c0f580290076006417b874f00c61684256846f00d21ccc0278099047e07d439381d906ca0dd437d8437043a15fc16c83ba809f0aa42a6846f0ace0fb444a85bd0df60634194821d07260e34150832f04ca1624037837500f610dc02740698b420bdc0ea82370016132c21b82850a020b2c23d406384d200a2025c02900320bdc38581c305fa0d3c13440298e86106400782f70faa00a43a6404991720c541868161012d00a601484190e8500a601480490e9e0084430873a809300a43a780210a061ce2014c7430ace168c02580490052018a024c437029e012422686fa80930bdc061818d12c2041c20187c5004a0124034807f00ee082c09b82050cdd018e3a7854100c615a2014c2f70e9e150426a80290ada018e2f4874e805310dc22686fb018606344b082b703721e943e2889d027200a4004866e80971d3c16a804b069a1af43d080b88097020417b8437089a053c3c586fb018606344b081210096038445c804302c204dc11583cd00c5053e21b844d0d621022014c1e9005103a632386c3084a098c0a7833b01d1074e17f83ba837b0adc37d417b8552151c14b4123851a178c322875f0ef60a1c4a0895b02f502263bd808881d70a040db864d0c52183c467837f0f12072c0f081f104ba03ac0c041118d8a17fc14284d5024503ce0fe8645048103c60bc850e80ab0a140db805481cf13544ba40b98a820d4a001c1bd000602e2044c1cb01e60b4c4a080890cc9019631b8773055200ec19882cd03a60194078825702221544180409985d208fc073809906b20a541c541a581ae07fa0c9c1a50325023e12c808e84d309a43a74343855200ec2a384450d5900460db8281057e18943b185bb0c8e00440fb40a7888a09e40f986c9014e1934314822710490d0605485d6866b0d9439941f58aae07d2124c3cb079e1002115c2490e3102ae11580aa81f703ec38c407980f21c62150c22b0541002e00587188013002438c425b84b61c62096c12d0e310cce36e871883eb07d438c41b983721c6207fc0ff0e310cb64548718846b08d438c432b845624da193c6e10e310c963608718864317b438c431f87a21c6218cc6b70e310c264508718860b202c38c405d80ba1c6202dc05b0e31087e10f87188437086c38c4295852a1c62111c2230e310bfe26d8718847708ec38c42fb8456137a02fc05f0e310886110871885c30cac38c429985321c62031c22b00c5093612687188497092c38c406180c21c6216cc4dd0e31093e127871885af08ac19642c786421c620e0c1c10e310a6e14d8718856f0c9438c4275863e1c62124c32504e908762ac89ac8313087438c4103820606220c1c2490e310436189810d0f6e17f4240843d03050ac61518335132a09fc2d842ad912e0e2a139c44d02f213d423e850b0d06071413940f186861dcc31b81df04ae03c214fc7630d86187c31b8773054e15041a387db0ec2205c2248148852f1354470427189aa0f5443942478bea20920dfc0050dcd064e411819280270a04326837f02de20ac1bb86291076224c418401180220a041bb81b704be091c3628625104606fc15f8013055a0aac40a843b08921d92123c5ff12450046140837f02de20ac1bb81b70b9e16c430880110d720afc3b186c300420ddc1bf816f034a208c12388310327064c2a282b112a90046000801300220b1c31287630c361b0c3fb8823048d094e238853a81cf039c38c41598b72120201bc159072100c61d1865b006e14ac24b80d3039e0744018424586321c62121c40b0e3102f605e857284670bcc119809906be0a5c1c5423f864e1c62119c38d07260d843e3423185ce16743a742158b4208ca0c0c16f0302173a0a5c2a9076208542a782310602052c2d540e58ac60ae4072410382060a7a105c3e701c1080e218815f08ed07fe19d82ce82ab055403741a78806227420483e7034e0c3a0e6c1cd06c507e60bc8482832309c416e40418a420f9c02082de820b0b6c26440f78a42226a078c2ff0a1a0c12040c0f101ba03dc12180810f8e06440e140f7810223b42cf81c281e30bb43e8809901e20414078841901ed03c607882ed03f2011444b82e281ef1f4404c82ed01fa03c43e8809903fe020407b826f0e9107fe2cf819103fe1cc207bc2ed0fae1d3c04083a701ee111c1a080a1074611bc48a40f784de1c02078c0f101ed070e137874e81e3070c078839506ba20ca0e1c59f01ef03dc3a740f185da070c11f8203041603c416c82d7072214c4082423f85da25740fd88cd0e9e25740fd82990566020427487330a9a08fc36788e2847f0bb43bd82b30fd608fa0e1c2b7056a195207bc26f0103070c04080f7008a08041a4833281ef0bf407b423f8e9a1ccc122871883d30f9c00641718ef6094c0b84103852e0262049c0c902050246049809080fb071c17d4079863208fc2ad8299046622141aa807900fa0924101820b08520c240f482e10a450dbe299840486c700ec43c42538396094a13dc901105616c413d833906ed0ac615889a8866b0cd447f435b90b6233a0d3c1a70071046e054811a807f1e2c025402d807e00b2018c3a30cb6197449c8415082e00c41f084710edd013e09f8069031e013c09d80bb0239) (ReplayFast.packedGroup 6 0x60418e85bd05521cca064c0f50411013e019872700ce1d0c17b8099007603e41c68733009e03ba019c70b01320a14033874305ee225415388930b7a187c3128181031a1dcc2dd838d065e077c0f384ad01aa035c01981f681331c2c04c86e7047e007417f82d9077624740d587430ab215ec0e284370c26179431c409981321c9c153823f003a0bfc16c83bb123a1d0c2ac899b0389007600e855707720edc2bc857703020324033811e81931b9c0ea8733055200742ab8579030200de0b980a903ea155c1dc811b0e160bd419e826f069e21ec06480d30e4e03bc0df82e308ee07ec01b401d803a0eec0bb80db0e8611742bf8577047e211403386e702361c2c17a826f0679036e00e83bb02ee051419a401d8376007439380db0e860a9c4cd40db8ab2250a00ec559003a1f640df401d8ab215e42ac81bb047e0c74399857708ae1d0c39884a5003a036c373401d86e6020400e870a80e7132c03941ef82fe018409041e9814e0eec16d852283bb017c00641d98666061c0c783210559074e252891082d70a243a6816b0d92193442341cb81b20b7a0e1c08d027e070a0e2c5790af626f4164408381de055202dc05b079e0f14041824e8387062418740cb8076032c0a68948821b067c0ce857a800f001c14940b7821e043403740a7816e029c1dd41bf81de055a0ddc181017215fa0bbc18102ee15fa0dcc2370e7506de02e813a8353025c3e2417181b205520acc1050442002408b831481c7044c186409f866e077404f817101c60842068c0d102b105b604680d902dd05660b6847102b101f63d081c50076034c237807d08261384141407d8ee6034c03e836280330be400c41a785e200620d2c4e102a9047e08f8466826b04d437d413b82761bea09bc1370df504f609e86fa827304e437d41a185c21bea0c2c1850df5061e0c386fa80bb017437d413382661bea02fc05f0df5030606086fa818b031437d4127824e1bea098c1310df5063e0c786fa8317062c37d418d831a1bea0cfc4610df5067619186fa83270c6c37d418186521bea05dc0bb0df502fe05f86fa80c3018437d417f88be1bea0bbc4630df5045e08b86fa825704ac37d412f825e1bea089c1130df504a609486fa822b045437d41718b02168a0b7c5990e9d05862c8874e82af16543a741558b261d3a0a7c5970e9d052e181874e828711d43a7413f86d21d3a091c36b0e9d043e1b0874e821b0d7c3a740ff86da1d3a07dc3170e9d03c61ab874e81df0d743a740e38b1e1d3a06cc3670e9d03362cf874e816f157c3a740a78aba1d3a046c5610e9d02263d281a680e7158c07740098572002200cc0cd0031019e3bb801880cb21cc3b18647084a1b0c153828903260f1a01ec8730ec61b0c30f86370ee60a9c01d83310a8e091c4068761059e107c2698148802f0f64154800500ca0a8c15885c302ae189c32d8939002e00f2032c3a30552001401d86430c8a07143af810f11221e0415f8471036a036200fc44504f21b1c344848302de1b0c336814303e6091c05380b70b4a067c1ec834280070aa4002864d0c520ac416082bf0bbe180c00f800280a71d7c0444047865e1d5a00ac44707421ed40fc400582fe00843a78053008e00542d386450ebe06dc002874300ca11842cd808d09350196010874f002a014c02386fb015203c202bc2230619014e3a680210e9e048c00a4047800a1d0c07185550dce00843a78015008e115c1b9800f05c207ba023c053008e1ccc37d86e700421d3c00a828d0f2d014e163805307760bfc121802100ab166c3a7405388ba03ea023c25b01fe074a00ec447023602d414281b700760aa4162861f0c4e189431b87a10d12186c2ff8073019614040bb8055099e0432000c743054e000432186450c9618dc3af86890742078444981cb057e055c37d81b50be216a42d980770c0e011c0ef801d0296019413e81d10302120a00ec0010e8619143af8893054e055c1d086fb057e01dc02381df007600740df805303a206942d84053867e1d341a782f911290076010874f0e6601c4403801c808f0cbc1988733003b00843a7814f0e9900063a182a70eae0cc419c833b00021d7c0ab82a30b610006144874306fe0ce4153833b054616c40ab87630d86064c312861b0c3e1a8449085b50b9e171c0aa8021000200740dd80c70b590076153833906760a8c2d881570c4a186c3138783051224842da85cf0b8e055430887f700ce02dc029801d07f20f6c02384cf00ae12ec27e40678b9e18443fb816100ce0ebc10c400186720cec153828912421a1401d8001036a058410981a107b2175409f847a82c308bc11684d700cd055e0f081cb12e20afa0aac2a70076110c13e84cf09fa12ec25c84b700ae185c30c85d50ec606a20a7c5610b3608320a3c2270e6504fe2108553062616bc2218982820b09d437d40ef84460412014c0290ace020439382a705e6038c1b984d50032167c3bb8743088a15cc35e86c70c6e1a243f6847b028e11a40ce873305ae151c08f80ef065e1fbc1808071041e17ea014c029025b1d3c2cf823281df11ec241846902ca165c0778390801f055c0074121827e1bea070c245061d030e2a081b7052d02e622d86fa812f116437d408f85ba0b7c0f1815480f716c412f84fc80ef1d7c0b84013836e135414484450ae6142436486450c3a))) (q (q (ReplayFast.packedGroup 6 0x1ccc00c818d031e061c037802f00821cec1c183850071010639d8019031e061c0378035070e00243998053037a003c3a680a1017e03140988781001a1d8c10d86c306a2092a01cc6e7057a1c9c02084030a6209bc04781e305c900be39d8019031e061c0378035070e002402d87328033003c3a680090e660aa401580530e7606f401d80670dce006405080bf018a1e040f9800d0c3e189c3b18437089210ec31b87a10d860a7c0a6860912821c9c3db82eb056a01c444b804f130e1c2c026813a8033014c39d80670dce0024399802b037a07bc00c81210272017402f8095057a1c9c175889710720b7a00cc0530e76019c373800f0e9a002439982a9005615040de803b086e025c3ed81f3048e02141dd86bd0d921b1c05180ad0e4e12cc31b87a10c521a240a681510c120cbc027870b0366032c30a817d060e1fc42d54009806a00ac029873b037a00240b2818d070a0e0c1c3818f030e1b9c0378189061a04540958129024e060c044853101be11bc3f4826f0902015c3934009806a014c39d81bd0032012c04b817f0776158c111829d0e4e011c004401980a61cec0de82b90442056428c85650ac60eec030817f0276006408983210712092c29982488013014c39d81bd03de002402580190272039408b83ba80131cec0de805303de00d404b83bb0ac6088c004802f064a03841868521022604bc1908183071200e41b7402f80a61cec033802f0dcd00d602c87330e7600d40c686e7005601440de82eb03b1016e02981bd001e1d3421b809702fe04cc12383bb0362087c0c140598e7600d40c7818700de0c840c686e702ca00ac02981bd06aa06241c5830d025604a4093818301120bac29a872708de09bc240805780fa1a0a01ac0350e66016c373802b0e7606f41938051857a1c9a01ac73b006a016c37381bd064e00bc39340358e7606f41c7805706420884071402f80560cbc028402b8e76033439d8035031e061c0de80b706420e2c0c686e702ca00ac39982f50e1600bc3978780805f1cec0de8035031e02dc0c3832107160bac393800f0e9a00ac399818d05ea081c385805300de094437380a100b210dc017813d00c2029c0aa852d01f500be017820302ae053c053826d0631016605680a300761f6c12386bd0d921b1c0d989a10ee618a42e480cf12920a3c2e688670786016201ac05b0dce003c3a6802b0e661cec0de803b064e1c9c03c838f04ee0a64190870b040e050404180a103e61e04224843b0c3e189c31287630ee616ec361834512821edc1d980350b9a172c0fb801b00b1020e39d81bd071e0a64385832100561ccc029800f0e9a07bc053815502ae050c0af83bb0272052c069843702c6073203cc73b037a0c9c393800f0e9a00ac399854705520cbc08780b7064201741c982f50e1601e405081f30f0210dc30f8109036d01e639980530e7606f4007874d03de048409a8437012e00bc08e8167013607a202dc05300ce1cea015c0530e7606f404680f1065a015c0c78187064201bc0c481c3061a0aec0958129024e0034349802b0305015e029873b037a0e3c025809702fe0c841dd811300ad015602e8121026a045c08a8465063e016c02a406d818202ec006405584420032029c00f0e9a160c39d800f0e9a1d0c029878d0dcd014e06681bd031a0bdc1c9838d021e0c82027c29905ce0e22025c033008f02fc062800c803306f41aa8019061606da01bc09101820032019c1050272048408a81dc803301740db8121022e045406280090019005e46780530c89003e00c873b004201540198845000a1b9c023872705e2069c1a78743094a003c39982a9006e005c19f4037851203ac45686ab065e069427f400f80321cec00286e7034e1d0c01b802100aa21140ce8171001e02e40d6404780321cec01982890042015400286e7054e012c023873306620ddc45686430e161dcc42f80008097006439d80330512008402a80050dce211c49086450e861d7c42f804a808f008402a8845033a04342bc89bd00020bec3b984c10c86011c0aa40338066006439d8021108a0014373805502f200dc3a1841910be14dc38584a504820a34324864b0bfe1a242808923099613842bb869902c100de00c83f50e7500ce0d080190e7600844228055038900662d08018803b0ae40ac40198066007417a833d009e02ac01b857500321c9c13781bf010611dc036834a803300dc18e873305520064373818102e602a412a403780660bd419e80370e4e09bc118403780321b9c04c8733006e0af44224037854e006437380790e86007402780ab0af626f40cf80370775026600c86e700660bd403c8743003a013c05583730372156c08683cf015205cc1dd809d09860cbc1c6838b02a60c3203cc07903020c7419a407980321b9c01982f5067a007426580790e4e08541188733055217cc438880e80f3006437380b1003a013c055803305ea0cf426581970c3e189c31287830bfe214440788450af626f421b83bb018e0fec05784b309820e5c03c87650e6606d40e781a280f303c40aa404f80660bd400e823f05fe0b641dd8559123a07142bd8743066a08fc03c823b0382046200cc03305ea0cf400c81030e861ccc137812d06ca0602019c099003a00cc26582070e160a143738895122100ce04c889500ce1d0c019872711da1cc447480c9009e) (ReplayFast.packedGroup 5 0x4c3a18003112a1c2c000800f0e9a019c06682eb09aa1b9c29c828503a500460098743000a1b9c358870b00060a0444a8001001e1d3420c82f10f5a13540d484a502f6004439982a50a1a072c27d80dd09c211dc0b64013800622543858001001e1d34222878d048e1b9c39980d905e2004c39d818d032603341c64001801e1d3400b85410e4e000c00c80010dce007435e87a106a607ac19f807c803b003c0ad874c80330a9c007874d01861c2a00bc727001e1d34001803b00021b9c002873b019a005c0b484a701a600c424b83a30d2a1b1c0e8822901a204942ec895b0f6d005e007874d0dce13543858895040e0a1448840018e4e0004033873b001e1d3400184d50512019444a82f90f5a12944ac40018006005c3a18727001e1d3403b862d0001005e3a187270e76003c3a68003088a00a444a82708013001c080810701ba139c0228043040201bc28e852101ee09ac00640038012008400480050dce005c0b2818b030a01bc00c8733004600743a186b1083206a4001889d0f4a11dc00f80ff032205ba00fc009000a1b9c35887a508121fd43c5800f0e9a1c9c01f8331007a009411281b1001a071c10d81ae803b003c3a680190e66007c0044019801200143738017031606140378165001e0414046813f0312070c00e8305006e0c3429082bb001a04ac09480690e16217403140178012001437380170d6210640d480190e66008c080866f0006102401381368007003c3a687330a8e0aa41f68009086e05fc3ed81f3048e0eec35e86c9096618dc326800310820a8c0a386630366173c0438611042d008e007874d0a8e0aa400480050dce0bc417c87270e160cc4161828d03da190c3be86c90ee618dc269895f0292079a00cc009000a1b9c00b84190d6206a4082808d03de00741dd804b04460064080804901b20c2200cc4370012001437384190d6206a41dd8223011a0414007874d05e20be4393870b054e0a3400c832f061a0c3c0978521095a0ef44ac84cb049900661ad80bd029601ca00bc009001e1d343a18017003e1cca00bc009000a1b9c046801d00da023400e810500121d0c00c80050dce003c00b8033006a045c08a8113025e119400683c9078a008c1598305061e01bc11a802c8047023401a811708ca0f3c0978113022a0414015802f00de099c130816f049a008c1574035820a04d4188805f0fc100be0828117022611940378189063d00ae082805d00aa04d403f88b901f9005e08280090e86003c3a6832f024604fc00b806f0e160a6c02a4019800a1b9c007874d05e20be4393870b03ae191413d806b0d9218a40ca40098056014c39d80350012)) (q (ReplayFast.packedGroup 4 0xe0028009001e1d34000844d00061c9c04081e50dcd000e002800f0e9a000406680030dce0d042f2823880070024007874d0052000a002c0090e7600040bc800f0e9a113400287271276123404f84d3099a0a4413f894f04e5001600286e700120be40f5800f0e9a000407480150ec618bc3a1876d10e6106405080a50166001c005816b0b49002e1538009007606640cd800d05a2010c04940098002003c3a6800b098a1b242df80090e1618e4373801180ce11443a1400b8e16003c3a68001089a002c14586e680171c2c256800f0e9a0004226823d00120334033800b0e861ccc05a854712790026007874d00021c2c079873a80070004007874d00ce002c3a187330a8e01d2000c01103d60024000800f0e9a000c17784d5003a1af436287a10bfe203c19f80ed01150046001870b001e1d34004811100390026008800900020b9c04080ef0006003c3a680cd09aa14e42528013031e061c283806f01be076c4b2401380020b9c007874d03920e440c982770e66151c434400980261d0c39d80050dce1ac4000801105da003c3a6800308321eb426a832b094a002428081651209004e0088001001e1d34001803b088a01dc3c686450ce61a8437380810e760f6426a832b0ae61d5c15180c70d92094c31481e102ba01ea008c0110e76) (ReplayFast.packedGroup 1 0x4007874d0006131436485f90c5200240f580050dce042c0b980a902ea1f0c160801b0556039c2d24005800a0004007874d0022)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2076739 : (runProg 6 (evenMask 217) (s2076739,get4 s2076739 0) p2076739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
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
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2189 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h44 h48 h50 h56 h58 h64 h90 h100 h107 h114 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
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
  have u3 := (R (R Z3927 u50 50) u114 114)
  have u67 := (R (R Z3928 u50 50) u114 114)
  have u33 := (R (R Z4091 u50 50) u114 114)
  have u97 := (R (R Z4092 u50 50) u114 114)
  have u39 := (R (R Z4120 u50 50) u114 114)
  have u103 := (R (R Z4121 u50 50) u114 114)
  have u43 := (R (R (R Z4141 u50 50) u107 107) u114 114)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s2076739 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1012,(R Z2164 u122 122),Z3488⟩,⟨(R u71 Z368 71),Z1193,(R (R u48 (R (R Z2460 u40 40) u44 44) 48) u64 64),Z3756⟩,⟨Z595,(R Z1469 u30 30),(R (R u56 (R Z2885 u40 40) 56) u64 64),Z3979⟩,⟨(R u48 Z778 48),Z1638,Z3211,(R u48 Z778 48)⟩⟩,⟨⟨(R u1 Z45 1),Z1054,(R u37 Z2290 37),Z3564⟩,⟨Z440,(R Z1231 u120 120),(R (R Z2645 u99 99) u123 123),Z3827⟩,⟨Z654,Z1535,(R u121 Z2944 121),Z4034⟩,⟨(R u1 Z830 1),(R (R (R Z1761 u97 97) u100 100) u114 114),(R u124 Z3303 124),(R u1 Z830 1)⟩⟩,⟨⟨Z179,Z1117,Z2339,Z3613⟩,⟨Z477,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u101 Z2729 101),Z3875⟩,⟨Z705,Z1563,(R u57 Z3106 57),Z4078⟩,⟨Z902,(R u37 Z1913 37),Z3341,Z902⟩⟩,⟨⟨Z293,(R u71 Z1158 71),Z2374,Z3661⟩,⟨(R (R Z545 u67 67) u107 107),(R Z1391 u123 123),Z2806,Z3944⟩,⟨(R u71 Z748 71),Z1589,(R u121 Z3144 121),(R u71 Z748 71)⟩,⟨Z958,(R u57 (R u43 Z2080 43) 57),Z3424,Z958⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1021,(R Z2169 u122 122),Z3509⟩,⟨(R u1 Z395 1),(R u56 Z1197 56),(R u121 Z2525 121),Z3762⟩,⟨Z599,Z1484,(R u57 Z2923 57),Z3990⟩,⟨Z790,Z1653,(R Z3234 u64 64),Z790⟩⟩,⟨⟨(R u65 Z70 65),(R Z1072 u69 69),(R u101 Z2307 101),Z3570⟩,⟨(R u26 Z452 26),(R u57 (R u26 Z1242 26) 57),(R u56 Z2654 56),Z3831⟩,⟨Z680,Z1542,(R u57 Z3012 57),Z4045⟩,⟨(R u65 Z847 65),(R (R u36 Z1842 36) u44 44),Z3319,(R u65 Z847 65)⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z1123,(R u48 Z2343 48),Z3617⟩,⟨Z493,Z1341,Z2748,Z3879⟩,⟨(R u7 Z716 7),Z1568,(R u57 Z3116 57),Z4139⟩,⟨Z919,(R u101 Z1936 101),Z3375,Z919⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1167 71),Z2382,Z3670⟩,⟨(R (R Z571 u28 28) u44 44),Z1426,(R u56 Z2811 56),Z3955⟩,⟨(R u48 Z762 48),Z1594,(R (R Z3179 u58 58) u64 64),(R u48 Z762 48)⟩,⟨(R Z969 u67 67),(R u121 Z2109 121),Z3436,(R Z969 u67 67)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1028,(R (R u43 Z2191 43) u44 44),Z3519⟩,⟨(R u65 Z418 65),(R u56 Z1202 56),Z2613,Z3787⟩,⟨(R Z621 u5 5),Z1496,(R u57 Z2927 57),Z3998⟩,⟨Z801,Z1657,(R Z3258 u123 123),Z801⟩⟩,⟨⟨(R u36 Z156 36),(R Z1100 u30 30),(R u101 Z2317 101),Z3577⟩,⟨(R u26 Z456 26),(R u57 Z1253 57),(R (R (R Z2696 u100 100) u114 114) u120 120),Z3841⟩,⟨Z689,Z1554,(R u124 Z3095 124),Z4056⟩,⟨Z864,(R u37 Z1885 37),Z3325,Z864⟩⟩,⟨⟨Z264,Z1129,Z2348,Z3632⟩,⟨(R u43 Z500 43),(R Z1365 u28 28),Z2762,Z3883⟩,⟨(R u7 Z725 7),Z1580,(R u57 Z3124 57),Z4160⟩,⟨Z935,(R u101 Z1940 101),Z3385,Z935⟩⟩,⟨⟨Z334,(R u71 Z1174 71),(R u48 (R u43 Z2389 43) 48),Z3716⟩,⟨Z577,(R u124 Z1430 124),(R (R Z2853 u103 103) u120 120),Z3961⟩,⟨Z770,Z1604,(R (R Z3183 u30 30) u58 58),Z770⟩,⟨(R Z992 u28 28),Z2135,Z3445,(R Z992 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1049 u5 5),(R u124 Z2265 124),Z3530⟩,⟨(R u65 Z428 65),Z1219,Z2624,Z3803⟩,⟨Z644,Z1528,(R u121 Z2940 121),(R (R Z4011 u50 50) u114 114)⟩,⟨Z811,(R u36 Z1727 36),(R Z3263 u123 123),Z811⟩⟩,⟨⟨(R u36 Z160 36),Z1107,(R u48 Z2330 48),Z3591⟩,⟨Z462,(R u121 Z1279 121),(R u37 Z2714 37),Z3868⟩,⟨Z701,Z1558,(R u124 (R (R Z3100 u122 122) u123 123) 124),Z4070⟩,⟨(R u26 Z878 26),(R u101 Z1901 101),Z3333,(R u26 Z878 26)⟩⟩,⟨⟨(R Z272 u5 5),(R u7 Z1143 7),Z2362,Z3654⟩,⟨(R Z514 u3 3),Z1381,Z2773,Z3939⟩,⟨(R u71 Z740 71),Z1584,(R u121 Z3137 121),(R u71 Z740 71)⟩,⟨Z947,(R u57 (R u43 Z2067 43) 57),Z3397,Z947⟩⟩,⟨⟨(R u71 Z362 71),Z1184,(R u48 Z2439 48),Z3722⟩,⟨Z586,(R u124 Z1440 124),(R (R u56 (R Z2880 u40 40) 56) u64 64),Z3971⟩,⟨(R u48 Z774 48),(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z3206 u122 122),(R u48 Z774 48)⟩,⟨Z999,(R Z2142 u58 58),Z3458,Z999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1017,(R Z2166 u122 122),Z3491⟩,⟨Z386,Z1194,(R (R u48 (R (R Z2461 u40 40) u44 44) 48) u64 64),Z3758⟩,⟨Z596,(R Z1470 u30 30),(R u57 Z2919 57),Z3980⟩,⟨Z779,Z1642,Z3231,Z779⟩⟩,⟨⟨(R u65 Z64 65),Z1058,(R u37 Z2291 37),Z3566⟩,⟨(R u26 Z443 26),(R Z1233 u120 120),(R (R Z2646 u99 99) u123 123),Z3828⟩,⟨(R Z675 u30 30),Z1536,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4035⟩,⟨Z833,(R u43 (R u36 Z1773 36) 43),(R (R Z3314 u112 112) u120 120),Z833⟩⟩,⟨⟨Z181,Z1120,(R u48 Z2340 48),Z3614⟩,⟨Z479,(R (R (R u26 Z1312 26) u28 28) u58 58),(R u101 Z2736 101),Z3876⟩,⟨(R u7 Z707 7),Z1564,(R u57 Z3110 57),(R (R Z4134 u50 50) u114 114)⟩,⟨(R (R Z912 u90 90) u114 114),(R u37 Z1915 37),Z3353,(R (R Z912 u90 90) u114 114)⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1161 71),Z2375,Z3663⟩,⟨Z546,(R Z1392 u123 123),(R u56 Z2807 56),Z3945⟩,⟨(R u71 Z749 71),Z1590,(R u121 Z3149 121),(R u71 Z749 71)⟩,⟨Z961,(R u57 Z2083 57),Z3432,Z961⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1022,(R u43 Z2187 43),Z3510⟩,⟨(R u1 Z398 1),Z1199,(R u121 Z2529 121),Z3763⟩,⟨Z602,Z1489,(R u57 Z2924 57),(R (R Z3993 u50 50) u114 114)⟩,⟨Z795,Z1654,(R Z3235 u64 64),Z795⟩⟩,⟨⟨(R u65 Z71 65),Z1076,(R u101 Z2310 101),Z3572⟩,⟨Z453,(R u57 (R u26 Z1244 26) 57),(R u36 Z2657 36),Z3832⟩,⟨Z682,Z1546,(R u57 (R u43 Z3013 43) 57),Z4048⟩,⟨(R u65 Z849 65),(R (R (R u36 Z1843 36) u40 40) u44 44),Z3321,(R u65 Z849 65)⟩⟩,⟨⟨(R (R Z191 u67 67) u100 100),Z1126,(R u48 Z2344 48),Z3618⟩,⟨Z496,Z1358,Z2753,Z3880⟩,⟨(R u7 Z719 7),Z1569,(R u57 Z3117 57),(R (R Z4153 u50 50) u114 114)⟩,⟨Z922,(R u101 Z1937 101),Z3380,Z922⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1169 71),(R u48 (R u43 Z2383 43) 48),Z3708⟩,⟨(R (R Z572 u28 28) u44 44),(R u124 Z1427 124),(R u56 Z2815 56),Z3958⟩,⟨Z764,Z1595,(R (R (R Z3180 u30 30) u58 58) u64 64),Z764⟩,⟨Z970,(R (R Z2112 u97 97) u107 107),Z3437,Z970⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1030,(R (R u43 Z2193 43) u44 44),Z3522⟩,⟨(R u65 Z421 65),Z1209,Z2615,Z3789⟩,⟨Z628,Z1497,(R u57 Z2928 57),Z4000⟩,⟨(R Z807 u112 112),Z1658,(R Z3259 u123 123),(R Z807 u112 112)⟩⟩,⟨⟨(R u36 Z157 36),(R Z1102 u30 30),(R u101 Z2320 101),Z3578⟩,⟨(R u26 Z457 26),(R u121 Z1274 121),Z2700,Z3854⟩,⟨Z693,Z1555,(R u124 Z3097 124),(R (R Z4059 u50 50) u114 114)⟩,⟨(R u26 Z866 26),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3327,(R u26 Z866 26)⟩⟩,⟨⟨Z266,(R u7 Z1132 7),Z2349,Z3635⟩,⟨(R u43 Z503 43),Z1372,(R u56 Z2767 56),Z3884⟩,⟨(R u71 Z733 71),Z1581,Z3129,Z4161⟩,⟨(R Z940 u3 3),(R u101 Z1941 101),Z3386,(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z339 7),(R u71 Z1175 71),(R u48 Z2392 48),Z3718⟩,⟨Z578,Z1437,(R (R Z2855 u103 103) u120 120),Z3963⟩,⟨(R u48 Z771 48),Z1606,(R (R (R Z3184 u30 30) u58 58) u64 64),(R u48 Z771 48)⟩,⟨(R Z994 u28 28),(R (R Z2138 u44 44) u58 58),Z3446,(R Z994 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1050,(R (R (R Z2271 u100 100) u107 107) u112 112),Z3531⟩,⟨(R u65 Z430 65),Z1220,Z2627,Z3809⟩,⟨(R Z647 u69 69),Z1529,(R u121 Z2941 121),Z4012⟩,⟨(R u1 Z814 1),(R (R Z1737 u33 33) u50 50),(R u124 Z3291 124),(R u1 Z814 1)⟩⟩,⟨⟨(R u36 Z161 36),Z1109,(R u48 Z2332 48),Z3596⟩,⟨Z467,(R u121 Z1280 121),(R u37 Z2716 37),Z3870⟩,⟨Z702,Z1559,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R (R Z4073 u50 50) u114 114)⟩,⟨(R u26 Z881 26),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3335,(R u26 Z881 26)⟩⟩,⟨⟨Z285,(R u7 Z1145 7),Z2365,Z3656⟩,⟨Z522,Z1384,Z2788,Z3940⟩,⟨(R u71 Z742 71),Z1585,(R u121 Z3138 121),(R u71 Z742 71)⟩,⟨Z948,(R u57 Z2070 57),Z3401,Z948⟩⟩,⟨⟨(R u71 Z363 71),Z1187,(R (R u48 (R (R Z2456 u40 40) u44 44) 48) u64 64),Z3724⟩,⟨Z591,(R Z1441 u90 90),(R (R u56 Z2881 56) u64 64),(R (R Z3974 u50 50) u114 114)⟩,⟨Z775,(R (R Z1630 u30 30) u64 64),(R Z3207 u122 122),Z775⟩,⟨Z1003,(R (R Z2143 u44 44) u58 58),Z3469,Z1003⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1018,(R Z2167 u122 122),Z3495⟩,⟨(R u1 Z389 1),(R u56 Z1195 56),(R u57 Z2499 57),Z3759⟩,⟨Z597,(R Z1471 u30 30),(R u57 Z2921 57),Z3982⟩,⟨Z785,Z1651,(R Z3232 u64 64),Z785⟩⟩,⟨⟨(R u65 Z65 65),Z1060,Z2299,Z3568⟩,⟨(R u26 Z446 26),Z1235,Z2647,Z3829⟩,⟨(R Z678 u30 30),Z1540,(R u57 Z3010 57),Z4041⟩,⟨(R u65 Z840 65),(R u36 Z1822 36),Z3317,(R u65 Z840 65)⟩⟩,⟨⟨Z184,Z1121,(R u48 Z2341 48),Z3615⟩,⟨Z484,(R (R (R u26 Z1313 26) u30 30) u58 58),(R u101 Z2740 101),Z3877⟩,⟨(R u7 Z713 7),Z1565,(R u57 Z3111 57),Z4135⟩,⟨(R (R Z916 u90 90) u114 114),(R u101 Z1933 101),Z3372,(R (R Z916 u90 90) u114 114)⟩⟩,⟨⟨(R u7 Z314 7),(R u71 Z1163 71),(R Z2376 u112 112),Z3665⟩,⟨(R (R Z569 u28 28) u44 44),(R Z1393 u123 123),(R u56 Z2808 56),Z3951⟩,⟨Z758,Z1591,(R u121 Z3150 121),Z758⟩,⟨(R Z966 u67 67),(R u121 Z2096 121),Z3433,(R Z966 u67 67)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1023,(R u43 Z2189 43),Z3512⟩,⟨Z410,(R u56 Z1200 56),(R u121 Z2532 121),Z3764⟩,⟨Z605,Z1494,(R u57 Z2925 57),Z3994⟩,⟨Z796,Z1655,(R Z3236 u64 64),Z796⟩⟩,⟨⟨Z87,(R Z1097 u30 30),(R u101 Z2311 101),Z3574⟩,⟨(R u26 Z454 26),(R u57 (R u26 Z1245 26) 57),(R u56 (R u36 Z2666 36) 56),Z3833⟩,⟨Z685,(R Z1551 u90 90),(R u57 Z3014 57),Z4049⟩,⟨(R u65 Z853 65),(R (R (R u36 Z1844 36) u40 40) u44 44),Z3322,(R u65 Z853 65)⟩⟩,⟨⟨Z247,Z1127,(R u48 Z2345 48),Z3619⟩,⟨(R u43 Z497 43),(R Z1363 u28 28),(R u56 Z2755 56),Z3881⟩,⟨(R u7 Z720 7),Z1577,(R u57 Z3118 57),(R (R Z4156 u50 50) u114 114)⟩,⟨Z926,(R u101 Z1938 101),Z3382,Z926⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1171 71),(R u48 Z2385 48),Z3710⟩,⟨Z575,Z1428,Z2843,Z3959⟩,⟨(R u48 Z765 48),Z1597,(R (R (R Z3181 u30 30) u58 58) u64 64),(R u48 Z765 48)⟩,⟨Z971,Z2117,Z3439,Z971⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1032,(R (R u43 Z2194 43) u44 44),Z3524⟩,⟨(R u65 Z424 65),Z1210,Z2616,Z3791⟩,⟨Z631,Z1498,(R (R u57 Z2929 57) u58 58),Z4001⟩,⟨(R Z809 u112 112),Z1712,(R Z3260 u123 123),(R Z809 u112 112)⟩⟩,⟨⟨Z158,Z1103,Z2325,Z3579⟩,⟨(R u26 Z459 26),(R u121 Z1276 121),(R u37 Z2710 37),Z3861⟩,⟨Z699,Z1556,(R u124 Z3098 124),Z4063⟩,⟨(R u26 Z869 26),(R u101 Z1891 101),Z3328,(R u26 Z869 26)⟩⟩,⟨⟨Z267,(R u7 Z1137 7),Z2354,Z3641⟩,⟨(R u43 Z509 43),Z1373,(R u56 Z2768 56),Z3885⟩,⟨(R u71 Z736 71),Z1582,(R u121 Z3132 121),Z4167⟩,⟨Z944,Z1957,Z3390,Z944⟩⟩,⟨⟨(R Z360 u40 40),Z1177,Z2424,Z3719⟩,⟨Z579,(R u124 Z1438 124),(R (R Z2856 u103 103) u120 120),Z3964⟩,⟨Z772,Z1614,Z3193,Z772⟩,⟨(R Z995 u28 28),(R (R Z2140 u44 44) u58 58),Z3449,(R Z995 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1051,(R u37 Z2278 37),Z3534⟩,⟨(R u65 Z431 65),Z1222,Z2633,Z3823⟩,⟨(R Z651 u69 69),Z1530,(R u121 Z2942 121),Z4015⟩,⟨(R u1 Z817 1),Z1756,Z3294,(R u1 Z817 1)⟩⟩,⟨⟨(R Z162 u3 3),Z1110,(R u48 Z2333 48),Z3609⟩,⟨Z470,(R (R (R u26 Z1309 26) u28 28) u30 30),(R u37 Z2719 37),Z3873⟩,⟨Z703,Z1560,(R u124 (R (R Z3102 u122 122) u123 123) 124),Z4074⟩,⟨(R Z887 u50 50),Z1905,Z3337,(R Z887 u50 50)⟩⟩,⟨⟨Z287,(R u7 Z1146 7),Z2372,Z3658⟩,⟨Z525,(R Z1389 u123 123),Z2799,Z3941⟩,⟨(R u71 Z745 71),Z1586,(R u121 Z3142 121),(R u71 Z745 71)⟩,⟨Z952,(R u57 Z2074 57),Z3412,Z952⟩⟩,⟨⟨(R u71 Z365 71),(R u56 Z1189 56),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3739⟩,⟨Z593,Z1461,(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3975⟩,⟨(R u48 Z776 48),(R (R Z1631 u28 28) u64 64),(R Z3209 u122 122),(R u48 Z776 48)⟩,⟨Z1004,Z2144,Z3472,Z1004⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1019,(R Z2168 u122 122),Z3500⟩,⟨(R u1 Z392 1),Z1196,(R u57 Z2503 57),Z3760⟩,⟨Z598,(R Z1472 u30 30),(R u57 Z2922 57),Z3984⟩,⟨Z787,Z1652,(R Z3233 u64 64),Z787⟩⟩,⟨⟨(R u65 Z68 65),Z1067,(R u101 Z2304 101),Z3569⟩,⟨(R u26 Z450 26),(R u57 (R u26 Z1239 26) 57),(R u56 (R u36 Z2653 36) 56),Z3830⟩,⟨Z679,Z1541,(R u57 (R u43 Z3011 43) 57),(R (R Z4044 u50 50) u114 114)⟩,⟨(R u65 Z843 65),(R (R (R u36 Z1839 36) u40 40) u44 44),Z3318,(R u65 Z843 65)⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),Z1122,(R u48 Z2342 48),Z3616⟩,⟨(R Z490 u90 90),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R u101 Z2742 101),Z3878⟩,⟨(R u7 Z714 7),Z1566,(R u57 Z3112 57),Z4138⟩,⟨Z917,(R u101 Z1934 101),Z3373,Z917⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u71 Z1165 71),(R Z2377 u112 112),Z3666⟩,⟨(R (R Z570 u28 28) u44 44),Z1425,(R u56 Z2810 56),(R (R Z3954 u50 50) u114 114)⟩,⟨Z761,Z1592,Z3158,Z761⟩,⟨(R Z968 u67 67),(R u121 Z2100 121),Z3434,(R Z968 u67 67)⟩⟩⟩,⟨⟨⟨Z35,Z1025,(R u43 Z2190 43),Z3515⟩,⟨(R u65 Z415 65),(R u56 Z1201 56),Z2594,Z3784⟩,⟨Z609,Z1495,(R u57 Z2926 57),Z3997⟩,⟨Z798,Z1656,Z3246,Z798⟩⟩,⟨⟨Z141,(R Z1098 u30 30),(R u101 Z2313 101),Z3575⟩,⟨Z455,(R u57 Z1248 57),(R u124 Z2682 124),Z3835⟩,⟨Z687,Z1553,(R u57 (R u43 Z3015 43) 57),Z4050⟩,⟨Z859,(R u37 Z1876 37),Z3324,Z859⟩⟩,⟨⟨Z261,Z1128,Z2346,Z3620⟩,⟨Z499,(R Z1364 u28 28),(R u56 Z2757 56),Z3882⟩,⟨(R u7 Z722 7),Z1579,(R u57 Z3123 57),(R (R Z4157 u50 50) u114 114)⟩,⟨Z932,(R u101 Z1939 101),Z3384,Z932⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u71 Z1172 71),(R u48 (R u43 Z2388 43) 48),Z3713⟩,⟨Z576,(R u124 Z1429 124),Z2850,Z3960⟩,⟨(R u48 Z768 48),Z1598,(R (R Z3182 u30 30) u64 64),(R u48 Z768 48)⟩,⟨(R Z991 u28 28),Z2124,Z3443,(R Z991 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1046 u5 5),(R (R u43 Z2195 43) u44 44),Z3527⟩,⟨(R u65 Z427 65),Z1213,Z2618,Z3792⟩,⟨Z635,Z1499,(R u121 Z2939 121),Z4008⟩,⟨(R Z810 u112 112),(R u36 Z1723 36),(R Z3262 u123 123),(R Z810 u112 112)⟩⟩,⟨⟨(R u36 Z159 36),Z1104,Z2329,Z3589⟩,⟨(R u26 Z460 26),(R u121 Z1277 121),(R u37 Z2712 37),Z3866⟩,⟨Z700,Z1557,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z4064⟩,⟨(R u26 Z875 26),(R u101 Z1892 101),Z3331,(R u26 Z875 26)⟩⟩,⟨⟨(R Z269 u5 5),(R u7 Z1141 7),Z2361,Z3653⟩,⟨(R u43 Z512 43),Z1378,(R u56 Z2769 56),Z3886⟩,⟨(R u71 Z739 71),Z1583,(R u121 Z3136 121),(R u71 Z739 71)⟩,⟨Z945,(R (R (R (R Z2058 u100 100) u103 103) u112 112) u120 120),Z3395,Z945⟩⟩,⟨⟨(R u71 Z361 71),Z1182,(R (R (R Z2430 u103 103) u107 107) u112 112),Z3721⟩,⟨Z581,(R u124 Z1439 124),(R (R Z2857 u103 103) u120 120),Z3965⟩,⟨(R u48 Z773 48),(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z3205 u122 122),(R u48 Z773 48)⟩,⟨(R Z996 u28 28),(R (R Z2141 u44 44) u58 58),Z3456,(R Z996 u28 28)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1053,(R u37 Z2285 37),Z3563⟩,⟨Z436,Z1225,(R (R Z2644 u99 99) u123 123),Z3826⟩,⟨Z652,Z1534,(R u121 Z2943 121),Z4016⟩,⟨(R u1 Z821 1),(R (R (R Z1759 u97 97) u100 100) u114 114),(R u124 Z3297 124),(R u1 Z821 1)⟩⟩,⟨⟨Z178,Z1115,Z2335,Z3610⟩,⟨Z473,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2722,Z3874⟩,⟨Z704,Z1562,Z3105,Z4077⟩,⟨Z891,(R u37 Z1910 37),Z3339,Z891⟩⟩,⟨⟨Z290,(R u7 Z1149 7),Z2373,Z3660⟩,⟨(R (R Z541 u67 67) u107 107),(R Z1390 u123 123),(R (R Z2802 u114 114) u120 120),Z3943⟩,⟨(R u71 Z746 71),Z1588,(R u121 Z3143 121),(R u71 Z746 71)⟩,⟨Z956,(R u57 (R u43 Z2076 43) 57),Z3415,Z956⟩⟩,⟨⟨(R u71 Z366 71),(R u56 Z1191 56),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3746⟩,⟨Z594,(R Z1468 u30 30),(R (R u56 (R Z2884 u40 40) 56) u64 64),Z3978⟩,⟨(R u48 Z777 48),(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z3210 u122 122),(R u48 Z777 48)⟩,⟨Z1009,Z2147,Z3477,Z1009⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2076739 ok2076739)
