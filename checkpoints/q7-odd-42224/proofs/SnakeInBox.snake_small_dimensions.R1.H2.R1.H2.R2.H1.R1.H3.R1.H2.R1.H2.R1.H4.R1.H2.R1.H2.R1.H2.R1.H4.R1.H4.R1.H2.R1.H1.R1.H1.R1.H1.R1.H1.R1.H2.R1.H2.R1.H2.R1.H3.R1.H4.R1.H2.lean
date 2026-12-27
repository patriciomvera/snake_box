import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1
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
private def s2478545 : Store4 := (node (node (node (node (node (lf 286725) (lf 11068262641749675245580) (lf 5973385241) (lf 3457327)) (node (lf 1433735) (lf 1499191) (lf 15168209060) (lf 3252619)) (node (lf 10330573011789929414664) (lf 69823216672815) (lf 202317388120112) (lf 126454307012636)) (node (lf 864779649745649816) (lf 1794255) (lf 14093884496544902529118) (lf 139654889193596))) (node (node (lf 2483134469) (lf 3154468903) (lf 1810525) (lf 3408193)) (node (lf 5570207763) (lf 12953526455) (lf 1925227) (lf 3539327)) (node (lf 1286173) (lf 140200551833775) (lf 137454121795762) (lf 12214362166)) (node (lf 1351717) (lf 1695823) (lf 3195139) (lf 1351717))) (node (node (lf 188423) (lf 4362477615) (lf 121510733455517) (lf 3227987)) (node (lf 1677893637) (lf 138001528610971) (lf 68726792478765) (lf 1105999)) (node (lf 4228128799) (lf 9445602264933595545776) (lf 8523833451) (lf 139650460008506)) (node (lf 10847144907794593103878) (lf 1794259) (lf 3211535) (lf 10847144907794593103878))) (node (node (lf 86321394720901) (lf 417827) (lf 193520355475544) (lf 3514795)) (node (lf 30238650343447) (lf 139100905906333) (lf 7449960495) (lf 13087473688)) (node (lf 35736342749209) (lf 14295801989) (lf 1711436586065690716) (lf 16913031292)) (node (lf 101166882275464) (lf 990909030104334484) (lf 3277083) (lf 101166882275464)))) (node (node (node (lf 1204357) (lf 130304007577771) (lf 1777817) (lf 3424565)) (node (lf 1187857) (lf 11437512784544503578662) (lf 65428391780423) (lf 3375485)) (node (lf 119307280507017) (lf 106115691405495) (lf 1007715) (lf 102266124582956)) (node (lf 2617548835) (lf 1925339) (lf 14093884494345342271550) (lf 2617548835))) (node (node (lf 78582687194285503361908741) (lf 11879702695) (lf 68725718605909) (lf 3522881)) (node (lf 12013707411) (lf 1515703) (lf 8255299691) (lf 10470088732)) (node (lf 88521223397517) (lf 1581121) (lf 1684415537855905846) (lf 116560447045686)) (node (lf 11611185315) (lf 1712335) (lf 3285391) (lf 11611185315))) (node (node (lf 1237127) (lf 4362477585) (lf 139103053717661) (lf 3490133)) (node (lf 83418980732527781374738436) (lf 9224227824150619963546) (lf 68726792233005) (lf 15435874311)) (node (lf 6375596055) (lf 565315) (lf 8255135803) (lf 13893107776)) (node (lf 12282355879) (lf 51132995510293) (lf 3178773) (lf 12282355879))) (node (node (lf 112711552868493) (lf 12550856883) (lf 193520221224992) (lf 3285391)) (node (lf 12282175639) (lf 35738356244527) (lf 140203773485287) (lf 126454038577176)) (node (lf 2214830105) (lf 1035941177349128326) (lf 141304224768237) (lf 14228774996)) (node (lf 58826892337187) (lf 14564352151) (lf 3178789) (lf 58826892337187)))) (node (node (node (lf 1335431) (lf 6936768500368374268044) (lf 6376087579) (lf 3359031)) (node (lf 3288604689) (lf 100617327796375) (lf 108203214782563297027211302) (lf 3473789)) (node (lf 1269787) (lf 106115691372719) (lf 679987) (lf 11543371820)) (node (lf 3422871587) (lf 7315628109) (lf 1153061709118554302) (lf 3422871587))) (node (node (lf 13221568645) (lf 16040452267) (lf 6241820701) (lf 3408201)) (node (lf 12013756563) (lf 12953526425) (lf 16846266603) (lf 12214919222)) (node (lf 8117288054694580748428) (lf 175926223028256) (lf 17181638840) (lf 105565599039546)) (node (lf 1417381) (lf 14027440332) (lf 3449251) (lf 1417381))) (node (node (lf 13745036271621) (lf 12953460909) (lf 1826911) (lf 3244383)) (node (lf 117108257235077) (lf 106115557187741) (lf 16980484301) (lf 17046683655)) (node (lf 14966595743) (lf 1630403) (lf 16980598971) (lf 139650862661696)) (node (lf 12416508069) (lf 12544200348022960848916) (lf 3375385) (lf 12416508069))) (node (node (lf 647185) (lf 12550824083) (lf 1892579) (lf 3457393)) (node (lf 1253401) (lf 35738356211743) (lf 1076488969238724782) (lf 100066027552796)) (node (lf 4362346521) (lf 1477237858288320520) (lf 141304224653501) (lf 16913129596)) (node (lf 102816082665643) (lf 122060287918278) (lf 3227943) (lf 102816082665643)))) (node (node (node (lf 873787397950718084) (lf 8707709976289488437388) (lf 16846135515) (lf 3244351)) (node (lf 7674638256168252833928) (lf 855785096552530070) (lf 127008761233574) (lf 3383707)) (node (lf 120407060603027) (lf 105015911309471) (lf 2056371) (lf 138550008840236)) (node (lf 11476983971) (lf 15906480325) (lf 17249067201) (lf 11476983971))) (node (node (lf 13221798021) (lf 8781505959783715651750) (lf 68725718556749) (lf 3195211)) (node (lf 46730922074131) (lf 11585104751532957909034) (lf 9224444023324234498218) (lf 12886007872)) (node (lf 8117414157133615890572) (lf 141300197744817) (lf 8523849851) (lf 13893058618)) (node (lf 30239724199971) (lf 12470404363979179180050) (lf 3383707) (lf 30239724199971))) (node (node (lf 10268844169) (lf 864788446912544912) (lf 17114587355) (lf 3408225)) (node (lf 954846693886673028) (lf 139100906021021) (lf 1135037413930401964) (lf 100065759117336)) (node (lf 14966579351) (lf 5704884293) (lf 16846250171) (lf 14228676692)) (node (lf 828759099600830600) (lf 121510599237829) (lf 3490073) (lf 828759099600830600))) (node (node (lf 1302673) (lf 20669939732) (lf 15504007331) (lf 3359091)) (node (lf 18143619751945) (lf 34638576148527) (lf 202317522370664) (lf 13087506460)) (node (lf 106113677910169) (lf 12175328519692063703106) (lf 1139548160517701820) (lf 138552693194836)) (node (lf 129205167022243) (lf 122059885166742) (lf 3375405) (lf 129205167022243))))) (node (node (node (node (lf 286739) (lf 11068532859376786292772) (lf 729113) (lf 3178801)) (node (lf 1695903) (lf 34638307581975) (lf 129757540286628) (lf 3449251)) (node (lf 10330573015638421454856) (lf 69823216672799) (lf 1007735) (lf 138548935098396)) (node (lf 864779649745617040) (lf 1925327) (lf 14093884496544902529086) (lf 864779649745617040))) (node (node (lf 4630618117) (lf 7449468967) (lf 6241869909) (lf 3440961)) (node (lf 1812127763) (lf 106115288719513) (lf 7449976939) (lf 10200743943)) (node (lf 10478164982626875818004) (lf 140200551833759) (lf 8523800679) (lf 13087719478)) (node (lf 3020202019) (lf 647239) (lf 3227907) (lf 3020202019))) (node (node (lf 319495) (lf 35737416605713) (lf 139103053766813) (lf 3277139)) (node (lf 5704458261) (lf 7010609527555859234970) (lf 8389501005) (lf 1695879)) (node (lf 6375612447) (lf 9445602264933595545760) (lf 8523833435) (lf 12885450816)) (node (lf 11745419427) (lf 1728659) (lf 3244303) (lf 11745419427))) (node (node (lf 95117487743109) (lf 417811) (lf 1585318752055656480) (lf 3539297)) (node (lf 10256524826167014998022) (lf 864795044787617948) (lf 8523735143) (lf 10201194520)) (node (lf 2214846489) (lf 954875284410613892) (lf 208915598884972) (lf 17046683715)) (node (lf 101166882259080) (lf 990910679573102740) (lf 3326235) (lf 101166882259080)))) (node (node (node (lf 1335429) (lf 130303739125925) (lf 14564368537) (lf 3473717)) (node (lf 2214731789) (lf 11437512784544503578646) (lf 108203214782563847118798918) (lf 3391869)) (node (lf 7969714099905612644488) (lf 106115691405487) (lf 1007699) (lf 105564659515436)) (node (lf 2885984291) (lf 1053962173398220994) (lf 141304358887647) (lf 2885984291))) (node (node (lf 9463472261) (lf 16040468655) (lf 68725718605853) (lf 3227975)) (node (lf 14161191059) (lf 12416639129) (lf 7449960491) (lf 11543085063)) (node (lf 103914654638235) (lf 35738356162593) (lf 17248755897) (lf 126456051843126)) (node (lf 1351843) (lf 1695943) (lf 3326211) (lf 1351843))) (node (node (lf 1368199) (lf 11215908654132681342992) (lf 139103053652125) (lf 3539285)) (node (lf 117108257235091) (lf 9224218816401005428890) (lf 16980484331) (lf 15436144742)) (node (lf 6375858207) (lf 581699) (lf 17114833147) (lf 116561118134336)) (node (lf 15503581351) (lf 12544200349672429731908) (lf 3227925) (lf 15503581351))) (node (node (lf 95118293049477) (lf 12282388643) (lf 1859683) (lf 3375473)) (node (lf 12282159251) (lf 35738356244511) (lf 131407411994799) (lf 138548666662936)) (node (lf 4362346525) (lf 4765294601) (lf 141304224768221) (lf 15435874383)) (node (lf 58827831877675) (lf 14967054535) (lf 3195173) (lf 58827831877675)))) (node (node (node (lf 1335443) (lf 8707709976289488486564) (lf 6107586587) (lf 3408183)) (node (lf 9731940489) (lf 105015642742935) (lf 131407143297191) (lf 3506557)) (node (lf 10404368998033204142098) (lf 106115691372703) (lf 13651140118577370775602) (lf 13892943916)) (node (lf 11208532131) (lf 14832771277) (lf 1153061709118423230) (lf 11208532131))) (node (node (lf 13221601413) (lf 12819226791) (lf 8389369933) (lf 3424585)) (node (lf 7748434236364146507923) (lf 1515673) (lf 15906726059) (lf 12482723847)) (node (lf 8117414157133615939732) (lf 1441187619047604256) (lf 1769656) (lf 12482797626)) (node (lf 1351813) (lf 1728595) (lf 3490053) (lf 1351813))) (node (node (lf 1677795333) (lf 11879686289) (lf 8523604059) (lf 3277151)) (node (lf 117108525670533) (lf 139101174472891) (lf 16980484269) (lf 17046757502)) (node (lf 10671579287) (lf 1728707) (lf 17114816747) (lf 1695811)) (node (lf 11208532105) (lf 12544200349672429617172) (lf 3408153) (lf 11208532105))) (node (node (lf 385055) (lf 837769598262853778) (lf 1925347) (lf 3482023)) (node (lf 13745439023113) (lf 69823350956087) (lf 1144045712696787118) (lf 102265050841116)) (node (lf 4362346513) (lf 1477237858288304136) (lf 1153060609606910172) (lf 17046683727)) (node (lf 102815948431523) (lf 122060287918230) (lf 3260711) (lf 102815948431523)))) (node (node (node (lf 1089541) (lf 3288719403) (lf 14832853147) (lf 3277119)) (node (lf 1204243) (lf 828762948696850582) (lf 130857387475110) (lf 3408255)) (node (lf 120409073885339) (lf 140200551866551) (lf 1859795) (lf 139649520484396)) (node (lf 12013854883) (lf 13758931085) (lf 17249050817) (lf 12013854883))) (node (node (lf 7231862348606289805445) (lf 1450033) (lf 68725718491165) (lf 3244363)) (node (lf 5704425491) (lf 11585104751532957909018) (lf 1941613) (lf 1105987)) (node (lf 1302559) (lf 141300197744801) (lf 8389615723) (lf 116560715481146)) (node (lf 56628540137507) (lf 1745107) (lf 3178765) (lf 56628540137507))) (node (node (lf 684626317392527492) (lf 1466419) (lf 17114587295) (lf 3440993)) (node (lf 954848893111279748) (lf 106115557073053) (lf 1957999) (lf 102264782405656)) (node (lf 14966841503) (lf 5704818693) (lf 16846119099) (lf 15435874371)) (node (lf 101166882275492) (lf 990910679573217476) (lf 3522841) (lf 101166882275492))) (node (node (lf 1433745) (lf 169328146415636) (lf 15772442787) (lf 3473779)) (node (lf 48929945329673) (lf 69823216705591) (lf 1657385143260479536) (lf 10469629980)) (node (lf 106113677893785) (lf 1695949) (lf 1153060608667254972) (lf 139652204838996)) (node (lf 1053937981860438178) (lf 1777753) (lf 3391789) (lf 1053937981860438178))))) (node (node (node (node (lf 9518817198302440767492) (lf 11068532859376786292748) (lf 1777877) (lf 3375413)) (node (lf 1695919) (lf 65425170161687) (lf 15839297700) (lf 3187075)) (node (lf 10330573015638421438472) (lf 96111964126363120197550110) (lf 974931) (lf 139648446742556)) (node (lf 864779649611399312) (lf 1794243) (lf 14093884496544902398014) (lf 864779649611399312))) (node (node (lf 2483200005) (lf 7449600047) (lf 8389369947) (lf 3473729)) (node (lf 10134659219) (lf 12953526455) (lf 7315742763) (lf 10201653272)) (node (lf 10478164982626875768844) (lf 9371810785588751483038) (lf 8523800631) (lf 12214460470)) (node (lf 3020201989) (lf 778319) (lf 3252619) (lf 3020201989))) (node (node (lf 581639) (lf 4362477613) (lf 139103053717709) (lf 3391829)) (node (lf 5704491029) (lf 9224227824150620029098) (lf 8389500973) (lf 14227767303)) (node (lf 4228112411) (lf 9445602264933327044768) (lf 8523833403) (lf 13087801408)) (node (lf 12282290339) (lf 1744981) (lf 3260687) (lf 12282290339))) (node (node (lf 95118293082253) (lf 3959873587) (lf 193520355475488) (lf 3359079)) (node (lf 10256632915856606773254) (lf 1564735) (lf 7449927727) (lf 13892780056)) (node (lf 4362346527) (lf 1630279) (lf 208915598884956) (lf 17047249022)) (node (lf 1400875) (lf 14967054547) (lf 3391773) (lf 1400875)))) (node (node (node (lf 1597573) (lf 130303739125901) (lf 1794139) (lf 3506485)) (node (lf 2214731785) (lf 11437512780695877238806) (lf 108203214782563847118798886) (lf 3416479)) (node (lf 7969822190145161576596) (lf 106115691405471) (lf 1007667) (lf 11543273516)) (node (lf 6644080675) (lf 1679437) (lf 141304358887615) (lf 6644080675))) (node (node (lf 10000343173) (lf 11745452199) (lf 6241820749) (lf 3342663)) (node (lf 10403111059) (lf 12953526425) (lf 109412288176133265261609002) (lf 11543830572)) (node (lf 103914386186389) (lf 1441187619047604256) (lf 2097368) (lf 138550679928886)) (node (lf 11611185315) (lf 1827023) (lf 3350935) (lf 11611185315))) (node (node (lf 1630343) (lf 11879702701) (lf 1135028616763703500) (lf 3244381)) (node (lf 117108525670547) (lf 9224227823600260169882) (lf 15906726061) (lf 16912449543)) (node (lf 10805829783) (lf 680003) (lf 16980599019) (lf 126456722931776)) (node (lf 15503646887) (lf 12544200349672429731860) (lf 3211543) (lf 15503646887))) (node (node (lf 112711552966797) (lf 12282388627) (lf 7181492323) (lf 3408241)) (node (lf 12282224791) (lf 69823350956091) (lf 140203773452463) (lf 139648178307096)) (node (lf 35736342700049) (lf 1477237858288320580) (lf 141304224768189) (lf 15436734566)) (node (lf 58827831861283) (lf 14564253847) (lf 3227941) (lf 58827831861283)))) (node (node (node (lf 1597587) (lf 8707655931444491223180) (lf 14967087323) (lf 3424567)) (node (lf 10805715085) (lf 7010591510958326464662) (lf 130857387704518) (lf 3539325)) (node (lf 102815008792731) (lf 140200686117047) (lf 2056419) (lf 116559775957036)) (node (lf 11476967587) (lf 15906513101) (lf 1148555359906676926) (lf 11476967587))) (node (node (lf 11074183301) (lf 16040452263) (lf 6241755165) (lf 3457353)) (node (lf 1220629) (lf 1531963) (lf 16040943787) (lf 12483354682)) (node (lf 8117414157133615939724) (lf 175926222913568) (lf 17181638840) (lf 13087752250)) (node (lf 11611185285) (lf 6107603027) (lf 3514795) (lf 11611185285))) (node (node (lf 1677860873) (lf 106114751766673) (lf 8523603999) (lf 3342687)) (node (lf 702645114753925252) (lf 103916399599773) (lf 15906480301) (lf 85772107743256)) (node (lf 12819095707) (lf 1859779) (lf 17114816731) (lf 1695939)) (node (lf 11879637129) (lf 121510330785989) (lf 3424537) (lf 11879637129))) (node (node (lf 9961593105864873607174) (lf 3422855189) (lf 1859747) (lf 3506545)) (node (lf 48929945346069) (lf 69823350956079) (lf 1144045712428351662) (lf 105563585773596)) (node (lf 87045020344130017658339344) (lf 876621) (lf 1153060609606910140) (lf 17047347326)) (node (lf 129205167038635) (lf 118761350283414) (lf 3195179) (lf 129205167038635)))) (node (node (node (lf 2483101701) (lf 3288719399) (lf 16846151899) (lf 3350935)) (node (lf 1543675923) (lf 855785096552431766) (lf 1071983720075411622) (lf 3441023)) (node (lf 120409073868947) (lf 140200551866543) (lf 1859763) (lf 102266795671606)) (node (lf 15235113123) (lf 15906611405) (lf 141304291885248) (lf 15235113123))) (node (node (lf 1105927) (lf 35737416622125) (lf 105181121517887267174711324) (lf 3260747)) (node (lf 1946361877) (lf 11585104751532957843482) (lf 8389501035) (lf 1597575)) (node (lf 2214846491) (lf 141300197728433) (lf 8389615707) (lf 126456320278586)) (node (lf 56628540203047) (lf 14698586323) (lf 3195149) (lf 56628540203047))) (node (node (lf 42334217674757) (lf 450611) (lf 1144036915530023070) (lf 3473761)) (node (lf 1237015) (lf 139101174472877) (lf 7449960551) (lf 105563317338136)) (node (lf 8191210140627843104918) (lf 14295867589) (lf 2072701) (lf 15436636262)) (node (lf 96768164659336) (lf 990910679573217428) (lf 3195163) (lf 96768164659336))) (node (node (lf 1695889) (lf 169328146415636) (lf 15839543492) (lf 3539315)) (node (lf 10330320810210796666888) (lf 69823216705583) (lf 202317522370608) (lf 13892812828)) (node (lf 106113677893777) (lf 1794253) (lf 2089087) (lf 138553901154406)) (node (lf 1053944579064422562) (lf 729173) (lf 3440941) (lf 1053944579064422562))))) (node (node (node (node (lf 1106053) (lf 11068532859376786243596) (lf 14564368537) (lf 3391797)) (node (lf 927837191354318982) (lf 11437260579116744491030) (lf 1892455) (lf 3219847)) (node (lf 88520954929289) (lf 96114251522628260181950494) (lf 974899) (lf 100067101294636)) (node (lf 1335331) (lf 1925315) (lf 14093884496544365527102) (lf 1335331))) (node (node (lf 4630814725) (lf 91277957943850287122169894) (lf 6241869853) (lf 3506497)) (node (lf 10403094675) (lf 12416639129) (lf 7449960547) (lf 10469212167)) (node (lf 88521223397525) (lf 9371810785588483047582) (lf 7986798647) (lf 13893025846)) (node (lf 1315075282931302404) (lf 909391) (lf 3260675) (lf 1315075282931302404))) (node (node (lf 1122439) (lf 3288702993) (lf 121510330736797) (lf 3424597)) (node (lf 5704425477) (lf 9224227824150620029082) (lf 7315497005) (lf 14228185172)) (node (lf 4228112407) (lf 9445602263833815416992) (lf 8255266875) (lf 12885549120)) (node (lf 15503515811) (lf 51132995624981) (lf 3326223) (lf 15503515811))) (node (node (lf 112710479126669) (lf 3959840803) (lf 193520355442720) (lf 3391851)) (node (lf 100615985504407) (lf 35738356244535) (lf 8523735087) (lf 116558433779736)) (node (lf 35736342732825) (lf 12027736546106338197510) (lf 208915598770268) (lf 14227767375)) (node (lf 32438613270563) (lf 14564352199) (lf 3178785) (lf 32438613270563)))) (node (node (node (lf 1204359) (lf 130303739076749) (lf 6376104027) (lf 3522869)) (node (lf 3288473609) (lf 11437512784544503480342) (lf 108203214755541699262988326) (lf 3441021)) (node (lf 7969822190145161576584) (lf 140200686117051) (lf 811059) (lf 13087637548)) (node (lf 2886000675) (lf 5167947789) (lf 1153061709118554334) (lf 2886000675))) (node (node (lf 11074084997) (lf 12819226795) (lf 8389369941) (lf 3375433)) (node (lf 12013723795) (lf 1581241) (lf 16040960235) (lf 12214255623)) (node (lf 6936696433977169445004) (lf 175926223028272) (lf 2097336) (lf 139650191573046)) (node (lf 11611185285) (lf 1958095) (lf 3416479) (lf 11611185285))) (node (node (lf 1122313) (lf 12953460911) (lf 1135028616763637916) (lf 3211615)) (node (lf 117108525703317) (lf 106115557187757) (lf 139104127639725) (lf 16912539772)) (node (lf 12819112095) (lf 1614019) (lf 16980599003) (lf 138551351017536)) (node (lf 8486322024707295297670) (lf 12544182333624451366932) (lf 3227927) (lf 8486322024707295297670))) (node (node (lf 918828891648401540) (lf 12550824099) (lf 6913024035) (lf 3441009)) (node (lf 6715326495144419672198) (lf 35738356211759) (lf 1144045712696983758) (lf 94568469331996)) (node (lf 2214797329) (lf 1477229060987322376) (lf 141304224653533) (lf 16912449615)) (node (lf 10994736881380318601250) (lf 14967005335) (lf 3211559) (lf 10994736881380318601250)))) (node (node (node (lf 1597603) (lf 8707709974640019669132) (lf 14832853203) (lf 3359035)) (node (lf 11879456905) (lf 855785096552530086) (lf 130857387704486) (lf 3359103)) (node (lf 102814874558611) (lf 105015911309487) (lf 2056403) (lf 126455380754476)) (node (lf 12013838499) (lf 14832738501) (lf 17249067261) (lf 12013838499))) (node (node (lf 13221666949) (lf 16040583343) (lf 8389369885) (lf 3490121)) (node (lf 1677893651) (lf 11584834533905444192282) (lf 15772442795) (lf 12885426183)) (node (lf 8117414155484147122316) (lf 106115691421873) (lf 2056315) (lf 12482895930)) (node (lf 1368103) (lf 5704933395) (lf 3547567) (lf 1368103))) (node (node (lf 9731907717) (lf 12953460881) (lf 12913288357382577569822) (lf 3375457)) (node (lf 954848893111279762) (lf 139100906021037) (lf 139104127393965) (lf 94568200896536)) (node (lf 12819095703) (lf 1613893) (lf 17114816699) (lf 14227767363)) (node (lf 12416508041) (lf 117112149942421) (lf 3473689) (lf 12416508041))) (node (node (lf 1187975) (lf 20669939748) (lf 15772475619) (lf 3539313)) (node (lf 18143619768329) (lf 69823350956063) (lf 7449944113) (lf 10469531676)) (node (lf 106113677910173) (lf 876635) (lf 1153060609606779068) (lf 126458065109076)) (node (lf 102816082649251) (lf 122060287819926) (lf 3244331) (lf 102816082649251)))) (node (node (node (lf 4630585349) (lf 4228259887) (lf 9224371956933029675162) (lf 3375425)) (node (lf 1812111379) (lf 855784546461073558) (lf 860263) (lf 3473791)) (node (lf 981871590655615122) (lf 140200551866527) (lf 1728691) (lf 105565330604086)) (node (lf 8338730055520019054755) (lf 15906480269) (lf 3162371) (lf 8338730055520019054755))) (node (node (lf 73735) (lf 3288719405) (lf 139103053766869) (lf 3342667)) (node (lf 46731190542357) (lf 11585104749883086422042) (lf 7315742765) (lf 1695751)) (node (lf 2214846487) (lf 7121298999747529801888) (lf 8389615675) (lf 138550948364346)) (node (lf 10846928735012479320070) (lf 14295916691) (lf 3162383) (lf 10846928735012479320070))) (node (node (lf 9887797112474236461060) (lf 483379) (lf 6376103969) (lf 3490145)) (node (lf 30238247673875) (lf 139101174472861) (lf 8523735147) (lf 10201096216)) (node (lf 1318945) (lf 13758931077) (lf 68727732019293) (lf 16912449603)) (node (lf 101166211170440) (lf 972894631594852500) (lf 3244315) (lf 101166211170440))) (node (node (lf 1302663) (lf 20669825044) (lf 15839543460) (lf 3228023)) (node (lf 10330573015638421454868) (lf 69823216705567) (lf 202317522337840) (lf 116558702215196)) (node (lf 106113677861009) (lf 1925325) (lf 69826438225983) (lf 139653412798566)) (node (lf 1417261) (lf 5973385241) (lf 3457325) (lf 1417261))))))
set_option maxRecDepth 524288 in
private def p2478545 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xfc2188c3130622021a3f8c2570fe10c8e1908323010d22ae02c80989153159428583ca914f072c2768496914b11c424a48a38a0e141444646b581ba0fca304c6b5010d162630485890ac9228606e845107e5227e25a81fa913b06cc23f489b83e6067a44cc5390b09225e0e684970b1a0a5a44ac4790a41212e28b83530aee15d420b884a8feb0a843fa489387ea0fdc1e0845c91231dfc293872e911f10141f9488d84f2222e3d883cc911318a419848878a7e18fe21b856486f318fc1bc40fd84f21ed407e488587fe030c441c1050f6a09e229ac2af0a69213612e828c905f2204417856488df156442641bb893e0d6c237848f091606ec26e878e88df11b4237878e910310bc1e6487f8a160f3243ec25d04ed21ee07080df0f2921e612e827a90ef09ec43ac511079921ce22883f890e3158c301c7cd0a01092e125860300e921be0b484688bab1754341865b10db100c23447bd8d0617522edc8690a961dd43b281310f7a1dea2dbc5b70bb517062e0807490d71ed408248698a9604c4433c77b0c23101429645b98c2216e430f833090431f54234481781d60a6a31dc63b06f11e1e07483f4826321a4098464985520a62303c0c30b6b0ffc0b880fe8b5f0acc0bdc4090a6504c6436854b0aa21d0412f87650eea205c2a682770c0a181c2dc85af0c2e18842da87050f0e192405a80c30dda05ec098875082f7166c0bd41318a961d943ba88170a2a11fc23e81b107361c6c098815f0adb091419a41318a961d942a687750f0e15443a08537027204c42b681110a5e0aec15582e70e5d19262a586490b361d442b685b50e0a15443a0825f10da09dc30385af0c421d943ba851910421c6c122832f0ffe0b9417381710e5e219c37646498a961d942a687750b6a1c143c385510e82097c43682770c0e16bc310857b05be1d4429782a905661cbc37682e70f5516d62a585510e82097c4368277018a21ac3a8859b0c1a16d432484310a2a21ba435c54b0aa21d0412f886d04ee181c2d786210a2a21ac122871b036211fa437c52d08fa0fec1ab83d290db14540d0847e90d705ac19a48698a961d943ba84d1102d219e0748865854e0a621e7c0b502710e7e06183ce82f70b7c0bd857b073e04e2083c10703b1218e268847e8c7b071414b45a986f216a431e45d98cc21762430c29b052e037417280ff065a1e5e3cb85d490bf1024296485d85ae07d410b485b908606cc0ef847f09020e64018836290b303a414d4857848a131442ac53f05ce158c3d0832e8f93143428387c88fb309743ec48538f360cba428c1710fb6158a427c0c304fd21361348309058d212e1ce84b3071521260bf8257055a0d12423c075060e1714334861a908b06cc0ef45c9800a03242cf86850b91210e0d9836109012106179832e8f671ecc30b46978d2e1a64302483f88e611f241ec1cd092d20ee12f827690731a1c2d048378a72158a2c4c6830d1d061625784f3046e08c41624181830201e40c245878b12140c2c348358a8a0ae2419c5070a1a1612418c23504560782417c68f0c8f1a0c323482d8a4a0bec145482b8a1a1592414c825010e0c6608a8319058d20960f88824904f138c27c48218362208231cc63906f1209618b82c482bb04540ae4823863a0c7c043482189a611fc28a84730f0e15e240fc1f30595207622483bb07b920162a885570f011fde0fb82c486170c2c3fb414f858e0b2c0a7880490370b642bb44a586360a62103c201040e12940f748198a360f7240bc54d0a9e0e2a40ac81310221baa0c9c1e10326078a409c42f08d120462cd852e901f096c12e825f0db61b64406c3090531202e0e480869013165c29648078362078a402c22f010d200e238847c9003134c23f45e58d1a17923ffc3350fca09fa3e8c6070b5e1f423fec54b0ae51fee2ab82cc8ff314fc2b247f7861a021a3fac1c906220a723f9c24f039207822ffc6730bfd1fc612780868fdf0c3c16347ed877a0f723f5c5cd0bbb1a1c2ee45fb8d1a17ea3f4c3fb0a651f9e26985748fcb1e2431045f58d0e17d23acc759003114d62cd85348fc71b1c3b480868e6b1cd435a80188be719a42f947c98f920cba3f0c5810f8a195a298c4050a611f7e03a83790b821a1c31c47dd889215da3edc7a106691f66179879d8f3a0cba3ebc4630fab189c32fc6610cbd1f4e20585328d171a2c34686588fa3188419a47cf87760fd23e6c79f0cd91f2e3e2866a8f93160c3dcc7b90d2d1f1e218816b08c51f1634c86968f87154429047c188e2125a056c153015a03ba3dec5150a9a153c3de47bf889215e230ac6830c291ef62b4838b06ba11f23ddc3bd0a411ee634c861e8c1f16dc30747b787760fc23dac6070d1a174a33cc5130aca19e43d9c6990d111ec63d2860c8f5f19e4289462d80ca08622e3c62d0b5b01d42d685c68f5b06640e747ab82e20cc23d4c2790f4f16c434747a58b6a19223d1c25f04f11e86310879f8d1a1a2a332c6990cc91e76144879b8c3e1e6634c86108f2f1a0c3114795800a01d42d086870b81169600285a38b4a168a3c9c3c107f11e4612e82788c5316dc31446458d1a19123c7c00506f2168c340863a8b6316c4304478d8a7e158a3c5c11b05951e2634686068c0716fc3428602870f0e1c00c47878886112c1c54785837a13942464435886a11a23c1c245065d) (q (ReplayFast.packedGroup 6 0x22043d88278910b05c444249658c0218924aec3310fca245a3dbc4050f6d1e5e06087ff066a00743cb422d845a25724b1c9610032232613788c892c309c408b82c692bf0ccc494862692bb06640fd495b84ba0bcc145480d84d220324acc5d90cbe03fc450846292af07e40cf495584d609b41a749538a360f7a3edc7db0acd2546325860f11b5253e2c0894d8f9613e24a5c5630f9a13e24a4c5630f4e09da4a3c3fd07a624441ac87de928b1e9c3fc47e18fc211824a1c3ff02de204a4a0c5990a5d24fe1ff88808c5b03cc146425584aa18b249ec451113104f61758331027a0aea465c511076e232a49dc2fb0b0524e60b180e1020524de21c84c30ac124d61e085209267015408249318ee2005c0068015003119f63b4867c925f15342a788de925b05ac198492b808200fc08149298cbe119a493c35306aa1482492c3a508cd248e0b082eb066124862698578923f05840a480fe907320e407241438282050c2c2490f8a8a115448742fd8a8a0bf42738582923b136c24b45f38a8a149417382650662187c3cc86170f8a1fcc1448835057624642c2858301be0384111818f0822044c0e085f30bc1246e061890092330bb447948ed82d210c4476491784be236a48ac60109fd244e27185230b0124461da84230799243e17f8584921b1f2c27d490b8a9a132c2bc49098fca09da33ec00d0cf9241e06e829e91bf1d2446f49018f460bb44804829801a20a2080c041007e0402482c2e11199240e3e887a292031f9419848f791ee0fd247fc45501c923f617a82f70b4d23ee0b8833491f31c9c00b800d002a19a247bc0ed08ba0fc2476c8ed09fd02fe1ff80bf08620f3247ac47108fd23ce2a288e6846b125424c823509e523c6211842d06f123be2a282ed065e1ee447348ed8cea197c23448eb89ce169a474c4710b86180428084ff0976136c23e849506ae0d941b648e78a46138c2c148bb801a22ea472c45308aa1f7a468c00d11a1238e1db83cc91c3166c2cb875091bf005c00a800d0ccd23762168468919b1ce446648db818609e246cc25d11af030c46ac2790f12234e31087aa919b23342bb857b0a9a153c26b800c91a3005400b86388fd7044c3f580e2919f0dcc1e4c3c908d123362bb857b0a9a153c26b88bb802e005439a4829802e0054321467d802e19f22e3c4510b250e8e1d185c706951fee23887ef890211fc1cc83628f2f1e5c08247ad8a4a0a223b2c4e909291d8616a806504211d7628b83dc83af090425e87de8217042c0eb810c8eb30b5431647558b5a19523a2c253049a0a52391c1f3118e005a387c27111760052186c30f061a117237cc25d0d0e09e43c486128dc3156c20f46c788e614821c2c26906361fea106c27104de0e12105c20d041600ea361c26104c61692340c55b0d020b1a35ec05701311aa62ab87ee8d070c2c04381150585106e20d855b0d061a3613782ca8d0f0974145468584ba0a22341c55b070a1a0413882ca8d0304741c2467f8ed207cc0fa800d0cfb005433941bb8a4e06ea33dc2d51051006636780188ce31a9433846698d6219a2333c6b90ccd19ce36387588cc31b2c33046438d52190a320c6d30c8118e6356863887171b0c1c54351809a0d4230ec04b0f590da61d5836886cf1b0c30e434b87460d2c1b3438b8d7a0e2a00bc01707150036006838a802b00541c540198ec20062338c6e1003119a639180188ccf1d1400c46618eba0062321c6f9003119063b280188c731c3c00c461d8eaa00621c2c38500310d461a8801886a70d4c00c434f869e00621aac355003116ae30e85aa8bc718742f140058cd20012294c6810a510ee634083b88be31a042f845ed8d0217b22e7c6810b9d172e34085ca8c571a0431546378d0e18e22d0c6870b4116f634385bc80eb1a1403a46338d0618ca256c68d095900a633080288c6b198431b42278ce6089a300c6730ce1170e33986348a5319fc29445138cf6144a2dfc67d0a2512b633384ac877319041dc45b38c860ee2113c601044d01d62df80748b4f170c03a40298b6600a2002c5a7000916ae2d5800483770d640dd480b854e202a43dc04110f5216e006885a8fb314943ec482984d220a20c2c3af0309217613482988f0b149c3c2482d899e2172412c26910491fce132882c8d330a843f941bf808606fa0e0c04303810ee61a683b888af0e9422b4367808a0d9a072c04101c9038e02080e287630c6c34c4363869e0d8a02dc04700b50ea61d483b081df012407747ad845a1eb2278c3af09e1073e02581ce88bb0eb422e44ef875e13ba279c3af09e513d61d784f486d30d441b4489f8462227a056c049015921fe43f856485930b2403a4839800a20e42e646998aae16522d0c5a10009185e34c86168bd303ac14c459f800a069c2cf86850bd11ebe34c87ae9197044c15f48c983e60b12463c5590589168e08980050b46177a462c0ed0531230e20c84150b2521d643a8278918303a41fb42958c12021c134804900960a52304c7390c1122fe13482d5117522f613488bb8ab207d416245e78ab212bc2c8417580ea05d42df86850bcd22e60d884848bd714e42b245c58d0e17aa164c6690b890b0e1648519058522de1ab8484916b00c424048b3875e0eac24d480b85320a5c073880a9163072414b45898a721622457c2e509b6160a456c417082a) (ReplayFast.packedGroup 6 0x15942b18391084a18ea438c5390c2618543cf869d0aca117c44c46778a02180c4388677084a10cc29d862913251f3629c85610f9a209a4c9c32f066a259c17781730fbd21ae435827e932302d421083dc931b09fc13b80c10d8526062e085a70b421b0c05b8278860b0aa4182852e92ff0a942984971885e222a4b6c2a90a5d180e3018566920b13142b3488b8186222c34a868f0c1e191c43a488b818620ac2b288db0a16222a25ec4bd1209259612081d70fbe241629d8562916f139c26f87de914710bc417468b8d16159241ec02d006a077a32ec1b103b5186e24f8826864b163411b8324860b186c182873a8c3722dc39884f7854a0e8e202853284ab09440d881e304aa1214018805a860b02c439f88b70e6210bc2cc87410a721cd436d865d0d661ccc39b85650d221a4c300865f12860c14234846102c6114c1d184bb098612f426287df0e12139c0d884ff11ea25fa1d1c87109fa127c26d873d06b311c441e43058cba1cd436d88b70e6202c439f842f0b321d0429c85650d26197c4a1868f0c661a5430786890f8a0a0435987330e6e11a4230816308a6228c164861b060a241447384df09ee0e8c3ef835906d924162c1850711b5228e273821f0b06030c45148b78e6a1b6c32e88b711d30aa429948b782e202c439f84050e7610bc40986590c8a1e7c2b38565097613142858709079606c445b48cf8d16159a40ec79f106d1cd620482ab0a6519be2b0868b08c119763f482ab08061b6a315c3dd084215922f8c42f0acd175e1b184d1072e170e2bc851508fd144e23a848108fe13441b140b18162144c15986da8a27144c38e825d120a165c3a089830e620bcc40e88d48b770fd41f88159014a03ba289c2a90161056e1fb83f51126147c0ad88c4869711c41bf84cb032f23d44c6847c80eb01d42dd805e816324142cb874113061cc43f480b10696144c0cb82f708aa059423386570cc61f14314858709ee0cca289c0b1120a14cc3f489830e62165c3a08409080a1b6c39d8171093e10b439e846908e215fc33185130e1218a41228332869702c448285330fd2260c39885970e821034229834b0cb21914202873b093e108c1da873d079611c44b6835708f90d2e233846102e2108c4c041978162241429987e913061cc42cb8741093e1cf4238819709be0d2c2bf8709048a102428986db02e20f222bfc4d313350f26199896509f90d2e25d84bf1339065e39e84710e821acc39987370c7618dc3158197081210141a586db0e7605c428983c911ca139c12089990c4218943c4860109fa12ec47a81a1109d0f260b8824900aa0ccc31186270f7a18cc32f810507920dba289c2e505e61c740e6846d853a0fb424c419788e21acc39b846d0b8205cc12484670cae198c3cc87c50c52065c199849905ca0bcc38e83ed053911b617a84e7048206464c885868163241429987e913061cc42cb8741016206440b884090db50dce2a089928323119c32b87990f8a064426d84e30e7a065c3e041bf834212ec47a4197836e073438e852505e620cc144419188ce1974300865b0c6613fc11d82450e12201c027837306ae06fa058c9050a661fa42288409080a1b6c39d819106ae11b439e847108fa12044b6856f0ad20f0420f85210162065c0d9873488db0d641ab87370e661acc48285970e82260c39881710afe23a429181bf0cd619dc46786650c520dac4cc848b08da23920dfc4ff09f2091425d88b90e11064639b87330d6624142cb87410fd214cc202873b13061cc420486db02e215fc474845308aa25c40c885c30c020dcc27f804f037d064629181710d661ccc39b86250cba1a7c4cc84690b4e170421685f10c6e26542a0846d05ca0bcc38e866f06e6013c0c8848d0cca19ac27f81bf847609144cf81e28323175c0db81bf053a064406e8513078e03fa337c46d0c5e18cc332866f091a13fc0db823b048a076c4cfc1b10e1125c639b87330d6623a422a873d12e218944cc83a306da18cc33784ff09f2091425d899d8e12266e0d888f493330bd4120833292e3170c300836d09fe09041d148e988aa138c27384df07462394216835908d225c41b6457f82e2092402a88cf09fe138c2bf873d066623a431248cf8cee19bc33a85b70c66197c4678104932f0eec1ed499589c6239c2c3854111c9264e2a187de93231a84314832e931f10fc1ee45818a8616024c6c03906c52416482852e92df2084198490593061cc44b782450e120acc15486db0e3a05c4201825d0c221cec46d860d0cbe11a42108431120a1bca4b7c96f10be1b6a4b7c9830e6205c420183350c4e197c234842112de12ec2b9898f10d125be4c1873102e2100c4b784fd09b6263c4c6496f930625bc398498f93061cc40b8852d0a5e1014154873b0e3a030c12e82f313120cca4c6c9830e621d04434895f8b1e164422882e512bd1f563ea8332931705ac062833513131f9413c48cd919a1c2206dc3fd08d1035e06b800901b5261e0be8257068d207605a80bd01861bcc39d840510392616157852e93070abc40849818e76102c36d497f893e1cf24bec78911b525ee06186f892f30eec290497783b6077c04b805a92eb0e5c24249738b2e16424b8c5c30cb925be4b2833492db1ce426584d1117525ae238849892d31c7429f872c92cf0bc4440c16506611ec61ff825d0186))) (q (q (ReplayFast.packedGroup 6 0x1e6154807892af09bc4ab476588ee1d92468c71311a122ee39c88ba8e1315643844369809a0da2340c32f066a0ba40b985a68c6b1dd400686808377181430686650c6a06ec4e749db83ea0b2a4e7c49f06d916e62dc868490ff13144e746818eea005c00a8640823b0474138801300120e24340887f0595276604884fc93af0c241348296929b25342c349d58a9a274e26585748523147c14883f88d331a640e4824f13a600bc0ed421583fa08520cbc471092a08d41bf84af032d274e03d805b0d3120f618888c5010d0c5e13481c9062e0a5a1a0c03103c508a60e6849a839f12ec26288f503621c1a079c3410686093c079402d801600b441e803703c612041148471039d274623c81c7092d178611e85e0939f1e7c2b349cd878603ac1fc49cb85aa045c09b49c9839e002c0c9c05b0325271e024804b053926f620189bc938b140c2b148cf886e05ac46748a98c8a1e7c45449c388ca270622887b68d07210c1b0868308e6111c220800c937f0124025829a937b05a421b88cf919e11a212cc1db012e0962190c1c906420a5a4ddc1b10e151e2e1298057035e078a31ec26b0c791a0e42180d30a360f82237c1fb0f1509f613e882e864b068c2d24257898a20da0abc1cd092e0a5c14d81570649054e134830905a20a6414b81c9038a24d41288257010e1a0c0a9846f03f526d625d84fc936312ec26288b90dad269e02781e29347262412288e10e9d262638c85970e3524e63a582450e2924d616880f3067d09f6288827c913309ac136866684fb205c13e487f845e07ea418c5970a5d0cae1a6834907a1086e0b9832b0572062c10d87948bc30b242f087df0226151c15d48298182014c082410d821a00b408748178c1a16c43d2868f10fd204e1358350812f076c04b81de8f53031405e86e68c7f14e431f4079839a01e439bc26d102d01e629987a90a5e073439b81df03c220c40e6880709320fb414d829d04d609a419c8351064a06bc03c8258900f147423b82970b1a13ca3d4c1cd0936125c1f6851d05351cee23881b303560d4424c47378a66073439b83ed05361474135885b06a11cde02381cd1166126c24c85150a3a11e414d8297124e055c11b8057010d1cce37e88288e1315442ad8930846708bc119819e8d67155449a45b3802e0054006838b04e6249a2a0c63b0b6615043d745a9884211a2203c2ad04ae093c1888087060b039c14e40fd81d2101c3e740fb854e039c08740f382fa05dc04340b193460c1438e80fd01f6149405882af0e620bcc12e80f30d0e1e642d440f381e603dc49c40b181fa013c058873f0d661ccc39884c50e120944403473381f6268c182871d05e616a407d83050e3a0bcc07e804f0f321ccc11d88410c421e2439b81b703be068443e4737860a1c7407d85250d091cce182871d01f6149407e804f03c206dc34246b381fa013c359823b03c60684058873f01f614e42b186950c1e268c1d1884f0e751ace058873f01f614e42b186950c52268c182871d10821cc444c89b7136116a630f87aa81f71d0407d89b90e6103ee182871d04ba1cdc39986b301621cfc182871d0b5203f404789a302e2204c07d89890f52075a4c4c8d5134524e64c483309027184c3cc879f0c3e18ae0eb833081f703f44d180fb02e216a431586930cbe204c234481983462602409c0b501621cfc210842f0e761bce1dd840507b918ae4d180fd01e602d4058873f011e0c1438e86b30e661cdc379873b03ae0a2c28183bb080a18aa0ebc2f103ae109421989648a7714ec260856283af15942b3853d03ad1bce06189a28b53268c058873f134e189c32f81710b52204c39d45a9880a02c439f89a70c421e7c3c4861f0f3203f44d183050e3a1ce435987330e6e12f412e827704f2068401280b5017a02dc07986f30b5212ec242847f06ba11cc40c8441117516a642885670a0614f4219828d0c7606242d240fd8e6e1ccc058873f060a1c744d180fd136a1cc44de873b080a0eec0b883350c4e197c31187bd0c421e7c3c4825d04f2264405a85390a7614f41ee84210fb6130c20185a908ce24e44dd49bd82e20cd4313865f10270ffc40949bb8ca6115a4dcc2af128126d615789a301621cfc44c89b4936f0abc1d149b5874626c64b8873a933f076c0f0802f00b5226615789a307fe0e8c39d40fd81fa268c058873f111710bc1ff888a81fb1cec1d1840513620eec07e80dd07e611444cf47b991321ee43d5499f81621cfc15787310d661ccc39b8249048226d44db899f03ad26d634a86930c1e197c4da49b78ac6159c25e853d08661f7a4dac3050e3a09741578731134605c413c80f508cd03f64d182af0e620c1438e825d02e226c407e80b507ba10844da85d30806040a4dac3050e3a0974058873f0d661ccc39b87890f3e26442b3853d136709240ebc4c303ad26c64d183050e3a02c439f80e113620abc39882f104ba259c442861f0c421cec3cc87890f3e0eec20286870a0626424d8c53307f6101439d83050e3a268c070816302061ef432d80b110261cfa4d7c15901dd264613c89910ac926b60d08480891f1e64332828d091e03741b283f493570eec20287b70f9e16ec0ac83dd1353105422e490d921a160a4d3c8fb1345269647384e31219268e2d786da934310bc2b2499f884a14f42b2499d8866266e26185669333) (ReplayFast.packedGroup 6 0x1afc1d08249048217042ee85c5034e000c0c6818b0cf20ae415f80670826044c15487e9119d02860ca873904be06643fc86950c1e09dc3d180250d12185c29f8629027a064409587530d7e0e841d683af08d6145433c859501420b94198821b065d04ae1d583ad0a4e1c9c4b687b702561da409686e483330eac1d6842f0f6e1da20c8c1950e721dd417689190322067a0cac1950eea06641798727065215740e141c7884a26ca0e1c59d12d906660ca87750a7206640cf88e70eda070c39385250b7206dc459419f91121a820ccc1950323066439387750a72067c0c885eb0d121f14473876d03870734459419f8a720eac1d788370d121f1447382290ed906463ba87530d7e0e84261816502e6117c21289b3116e06420ccc7750a4a05c443886e50d0e03741d583ad08120fda033c0670e4d06561d783ad076206540cc419d83121e520ccc3af075a0ec43938067066205c42d786e4832b1c9c30f86210f321e243cf887d0f220654293807a832b019c01284bd0ea61afc1d086870d0a02740c485a5133214f44ce863a830b0eac1d687b711161da2096c59711161dc2095c3ab075a1024460408387e20eac04183ad025501ee03d876c82570fdc1e180ee80cf0eb41bd83af00cd03ce0d789e281b309943d6407b87560ebc452406785ca0b9c45d8594802718dc11e82430b81002e03d80670016004c4c187488027004406c801302561d42009c01101b2154416c80f3012e004a079c57d05b21544137847b03f20b140ca84cb09710366157859b01e5002e033807b025a002c037c475033d002e06c876d001611240d585128017148c2a882d907020214041807d07060dec2be83290016066447c832705e60974464871300de09140c282b30dca060c1e788d4833306ac137800b038a0aa41558976832b08dc27a40d986520364265801281b30b642a88097889613442bc401382aa0b642a8826f0016004c00b811b08860b2c4f7819903ee067404b87bb05660362096c0670aa209bc0858475035611fc26884cb002e1eec289412b8aa2042c16c826f0b2e27cc2ba85770886005c23d84af0a42163c1f2852c82170ebc1d687750b2e163a033c07b0efa1dc40aa806705a21d3c0e188050f021c641228475035611fc240839909b2255c0e2872d0a4e0b443a781ab12ae071439681b702160b940ca410b85a21d3c0d58957038a1cb412e847508fe12bc137852112ca1654095812d08a20f941dd83ef0ef2042c37588db02e20ffc494860c83871c641228475035611fc240839909b2255c0db81c50fb21cb2033c4750ee2055438c807b0efa09bc0d5847f09020e6426c84b312ae0b940db81c50e5a149c033874f048a06564298684830b025c0db879c812f06ac12c40678ee205540e3807b0efa00441688153055e1cb429380f30b321e04271849f032a08ec0e182e506160cec033822b030a160c33585090cca12340db809684571a7c300882680cf002c00987090582019c09a812f088e0e4c45580d883870b441378011126a070c0fb82c50472156427740f385a2261c18580f2832b071c3b8826f002206ac240847f073213641c484b3061a0b9418580890329071e25d819f835611fa0cac4e30a4e1d7c3b786cd001613ec486866b0a1219943e2848b0f0a26541b2838d0f6e06ac1b18480830b0b443b8826f002208ec0c287f71269061618788270f0101ee23c81a9038e22cc24b807b032a0aa415981850e321d3c39686eb048a067c137822b0a41067e1378805122a21040fb81a1033d08ae12e8171066a18843c488db07761de20c2c47904de0044005855105b214840c2859713e613a42bb884b0836005a0c2c2d90aa209bc0c2419588f2071c24c826f032a154429983e70a4106160c28416832b01ec11581950b3a14ba0cac1c7116606a423c826f0022155c4538823010e096408a8195059908ae0e380978356025a03dc2af08f2071c24c849704de2504299840907ce14842ac8915045601ec4cf441788f209bc28b8579082e112c00b81f90d1a12e427582c5022a0c9a147c14701fd0a1e3f28790842f0a3c283828683e71ed407f415585aa0044005881f03e6055410b49158ab2155c27948598f321f144ad87dd91421612115c22b09e51c8e48a862485570aac42c41558022002c40f82d500da055439141a9838e06a2119c5510fb9085e0d68217041f13344fb415583e60044005881f05aa09bc0368065002e0c2c411847b0d1a15640aa867b064e08cc11b820f097127de26a801693eb1564290484184ba242442049f38b2e152c4f8c575073a15da4f7c133026e025403747ad85f61eb24f6c7890f3e20ac13c481f85aa046c2ad820d103d27ae06183cc817302e447149e9816a1bca4f3c36907f1279621783d293c701ac10c48778c8a21da346c5590d1927860f8821093bf156c463c11b058d12ce25988c693bb110c2bb49cf884a1f7a44dc2e505ce164c2ab80b0835309bc23c81a91135256e292895a923b06dc48e49658ab212cc16646e182361b8212ac2db04a9232e1da88ca823b003c08e495788f6255a45dc5570aa6155445d4947849225920ddc3fd03750cae195894684ab0abc12a48cb8a16232a476c40111d922de1d388b691cb0e9447241538542054a289c00b0a25258e16a89628e4709bc391469985421a6208ec55b0239)) (q (ReplayFast.packedGroup 6 0x1654058804d0926083401881dc891b05c4311868f091704ac31588fa881f00e4283872d0d9a1dbc3bc817111b60ffc207408382c2166404182a90e3e0eec293874d0b2e1d3c29585070916271434a868f0d26183c319865f04f202d405e86f307be1bd42108441088e0d5c46f84030eca11a41b280f981f20dba245c4bb098a26ec47a441b8b761bca0b6c9af07e1020e04181710a5600e4283841b04f205b405a86930cbe100c234847b88421bca20dc1710a0618342d885d90cbe188c347812b11f60cc42b28241084a100c495892508ce052c209c5ad0caa115a207c60d0b62197c311896702560cd412085ad0caa119c234840f08ad020e0b0859705521cb4293877d077605c428384711086104c05882e70662188431387890cbe09e40418417884221b2209c55706ce14841fbc27100310cb628285030e9e0b043a5416d8a0e09dc0d085031322158c28d84bb08fd05860b080390a0a05b43c082a90e5e1ec4433416d82c200e41fb871b0ee61d8c36885050a0e21a415482af0e5e1d440b8852d07f610143bd80c311b6223444286050c1a16c4210842d0862108c02a86170bb2188c2bb87050c0e0b6414280e101be02c42f0832c82c300e41fb871b0ee61d8c368850705520abc397875108261e042628245138a1a54314860f066a1e0c13b816d02c20bbc0d28818882700e4154872f0a4e1dfc157875107ee1c6c2838171048a09240c883350ef60684310878908e211fc13c856f13d10fde01c82a90e5e149c3bf83f70a5a10143bd888b0afe1e021fbc3f7080f0abc2ce4103880605c430685b10bb2188c34788fb06620a140eb805502050fde01c82a90e5e149c2bf877e805700ac3f8420f8056083a0aac02b02a90fbe015840687cf00ac2d941538056054a1f2c02b10790f3e015868282b700ac0ad400d8056003200ac02b00290ebe0158744802f00ac00b431180560c42191c02b06450eb60158822875700ac405429580560a521d0c02b1125053e015814e872700ac33d430b80560c2a043c02b010d0e0e38f85270e990e0637885270e010dee267863486cf155c1378894867713540da835f09090c9e01588bd0e1e003449342c1818610bc1ff882e84670b64119423781fe228423341cf87b600dc1ee40398a4a0c9c01c82370e5900e629283270072101439480c30a461cac2828503039d08de19385250072101439485230e56141c11b8811058108de29283270072101439482af0e3e05c448d80b10aa214ac28382370492108438382d70aed0c9e01c83fb0a460c9c202877701860d9c19d877c86cf141428188a28677148c1938039080a1ddc154850710221d340b8891b049208dc05887170842154416b892086670aa4186c1cd06190c9e15481cd01e20c3639b82cd88e21cec42d89768073149401c88e90e52030c291872b0a0a140c166872d039f10bc49f86470d1e073c2b042cd8a4a00e447487290a461cac283853505831c7c0b882490afe1c1a124c2450fa2236a11cc037006604da11bc3ff0a0a27ac323865b02e211a201cc0390a4a0e8c157871f0a5a08dc21083bb078a15f4283859d02e215740c98403017a08e201cc237077615f401c83690f6e105447b40398afa00e411b423992b2183413c403987760e8c29682a50b3a10fc2b5856f08e223dc47a88030a42013401c423787760f6c115852d0a4a148c39583a3055e1c7c3798037016a0eec2be859d02e224040588551046e11c42904237815209bc334422b85520e8a114c58904ed067e1ab819e83f310140fbc59d0a59020e05a80c30105067e4a8839e807300e44aa41998de61dda0cac8210669064e396872908921bc20c8c50712120cd2096c5510af1042e3bc8703088e11044984085889210fc222873281071bcc3bc407d85da0cc203dc3571359019e15987d2805716bc1d583ad0f6e1da40c8810b075e00ac03d835905521db424f84e30dca1d24033877109a601f203dc02b09761b941d583ad0f6e1da408581910e921d4c35f83a10e4e0bcc04183fb02e201ec271849f09f225341e4866b0cea115412482410f8a197c2d6899508d20dd4478408387560eb4041402b87560eb40ca802b055214ac041402b821606443a4807b090e138c24f819f00ce1dc437283ab075a1edc3b483ff02e2042c03e802b047623b427f81990dfa19d409682e10cbe16a42bc407d82e2019c3b8808507061c4c12288ed03321bf4172812d05da18f439c81fb04d20b64162402b875a0eac4e686e502e21edc3b4807d0056064c1b3402b8216019c3b881af03c6246c015873905ae08620cfc6e503221d240b8810b010a01f439382f3033208ec4e4899e83331c8c19941958dca0eac1d687b70ed206443a4852f02160aa439382f311b1064603389830ee106162cd82d30ae9042e03387710eea152c085412d80ce1dc42a585510eea0bb439c412b82e6092419a40a1893e10bc3e6406780ce1d24157818502f61b92033c07b0aba0e0c1bd81950e72097c0cc87f90d2a183c13b81a1014211fc26c81ff0f46009434486170a7e18a409e819102561afc1d08067065e0cd447d868105d205ac0b985cb0bda17040d385dd000606340c580c9119619e2033c55d07060dec0ca873904be06643fc86950c1e09dc0d080a108fe13640ff84bb0f46009434486170a7e18a409e81910256) (ReplayFast.packedGroup 6 0x130e23c826f0f850dce45b83730b0512962c385850a8622da246c0bb11c511b6138811713b600520dac55105b22484221844b00d606d4416800c88cb0edc4464287850e0cc2222c25b0a3e1ad41454217925a18843c480c5818a1e42021c0410086085a059c27101650b7608d82dc887f134c19340b3878602ca1d8c43f08890e0e21b89ec8583147c1608786869710c4382434188620cce234830d0cb10c9e2a884ec861b1e24322887485bb110c099425789be23c210dc2770b621a3c12b40fd86d203f2059c1170165042e28e81cd10b6042a0e3c2dd0fcd01ee006801700f505fe1c5832682b7155c4b0403982fe05e404340098012261400480390b32071c10d838302b6129210dc009007216640e3853308120c3424641c785620a94246418783622002004c341007200242d786d90a4e1ba2004c039001216bc36e407b802a19c2004c3330682061c01c85050a0e11c4296885f07f6101437380090dd611b4217807a80130ccc1a0818710be00e42bf86d70a5a10141a586e70db20fec2388507048a262c36a81c704ee068447a85130ff61344004800d08b20f0435984430dc209ca0e3c2450c1a182c2d8865f0c02188c3c182e511360f2c22884db09f611820c8c2ef04820cba0c3c5af08e2165c01c85050a06141c37186df0d461b643758191034223d424084bb06ae158c34a868f0c1e191c13c81870dce10bc2754187804a02d428181a111ea12ec2b186950c521a2430b86a30dbe1b8c23883c5080a0eec1b086f30842061c33881c70d660ec429041878a06141c0c3836701620b9c49684c30575071e28185630d26197c34486170a0e026c057827107e602c42288855043611920c8c5030a0e09dc0c885b10c461a3c4b38563038e1592261c09f0b910646281850704ee06442d8816502e6188c347832f0ac6159425e82ef0986273a276c2d70ae911b628189a08797152c4b943b18aa608521a0c33312da1cd42cb80390dba1bac01c846d0dd20aa4281850707461b9c21785650d2a183c13c8277018e02ec1a04323810e0c8c46243418a060aa41d186e7085e1594349865f0d22180434786470d12185c35186df0dc61414283853307f6127c1a083cb08c20d5c22889b109f2180c26d821b07621b6a236c2a90a5e0d6427681cd05521634403846d11d1086e0b2821a80f71a54347860f0c8e09dc03d83ca89f710844da87fc86670ccc01c85af091913d6159853289d70ff41e544a59122148c292872a89331d44292871e891b1bb429286d886671cd401c8333070512260b5890082b71024074836902b50e0e37685230dd10e0622c8592861b0a84186436d8886112c47c41538542054c02589d686bb0c6c134829e82170734160896a810b0f14042810a8683140c3458468865b155410a848086430b6416342c184da204a142c3c1083d09261a78480842b0d841ae838b002a005c1a741bf802a005c006866082c311d4290410186ba135424240bf84d21292041c049009a0fd202dc577099e110c33e4039810614bc041805b02020e8c05f855d0072166419640398072141439787b10ef5040605f85071116016c08087290eae1d9c3628083091a16c413b81a109ea11c40df87fb090208ec1a0405b817e157404181610b32016c1d1832c80b704040788161017e222c041828508061ddc2cc82c10976131403787150362092423f8485017a147423983570dfe0c841b6823b03c600c402d809304290db624f840311f6188c31286330c020db424484fe8583127c2018503138a21444a5868f047624e424486330362269c1b84285839a11c444b885b04d609b4339424982e2141c13c88830b62013c31181e3047623ea0b0c0bf010600e4282850307460b043bd40bf8072040405f81610b2e1664366874f0ede05c41ff80c300721414283888504f2223402a860d0b62108c2ec865f0c46181c23388fb0292115c1208754833f11c40d8848082c300e4283878111c205c4124898907fe141428384d30362067c24241038976252a080c083074502fe3bd85970ef1020e08185050186141c46d860d0f4a24fc04182a902c20abc28381030a0a030c1ff888d084204041b484fb0a961ff42bb83830a0a141c46d860d0f4a02fc1c082d90a96176430380dd099613441f384590f25040604184eb02c20abc283810311b6141430687a5017e030c1ff888d08420e7c1ab81010e9e1bd42a587fd08e20d2c268848111be074439d84590782046420f4101890e00e4283810311b616c4311860d01860ffc2ec81010cbe181c0b888fb025624941988241050a051c29485a682070abc15484eb0106058428387290e961d9c362875709ea14b40b8858f0ef2040c13b81a107f623d425d89c50d2a1a4c314865f0662126444d458f89d6058404182af0e960aa427a852d0a960fec2bf871502e209144af88fb0322136c31281a10c0216264da88f48a6b091447d44fb8efa149c39644f58e52149c3bb44ef85c21f9a275c0830c21111622288de842b1d6410a447b816a11ea0dfc50302e221440df81908973136c1e4449988a2119a207c5c708cd020e04181610b2e1664196852b0552103c283888b0e521d9c3628757091a16c413b81a10a4e1ddc0b8850308e223d424084bb073221444e2823b12721a5426686290cfa0cc42aa845907821acc17282e707e2)))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c15a8551004e0b94179872904d20b1c03088c9104a0aa414c80eb01da19cc3f1811f075e015c031809906fa0ea2030c55104d20b1c08882c5017a05c438a85350c4217941548123062e18f4210890b03f5009e37f80bd125a18843c480610dfe24b431087890c3e1f1403c802704f101863c88728800b006c002806105ca0bcc176872902fe02c2030c121003616bc3738171013a02c42a2807d0c3e1f1448c8060813b163c002c01b0b5e1b9c0b8855d0e2a14d4313865f000a0b9417982ed0e5202c41348551058a002c154831703f612cc20b812c800b16bc00d86e70e2a14d430f87c5127204840b880050162151447780618b06136c020c0410be61ca2020c3590eed00162d7801b0dce1c5429a86210f12187c3cc8939000a1ca44ad879101ea1b9c29a861f0f32256c0b8879701be189c32f86210f121d5c362887d03461694326855102421574233846908a2114c210843d12160e3433e811b050900162a885af00361b9c134831905520c5c3f1808908060aa438a85350c3e1f1449c81710f2e001443088d5039a009e28688e70eed001638a85350c421e2430f87c502e21d9c3ab86c5016e001413a883308aa16a2002c7c50e2a24e43b387570d8a09dc0d081a3024a1694002877709c6239c28485430a82131c1e4401f876a0edc089401b8b5e01840b8891b01620e3c00d82d705b20bdc17982e502e20ffc061801f0c42174c32c812b0a6a01042da892511fa1bbc2e78026803f0ffc0618789061a236c218825b0de21bbc29a86230f7a04d200dc38f05ee0bcc172806102e2246c05883ff018616bc00d801f0c42174c32c812b008216d449288fd01ba173c01381510de1009e21880e4803f15441ff80c30f12191418688db109e02744888421086210b412d850d0a1e14442bc86a70df60b141cf84bb03ca009c36183e90c75006e1c782f305ca01840b8891b016215440618961003618842e985350b6a03740da818280370e3c179806102e20ffc06185af0f12191400d88db013a14d431186270f7a197c020801e83071c1c0a8c2690c9104d62da807181ba192200dc38f05e60b940308171123602c400d86af02fe1aaa00dc06102e2246c058838f05ca15444b085af07fe191404e82f301860bd4038808907660554232817f0cd2006c0358349034220b41b688f902360c8409a851f0306054437043498c8a24443c48551069209ec210842d04b6143428786c30af20b1431d84bb03ca0fa626f84ac876719142a880c30e0e09a419082c502360fa40b883ff079a11a41d986630a4216dc25b85b5045a241a1f4c4210af212cc26888d085eb05c448d80b105ca15444b082f505ee0bcc1f481b582aa05fc0da866882ff1544232815504d222fc190811b02fd0fa60b8891b0162154432280c30aba1c4438385ad04d20b1400582a9062e07ec25088f106550e3e03085af04b305c41ff80c30662235430f86210c461434288825d04c2098c3e287890c8a1ef42c2839f109e027402085b508aa009c41c41258552073412c401f8b6a007c08240a388aa22da030c5af00c20bb405880a305b21b543d4816b08620ff419940a385e61b6417680b104d2154417282c70222028c45e81250daa1ea40b584310246179432c80da824b1544232811b00f5028e17680b10aa20bcc36c826905ca0b1c08886d701461b543d4816b0862048c2f286210ad9028e17282f30db20bb405882690aa20b142ae82a9062e002c14c81fb096e14841f4853280c301842d780a305c20b5c36a834d0db5028e03085af024a1b6c1a680a30da90d363d484888147048405181a109a611fc2e1847304af112c221807a8147151441d86050f8a028c2e686d8824b16bc35186df0dc6095c36a87a902d610c4496861f0c421f142f287890c8a049413f827900421434288826104c620cc2c183d10b56114c26f838f06f1095e2d7834d00c316bc36b82570daa018416c84d680c316bc36b825700c2135e26b86da8b9b239c2c186e909b60d6226bc545048a1e0c477861f0dd21f142c180a309b60d6436c40618b5e018436a82578f5210c4496862107fa0c32030c3fd0dae1e0c3108789048a1a8c36f86e300c20c3413c827f04c2098c3e481a50b56095a030c6d70aba02d426b81a1001601842258443082201ea16ec47308fd01862a885791216134403d811b023a0b7409b86710066018400384810a3a053a26bc0c70d461b7c37184d702ca05cc2d4c2450f0618843c482770d8623ac3e444d78aa20ad435186df0662187c31086270f8a17ec3c4865f04ee143413086c30b0617dc2d485790976091426f84e703de080a232c44b09ae15e21a6c55102aa24840da844b088611b433843498f1221da072c0e5043b098c232419d831221ea00fc51104c2098c1cf801f0b42173447f8466813b0d341a48757073e1b7a020c0410d8a181c351401392ce004c4c94091804a1a1c04e832f06621a14048821d0339171e23984cb113917161de898e8b6716c443e458f89a606c40da85d70909104623984cb08fd028e2a2825d05e61e6430b87c512b60aec4878585014610443f54465817611922c6c2450faa11a2294c3a7074a161a16ec2d905b9141e12689e08a0b1e9c3c845038de60da43db83f502b226a227dc7990f8a1f7434344f98d121592276c5450fba1fca275c2f310b1) (ReplayFast.packedGroup 6 0x1a60b8806911160d2439682690e7e0ba406183ff04b6236c30685d9040a16c4311865f0f4a1dbc366818101e704ac164409d8d8625f2034c88b02e20d2439683ff018601c439f809d00d20d3438185d308620c3204ec88b0ebe1b340618073043e1e5c19a86210c461e243de811111b603fc130883880e3030c17289170c1a1764038406982e2222c396876f0d9e1b341728181056a0d342e987bd0f12191431188db066a14d4095851104761c64423839f05aa258c45e839302760d5c02b80f3058a0b1c04e820b024e01a21a6c88b0e5a030c172807180e203fa1a4c3ff017216c4311860d0cbe1e9412e82f105de0604445876f0d9a030c0b88885066a023c164434182e2183432f87a5018606041644143826a050a118c4b5046213c20a1c38b02850cae4f8832a86670ed41e64143802a050a195c575095e23e2164c2c90ca6244413343218a96155c39f406980d20aa41d780f3072a1af2147c68f128d08160a0828e80bf10e41904021840a080c010805e864313242b3426788ae119a111c4391335024629e809083cf099c0f388348133088c2c1406d939601b404c4033873600ca18cc1550cc10a1e12c8285818e069413f42598b4a1b0c0d18276845f08bc36b4181850e0104078857d050a096420283bb07460aa44d5836908e215fc42182f50162151400481710f56187c3e281810b06161438384db08a2100c2c689d107e610841a880a50de50bd626182f485ff11c41b442f787b220fa051c5170a9a153c05142ed817a21aa142c287008203c42be82ed016209641dd828513560da423884c310860bd63e1827106a10bce1b489aa850b0eec20282690f8611c414242cb87f20a66056841e8523132426083788517156436342878afa0ca40fc825882c30eec04187cf0f6e23dc0758415083a265c0e7834f12aa0582142c3bb010609a41b485030f9e1edc47b80a5082a156c4cb81cf0a4211d41a740618a4a0182131c167017a0a1a022c26307b900fe022803f06e109d63e2879909d9098e1ed81cf019a0d3a12cc57d0652001600480048473145c2ac855b014708541ed40418b5e028c375800900821b9c11586d905e615f44d583690afe1b5c12287830fb2188431281b70f1218043e0887d09b606842c440a38472002402086e711d21b6429c83bb0146060421084f8814714e400483bb0de602d405142398012010420286e6845f09a416a88bf13be01ea0fdc0cd01a619c20f6c44703cb110404c41b5801201020a1c00d002e249a09fc13f02861434145418585b20b5c37741838a520dca0c0c00909d505fe00485b8805b06cc016416f80121be20abc47110b50546004897a826b0b84232412d88e2120204cc2d501310496004868682470024342411f8aa20612088c0bb04c609e2076c04901da021a051c2f301461e42072c697122d03661e387908173097446d40a389f6181204ec709118e24c204cc46d0ab20052048c4290ac901863cc87c501b224742c14041865215f41e28004806700cc1b1401b8aee15444664005800a1d2c00d85af0dba009e1ff89710e9d006e00d85af000a1d2c36e83ff0186009c04886dd0e96048439882fb0e3e0b941ff80c3122e181430686170f8a17643d2865f00c20102013c6dd0e960ffc061802701231bd40b4834080c710c40b483ff01860cca013c2e5004d0186154863d0e62097c2a2896d00c21d341b4891308a2117c44180ff139a013c06e8667108a0a4414c406188e2042c0ab404187fe02e41e983cd0d6e1d0c3a382fd05fe0d6c234816f0b820cac2ee85a103da232a013c2d90aba15444b0800b0cce171c0d9807d0081006e2d7800500c61b743a583ff0186009c216842300c21cc448b86050c1a1f142ec801a80c3009c21886f5084206842ae855105b2002c020c0410af1009e1ff80c3061a196434d80610c96183c46d87910a1a009c38f40418aa2132c49084d111be046c08e86670082147411c84808083132c26888df0236154449082cb008208bc190407d8896110c46f4063800a018c3a540798aa2206a031c5af0dba030c427860d0cbe18143e287a500c210c437a842d08420ffc48885d900361cc416c812d00f201f438f897b01c2018a03ec55d00160b641548269062e010203cc5af0dba030c427860d0cbe18143e287a500c210c437a82e10842154449040638aa21adc3a1890b09a2237c08d83c1083e1144252816f08cd006e35b87430a8a161400d845f126501861ff86b70e8e0f3428585850b06115427384df08d205bc19540418aa2242c268846f11bd009e2c188e709b60d643a6401b8b06028c2c24005803600142d786e70ef2009c2ce82f312da1ca2013c5390ece1d5c36287ab0f72187c31084530f8a1e243cf8583106e17ac25183910c7626340d084bb0a72239c47a87768037001400d82f3004e1674445896d0e59009e2ce85af12da1b6200dc0050b5e096437186df0d461bac29c842f0bd61a2434a87990f8a18a430785830b0a239c26d84550dd20d6436c8791012221f2002c01b0b5e1b9c0b88005004e02c42a282ed00fa187c3e2858309b601041a686fe80831b9c0b8807d0c3e1f1448c81210081009e0b882d705b2009c38a86ff05ca0bcc29a80bd0e52188c13487bd05520a6429980dd07f603fa002c01b0b5e001437f8061069a02c2030c6ff0302)) (q (ReplayFast.packedGroup 6 0x258433981af00d6141c028803b0fc6116c08a83f30a3e0b1a01dc06b035e00ea05bc01d01e202d43d486ff016e03043ab86c50ece15f407587ab027605fc310862701c203d43c4879f0cbe21f425e81890b42169432789990a7a099a075c2d502aa155c172889b12c2116422d8673035e01ac28387e30077094c3ac803b0ec20e6433f40bf803a1de41138043003a1d5c362876703fe05c40dc82a9016209a418d8317017e231431e829501d61e2c33941b9813e0bac0dc4227803a1de400e87290f2216c434786230eae1b143b3817109150816173813a824f100c12f81710f46220c306865f08d2109c09341f38f460bac06f89030b6210ec215828e83d307cc3c841b98f46037c48185b108661094147409f84be14fc198861f0c42185c3c482b905761e8c41d818b013e03042cf405385ce221c3d0892c8087010c1158052826f11a44f686588087014c1028043003a1bfc38a8779086e098206fc7f90f4e1e8a029c13701be15f400e80f30ece1b143ab87150e5202f402940df826e010c00e80f30dfd014e29a86230f7a189c32f862502ce100c2348435084e100c2338245020a03fc48f812700a6037c22b82ef0ca2193c2d28637037207a42708226841706ac0ed4137808600740b8820b026e1de438c85350c46189c3de865f017a10141dd820f880608da09bc43704c21c1c21b82610e221c34355825d017a098c13c89ed0b621884347813684171c0c37b86a70df6021437741938a2a0cb2021c043032608162cb896c8327010c00e81930552075e1d187148327010c115801d0ef200743ab86c50ece02120c2c49f0a0104c631d853d1331021626282450a6a2144310850d0a7a1e243cf8279018204c2021c043010a007438a80f3880a2022042c01d0086157409080850326152c2cb85730976202412283fb11f605c4312860101e502160218597010a112411980b102e2165c2a5857305ce12ec40483fb048a12e44af4085803a010c2cb808502e2165c2a5801d065220241fd89390b1a257c21084db0ae612ec1e440858a960b9417380b105b201e44f885750886179c33e404380860212098c53b0ac6159c2868433026102160428706826318ec13c80b704b10216396801d0e521ac40b880f1080a131412287db10a210841058968808705c400e80430e2a1c6412e8085066204ec31080dd0f121e7c3c884050776061407a83f31322157c09841858f121e7c3c8847b0acd021617380b10086007438a80f1079e021209bc8fb0256075a042c557080a0eec041820b088e110446886c704e209bc1c340438086021400e877902e210141dd852d026e05fc06e81b707ea0fcc2c587c106d1021600e877901e20b9c0588321079e1b3c09084050776082c042800b07ee1b1a021c205008605c419886210f3e1e2420283bb030a02c4132853f132106160b883310c421e7c07884050776020c10584211209010e0b883310c3e1e6402186210f1200743b38757024a21f410780e10346090c11e8184840b0b9c058820501e210141dd808304161084130c53510fe1882102c01d0ece1b143ab8205041f05c447d86210f121e7c43e87910a76068c0d280b70b4a16ac4cc853d05221e3c21987da840b0bc4177824303ae1e9c102420b87760f7402285bb06ce0da2102c87d0346061643e81a5130104de09b878282770cc409bc79b024900a61ad8028812f083c2414095826e02540994051878211641f9403b80ae06bc01d401d8302025c1ff817100a20cc4313865f11ba188c3de86210c8a1e2430f86650ec61dcc36880090186236c42781110172181c082891104b6143c2888261003a1cbc06e839f0f1e0aa414d81b7039a1dfc26e836b0921025e04b843107fe059c028896e826311443eb8330812f025c2cb8181012e04c4028818502e20ffc3d5813b0c4e0c6c32f840e830b025c028818511b21bc20c2c1850842030c0288401061a234a0c2c05100f2235c12e825f0e3904ee028895d016103ce27e84db12bd02761e084590595025e028888b02e2025c396833112ba188c05887bd0c0e037415480be812f014446c408f8f1202e2038c31b052d01a61118091128d01460c0888b013a0ffc0348781018601c42b8813105ca023c0288789061a245c46d874104b612cc1a589df012e18d2047c069011d01c603481810186222c3c0813107fe03cc2bc8421061a18842e9865900a2081417780b90c1a1e9403840f38302222c04e83ff02e201a43c080c3065203cc3828431061a188402888fb05ce268c16b8740813b01a40c0809d0502222c3c0813101860ffc0288789061a245c21084310e8215dc16c870480a30ffc0b8818100d21d8c3b986d10c42174c47d821f00a103ce16c82e10e821c6c1228902813b0604034872f011f030c17882ef017218342d887a50cbe188c038c3ff02e206043b986d101e501a6034859712da100403880b105d20b9c48b87250e421abc30685d902e20142038c0690802060417281310b2e164c1e580c302e201c422c832b05b20b5c378870708620c34310853480e3100405c85b10c460cd4306865f03020b9403481310b2e164c22887c708c610842bb8245030901460618105040a014448b8903011e0d02028c181108e0c1c09580510c320274310406982e20ffc445806906420b9c396851900e1049e23380550825) (ReplayFast.packedGroup 6 0x1902042c2af12820abc1bf8081009a012c02386d309e6126c00d849f09c626142cd86cf03c208ec12884ff0d5a19b4262881c808b1ac40088007001e03d407580a7008a03d4358859b12fd011635880850d4a012c0268044810b1ac4024804b01ea0214008800f000e19cc152829d05ca0a6c28e85450012013407240f58022001c007866703020044003800f0c82029c2cb896d0d6103ae3208315054a271a072c0e50b06136c24e88f30035029e36786b1009a012c0088007001e029c33980eb0cce007407a40eb8d62013402580eb01eb011435240eb8022003c00380a70ce6021400486b1009a012c02489170c0a1f14152829b053a147c172831507f224f436940a7809a012420287ce810b1ac4040807f00ee012c00880070092003c304826906ba1b4c14f83090302199a00dc01b0b5e1ba200dc0a7080602143bb80eb0036108407b80f50efa16643bf85eb0d26197c00d842106d2270423040f781d6006c210859b0b321df43bf89ed01be17ac2e9873d0d2a183c3c8872b054a203406e80ff02d2054c3804085810a03aa07ac0bd018603f2075c0eb055e029a075c0eb01ea1c040b480bd003610841ff830d01ed03d607a877d00361124221844b0eee04bc0df801d0e9a0b7c4e940fd8eee112438040f78cb221b207ac88b01d714c43bb401b81d61df42d786e90036222c0cc40eb81ee006c0cc85af0dd200744c2874c80d3188c347896700d2051a06bc8170f21033e1738216814b10bc3fc409785c21efa041c2e10286133c3df401b80361ddc04b86e901ae00743a680a501061df2052c01b0eee025c44586e8812f217c2d7801b0eee1ba4042c01d0e9a166c445877c8037006c39e8085136e1d32042c0b503021dfc07a80cf0e021e8c2d88623125a03f4173872a81070b7c2cd813b0aed006e04b872b00361c5c0b3877d0b5e1ba43b5875b0d9202143a682a5101a029407580830cc103ae15283090c79025e00d871702ce1df426285af0dd202d43b5875b0d921e4404280970b621d34380868f01a6033416888370ac619843bf812704de166407541678b5e1ba4053855105a6166c2bb40978a0a028a00dc1670106006c06a840b0cc209bc36581ad012e11d411c8520810700dc04140f78b361d340c085970efd006e06586e90036029e07b874c8037059c38080a5014e09c40ff82b5016a0b3c354877f02fe1df42cd801a82ff18fc34a860f0f221cac18482a510b9059e06980cd063105860e2820a8293097c15f4147897a088c0488992827715ec268812f8a9e15340df41278a7e14e439e830f0efd04961a38343062600aa04bc3bd07ae025a08ac2bb0f66158a07bc18100761dfa07ac03b0dd1025e28d83bf012e0d4a071c16905d9017e29d805f012218ea051c437120901561468289028e038a022c4090556147c3c3400b901223a402a88e90e3e2024033852d0dba028c299847108060a043a88499108604541b283bb0016148417a873105f603d42e8862f008a1854092844508a21184233842101ee265c1ab836e822b11c44b5823503a2104202ac5af05e5002e140857d0b5e26ac1b484050a5a167436e84030a4a0eec3a387430cae198c3e2860f0b6e002c37a8169017a03fc414810500aa0454180887b10f2068c2bf870a822b03741f984510f8a1e6412e85250b0e0a24273819d04f503d617d8274808b002420283bb0cb61a7400586f502d202f4107400b8aba1ae422480450016274439884db0a8a24ea078c4d5099a237a077c1611355028e2ce856b014503b62cb8005800a1d42075c557058a08c42c840c182aa1b5a055c5150a2e153449783b109a20f8401a8482813f06043bd801d0dd900d60d580350cce02d40d0827f0c1a197c06686f501961b7405580a502d2100c2338451111d020e202899680b706042cd870a80870524092403b8076010c07985970a9615f400e80f10ece1b1402d86ff02ce020c05887a90f46240c2d88241024e188c4914083803a152c2cb805b0dfe0b5c19389f30aee133c33e88c305ca0c6c131872880b70b8409a805b0ae900ee01d822b0076010c0ff80f1080a020c05881710362040406080bf03260f9c02880dd040a1c8435787250de21cb404f80bd03e503061dd84050362040405f819307ce110422c829900a102fe26682dc810703c401d8043017e155c1dd84050362040404185bb018206a41b440838aae0eec20280830de60f7c227836108b208343dd82ff0f6d030604185bb06d2067c23880370a4209c41a740bf877610140418155008a111c0f280b783620f3c1aa824880af188c31387bd0cbe083a01dc01d0ef202fc02b80b501e21ea400e82a900861bfc01d80b1003a0aa43ab86c5008607fc0b8809f05ca271c31e80b30ce602dc060832301da1f8c28f829d08b607344f340c185521e2a05bc2a9049a072432e40b384da17a201dc55704d20c6c18b815505aa26fc4ef832312c200ec3394057803a1ca405f87790eae1b1402181ff00ae02c41738171013d015e0b8801d01e202d439487a90dfe055405b80c105ca0c7418f87ab027605fc3f1862101ba06dc1298789016621f433981a100ae0772060c2d502aa155c4b08673035e01ac28380ad018214ac3c587e308b604542ca82c3058e07d428e851f09e20fe4249885a815b02b4077814d025d03060aa855705aa))) (q (q (ReplayFast.packedGroup 6 0x4bc0d440fb8976131412a805881f312bc07e40e9880203e44f240e7855e09440cf81b103c600c40cc40e58262016205bc4530b0102660b281730399025612f837703d6151c0a482b9028a168a030c54500c101fe21b886e80ef11d4137852080b703dc4fa405980b6016403b405b855e016c0eb407d9382244a02dc05b0e32222c03b405b80ee016c02cc0590e15016e2ae805b130901de2d786d680b71c6402d898880b3060403e404789a2132c00a4039856e143415e40118a7209f2003c2a701d21fd4003803901c9001e00382a703a60164025829c800f0a9c0038077008e0392003c0070392004403f4007802201dc00382a7016e00ac19b830480ff039c1498849003501de0998094802301fc04c81c9002200e415380e9021e01da04cc2a701320764023c05900960044023407f854e01fc025833900b2078a03fc2a700fe039c084802b03c501fe4328011854e00440f1802b02f2004420480fa802300440ea807e802302542048010816f0a9c0ec809500b202da026c3bf0099017e3cf811900bd030636d86d5018207ea099c24f007104c612882af0362084c0ed812702a50496004884c80ef012c458807682330444143409d8aaa22b404e40ed904e1f2c47940e385d62202022c55b02360112070c00b017205c447d80eb0c4e100c09240b98302091403ec03b0e35002e00581330e95002e00583c501da217c03186dc801702e41e280ed0016134426588df097602ac37a807d00f202c412f82790c0a182c3cc860105521c7c1e0852d01c205bc09180dd036e038c1fc841f01d6046407a819d0a42144c13940e388b20fac3a8861b032d038617282fb07021d4205cc0c305661b72005c0ab05520acc38f86dd0172002c295857305ee0ec205cc7430d6e02ac3a580ed018615cc21080b90c1a1e9420083d3043a0ccc1ab847d090a059c23981a1037601f41b580e30de902ae28a85370aa215342a785db015606bc0d0817f030202c40d88983037e1d2c3a1870b08fa015c12f80ed06ae0e5c15482b30a5a15ec13b871f0dba0fec17186050c1a0bec0a880c30242185c3d280e105720aec1cf83d303d6007c2f181f2800b0014098405f800a017a009c005002505d6002817483f3001412541f5800a1a020ddc005037507ce00288f083cb00144a341e1800a19da0efc005132901d6002807483bb00144c941d1800a1f7a0e7c0050b59073600285c0839700142d341c5825e1cda0dac12f035905fe2a7854d09a2005400680170bb602ac33e81b502fe199a076c59b01d906be4c185db0302153c2a6851510c6237a055c5db030206bc05541bf8302237a06ac12101a906be2a6854f042a145423e817f8ad226120b6c4bb0c35053e272823f09fd045629f8114827f16640bf413b828204fa04ac2ad0129015e2ae8056800f0a840034135873a25d2086c1b102a503be2cb885e800b16bc37180ef0e8e00ec00240ef8dc603bc08689b70ecd043620182af074a0e9c004842f12821dcc29c87e081df1dbc086876701de1b8c00e89830e8d03be3b782b300af20c4077898500ad04363b7861101df166c2cb80058b5e001404f80570aba07e2041c25b04be14842ad80b080af00142d7809f0c2200140c0878101de16bc04f86ed01061c1405e83bb0bb6015c0c0809f080a176c1dd80f512f2043432081cf06c215bc0b3410d83021bb42018171013e09b413880a90e5e02c4379818705ce10842c6871a810700140c0878101de16bc04f86ed0892020c3794097812e04d41bd408383021e040b880b50bb6034c06686410276015c28f83bd07ae020c4d189ad0ffd015e0c08171035e0434058872f05ce0cc4202805681df00142d780ee824b197c4e0846681df03ac04f840501dd0016002812503f102ae2a7854d042a02aa099c40500150496002840500160012030c2fb00c1041e129824d0035025601c81c9020e1fd2022c095008a04ca038c26900e1043e02c810e821b04ec1358520816f012c1a24099855a0ce4182802a810f22bc14b40858132048a003c0070249020600380b68073001c01c402b800e00aa03fc00707dd01de00383e480d3001c106404d800e0d4a025c0070621012600383ac808f001c1d54045800e053a01ec0070615006e003808680230b0407482a30219003e202816d07e9001e03f804d009201a44dc81bf0022003c003867100d2012c02382af03c2094431c89b90c82006c271823b008a149c042808100fe01dc35d86c1007a204400c8539098a127c30d81c5134a253c336867507160e8c181830108a61e7c32f84a10fc624dc4a187de838b006c27180450a4e0134024849f129e0f0443940698022001c0078068837f10241d040e58812043a00dc0e500350186030801a837315fc00d412d825a006a0d7c4c30035065e0cb801a835b1f0400d410b8216006a0cfc19f0035055e0ab801a83530b3400d419d8e76006a0ccc7fb003505fe11a801a82cf200c00d415391ea006a0a3c1cb0035050e274801a827711e400d412f839a006a093c4870c3903fe24b801a81fb125400d40f788ee006a07ac471003503ae243836881cb0134025896a810b0044003800f010a01a633380e50d4a0acc008800f000e199c0c08641008a012c02386bb0d8200f43e981df106219cc0d086cf0b6601a2072c011000e003c053c1810076) (ReplayFast.packedGroup 6 0x4c34487990322259c09581cb0bda173c12e805f001204443c8887d018e069c0c480548027259c048899d097a07940ee4001801a010403f854b0b2e004c05c801d0d461b7c05186d904ba008400086130f321e2430f811302560644064402182ca057405880cf008d0076006804101de01fa009c00d078a03ca006c181007601fa001c2710089000605c80e904ba000430f86210c4e185c3c4865f018a0a1408882770226011c0d185df0b4216ac2f7800d0246000c04a803903e606f404c80da8007000405c86210f120314023818100fe02c42d7801d000500360c0807f0172007417380b10b5e000e02f859705b2275403c4001817203a412e878305ce0bbc17880010f12044c09581ca80030b940c0807f0162155c12e80b9048a262c02380010b2e0f2c16c89f1021a03ec2d7800c8003091405c80e905de0974178812b0396044c30585ff0cda262c0e781cd0b7a036400e805f0002000c0d285a5043a0fec27a400384ba0bbc178812b0396044c30585ff0c1a1e94122898b039e07342de80d90bea081c00180c700ba008c1e883b5002612fc01084ab09f9000e0e685f5040e045403a837503dd000617782f10396173c12e82451316002400e80010006068c08a818f00a904561018201098e01d2089c28502220c9413b40d984ba002421681f3097e13f425584a9094e00842fc85fd0f5e16c406c40e9803a16bc36f40e18976054a05cc18100fe00ec2d786e680e301c40a2838480af04e4023400b8016015a04fc441008d025e097833e80bf1bac26282450dbe1a8c02f86210cda0cbc19a8141012e1a5430782850222096409581cb044a13f204bc4c50be1017e3c4805e805f147401788b4808b059c02240438012010c09d8466810f0ac40bd407f80fe03a43bd407f80fe184420383a280ff015c15982af0ea2027c202807f010e015c15982af0ea2027c24f815f0dda02e40b88403032a108419a86210f1209743c88277016a06842e280e107c5021e074877b080a13d4376811301d21dec03f825d022a1e0404380970a6a18843c4879104ee02d40d085c5025a03862088214812f057c3c04087822a1e04089832909ea1bb4074877b0a6603840aa809708d6100c27a86ed022601fc3c885b10c461eac302817101d21dec12e81e907760a0c04340978bb602d405e85c5012e011a08ac113065215740fb41138ea20abc29940f9822a011a074c0e90b5e1bb2074c01d0ea2260c44587808193259c0e5407f819201fc0e1872e80ff1cbc00386ed01921e04150888b07461dea00bc07f002e1962064c72f0552015a059c9e901bd023626289bc80e7069c00180c88073185c3cc825f00120b9c14481c100e600e411081130a920ae2023c08d008e260c38140478166011c37f40b3936e0232050c0f50a5e04fc07c8152808f023415789410e0a0ca402386a7078a10bc2f585af0d121a3c34886930daa1f1431986470c02197c436894302c602840cb812d06ca0d5c07440a18a72138c24f80a111ce13fc262821f03f1023637a81810e0a00ec2d786d4808f06840d580290366190c02386f503020914382803b0daa0acc3e988310dfe1c0c21784c50ace180c34a849f0c1e071443e86f0808f0abc02380570e05011e15789410e0a011c058854504be00a40d0808c808f06ac0d986430052060437a82af008e1c0c0b986f1061202ca023c11f05a60474023417384ba00a40d0821a820b100c2ea810482df17740e640ab84be002429f842f0cf1005e05e8382801b005c00640a78e3e1ca400e86d8802b1bac02986d4801b0054006806d814e19c2022c04500d90166055805881cf039c02c40b983fe02e2070c1ff01c101b60368058812f025c02c4107820e01620b6c8b900b103c6078805882d7141c02c416783da0162040c08100b102fe05f805882cb10fc02c415f83720162080c10100b10576277805882ab061c02c415182aa01620a5c33b00b104760ff811c8293197402c414583fe08b209bc1ff113d019603280588267082402c413183fe1362035c06b00b104be12880588233086402c411585b60162087c2d500b104362a789dc815702ac0e3410b83e20162021c14b0085038e108805881470aa405188310dd9028e0c089830db9027609580e303ea09040e5405380a61b9c1fe86dd086e05ac3d4813680a71b74051824500b206c405f810100f606043768193080a0ef436e81810dda23a436c809d00a603ac05880f5108601a429040a3886e05ac19a810b0c42189c373879f0cbe159c05184bb00b2043407589c2821705ac19a86210f3e10dc415898a80f3095c03c40f38302015c15986e701e61bb201cc2f90f32185c0918221007103ee2a684af0ae9023626289488117251441d40878a4e123a014c1b100b1004619483c50dba004401486d4802310bc29c85650d2218043478647078a1ea4157853307f600441e981a106ae12140b6812c8053002429c857d0dce10bc36e82af0d46048429983fb01f619bc050856108a2115422980e7032e1a2434786910d2601641f686170f8a191c300865f101e021c24688150db200a4058808b09fa276411f81748117057c09084db09ce06b40ba8147011200f40ae801a8053002436f86a305f60bf40f3811502ea168c045808d034a031c0144087836a04bc08580868213050423340fd838a)) (q (ReplayFast.packedGroup 6 0x3c00e80050dd600443734005803a003c005877900c6003c00380048017003c0028403002e001e07c82a5001604bc014800702c202fc00981fd001a006c07140058006007424f84e300461de4061800502d210c447681050476013c157802903c50016001801d0e5a127c00180f901ca001425d80210161008e0018403093e138c29c801701f2040c072400f89ee000c075800e803b166c02c4005800603e4157812f005200140a4833f03c6049c012803c801f0eec202800f08350066001849f0c621964336869b0006148c27180b70c3600fc27f814f098e12fc12381df03a223940844015898a252a002c02900260014017816a801b0abc04b400580720052001c001130600040068087003a008c00280030f5210c400c80630dd50066043803b0031008e0028003003f1de404686e6803b000c0734019803a14b41fd80d711161b62002c001001a00040438001000a002600e8984800b00d401b803b0dd6030c1ff872d0002000c4c282af000a06cc0168157025a054c0a3803306be00c4098801303c60e2419e802700ad0016000875f0d9a000c00480f5033206840d588790032181430683c30f321f1403087a50cbe010c0588911007209c4011852100b614dc3848005071a0b0c1728085003d00ee000888b002100de0018009000203d439487790dce09742628403043620dc0d086890d2a1a3c157812d01421fbc3cc860f0c660d5c1b281570f220dbc0db862c806b000c0738000804f04d4226401f85ca007c01e40158076011c01e8014800726dc000c0010005009604980e2801b0a84006402185f603b2005c2a101f20c24005401f8112060a00dc0450095003e456802107e1002e18b880d001e053400540158036042c1614013808e002a007c12f05420cfa005c03b003500160a2813701fd000e0138005001e000c00580350259002e001804d004e014c00240038006003c005874f009a009c00280f506c208541de808300261fb401b80b5097609e42d8868f106e1e3400a873100d21eea009c003004e001410a800f01ea0d84005874f0842106404f87bb00d21cc406f80bd00ce1b72001c00f004e001407b801306c201041ea852104b61084007800b0e9e000c012801f095e08a40d08152804b196430988990e3e1084007804d01ee0e241bf800b0e9e009c3a186b701fe06dc0cd81250cce037404d827107e61cc4228808b01be01240d0802508c202fc20181a30b91010600780f7004e001401b84af01fe25e437980a90336199a01bc00f004e00140a980350de5004e2ac84b100261cc412f800b0e9e003c0268027000a054c0d08035045210843ae400f80161d3c0268027000a00dc020800f0a6e1d7400984210bd603ac34487c500f9010601b804d004e001402083e307be254c1de88df073a11f2020c037009a009c002821501d61fb420a87b6801f03ac02e8037009a009c00283bb07ea0f7c36380af06c222640074037804e001401b83bd009a03ac27a88e90b7500de0138005006a02d4028847300be00dc020866709020f5c02a800b0e9e013403788e909761c7c282856280bf01442398027000a00d4240836107ae11cc0138005006a017406a80a908fe12c4290405d809a13d2028c027000a085402880f102d9014602f8027000a014402e80d10db90176005808d0e9d0146005874f098a017c013800500ba0144333405d804e001401a805c80bf009c0028035006e0104333805d88ea120202ac00b0e9e14dc29f80770e61014e1dd83de80a3032c4de86dc809b009c202800480430fd40ac8020804f16bc36e800b004d0126090844e808f05dc023404580ca011a020c0d3008d00ee0be804680730b440234037819a011a017c129008d008e08b8046804315f422e401f828601fa00ec59900fd00562aa807e8027154c03f400d8e6a03f2003c0070d31001605c874a800316bc00040038f121e7c13b856703420382000c00d00021bac0018245098a0014058878d10ae1a4436c86010552061407e4005801a010403f85570002004c05c8329002a0f3c00283bb00ed0016006804100fe155c00086eb00061314122801301720ca400a86df0d4601b40268271022e0a2c29080f5093e078436c82a900e1000e00980b9001a0004375832900a6005400282b5021e054406080030101001600680010dd602c429f825f002602e41948053002a1b7c3518009005202fc080807b081a0074219801f0d2a1e3425e84bb000a01bc23f808108d6026c1dc85be803f097c00686290c1e027413c82770b9617b40128072803b00a405f810100f6110405980b08027003400086eb0652014c36f86a300be10bc00980b1014a097c29f808b01be1a2434a80c70176185c314859f027a04ac0c5818d05720afc05582e902de007a009c00d0652000402f80290dd610bc1e2804100fe005436f86a30012043c00982e506360c7c02480a7020e019412e81190976159c34486950f32183c14481110f2221f40c480c70b3d004e0068329008201fc000801500be05440878029017e004c0ad867100d6052c03d822f13be046c28e802f058611fc2408133006e078c056852b00a1004e19483c5002625b40534013801a0004375842f00be004c310879f0ace12ec0b6852d06ae0fec4544013801a000437586df0d46004c34a860f001a1a8c36f80010dd6) (ReplayFast.packedGroup 2 0x80090b5e000c24f8005000e002c4c186ea80170014007800b00c6260c00f400b8006100c24f800713061d7c1578779001600643c48011062e004c0064011922e02c2006c039061209a419f88c50055002e0018403093e001c3af87790e5a023c00c40078006138c29c8014800b)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2611 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h30 h36 h48 h50 h56 h58 h64 h84 h90 h100 h107 h114 h122 h123 h124
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u56 (R u48 (R u36 Z2028 36) 48) 56)
  have u43 := (R u107 Z2170 107)
  have u112 := (R u48 Z2435 48)
  have u116 := (R u124 (R u114 (R u84 Z2688 84) 114) 124)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478545 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z1097 u30 30),(R u36 Z2238 36),Z3540⟩,⟨(R u71 Z328 71),Z1341,(R (R (R u114 Z2591 114) u116 116) u122 122),Z3854⟩,⟨(R Z570 u28 28),Z1571,(R (R u56 (R Z2885 u40 40) 56) u64 64),Z3975⟩,⟨(R Z807 u112 112),(R u101 Z1895 101),(R Z3232 u64 64),Z4167⟩⟩,⟨⟨(R u1 Z41 1),(R u7 Z1141 7),Z2329,Z3615⟩,⟨(R u1 Z396 1),(R u84 Z1425 84),Z2700,Z3886⟩,⟨Z652,Z1597,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4036⟩,⟨Z864,Z1958,Z3319,Z864⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u56 Z1191 56),Z2362,Z3701⟩,⟨(R u26 Z454 26),Z1489,Z2762,Z3919⟩,⟨(R u7 Z713 7),Z1654,(R u57 Z3116 57),Z4064⟩,⟨(R Z940 u20 20),(R u121 (R u107 Z2102 107) 121),Z3384,(R Z940 u20 20)⟩⟩,⟨⟨Z284,(R u57 (R u26 Z1244 26) 57),(R (R u48 (R Z2456 u40 40) 48) u64 64),Z3763⟩,⟨Z499,Z1546,(R u56 Z2810 56),Z3947⟩,⟨Z764,(R u114 Z1758 114),(R (R Z3179 u58 58) u64 64),Z4100⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z2168 u122 122),Z3446,(R (R u84 Z1021 84) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1106,(R u124 (R u107 Z2259 107) 124),Z3566⟩,⟨Z334,(R Z1363 u28 28),Z2611,Z3873⟩,⟨Z581,Z1580,(R u57 Z2923 57),Z4001⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),(R Z3236 u64 64),(R u1 Z814 1)⟩⟩,⟨⟨Z61,(R u71 Z1161 71),Z2335,Z3619⟩,⟨(R u65 Z421 65),(R u124 (R u84 Z1429 84) 124),(R u37 Z2714 37),Z3898⟩,⟨Z680,Z1606,(R (R Z3024 u43 43) u60 60),Z4041⟩,⟨(R u84 Z891 84),(R u101 (R u71 Z1988 71) 101),Z3324,(R u84 Z891 84)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u56 Z1202 56),Z2374,Z3713⟩,⟨Z462,Z1497,Z2773,Z3929⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1666 1) 37),(R u57 Z3124 57),Z4069⟩,⟨(R u84 Z948 84),Z2135,Z3412,(R u84 Z948 84)⟩⟩,⟨⟨Z289,(R u121 Z1274 121),(R (R u48 (R Z2461 u40 40) 48) u64 64),Z3823⟩,⟨(R u107 Z529 107),Z1555,Z2843,Z3955⟩,⟨(R u48 Z771 48),(R Z1814 u100 100),Z3186,Z4115⟩,⟨Z1030,(R u107 Z2200 107),Z3488,Z1030⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1123,(R u37 Z2291 37),Z3572⟩,⟨(R u7 Z342 7),Z1381,Z2620,Z3877⟩,⟨Z599,Z1584,(R u57 Z2928 57),Z4006⟩,⟨(R u1 Z825 1),(R u37 Z1913 37),(R Z3259 u123 123),(R u1 Z825 1)⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z1171 71),(R u48 Z2342 48),Z3653⟩,⟨(R u65 Z430 65),(R u124 Z1439 124),(R u101 Z2734 101),Z3906⟩,⟨Z700,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u124 (R (R Z3101 u122 122) u123 123) 124),Z4050⟩,⟨(R u114 (R u84 Z903 84) 114),(R (R (R Z2058 u100 100) u112 112) u120 120),Z3333,(R u114 (R u84 Z903 84) 114)⟩⟩,⟨⟨Z152,(R u84 Z1219 84),Z2382,Z3753⟩,⟨Z481,Z1529,(R u114 Z2796 114),Z3937⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1698 65) 101),(R u121 Z3138 121),Z4078⟩,⟨(R u84 Z998 84),(R Z2142 u58 58),Z3432,(R u84 Z998 84)⟩⟩,⟨⟨(R u7 Z306 7),(R u121 Z1280 121),(R u121 (R u114 Z2516 114) 121),Z3829⟩,⟨Z546,Z1559,(R Z2855 u120 120),Z3963⟩,⟨(R u48 Z777 48),(R (R u36 Z1843 36) u40 40),Z3199,Z4129⟩,⟨Z1051,(R (R u107 Z2217 107) u123 123),Z3501,Z1051⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1128,(R u101 Z2310 101),Z3609⟩,⟨Z386,(R Z1390 u123 123),(R (R Z2644 u116 116) u123 123),Z3881⟩,⟨Z632,Z1591,(R u121 Z2941 121),Z4015⟩,⟨(R u65 Z849 65),(R u101 Z1937 101),(R u124 Z3297 124),(R u65 Z849 65)⟩⟩,⟨⟨(R u65 Z71 65),Z1177,Z2346,Z3663⟩,⟨Z444,(R Z1469 u30 30),Z2748,Z3910⟩,⟨Z704,Z1641,(R u57 Z3106 57),Z4055⟩,⟨Z928,(R Z2086 u43 43),Z3341,Z928⟩⟩,⟨⟨(R u84 Z184 84),(R Z1232 u120 120),(R u107 Z2420 107),Z3759⟩,⟨(R Z490 u90 90),Z1536,(R Z2803 u120 120),Z3943⟩,⟨(R u71 Z749 71),(R u36 Z1723 36),(R u121 Z3149 121),Z4086⟩,⟨(R u84 Z1017 84),Z2154,Z3437,(R u84 Z1017 84)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R u121 Z2529 121),Z3833⟩,⟨Z557,Z1564,(R (R u56 (R Z2880 u40 40) 56) u64 64),Z3967⟩,⟨Z790,(R u37 (R Z1888 u5 5) 37),(R Z3209 u122 122),Z4138⟩,⟨Z1067,(R (R u107 Z2222 107) u123 123),Z3527,Z1067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z1098 u30 30),(R u48 (R u36 Z2241 36) 48),Z3545⟩,⟨(R u71 Z331 71),Z1358,(R (R u114 Z2592 114) u122 122),Z3861⟩,⟨(R Z571 u28 28),Z1572,(R u57 Z2919 57),Z3978⟩,⟨(R Z809 u112 112),(R u101 Z1896 101),(R Z3233 u64 64),(R Z809 u112 112)⟩⟩,⟨⟨(R u1 Z42 1),(R u7 Z1148 7),(R u48 Z2330 48),Z3616⟩,⟨(R u1 Z398 1),Z1426,(R u37 Z2703 37),Z3895⟩,⟨(R Z675 u30 30),Z1598,(R u57 Z3010 57),Z4037⟩,⟨(R u26 Z869 26),(R u37 (R u7 Z1971 7) 37),Z3321,(R u26 Z869 26)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1196,Z2365,Z3703⟩,⟨(R u26 Z456 26),Z1494,(R u56 Z2767 56),Z3920⟩,⟨(R u7 Z714 7),Z1655,(R u57 Z3117 57),Z4065⟩,⟨(R u84 Z944 84),(R u121 (R u107 Z2106 107) 121),Z3385,(R u84 Z944 84)⟩⟩,⟨⟨Z285,(R u57 (R u26 Z1245 26) 57),(R (R u48 Z2458 48) u64 64),Z3764⟩,⟨(R Z515 u43 43),(R Z1547 u90 90),(R u56 Z2811 56),Z3949⟩,⟨(R u48 Z765 48),(R Z1760 u100 100),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4101⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z2169 u122 122),Z3449,(R (R u84 Z1022 84) u116 116)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1109,(R u124 Z2265 124),Z3568⟩,⟨(R u7 Z336 7),(R Z1364 u28 28),Z2615,Z3874⟩,⟨Z594,Z1581,(R u57 Z2924 57),Z4002⟩,⟨(R u1 Z817 1),(R u101 (R Z1904 u69 69) 101),Z3245,(R u1 Z817 1)⟩⟩,⟨⟨(R u65 Z62 65),(R u71 Z1165 71),Z2339,Z3645⟩,⟨(R u65 Z422 65),(R u124 Z1430 124),(R u37 Z2716 37),Z3901⟩,⟨Z681,Z1614,(R u124 Z3097 124),Z4045⟩,⟨(R u114 (R u84 Z894 84) 114),(R u101 (R u71 Z1997 71) 101),Z3327,(R u114 (R u84 Z894 84) 114)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1203 u20 20),Z2375,Z3715⟩,⟨Z470,Z1498,(R u114 Z2784 114),Z3930⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1672 1) 37),(R u121 Z3132 121),Z4070⟩,⟨(R u84 Z950 84),(R Z2138 u58 58),Z3415,(R u84 Z950 84)⟩⟩,⟨⟨Z290,(R u121 Z1276 121),Z2488,Z3826⟩,⟨(R u107 Z535 107),Z1556,Z2845,Z3958⟩,⟨(R u48 Z774 48),(R u36 Z1822 36),Z3187,Z4122⟩,⟨Z1032,(R u107 Z2201 107),Z3489,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1124,(R u37 Z2294 37),Z3574⟩,⟨(R u71 Z361 71),Z1384,Z2639,Z3878⟩,⟨(R Z621 u5 5),Z1585,(R (R u57 Z2929 57) u58 58),Z4007⟩,⟨(R u65 Z840 65),(R u101 Z1933 101),(R Z3260 u123 123),(R u65 Z840 65)⟩⟩,⟨⟨(R u65 Z68 65),(R u71 Z1172 71),(R u48 Z2343 48),Z3654⟩,⟨Z436,(R u124 (R u84 Z1440 84) 124),(R u101 Z2736 101),Z3907⟩,⟨Z701,(R (R Z1631 u28 28) u64 64),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z4051⟩,⟨(R u114 (R u84 Z906 84) 114),Z2064,Z3336,(R u114 (R u84 Z906 84) 114)⟩⟩,⟨⟨(R u36 Z156 36),(R u84 Z1220 84),(R u48 Z2385 48),Z3754⟩,⟨Z484,Z1530,(R u114 Z2797 114),Z3938⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1703 65) 101),(R u121 Z3142 121),Z4082⟩,⟨(R u84 Z999 84),(R Z2143 u58 58),Z3433,(R u84 Z999 84)⟩⟩,⟨⟨(R u7 Z314 7),(R Z1282 u90 90),(R u121 (R u114 Z2519 114) 121),Z3830⟩,⟨Z548,Z1560,(R Z2856 u120 120),Z3964⟩,⟨(R u48 Z778 48),(R (R u36 Z1844 36) u40 40),(R Z3205 u122 122),Z4130⟩,⟨Z1054,(R (R u107 Z2219 107) u123 123),Z3503,Z1054⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1132 7),(R u101 Z2311 101),Z3610⟩,⟨Z387,(R Z1391 u123 123),(R (R Z2645 u116 116) u123 123),Z3882⟩,⟨Z635,Z1592,(R u121 Z2942 121),Z4016⟩,⟨(R u65 Z851 65),(R u101 Z1938 101),(R u124 Z3303 124),(R u65 Z851 65)⟩⟩,⟨⟨Z87,Z1182,Z2349,Z3665⟩,⟨(R u26 Z450 26),(R Z1470 u30 30),Z2753,Z3913⟩,⟨Z705,Z1642,(R u57 Z3110 57),Z4056⟩,⟨Z932,(R u121 (R u107 Z2093 107) 121),Z3372,Z932⟩⟩,⟨⟨(R Z189 u100 100),Z1235,(R u107 Z2427 107),Z3760⟩,⟨(R Z492 u90 90),Z1540,Z2806,Z3944⟩,⟨(R u71 Z751 71),(R u36 Z1727 36),(R u121 Z3150 121),Z4093⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z2164 u122 122),Z3439,(R (R u84 Z1018 84) u116 116)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R u26 Z1312 26) u28 28) u58 58),(R u121 Z2532 121),Z3839⟩,⟨Z561,Z1566,(R (R u56 Z2881 56) u64 64),Z3969⟩,⟨Z796,(R u101 Z1889 101),(R Z3210 u122 122),Z4139⟩,⟨(R Z1072 u69 69),Z2223,Z3528,(R Z1072 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1100 u30 30),(R u124 (R u107 Z2252 107) 124),Z3563⟩,⟨(R u71 Z332 71),Z1360,(R (R (R u114 Z2593 114) u116 116) u122 122),Z3866⟩,⟨(R Z572 u28 28),Z1574,(R u57 Z2921 57),Z3979⟩,⟨(R Z810 u112 112),(R u101 Z1898 101),(R Z3234 u64 64),(R Z810 u112 112)⟩⟩,⟨⟨(R u1 Z43 1),(R u7 Z1149 7),(R u48 Z2332 48),Z3617⟩,⟨(R u65 Z415 65),(R u124 Z1427 124),(R u37 Z2710 37),Z3896⟩,⟨(R Z678 u30 30),Z1603,(R u57 Z3012 57),Z4039⟩,⟨(R u26 Z881 26),(R u37 (R u7 Z1973 7) 37),Z3322,(R u26 Z881 26)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u56 Z1197 56),Z2372,Z3708⟩,⟨(R u26 Z459 26),Z1495,(R u56 Z2768 56),Z3921⟩,⟨(R u7 Z719 7),Z1657,(R u57 Z3118 57),Z4066⟩,⟨(R u84 Z945 84),Z2117,Z3386,(R u84 Z945 84)⟩⟩,⟨⟨Z287,(R u57 Z1248 57),(R (R u48 (R Z2459 u40 40) 48) u64 64),Z3784⟩,⟨(R Z519 u43 43),Z1553,(R u56 Z2813 56),Z3950⟩,⟨(R u48 Z768 48),Z1765,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4102⟩,⟨Z1023,(R u107 Z2197 107),Z3452,Z1023⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1112,Z2276,Z3569⟩,⟨(R u7 Z339 7),(R Z1365 u28 28),Z2616,Z3875⟩,⟨Z595,Z1582,(R u57 Z2925 57),Z4003⟩,⟨(R u1 Z821 1),Z1905,Z3246,(R u1 Z821 1)⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1167 71),(R u48 Z2340 48),Z3651⟩,⟨(R u65 Z424 65),(R u84 Z1437 84),Z2722,Z3902⟩,⟨Z684,(R (R Z1627 u28 28) u30 30),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z4048⟩,⟨(R u114 Z897 114),(R u101 (R u71 Z1999 71) 101),Z3328,(R u114 Z897 114)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u84 Z1209 84),(R Z2376 u112 112),Z3745⟩,⟨Z473,Z1499,(R u114 Z2786 114),Z3935⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1677 1) 37),(R u121 Z3136 121),Z4074⟩,⟨(R u84 Z952 84),(R Z2140 u58 58),Z3424,(R u84 Z952 84)⟩⟩,⟨⟨Z293,(R u121 Z1277 121),(R u57 Z2499 57),Z3827⟩,⟨(R u107 Z538 107),Z1557,Z2850,Z3959⟩,⟨Z775,(R (R u36 Z1839 36) u40 40),Z3188,Z4123⟩,⟨Z1041,(R u107 Z2205 107),Z3491,Z1041⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1125,(R u101 Z2304 101),Z3575⟩,⟨(R u71 Z362 71),Z1388,(R (R Z2641 u116 116) u123 123),Z3879⟩,⟨Z628,Z1586,(R u121 Z2939 121),Z4008⟩,⟨(R u65 Z843 65),(R u101 Z1934 101),(R Z3263 u123 123),(R u65 Z843 65)⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1174 71),(R u48 Z2344 48),Z3656⟩,⟨Z440,Z1447,(R u101 Z2742 101),Z3908⟩,⟨Z702,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u124 (R (R Z3104 u116 116) u122 122) 124),Z4052⟩,⟨(R u114 Z909 114),(R u57 Z2070 57),Z3337,(R u114 Z909 114)⟩⟩,⟨⟨(R u36 Z159 36),Z1222,(R u48 Z2392 48),Z3757⟩,⟨(R Z487 u90 90),Z1534,(R u114 Z2798 114),Z3939⟩,⟨(R u71 Z745 71),(R u101 (R u65 Z1704 65) 101),(R u121 Z3143 121),Z4084⟩,⟨(R u84 Z1002 84),Z2148,Z3434,(R u84 Z1002 84)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u26 Z1296 26),(R u121 (R u114 Z2523 114) 121),Z3831⟩,⟨Z550,Z1562,(R Z2857 u120 120),Z3965⟩,⟨Z779,(R u37 Z1876 37),(R Z3206 u122 122),Z4131⟩,⟨Z1058,(R (R u107 Z2220 107) u123 123),Z3519,Z1058⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1135 7),(R u101 Z2316 101),Z3613⟩,⟨(R u1 Z389 1),(R Z1392 u123 123),(R Z2646 u123 123),Z3883⟩,⟨Z644,Z1594,(R u121 Z2943 121),Z4034⟩,⟨(R u65 Z856 65),(R u101 Z1939 101),(R (R Z3314 u112 112) u120 120),(R u65 Z856 65)⟩⟩,⟨⟨Z88,Z1184,Z2354,Z3666⟩,⟨(R u26 Z452 26),(R Z1471 u30 30),(R u56 Z2755 56),Z3914⟩,⟨(R u7 Z707 7),Z1647,(R u57 Z3111 57),Z4060⟩,⟨Z935,(R u121 Z2096 121),Z3373,Z935⟩⟩,⟨⟨Z266,(R u57 (R u26 Z1239 26) 57),(R Z2432 u112 112),Z3761⟩,⟨Z493,Z1541,(R u56 Z2807 56),Z3945⟩,⟨Z754,(R u114 Z1755 114),Z3158,Z4094⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z2166 u122 122),Z3443,(R (R u84 Z1019 84) u116 116)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R u26 Z1313 26) u30 30) u58 58),(R (R (R u114 Z2588 114) u116 116) u122 122),Z3841⟩,⟨(R Z567 u28 28),Z1568,(R (R u56 (R Z2883 u40 40) 56) u64 64),Z3970⟩,⟨Z798,(R u101 Z1891 101),Z3211,Z4160⟩,⟨(R Z1075 u69 69),(R u48 (R u36 Z2234 36) 48),Z3530,(R Z1075 u69 69)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1102 u30 30),(R u107 Z2253 107),Z3564⟩,⟨(R u71 (R Z333 u69 69) 71),(R Z1362 u28 28),Z2594,Z3868⟩,⟨Z577,Z1579,(R u57 Z2922 57),Z4000⟩,⟨Z811,(R u101 Z1899 101),(R Z3235 u64 64),Z811⟩⟩,⟨⟨(R u1 Z45 1),Z1151,(R u48 Z2333 48),Z3618⟩,⟨(R u65 Z418 65),(R u84 Z1428 84),(R u37 Z2712 37),Z3897⟩,⟨Z679,Z1604,(R u57 Z3014 57),Z4040⟩,⟨(R (R Z887 u20 20) u50 50),(R u37 (R u7 Z1974 7) 37),Z3323,(R (R Z887 u20 20) u50 50)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u56 Z1198 56),Z2373,Z3710⟩,⟨(R u26 Z460 26),Z1496,(R u56 Z2769 56),Z3922⟩,⟨(R u7 Z722 7),Z1658,(R u57 Z3123 57),Z4068⟩,⟨(R u84 Z947 84),Z2124,Z3390,(R u84 Z947 84)⟩⟩,⟨⟨Z288,(R u57 Z1253 57),(R (R u48 (R Z2460 u40 40) 48) u64 64),Z3803⟩,⟨Z525,Z1554,(R u56 Z2815 56),Z3951⟩,⟨Z770,(R Z1791 u43 43),(R (R (R Z3184 u30 30) u58 58) u64 64),Z4114⟩,⟨Z1028,(R u107 Z2198 107),Z3469,Z1028⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1121,(R u37 Z2278 37),Z3570⟩,⟨(R u7 Z340 7),(R Z1366 u28 28),Z2618,Z3876⟩,⟨Z597,Z1583,(R u57 Z2927 57),Z4004⟩,⟨(R u1 Z823 1),(R u37 Z1912 37),(R Z3258 u123 123),(R u1 Z823 1)⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1169 71),(R u48 Z2341 48),Z3652⟩,⟨(R u65 Z427 65),(R u124 (R u84 Z1438 84) 124),(R u101 Z2729 101),Z3905⟩,⟨Z699,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),Z4049⟩,⟨(R u84 Z902 84),(R u101 (R u71 Z2000 71) 101),Z3331,(R u84 Z902 84)⟩⟩,⟨⟨Z141,(R u84 Z1213 84),(R Z2379 u112 112),Z3752⟩,⟨Z479,Z1528,Z2788,Z3936⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1692 65) 101),(R u121 Z3137 121),Z4077⟩,⟨Z969,(R Z2141 u58 58),Z3425,Z969⟩⟩,⟨⟨(R Z296 u69 69),(R u121 Z1279 121),(R u57 Z2503 57),Z3828⟩,⟨Z540,Z1558,(R Z2853 u120 120),Z3961⟩,⟨(R u48 Z776 48),(R (R u36 Z1840 36) u40 40),Z3198,Z4128⟩,⟨(R Z1049 u5 5),(R u107 Z2209 107),Z3500,(R Z1049 u5 5)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1127,(R u101 Z2307 101),Z3589⟩,⟨(R u71 Z366 71),(R Z1389 u123 123),(R (R Z2642 u116 116) u123 123),Z3880⟩,⟨Z631,Z1590,(R u121 Z2940 121),Z4012⟩,⟨(R u65 Z845 65),(R u101 Z1936 101),(R u124 Z3291 124),(R u65 Z845 65)⟩⟩,⟨⟨(R u65 Z70 65),(R u71 Z1175 71),(R u48 Z2345 48),Z3658⟩,⟨(R u26 Z443 26),(R Z1468 u30 30),(R u101 Z2745 101),Z3909⟩,⟨Z703,Z1634,Z3105,Z4054⟩,⟨Z917,(R u57 Z2074 57),Z3339,Z917⟩⟩,⟨⟨(R u84 Z179 84),(R u84 Z1225 84),(R Z2408 u43 43),Z3758⟩,⟨(R Z489 u90 90),Z1535,Z2799,Z3941⟩,⟨(R u71 Z748 71),Z1712,(R u121 Z3144 121),Z4085⟩,⟨(R u84 Z1004 84),Z2152,Z3436,(R u84 Z1004 84)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R u121 Z2525 121),Z3832⟩,⟨Z551,Z1563,(R u56 Z2866 56),Z3966⟩,⟨Z787,(R u37 Z1885 37),(R Z3207 u122 122),Z4135⟩,⟨Z1060,(R (R u107 Z2221 107) u123 123),Z3521,Z1060⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u7 Z1137 7),Z2325,Z3614⟩,⟨(R u1 Z392 1),(R Z1393 u123 123),(R u56 (R u36 Z2653 36) 56),Z3884⟩,⟨(R Z647 u69 69),Z1595,(R u121 Z2944 121),Z4035⟩,⟨Z859,(R u101 Z1941 101),Z3317,Z859⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u56 Z1186 56),Z2361,Z3670⟩,⟨Z453,(R Z1472 u30 30),(R u56 Z2757 56),Z3918⟩,⟨(R u7 Z710 7),Z1653,(R u57 Z3112 57),Z4063⟩,⟨(R Z938 u20 20),(R u121 Z2100 121),Z3382,(R Z938 u20 20)⟩⟩,⟨⟨(R Z269 u5 5),(R u57 (R u26 Z1242 26) 57),(R u48 Z2439 48),Z3762⟩,⟨Z496,Z1542,(R u56 Z2808 56),Z3946⟩,⟨Z758,(R u114 Z1757 114),Z3166,Z4099⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z2167 u122 122),Z3445,(R (R u84 Z1020 84) u116 116)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R u114 Z2589 114) u116 116) u122 122),Z3853⟩,⟨(R Z569 u28 28),Z1569,(R (R u56 (R Z2884 u40 40) 56) u64 64),Z3971⟩,⟨Z801,(R u101 Z1892 101),Z3231,Z4161⟩,⟨Z1076,(R u48 Z2236 48),Z3531,Z1076⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478545 ok2478545)
