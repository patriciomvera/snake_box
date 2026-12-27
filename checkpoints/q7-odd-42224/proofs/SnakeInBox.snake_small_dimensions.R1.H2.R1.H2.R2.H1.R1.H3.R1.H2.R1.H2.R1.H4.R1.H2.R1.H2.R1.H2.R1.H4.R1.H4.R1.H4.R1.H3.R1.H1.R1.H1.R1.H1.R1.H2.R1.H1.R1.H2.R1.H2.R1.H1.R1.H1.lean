import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2486094 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15033491552) (lf 286739) (lf 286739)) (lf 1368201) (lf 7315628109) (lf 62129722662989)) (node (node (lf 1302673) (lf 14228570196) (lf 1302673) (lf 1302673)) (lf 16174686383) (lf 118761551708308) (lf 9445818463007429755056)) (node (node (lf 118209782161559) (lf 15034081376) (lf 118209782161559) (lf 118209782161559)) (lf 139101174472877) (lf 123710025195735) (lf 141304359002361)) (node (lf 12819095703) (lf 117111478853765) (lf 1892455) (lf 3178801))) (node (node (node (lf 2483200005) (lf 116558433779736) (lf 2483200005) (lf 2483200005)) (lf 129204361715875) (lf 1712209) (lf 132507057627309)) (node (node (lf 9731940489) (lf 123157785346106) (lf 9731940489) (lf 9731940489)) (lf 3959840803) (lf 9076770979996205891734) (lf 16712130791)) (node (node (lf 14563877015) (lf 126458065109076) (lf 14563877015) (lf 14563877015)) (lf 106115691405495) (lf 53332622835744) (lf 141303419248833)) (node (lf 123705863954589) (lf 7896134315035445444742) (lf 62129454243941) (lf 3195211))) (node (node (node (lf 1122313) (lf 1695900) (lf 1122313) (lf 1122313)) (lf 8707709976289488486540) (lf 132506252353681) (lf 110620845065368920025317422)) (node (node (lf 3422740499) (lf 131954281152576) (lf 3422740499) (lf 3422740499)) (lf 1581239) (lf 136904298930377) (lf 8523833435)) (node (node (lf 102815008776339) (lf 139653010145376) (lf 102815008776339) (lf 102815008776339)) (lf 7084410014100092207262) (lf 6913040483) (lf 3178761)) (node (lf 2885984291) (lf 110514274869385) (lf 16175145191) (lf 3293533))) (node (node (node (lf 95118293082253) (lf 1695916) (lf 95118293082253) (lf 95118293082253)) (lf 12819226795) (lf 14430134419) (lf 62129856946281)) (node (node (lf 86321931657363) (lf 13422420040) (lf 86321931657363) (lf 86321931657363)) (lf 105016045559963) (lf 68725987057749) (lf 140754468831420)) (node (lf 846764701413179532) (lf 1728707) (lf 59930430971941) (lf 3195163)) (node (lf 15369281669) (lf 1695949) (lf 7315742819) (lf 3342703)))) (node (node (node (node (lf 1335429) (lf 16644104312) (lf 1335429) (lf 1335429)) (lf 1450121) (lf 15906480325) (lf 13429788191944845590604)) (node (node (lf 1433735) (lf 15436529766) (lf 1433735) (lf 1433735)) (lf 16174686381) (lf 1761367) (lf 811091)) (node (node (lf 6715326495144419672198) (lf 15436734566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1135012671898730668) (lf 140202833862815) (lf 141304358969585)) (node (lf 1318945) (lf 125907840311429) (lf 495453140528185382) (lf 3326257))) (node (node (node (lf 10000343173) (lf 126454038577176) (lf 10000343173) (lf 10000343173)) (lf 103915728511147) (lf 53331750363153) (lf 139104127393965)) (node (node (lf 11879456905) (lf 136351925076026) (lf 11879456905) (lf 11879456905)) (lf 12282388627) (lf 119311441764553) (lf 17114783959)) (node (node (lf 14563942553) (lf 139652204838996) (lf 14563942553) (lf 14563942553)) (lf 106115691372719) (lf 123710025179297) (lf 9482770504547611443392)) (node (lf 123705863938201) (lf 44535120453701) (lf 62129454243913) (lf 3342667))) (node (node (node (lf 1188989885118226436) (lf 15302099044) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 3288719403) (lf 1728595) (lf 140203907735787)) (node (node (lf 10403111059) (lf 13423370312) (lf 10403111059) (lf 10403111059)) (lf 2039991) (lf 1794139) (lf 2072701)) (node (node (lf 981886983952621714) (lf 138553766936676) (lf 981886983952621714) (lf 981886983952621714)) (lf 35738356162593) (lf 6913024035) (lf 3162383)) (node (lf 11476983971) (lf 119310502109321) (lf 136905372803301) (lf 3277151))) (node (node (node (lf 112710479093893) (lf 15302230116) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 51132995624981) (lf 62129722499121)) (node (node (lf 117108525703317) (lf 123158724870216) (lf 117108525703317) (lf 117108525703317)) (lf 855787295844221098) (lf 12839492374438441861196) (lf 69827176546398)) (node (lf 6375612447) (lf 42336097181701) (lf 486445941139456036) (lf 3178785)) (node (lf 161631296610338) (lf 1794255) (lf 4501501009324950700074) (lf 10201653272)))) (node (node (node (node (lf 1335443) (lf 11543969816) (lf 1335443) (lf 1335443)) (lf 1342104577880973346) (lf 663631) (lf 139104127639781)) (node (node (lf 927837191354318982) (lf 17047142526) (lf 927837191354318982) (lf 927837191354318982)) (lf 12953460881) (lf 51682885648406) (lf 2023651)) (node (node (lf 18143619768341) (lf 16644694136) (lf 18143619768341) (lf 18143619768341)) (lf 35738356244511) (lf 8265145767599913156766) (lf 141304358772929)) (node (lf 35736342700049) (lf 8412670170696942895236) (lf 131407143297191) (lf 3350935))) (node (node (node (lf 11074183301) (lf 139648178307096) (lf 11074183301) (lf 11074183301)) (lf 95119232770189) (lf 123709085556937) (lf 1957999)) (node (node (lf 14027202705) (lf 109964048269376) (lf 14027202705) (lf 14027202705)) (lf 3422855189) (lf 136904298930391) (lf 16577650871)) (node (node (lf 1270046982769172498) (lf 136353804124246) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 140200686117023) (lf 141302345441441) (lf 3195139)) (node (lf 123705863905425) (lf 44535120437257) (lf 66527500738633) (lf 3162451))) (node (node (node (lf 110511187370117) (lf 16912711804) (lf 110511187370117) (lf 110511187370117)) (lf 4228243499) (lf 6107619411) (lf 140203773485287)) (node (node (lf 1220629) (lf 14362894422) (lf 1220629) (lf 1220629)) (lf 2039961) (lf 4501428942933745877018) (lf 8389607516)) (node (node (lf 88521223348365) (lf 138553901154406) (lf 88521223348365) (lf 88521223348365)) (lf 4362469408) (lf 15369789603) (lf 3293455)) (node (lf 6778298403) (lf 8560262142083443769480) (lf 16712016101) (lf 3178861))) (node (node (node (lf 253969) (lf 16912842876) (lf 253969) (lf 253969)) (lf 62126769446929) (lf 46734747664404) (lf 508967238012370992)) (node (node (lf 954846693886673028) (lf 136352864600136) (lf 954846693886673028) (lf 954846693886673028)) (lf 855786745484361882) (lf 69825498701911) (lf 141304358887647)) (node (lf 6375858207) (lf 55531042021381) (lf 125909316706469) (lf 3309861)) (node (lf 12282355879) (lf 1925339) (lf 16040943787) (lf 12483354682)))) (node (node (node (node (lf 1089541) (lf 13087473688) (lf 1089541) (lf 1089541)) (lf 102815948431523) (lf 1712335) (lf 132507057823949)) (node (node (lf 5435957257) (lf 12482895930) (lf 5435957257) (lf 5435957257)) (lf 1466419) (lf 122609976533143) (lf 1859763)) (node (node (lf 13745371906056) (lf 17047347326) (lf 13745371906056) (lf 13745371906056)) (lf 69823216705583) (lf 53332690051105) (lf 141304224686305)) (node (lf 10625756950164884619280) (lf 1468220762757857351) (lf 9076843046387410583718) (lf 3211591))) (node (node (node (lf 1122439) (lf 12886179904) (lf 1122439) (lf 1122439)) (lf 130303739076749) (lf 132505178579089) (lf 62129856897071)) (node (node (lf 1812111379) (lf 117660629778496) (lf 1812111379) (lf 1812111379)) (lf 3355738132) (lf 136904298930389) (lf 8389615723)) (node (node (lf 120407194837147) (lf 126458870415456) (lf 120407194837147) (lf 120407194837147)) (lf 140200551866543) (lf 1153045214564843680) (lf 3285391)) (node (lf 8265006124671624741008) (lf 468418346611163144) (lf 128108608659657) (lf 3178845))) (node (node (node (lf 13490135177) (lf 12886310976) (lf 13490135177) (lf 13490135177)) (lf 7449600047) (lf 14430150867) (lf 9372026984762365821102)) (node (node (lf 1677893637) (lf 16107724912) (lf 1677893637) (lf 1677893637)) (lf 549473243359494186) (lf 53332555817045) (lf 17181941996)) (node (node (lf 720662262378037388) (lf 139654083887216) (lf 720662262378037388) (lf 720662262378037388)) (lf 17248559265) (lf 8634112179769926238370) (lf 3211543)) (node (lf 15369281699) (lf 745551) (lf 16175145161) (lf 3211631))) (node (node (node (lf 647199) (lf 1597622) (lf 647199) (lf 647199)) (lf 11879702701) (lf 119311307530389) (lf 9445818464107210014896)) (node (node (lf 47830836387863) (lf 14228774996) (lf 47830836387863) (lf 47830836387863)) (lf 103916399599773) (lf 69825364418591) (lf 1153061708850118846)) (node (lf 14966595743) (lf 117111747322053) (lf 8707908163813707907236) (lf 3326247)) (node (lf 127005875364007) (lf 6241787981) (lf 62129722712165) (lf 1105999))))) (node (node (node (node (node (lf 141839281831940) (lf 15301927012) (lf 141839281831940) (lf 141839281831940)) (lf 1908903) (lf 14027432133) (lf 68727060930637)) (node (node (lf 1433745) (lf 14362787926) (lf 1433745) (lf 1433745)) (lf 132504104607919) (lf 972894631594852500) (lf 1007715)) (node (node (lf 100615985488019) (lf 15301640271) (lf 100615985488019) (lf 100615985488019)) (lf 139101174472861) (lf 140202833862875) (lf 141304359002353)) (node (lf 14966579351) (lf 125907571875973) (lf 495453140528414790) (lf 3244337))) (node (node (node (lf 4630683653) (lf 117657945423896) (lf 4630683653) (lf 4630683653)) (lf 129205167022243) (lf 62127843418185) (lf 139104127590605)) (node (node (lf 10805715085) (lf 125356808634426) (lf 10805715085) (lf 10805715085)) (lf 3959840787) (lf 9076798002144061472918) (lf 16712130775)) (node (node (lf 88520954912905) (lf 131955623329876) (lf 88520954912905) (lf 88520954912905)) (lf 106115691405487) (lf 53332488618016) (lf 9482770506747171700960)) (node (lf 123705863954585) (lf 8486430125394151096454) (lf 66527500755045) (lf 3244363))) (node (node (node (lf 40133852209157) (lf 14228357204) (lf 40133852209157) (lf 40133852209157)) (lf 8707709974640019669132) (lf 8855446076609906966728) (lf 110621361578709332567638062)) (node (node (lf 10134659219) (lf 136352327729216) (lf 10134659219) (lf 10134659219)) (lf 12953510041) (lf 123709622395033) (lf 8523833403)) (node (node (lf 120409073868947) (lf 126459138850916) (lf 120409073868947) (lf 120409073868947)) (lf 9371810785588751483038) (lf 7181475939) (lf 3211529)) (node (lf 3422855203) (lf 119311039013063) (lf 136904835915977) (lf 3342685))) (node (node (node (lf 112710479126669) (lf 14228488276) (lf 112710479126669) (lf 112710479126669)) (lf 16040452267) (lf 14698569875) (lf 62129856946257)) (node (node (lf 117108257235091) (lf 13893173320) (lf 117108257235091) (lf 117108257235091)) (lf 105015911211163) (lf 68725987057741) (lf 2089087)) (node (lf 1302559) (lf 1859779) (lf 57731139018789) (lf 3244315)) (node (lf 125905692565637) (lf 1679555) (lf 7315742763) (lf 3252619)))) (node (node (node (node (lf 1597573) (lf 16912539772) (lf 1597573) (lf 1597573)) (lf 1908873) (lf 13758931085) (lf 132507057873125)) (node (node (lf 1433759) (lf 16107618416) (lf 1433759) (lf 1433759)) (lf 106114751766673) (lf 52232641470487) (lf 811059)) (node (node (lf 7895918115861830975622) (lf 16107044943) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1135012671898615964) (lf 140202699612375) (lf 141304358969569)) (node (lf 35736342749209) (lf 125908377182341) (lf 495452590436827174) (lf 3244351))) (node (node (node (lf 13221568645) (lf 131951596797976) (lf 13221568645) (lf 13221568645)) (lf 97318390292621) (lf 62128917192721) (lf 9298240007368016167116)) (node (node (lf 14026940553) (lf 138550948364346) (lf 14026940553) (lf 14026940553)) (lf 12550824099) (lf 136903762043093) (lf 17114783927)) (node (node (lf 7969714099905612644488) (lf 123159664394326) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115691372703) (lf 123710025113761) (lf 9482761497348356702400)) (node (lf 106113677893777) (lf 40136939708425) (lf 66527500755017) (lf 3178833))) (node (node (node (lf 9731907717) (lf 15436316774) (lf 9731907717) (lf 9731907717)) (lf 3288719399) (lf 5839167571) (lf 140203907735783)) (node (node (lf 12013756563) (lf 1597519) (lf 12013756563) (lf 12013756563)) (lf 16711606425) (lf 6376104027) (lf 68727732019293)) (node (node (lf 88521223397525) (lf 139653278580836) (lf 88521223397525) (lf 88521223397525)) (lf 4362584112) (lf 13060772241828668530722) (lf 3211535)) (node (lf 15235113123) (lf 8560262142083443769540) (lf 132506789388489) (lf 3318163))) (node (node (node (lf 112711552835717) (lf 15436447846) (lf 112711552835717) (lf 112711552835717)) (lf 8781505959783715651750) (lf 51132995510293) (lf 508967238281003088)) (node (node (lf 117108257235077) (lf 125357748158536) (lf 117108257235077) (lf 117108257235077)) (lf 855787295844221082) (lf 12839492372788973043788) (lf 69827176546366)) (node (lf 2080595991) (lf 55531042054213) (lf 468429893160960036) (lf 3277089)) (node (lf 11745419427) (lf 1925327) (lf 16040960235) (lf 1278087)))) (node (node (node (node (lf 1597587) (lf 12215058456) (lf 1597587) (lf 1597587)) (lf 1342130966160039970) (lf 647239) (lf 130307900350637)) (node (node (lf 1187857) (lf 105565599039546) (lf 1187857) (lf 1187857)) (lf 16174817457) (lf 47834259308566) (lf 2023635)) (node (node (lf 18143619768329) (lf 16912449615) (lf 18143619768329) (lf 18143619768329)) (lf 69823350956091) (lf 9371954918371161129118) (lf 141304224751857)) (node (lf 53328528744465) (lf 8412670172895966150788) (lf 9076870068535266394310) (lf 3178821))) (node (node (node (lf 13221666949) (lf 1409180) (lf 13221666949) (lf 13221666949)) (lf 130303739125925) (lf 132505178579145) (lf 62129856929895)) (node (node (lf 7674638256168252833928) (lf 12885549120) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 409636) (lf 123709622509721) (lf 2039929)) (node (node (lf 1270064574955216914) (lf 138552827412566) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 105015911309487) (lf 1153045214564909264) (lf 3227907)) (node (lf 123708011454609) (lf 468418346611163204) (lf 66528037642313) (lf 3195219))) (node (node (node (lf 13490004101) (lf 17046929534) (lf 13490004101) (lf 13490004101)) (lf 7449468971) (lf 5839151123) (lf 140203773485231)) (node (node (lf 1677893651) (lf 15033983072) (lf 1677893651) (lf 1677893651)) (lf 136352328237208) (lf 14967070875) (lf 68727664902236)) (node (node (lf 103914654638229) (lf 139653412798566) (lf 103914654638229) (lf 103914654638229)) (lf 12953575613) (lf 15772475619) (lf 3326223)) (node (lf 6778298373) (lf 8560262142083443753096) (lf 15638241481) (lf 3244397))) (node (node (node (lf 385041) (lf 17047060606) (lf 385041) (lf 385041)) (lf 1369129474381430800) (lf 414377900465750036) (lf 508966138500743216)) (node (node (lf 1237015) (lf 138551887888456) (lf 1237015) (lf 1237015)) (lf 106115557187757) (lf 53332690001951) (lf 141304358756543)) (node (lf 10805829787) (lf 11953868503918762827780) (lf 130307766132933) (lf 3211559)) (node (lf 15503581351) (lf 1053962173398220994) (lf 15772442795) (lf 12886007872)))) (node (node (node (node (lf 1409359877) (lf 109961363914776) (lf 1409359877) (lf 1409359877)) (lf 129204227498147) (lf 1695943) (lf 132507057823917)) (node (node (lf 3288604689) (lf 13893058618) (lf 3288604689) (lf 3288604689)) (lf 483379) (lf 9076798002144061571270) (lf 1728691)) (node (node (lf 17593863946248) (lf 117661971955796) (lf 17593863946248) (lf 17593863946248)) (lf 69823216705567) (lf 53332555735073) (lf 141304224686273)) (node (lf 10625756967207516225552) (lf 1468229558850879559) (lf 9076870068535266164902) (lf 3227975))) (node (node (node (lf 1237127) (lf 1597596) (lf 1237127) (lf 1237127)) (lf 6936768500368374268044) (lf 132506252353737) (lf 69826572574767)) (node (node (lf 3422724115) (lf 123158187999296) (lf 3422724115) (lf 3422724115)) (lf 294932) (lf 123709622493337) (lf 8389615707)) (node (node (lf 102814874558611) (lf 131956428636256) (lf 102814874558611) (lf 102814874558611)) (lf 140200551866527) (lf 9445746397715736690848) (lf 3293443)) (node (lf 8265006124671490523280) (lf 468418346611146760) (lf 15638257893) (lf 3195229))) (node (node (node (lf 7379382255801213173892) (lf 1597612) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12819243183) (lf 14698586323) (lf 9372026984762097385646)) (node (node (lf 5704458261) (lf 16644595832) (lf 5704458261) (lf 5704458261)) (lf 549473243359494170) (lf 68725987057755) (lf 140754468831420)) (node (node (lf 846764701413228692) (lf 138555109113976) (lf 846764701413228692) (lf 846764701413228692)) (lf 9445602264933595480224) (lf 1876069) (lf 3227927)) (node (lf 125905692565667) (lf 876623) (lf 16712016073) (lf 3244399))) (node (node (node (lf 647215) (lf 13423263816) (lf 647215) (lf 647215)) (lf 106114751783085) (lf 117112149942421) (lf 8892402629997261095088)) (node (node (lf 1252017190694215698) (lf 14362001487) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 139100906021037) (lf 105784551419033653416149022) (lf 1153061708849987774)) (node (lf 10671579287) (lf 125907840344261) (lf 1044961022799544484) (lf 3162411)) (node (lf 8486322024707295297670) (lf 7315529805) (lf 68727060930667) (lf 1695879))))) (node (node (node (node (node (lf 1106053) (lf 15436144742) (lf 1106053) (lf 1106053)) (lf 1351817) (lf 15906513101) (lf 68726792429645)) (node (node (lf 1695889) (lf 15033876576) (lf 1695889) (lf 1695889)) (lf 12953460909) (lf 117112082825364) (lf 1007699)) (node (node (lf 118209782145171) (lf 15302516836) (lf 118209782145171) (lf 118209782145171)) (lf 139100905906333) (lf 140202833862871) (lf 141304359002337)) (node (lf 14966841503) (lf 125908377247941) (lf 495453140528414758) (lf 3260721))) (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (lf 1053937981860438178) (lf 62128917192781) (lf 139104127590573)) (node (node (lf 14026940557) (lf 126456320278586) (lf 14026940557) (lf 14026940557)) (lf 12550856883) (lf 9076798001593970114710) (lf 16712130743)) (node (node (lf 10805780629) (lf 136353669906516) (lf 10805780629) (lf 10805780629)) (lf 106115691405471) (lf 123710025179345) (lf 9482770506747171700928)) (node (lf 88521223381137) (lf 8486466157489704943750) (lf 57731273498697) (lf 3260747))) (node (node (node (lf 40133852274697) (lf 14362574934) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488437388) (lf 8265082710607389065360) (lf 110621361574202983892762670)) (node (node (lf 10403094675) (lf 138551351017536) (lf 10403094675) (lf 10403094675)) (lf 16711688375) (lf 9150562459341049888920) (lf 8255266875)) (node (node (lf 837756402579759250) (lf 131956697071716) (lf 837756402579759250) (lf 837756402579759250)) (lf 9371810785588483047582) (lf 6778806307) (lf 3227913)) (node (lf 6644080675) (lf 119311039013061) (lf 16712016103) (lf 3211615))) (node (node (node (lf 112711552868493) (lf 14362706006) (lf 112711552868493) (lf 112711552868493)) (lf 12819226791) (lf 8043744303020015894674) (lf 62129856946225)) (node (node (lf 117108525670547) (lf 116561655005256) (lf 117108525670547) (lf 117108525670547)) (lf 102816351084699) (lf 68725718556749) (lf 69827243663455)) (node (lf 2214846491) (lf 1613893) (lf 59930162274341) (lf 3277083)) (node (lf 1026915284114751620) (lf 1794253) (lf 7449960547) (lf 3187075)))) (node (node (node (node (lf 1204359) (lf 17046757502) (lf 1204359) (lf 1204359)) (lf 1044931881714614408) (lf 1062963875027648652) (lf 139104396091627)) (node (node (lf 1695903) (lf 16644489336) (lf 1695903) (lf 1695903)) (lf 132504104607917) (lf 52232641372183) (lf 679987)) (node (node (lf 7896026205551489900678) (lf 16107823216) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 1564735) (lf 140202699612319) (lf 141304358904033)) (node (lf 53328528793625) (lf 7822338331541218279556) (lf 131407277777123) (lf 3277119))) (node (node (node (lf 10000375941) (lf 136349643374616) (lf 10000375941) (lf 10000375941)) (lf 130304007577771) (lf 101553310987325458780586000) (lf 8855504637150434525356)) (node (node (lf 11879587985) (lf 139650460008506) (lf 11879587985) (lf 11879587985)) (lf 12550824083) (lf 119311441764505) (lf 16577781975)) (node (node (lf 1269787) (lf 126458199326806) (lf 1269787) (lf 1269787)) (lf 140200686117047) (lf 141302345490593) (lf 3162371)) (node (lf 123705863938193) (lf 57729259986953) (lf 66528037642341) (lf 3244369))) (node (node (node (lf 110510650499205) (lf 16107405424) (lf 110510650499205) (lf 110510650499205)) (lf 4228259887) (lf 6107603027) (lf 132507192058031)) (node (node (lf 14161240211) (lf 1695939) (lf 14161240211) (lf 14161240211)) (lf 1581209) (lf 6241869907) (lf 68727664902236)) (node (node (lf 88521223397517) (lf 131956831289446) (lf 88521223397517) (lf 88521223397517)) (lf 4362584096) (lf 15504023779) (lf 3244303)) (node (lf 8338730055520019054755) (lf 7969930299079227113608) (lf 16175145189) (lf 3342687))) (node (node (node (lf 112711552966797) (lf 16107536496) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 50583239802948) (lf 508967238281003056)) (node (node (lf 117108525670533) (lf 126457259802696) (lf 117108525670533) (lf 117108525670533)) (lf 855787295844155546) (lf 1826911) (lf 69827176415294)) (node (lf 4228112407) (lf 55530236715013) (lf 486445941139210276) (lf 3178789)) (node (lf 12282290339) (lf 1794243) (lf 15906726059) (lf 1409159)))) (node (node (node (node (lf 1597603) (lf 102264782405656) (lf 1597603) (lf 1597603)) (lf 96218878664867) (lf 778319) (lf 139104127639725)) (node (node (lf 2214731785) (lf 13087752250) (lf 2214731785) (lf 2214731785)) (lf 16174686353) (lf 51682885550102) (lf 2023603)) (node (node (lf 18143619751945) (lf 16913129596) (lf 18143619751945) (lf 18143619751945)) (lf 69823350956079) (lf 1843297) (lf 141304224751841)) (node (lf 53330676293657) (lf 1630279) (lf 9076870068535266394278) (lf 3195205))) (node (node (node (lf 13221798021) (lf 1491100) (lf 13221798021) (lf 13221798021)) (lf 130303739125901) (lf 114912724066449) (lf 69826572574827)) (node (node (lf 1204243) (lf 13893107776) (lf 1204243) (lf 1204243)) (lf 409620) (lf 119311441666201) (lf 1153058410315186392)) (node (node (lf 87421711769747) (lf 139652339056726) (lf 87421711769747) (lf 87421711769747)) (lf 105015911309471) (lf 1013431976446263456) (lf 3252619)) (node (lf 7084274890716363292816) (lf 360328107062231048) (lf 132506789404901) (lf 3227987))) (node (node (node (lf 10268844169) (lf 1491116) (lf 10268844169) (lf 10268844169)) (lf 4228243495) (lf 6107586579) (lf 140203773452463)) (node (node (lf 46730922074131) (lf 15302418532) (lf 46730922074131) (lf 46730922074131)) (lf 1531963) (lf 14698569883) (lf 8389492828)) (node (node (lf 103914386137229) (lf 136355548954736) (lf 103914386137229) (lf 103914386137229)) (lf 12953575585) (lf 15504007331) (lf 3178773)) (node (lf 1315106069256880132) (lf 647245) (lf 136905372803273) (lf 3309933))) (node (node (node (lf 647185) (lf 12483739706) (lf 647185) (lf 647185)) (lf 1369155862660497424) (lf 50583239688212) (lf 141303419314353)) (node (node (lf 17044108140563) (lf 139651399532616) (lf 17044108140563) (lf 17044108140563)) (lf 106115557187741) (lf 69825498701855) (lf 140203773386943)) (node (lf 10805829783) (lf 11953940561512800755716) (lf 1062977070778040516) (lf 3227943)) (node (lf 15503646887) (lf 1679437) (lf 1071986469458690218) (lf 1597575)))) (node (node (node (node (lf 2483101701) (lf 10201194520) (lf 2483101701) (lf 2483101701)) (lf 129205167038635) (lf 1827023) (lf 139104396091597)) (node (node (lf 5436088337) (lf 116560715481146) (lf 5436088337) (lf 5436088337)) (lf 417827) (lf 8191327264458147414166) (lf 135255098540210)) (node (node (lf 17593863929864) (lf 123159530176596) (lf 17593863929864) (lf 17593863929864)) (lf 11732417495893935505438) (lf 53332622934096) (lf 141304224555201)) (node (lf 88521357631641) (lf 1468229559387799623) (lf 9076870067985174806694) (lf 3342663))) (node (node (node (lf 1368199) (lf 13423050824) (lf 1368199) (lf 1368199)) (lf 8707709976289488486564) (lf 123709085524113) (lf 69826438324327)) (node (node (lf 5570207763) (lf 125357211287616) (lf 5570207763) (lf 5570207763)) (lf 16577454263) (lf 136903762026697) (lf 8389615675)) (node (node (lf 120407060603027) (lf 136354475212896) (lf 120407060603027) (lf 120407060603027)) (lf 140200551833775) (lf 1153045214162190496) (lf 3326211)) (node (lf 1335331) (lf 114912455614661) (lf 136905372803303) (lf 3244381))) (node (node (node (lf 86321394720901) (lf 13423181896) (lf 86321394720901) (lf 86321394720901)) (lf 16040468655) (lf 14295916691) (lf 9372022478413690945710)) (node (node (lf 5704425477) (lf 16913031292) (lf 5704425477) (lf 5704425477)) (lf 549473243359428634) (lf 68725718605909) (lf 17181941948)) (node (node (lf 846764701413228684) (lf 139654620758136) (lf 846764701413228684) (lf 846764701413228684)) (lf 1614019) (lf 59930162520101) (lf 3277079)) (node (lf 11611185285) (lf 876635) (lf 1925227) (lf 3285391))) (node (node (node (lf 1216014783430770704) (lf 1491023) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 132503030849709) (lf 119311307415701) (lf 9445818464107209818288)) (node (node (lf 1252047977422446610) (lf 14362992726) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 139100906021021) (lf 105785658228184424664121374) (lf 1153061708313116862)) (node (lf 12819095707) (lf 112713432342661) (lf 1062975421309026468) (lf 3195179)) (node (lf 1368229) (lf 6241755205) (lf 68726792478821) (lf 14228185172))))) (node (node (node (node (node (lf 1204357) (lf 16107233392) (lf 1204357) (lf 1204357)) (lf 1908901) (lf 14027432077) (lf 13429734148749317144652)) (node (node (lf 1302663) (lf 15302312036) (lf 1302663) (lf 1302663)) (lf 11879686289) (lf 118761551593620) (lf 1007667)) (node (node (lf 118209782210711) (lf 15435874383) (lf 118209782210711) (lf 118209782210711)) (lf 864795044787617948) (lf 123710025162911) (lf 141304359002305)) (node (lf 8191210140627843104918) (lf 117111747289221) (lf 468430992672604198) (lf 3309873))) (node (node (node (lf 9463472261) (lf 125354526933016) (lf 9463472261) (lf 9463472261)) (lf 1053944579064422562) (lf 62128917192777) (lf 130307497500845)) (node (node (lf 10805715081) (lf 131953878499386) (lf 10805715081) (lf 10805715081)) (lf 12282388643) (lf 123709622509781) (lf 17114783975)) (node (node (lf 10268876937) (lf 138552693194836) (lf 10268876937) (lf 10268876937)) (lf 140200686117051) (lf 141302345490649) (lf 9482770506747171569856)) (node (lf 106113677893785) (lf 1646665) (lf 66528037642343) (lf 3293515))) (node (node (node (lf 1188963496839159812) (lf 15033663584) (lf 1188963496839159812) (lf 1188963496839159812)) (lf 1433647) (lf 8855378520966094717072) (lf 132507192090855)) (node (node (lf 12013707411) (lf 139650862661696) (lf 12013707411) (lf 12013707411)) (lf 1499289) (lf 9150593986187843141784) (lf 8255135803)) (node (node (lf 981871590655615122) (lf 136354743648356) (lf 981871590655615122) (lf 981871590655615122)) (lf 1581121) (lf 7181492323) (lf 3326217)) (node (lf 11476967587) (lf 128107668906181) (lf 15638257865) (lf 3244383))) (node (node (node (lf 95118293049477) (lf 15033794656) (lf 95118293049477) (lf 95118293049477)) (lf 16040452263) (lf 1744981) (lf 62129722695729)) (node (node (lf 86321931657349) (lf 117661166649416) (lf 86321931657349) (lf 86321931657349)) (lf 7010609527555859234970) (lf 12839366271999406669900) (lf 69826438225983)) (node (lf 4228128799) (lf 55530505183301) (lf 486445941139456068) (lf 3326235)) (node (lf 1368103) (lf 1925325) (lf 7449960491) (lf 3219847)))) (node (node (node (node (lf 1335431) (lf 10470227992) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 1695823) (lf 132507057873069)) (node (node (lf 1695919) (lf 16912924796) (lf 1695919) (lf 1695919)) (lf 132503030833297) (lf 51682885648454) (lf 67076786634802)) (node (node (lf 1253401) (lf 16643981391) (lf 1253401) (lf 1253401)) (lf 35738356244527) (lf 140202699579551) (lf 141304358904001)) (node (lf 53330676293663) (lf 8412634141899923931268) (lf 131407277777095) (lf 3326271))) (node (node (node (lf 13221601413) (lf 138548666662936) (lf 13221601413) (lf 13221601413)) (lf 103915460059301) (lf 101553901283135817486237712) (lf 9298240007368015970476)) (node (node (lf 14027071633) (lf 13087801408) (lf 14027071633) (lf 14027071633)) (lf 837769598262853778) (lf 123709622509769) (lf 16577781943)) (node (node (lf 50031738707987) (lf 131955757547606) (lf 50031738707987) (lf 50031738707987)) (lf 140200686117039) (lf 123709622460577) (lf 3187075)) (node (lf 123708011454621) (lf 57729796874309) (lf 62129454227529) (lf 3342673))) (node (node (node (lf 10268778629) (lf 16644276344) (lf 10268778629) (lf 10268778629)) (lf 7449485359) (lf 5704933395) (lf 140203907735727)) (node (node (lf 7748434236364146507923) (lf 14228676692) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 2040001) (lf 6241869851) (lf 8389607532)) (node (node (lf 86322065875085) (lf 136354877866086) (lf 86322065875085) (lf 86322065875085)) (lf 35738289045536) (lf 15772459235) (lf 3260687)) (node (lf 1351717) (lf 8560262138234951729288) (lf 136904835899593) (lf 3309923))) (node (node (node (lf 918828891648401540) (lf 16644407416) (lf 918828891648401540) (lf 918828891648401540)) (lf 62126769446959) (lf 50583239802900) (lf 508967238280806448)) (node (node (lf 702645114753925252) (lf 131954818023496) (lf 702645114753925252) (lf 702645114753925252)) (lf 846779546229620890) (lf 69825498701915) (lf 69826371108926)) (node (lf 6375596055) (lf 55531042086981) (lf 130307497681093) (lf 3227941)) (node (lf 15503515811) (lf 1925315) (lf 16040943843) (lf 1491079)))) (node (node (node (node (lf 873787397950718084) (lf 105563317338136) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082665643) (lf 909391) (lf 139104396091621)) (node (node (lf 3288473609) (lf 109963645616186) (lf 3288473609) (lf 3288473609)) (lf 132504104607889) (lf 122610110881943) (lf 1859795)) (node (node (lf 17593863946260) (lf 17046683727) (lf 17593863946260) (lf 17593863946260)) (lf 69823350956063) (lf 53332690051153) (lf 141304224751809)) (node (lf 53330676293649) (lf 56630687899719) (lf 8781695141208057757862) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 12483526714) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 130304007577741) (lf 132506252353741) (lf 69826572574823)) (node (node (lf 1543675923) (lf 116561118134336) (lf 1543675923) (lf 1543675923)) (lf 3355738132) (lf 123709622493385) (lf 8523849851)) (node (node (lf 102815008792731) (lf 125359358771296) (lf 102815008792731) (lf 102815008792731)) (lf 140200551866551) (lf 1153045214564909216) (lf 3260675)) (node (lf 8265006124671624773784) (lf 468414498119122952) (lf 136904835916005) (lf 3277139))) (node (node (node (lf 13490069641) (lf 12483657786) (lf 13490069641) (lf 13490069641)) (lf 7449468967) (lf 12470404365078758055954) (lf 8855513644349823500462)) (node (node (lf 5704425491) (lf 15436636262) (lf 5704425491) (lf 5704425491)) (lf 279255615845777434) (lf 122060489244826) (lf 141304224653501)) (node (node (lf 6936696433977169445004) (lf 138554572243056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 12953559201) (lf 15772442787) (lf 3227925)) (node (lf 11611185315) (lf 745549) (lf 16712081641) (lf 3342701))) (node (node (node (lf 385055) (lf 12886392896) (lf 385055) (lf 385055)) (lf 11216124835161333678096) (lf 119311307530437) (lf 9445818464107210014928)) (node (node (lf 47830433718291) (lf 14227767375) (lf 47830433718291) (lf 47830433718291)) (lf 139101174472891) (lf 69825364451415) (lf 1153061708850118878)) (node (lf 12819112095) (lf 11953940565911115702276) (lf 1062977070778040484) (lf 3309863)) (node (lf 127005875298467) (lf 5436448837) (lf 1941613) (lf 13422878792)))) (node (node (node (node (lf 4630585349) (lf 13892780056) (lf 4630585349) (lf 4630585349)) (lf 102816082649251) (lf 1958095) (lf 139104396091565)) (node (node (lf 5436219409) (lf 117660227125306) (lf 5436219409) (lf 5436219409)) (lf 417811) (lf 9076798002144061571222) (lf 17114800375)) (node (node (lf 88520954929301) (lf 125358553464916) (lf 88520954929301) (lf 88520954929301)) (lf 11732696719070832476190) (lf 53332622934048) (lf 141303956250849)) (node (lf 106113677910173) (lf 127008023060679) (lf 1908841) (lf 3162443))) (node (node (node (lf 1630343) (lf 1278031) (lf 1630343) (lf 1630343)) (lf 8707655931444491223180) (lf 132505178546321) (lf 69826438291503)) (node (node (lf 1812127763) (lf 126456722931776) (lf 1812127763) (lf 1812127763)) (lf 9076653868811560468630) (lf 119311307448473) (lf 8523833451)) (node (node (lf 120409073885339) (lf 138553498501216) (lf 120409073885339) (lf 120409073885339)) (lf 140200551833759) (lf 1859683) (lf 3350935)) (node (lf 2617548835) (lf 119310502125765) (lf 132506789404873) (lf 3277149))) (node (node (node (lf 95117487743109) (lf 1409103) (lf 95117487743109) (lf 95117487743109)) (lf 11745452199) (lf 14698602707) (lf 1974385)) (node (node (lf 10182981044251920580612) (lf 17047249022) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 549471593488007194) (lf 53332555767885) (lf 16980476092)) (node (node (lf 846763051944411276) (lf 139654889193596) (lf 846763051944411276) (lf 846763051944411276)) (lf 1630403) (lf 55531981545509) (lf 3326231)) (node (lf 15369347237) (lf 1486246157188972620) (lf 7449976939) (lf 3309935))) (node (node (node (lf 1187975) (lf 1695926) (lf 1187975) (lf 1187975)) (lf 12953460911) (lf 118761551708356) (lf 9445818464106941382832)) (node (node (lf 118207768879251) (lf 15033172047) (lf 118207768879251) (lf 118207768879251)) (lf 106115557073053) (lf 105785658223678075989245982) (lf 1148553160883421374)) (node (lf 14966579355) (lf 125908377215173) (lf 1062977070777794724) (lf 3309867)) (node (lf 1450151) (lf 7315497029) (lf 68727060930661) (lf 14362402902))))))
set_option maxRecDepth 524288 in
private def p2486094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2cee3a487e50ed12ce630d81df0afd2cde32886f88947107420c853a893b127434984a2966b1ab41cf84a295032a0403e474f8fba1d3a599c48d0b0d26364c68244966327cc43a4b2f80c2055a596c6210cf92cae06d880e87270d741c94b2985e62c9e193835a944700ec01c87eb14461fa2592c5bf0c9619fa591c05701652c86324860f0cf92c7e34286cc963b03fc24f4a0183be28022bcc1df0a9a15e258dc5a70b6623b2195c0f309210ca6195832901210a46160881684ff0a4413f4b19867a0cfc0484b17887a14ea02ac05501652c562e68b138c162c462a78576961f0a9417a82ea961b1b44585c68508d92c262258492960f109c3394b0583e619542ca4b038b9615d2580c6b70da12bb62a68aec8fe31fc40484aff8d221aac2bb888695fb290415a4afb8a9a153c32e4af98be2089257bc1d7043208ea57ac21903992bce35b86ec95e301840d2816095df1f9439680028f2f1f8c3cb47458fc61d12576c6a70c96164a575c61d0db12b2e56582b495d312142438459098d1ea63d483de95cf17dc36f4ae581b60ad2100c201057d2b8e22c84a909012b8625b848695bf036c08e4add8bfe1b5256dc36b08e12b6602c83ce95af151c2a4897895ab13842374ad38d0a11ba568c36b15612b3e21383ba959b0adc565c68d08dd2b261cb8586958f0a2c13d809092d309cc4b4807c958b171435a474b8e9601f2561c397158315042c14abf952a121255ec17f0291170e2e186b4957718a45484ab9880a1b8255bc44b08dd2ad62da85769567109c29147a38f460f7a558c5410acd2abe06d8195022d2a360648a8c939f273c2b54aad86d62752555c95d15530b244484aa783be15da552c4c10b9e1ad2551c0db08e12a861608890953f0b1c4484a9d8b9a15da54dc98911592a6631486e0952f0a6c54ac0d105692a4e1c2857c8f4b1efc39cc3df0e721e92548c06d04892a3e12f81c9044d2a360bd814895170e0c2bd424385f608741214a6b8a9a16ec535499583462652544c54d0d5a0e7c2dc8598950f1a0c3674a8581b60aea541c07d063e2a063a787dd0f1929fe2ff86ce94fb02b404847558006037c39687e50ea929ee1c2847e94f3116c2424a778a9a0dfc2dc857a94eb20f42d9884c94e707841c5857a94e3140422f849a94df06241a64a6d88b611fa535c1d90aed0a06140809094d3182c2a7857494cf03ac2414a658aaa07bc2cc405180a20e041e74a638c9607d42ca4297852e0a0c048479f815a0974048472f8e5e1e7c1ef4a6182020e7c2504a5f8c6e13c43774a5d8a8215a252dc7e70e612966138842b0ce5295e1d285c70741295617584d30dfd294e35b86ce837717ac32c826904c60ba20dbc1b7010206ea2f2c5df0bca159a528c17f09a6144a527c44b092129361db80990765292e06d80a1856a1a342384027841a0b1c01380a100b5292636182d8948f1a1c3764a458c9e0a0433f4a238986288a521c71913b5290634386d0947f28cc0488a3d826e0cd41754a33842e28ca514c217145128ee1bf8574947303942424a378c6e19aa51ac7a107bd28ce19982e894631c0436e4a2f86720cec0484a2d8e0a28ae28286a90df528a609b8090944f08641774a2588b21202511c1a902550c961918324944313c43764a1f82e6281e17582ef02ee281a50ec2790121286e17e86dc9433175435a4a178d2e120250ac4310a79284e18186dc942306a421d84c30a79283e423885110a6283638286dc941713842914a09855a0aac00b4a0784c20242502c54d0ae9280e3128576940315342bd49ff8512187c34049fd812e0d424fdc5330a7a05e40da49f988121b624fbc64b0df127d61cf86ad094127ce35e86d093e31a1436849ef8d421a8c1d249ed8d2215da4f5c37f0af527a60f5820c93cf15042d1856a93cb0cb435586f893c7005c4f0c35d06be0f3a192c3250121277e12d8177012127760ec857a84ff09fc04849db8c3e1b6a4ecc45b0901275e1e883cf08060e4a4dec6970aa226f424149d5889611c24e9c1df041927463ac87618fce1d824e7c68908e127364e68285051223024e6c859052621b24e5c6250db527260ef85d304191df63f3877c938f1a5c2bd48cf919e005a4e2c43b07a1270e1bf85750d2e11fa4e0c7fd11f202424dfc43b0a7926f60718016937711740674895912a1fc400b49b98e0a22ea4d4c9a911d526de35085b70d6926d60bf8146936701f41ef874b0fce1e824d8c69708ee15ea4d7c5c90d6926b625c84809357116425049a98b9a23ba4d3c5d10aed26962a685bb0b29268e0bd80c902112686278851e933f116424f499d88b61a724cdc45909352666071845d0901265e163887a932b06c404849938082046a4c8c07d00921d243f287408ea70184122473f80fa1cfc3a9498f839207ea4c6c5f70da5262e2e4861b0aed262614d82b4838f091412081c7044d261e0ca834c930b110429c498388c61a724c0c00300fa1cc43f3874a8e6b000c399c7350e6525fe14d82b292fb0b2443d497b865a0cdc183497980060f7c39987e30f4525de2fb86ce92eb110414a867e8e7b000c39f873c92e702ac10649718d7a1b3a4b7c2890cf125b604d896b80fa09d44b4c7490fca1e024b3c2f905c609024b2c1ad034202421f7c3ef002d258e1bf847e92c325844a185a7128925862d685a31299) (ReplayFast.packedGroup 6 0xbc25c6c2ad05560fb2587c13f161d2e2e14e829f0e692e26205848496fb10242424a57854a0cdc174498f809602ca13dc2f304f60a2c4c74a358a861a3a50fc4ef09e21ea439c87510e7a27be2a2868e93c30ab44dd498f864a024446fc13705d9237615582ee91b71a6c24245978b2e1a442cd48d982860fb246bc8f90432087400588d580261faa469c69b055623461ae8484919f085c10c87b70121233657787350eda1e8c30281d485071c3c14148af810e278200bc807002d21e640088ae90b7202c43c48198fd2206241dc80910b51ff63f7883a8fcf1fcc3f347eb8ffa233a3f2c7ff0fc91f8e40287e28fbb1fac3ee47cf90061f3a3e5c80d0f951f063f687c08f771fdc3dd48cb8836295a1f9c7fb07e51e463fc879086bf00fc1af48c9883627ba3fac03d131d0e9620d83a48743106c1d043a388360e8a3dbc7fb0f6d0e76209839c8737104c1cd439988260e621f9c7f507e5005600a83f28017002c1f9401380260fca00bc8d9002d22be469801690f3237400b48199032005a42dc8db002d20ee43c80168fcf22bc00b47e591a2005a3f1c8d7002d1f7641d80168f9f235400b47cb91be005a3e0c85b002d1eee46480168f6f233400b47919196005a1f6c3ed002d0d7e1af801686c30d8400b43e387c6005a1aec35d002d0d8e1b180168f1f1e443c747898f221e223bcc7910ef11d9e3c887668ebf1e443af47478f221d1a1efc7cb07bd01f63e5807c80071f2c00147b58f961f0239bc7dd0e6d115e3f184568eeb1f8c3ba476f8fc61dba3adc7e30eb51d5e3f187568f371f8c3cd474d8fce1d323d9c7e714691cc63f387308f631f9c3dd47958fce1e523d3c7e50f4d1d263f287488ef71f943bd454b8f9e152a22bc7b508ad1e9e3d884568ea31edc22b474d8f66115a1efc7a707bd01f63a8807c8e931d2403e473b8e9a01f2001c73b00051cde39b800285072df414147a1882e1e820ddc41f037527860468a1e937b0d8c4de49d793c2275a5bec28d16f92c3e1908b0e960b1a9c58245798b7615e25c3c45b09ad014625f8050848718541214a5d8b46297252bc35f14ad28ce1528a328c87105c321442f882210ba320c4170c81191620b864489ff105427f44fb882a13ea27ec41509f910b6208842c95f7107c57d4b85866e2dea3cfc41f0f3d27be1af89ee871b0d741c6405b8072016a223c419088d111620c844488871064221410b8076042a084c03b0211043601d810c931f097c4c74657883e195a0fdc03d03f5144e20e851288cb0d84232438f86ba0e3a1c8c35d0721196620f86588cb7107c32d455986c61562288c41d0a210e961af83a487430d7c1d0465d883e19721d1c35f07452be61318af894a3107452849a38076268a5bac41d08322dd25c1c43d01212e062a0858485cf2b4c36840f185ce0b04078883496ff1ab41cf859295b30e7c56c474f8e9e01f252dc00314b61d625bec70f16512dee35586fe95032a0418e40f181e20b0417340f190fe03c25afc6910af903c65af80f1102621d4514c0db13111e162a685768e631cc400140f196be0b9c17f84670f0a21e451480f103ba075c118801702760bb25bccb5b10e91e1617f878506492dde2fb823c96eb14d44804b71843608f25b7c6310b092db627086cc96bf0b341734a3f86d60eca4c6c4e115990b9e41c898d05ce21dc3f988b5147e224c5ad88bb04f2259251fc0ad143b0a9417c8a3e93bf02b44ef498d907226345b78892931b22bc4c688b505f21fcc1738b5f02ba04dc1438a1c96c315440e6498d931a0b9c43b87f3116a2d841438b1896c3224c45988c716da2c024c6c2e704b621dc3f988b5066a1d8a173cb6b102e036c5b9883905ce21dc3f988b5054a0be44c684e1117606b451f4a098d1615a24c6c87716d6205c41c898d16a60be415282e70fe622d44578b47039e28245b0823b04320bac09f813b02960fcc00b8409006e029c51f498d96d6205c06d8b7305ce05dc5b58817107221dc3f988b5066e0ccc17c88c70122259435b80a3117613845a381cf13190b9e5b5881701b621dc3f988b5115e119c41c8b7116e60a9417c8b53145203c4036823107e604fc1734a2994122d845144b7196d6205c06d88770fe622d42338b7116e726244494b7186660cd417c80910f0b01843c280f182c20574018813b01e11cb600181d50e5a1f943b64b6f93e622cc5b6c4e509ba0a6c15a80dd01ae11a435e829b0d1e1b3c15981c50bc225e25b5c2c710ed2da62b4868b056d2d9e282843b095e14ca5b0c2f916c128a617c8a2902c2057411d813f027617b407883f3005210140594a0985f208f4122821900ce005c5048b6582760baa5afc2f90456019c5af427d851e09f40484b6384320ba25b0c067046a2d7e50482e894530be40ae8a2904752d7610d81cc96b713844f94763850e0242399c13300061ccc3b147a187be19043d087e70fb12d66261843b0a691e1617c815d05c608ea3b5c7850fba1daa5abc03b007a203435582be96ab040424e47f191361fc25a9c2a516a30be45a64b4f854a2d3610e82e89697192437c4b498d6e1b4a5a3c0db15992c9e30d857e85070bd41418b26968b1a541744b4389f213dc4d94283864e0bd4141870f052e04dc17682eb0d2a0aac57c86f896830b344094b3f8e1e192c33c4b3b967601f259ec6a90dfd)) (q (ReplayFast.packedGroup 6 0x242691c4a913352a9e2a6861b154d348604b80990ce5347e00f837695db16d45764cf599ea1b3a68ec5050e1a1bda68dc64b0d4e1bdc0c286f89a33026404a85209a2f04e426b4b1f963e11b268ac2c910e9344e0df82b29a23116425584808d3f1a7c38586b49a1f17fc5294d0d89c2339a4f8c4e113e22b52685c08300b534260e882b2973f09c43018b9e9a0f0e5c24a4d058f8a13f2679c4db09c61eca0c0ccf305690426282849b093a118408481810df51bc61cf86f09a0714fc2b34d0188b212ac3518cff99921202638c71f18e133f626d86bb0da133ee2718cf98c061b5267bc6d10d9e100426d87a2974f1a845d34cf58d06159a679c0d1090133c615d82b319df03645c54a19897a2862676c74b0e761cc45c580d3056933ae50482b299d31b4c2b34ce794822b92672c1cf0575338e27b8bf299c30c5418b89b299bb17ec66e4cdf84de2e7c4d98cdd8d721b3a66dc63b0c6a26ca66cc44b01b62b5251bc4270b5228da66bc1dd00ce091411d85ed044d332e665885699ab02dc07d4cd38b520e5c1dc4cd18b4218dc5604ac38c6e2b0a667c3510ce6064421646d38d061b4a666c3650acd332e0ed81e311293326250849b0306030c0844cc7978a1a0c2c14cb197a232c42ba4cc5884e1482661c27106a132ee35f8cba99831e743cd873f17be18ec3774bf58896123a2fcc5f917e932fe1b68b8a997b116423f4cbb8d8226ca65cc6890b0532de2a9869c996b1b043744bb78702299a215c42b176d32ce340867704ba2bea658c035071932be1cb8582995b1c546384cab8c2e1b6a654c7150db92b163508ac4994f076c0f183ee994b15342cc4ca38d361202650c4bf0905327e43a86bd111d327617882e905ea051a64dc18f0699326635184ab1335097e219840c8393097c0e44c9783a60ada5b2c5d510b62d8e1558b628bab0ab45b241c983920892140c295050116f638f86b50b7a17541d14c958592223a649c3990f361e8a648c5f912f1323e0df8584991b05d40844c8b88760f4a644c47f190f1204642c033071d2e0e29b853d0a122e0a641c5030a6d3206228845312f131fe11181cc98fb0a9c154835c965b0a3c21c8b2c98f70dfc63b857a98f314144cd4b4b8e1a0cdc3558b4a98ef1a5c2414c75851a0bfc1ad4c7389e21ba2638c6a309621ad2637c5670d1211b2636c71f0876130429e4c6b85b20b6c2f181330ece1ea2634c4dd0da1319e082846113e9282e21581931415319618686fc98c71384368475391fe26ca145c28b0ea5113e227847093df01840b04165862205941a642a1854227ba151c2a3089e1a3a0b2c16505b5318612787a098bf157c3474c5d8a86159a62dc63d0b053166344858698af192437b4c558f46151439a4c538efa1d2a3eac60707be1f52628c44d08d9313e0c88350989b09b43364c4b838a1a3a624c6350dd51e963d284e6988f1394622c6030d99310e20884150a39310620884170cd530fe48189b2987b072c11d4c3b83221cea61cc5510af930de0338036986b01b420640f581aa03d408b4c338fb21912618c6010bf215943d4873d089e03542384c2f922a0054005801310b5235647c88d4985b185c36c4c2b8c3e18a4614c90d002a002c0098016984f06541a84c2597161e8a611c16d022d2f263398bc908561d2a610c29b05b5307e6088c04983b093c3754c1b8e0e1c744a049b99372231a60ccc1712b21c644a04c178e0a1c0c49d43f787f20fdc23a4c1586c20d8c34e4c13882210542904c1188de0ff42384c058e721efc27449d5980a1d243a787b90f9213ec22589d508de0ff42744c0f891a160a606c18b06220d32605cc0b118e1c0c4604c0b8e0e1c6c4ac4c098c4a1b7a5f5c6c317fa2fac08b4c07831605bc08b4c05889a132c2374c0389e203f2600c44d09b2134627784d097ff112c2278a5b94b603f25f5c6c302de2faa5fec16702d21bb20cdcb3b03352fee20b84150dd12fe636184f517d52f26339866d084a2f225fbc6c3063218ec3754bf58c021e8a5e7c313179d2fce31b86e897e317e42a1856897df113426c846e97db18d42fc866c97d70c6c3764b0386f62c0a5f4c37b0b7215d25f3c6110dbd235600588d497cb03cc15f4bb9916a2ee25d8c00b17612f8e34f86a511212f4e5e984a097c313d407e4bdf862a0c5c39d47ab885e1cbc3d54bdd8d860c4c5104bdb8bd6195a5ecc0c302152f5e0ca884697ab21fc00a800b00261ff25e9c1070a26126a5e8c54d0b6e15da5e7c6c317892f3651088829797164c2cc82670cb12f2631a87b2978f0e541d94bc58c6e1baa5e1c73b0f360e6a5d9c00b17652f0618089da975b002c5d64bbf89de13d44d94bbd90c221b430e8bb580162ed25ddc44f08dd2ee600a801300161f9a378c49d09421bc434b8592976f10944d9477f80061dfc10945c38d42170a5dac013002a1f025d9c015002622525d8c01500261f7246ac01511a92ebe27686fa975b0054009883a975715ec2bb840907192ea63508713174f16f435a4ba58d4e19442c94ba385f2018411d4127824e08325d0c4410e1a14f25cfc26f0bf626ca5cec4410e1a1a025cdc2f90ea52e6635b8af3069a0d2c3688169099613ec04d873f0f992e5e1c580350c5609125a6c2ad169a004a5cac1430a02135a5c9c49d093e1ab41d14b918a9e1a725c7c2a5066e) (ReplayFast.packedGroup 6 0x385616482cf10ed269e2a889a69c270fa41f583e105922f52708c2c910a9383e186834a934f07644d344b1898212c41d04e0d884e19aa705c4e10da9382613e86210481381e09b815c84bb097432c4e0595de1d0257ac1ef15e908e617c823916c52a4e120823b0bee073c2b44a27928e25542ff895a8ec7076c3138a928473003c11c8e0513be096c513817d0ec5380635b8a20944f0be40ae42658c26380211cc219001e002451382f9055601b40308015064a28bc2ab88dd02fa28741a2826504d208e42fa4e058432003c0048a2705f20aac0eb8af7174601b400a855711ba09940be80909c0718a430a80149c03189c00a4bcd979a22126ffc95d127a1c344aa4dfd82b6057c051806e9bf70c146044a2785f204fc5c68a269aa712f44b14b7781b6325c6a982b692cf036c23740d581aa2eea191c32305d90a5e4b38355052e2ddc0e78df992fe21d214bc29710a917262e4857f13da1a0435a8403078a11126f2c5f712e10a5e5bb896706b206bc43f87ef033e0a5c0d58d251782223c64f8d2712ee08f41318de49bef00bc46d4df58cfe101433c4de3890a2ba42e58dc696ef259c3f7887f1a4a067c14b8855042e0bb409f814d1bea09024b3c34710aa0a345e0888f16ee259c3f780f1110237dc03680671bf2056c4698de29bf3019c072814f0ffa08641764df782c203b40728af70ff9259e5bb8855051a1fbc43f832500c205744b3813f1beb18843078bd496ef37d40ad812d10aa21d45e0888f0536327c14682df05661b3c10781cf16ed37d654b88749bc704fc6f18bd49be716c41b58d569be304fc0ae4def85260d6a6f6c60d0dc137ae03382449bd31bb412c86e89bcf01f43ef4de58cfa19e42ec84449bc7175417482230ff9378610b823a9bbf04fc1754c998bda0ba25e9c71b0db92c762308b1c94a31d3c3ae80fc933b0a943588459135632645e9803b14a2267417881cb1b4d37763028ddb89c61b526ecc6b71ab2294c368860509b626ca677c2bb056633bc6cd4b3b967606626ebc4ed17092bd6155855503ae2bd267fc45919fd375617c82ea9ba718843078c2e9ba304fc0af4dcf843a183c32385f49b9b175c35a4dcb8bda0bc26e4c13f09ad371e34b8574996331dc2ba4b978d4232c2530c387172d23263588a608b7b23242de4d7388b235ca63fc55718fd34fe20d841f0b2d287e20a8a1e99bf09c466f49d5882a275266dcc131a7d2e5e0178b969707105c66d442b882210aa5a1c4151685128e2518b82977f10545df4c93882a324a6d3c6971b4d2a9e2da8aa68de31a9c3784cd78012335a671c6c119c52d9617c8b6497a71ac45e94a61896a29826b5c5bb1ad52b0e2d08ac29a4f188469345bd807e16f26cfc6bb18d1234e15688d296e3184c5b84ad18b4a2b4268ec6a91a392ad62a68ab498ff0aac63f4c018d8230025f4c54d17d12c0e30c8b0285170bfc1454b9588c22e525decc1b177922be04088ae9a5b1ac46cf4b7f8b7e2dfa615c6171a59306e30a8c2a9373306c4dc4bc18e362f025d2c55317492ed64308bb49767226c5d94bad92222eb2465c03f1195232601f88c8874b00fc1d243a3807e0e8a454cd1511512dc60ed8b709b8b0be40b0815b00ce04ec3e54dc386960d4418781970e7536ee48c800b1b75370610e82ee9a17342c1064dbf884e16a41d94dbd86da074c2b54dbb9232005400987ca9b73249422c89309b6f0c1430a86e09b6b017c01a8233081936ce2d48397197332e42494db1855220ea6d7c1f50d5e32926d6c0ed10752b6e06d8ada992713c42778c929b57174c2ba4ca58b7632926a9c1d11aa532c62a6859317960f9c2f58cb0874300fc1d04da985fa1b7a6d3c47f090200cc06183629b4b17fc44385f717a2077c42a4d698b5218dc6b44da38aaa07bc2ca4da188ba12126cfc461020a1292214c4290a41367617c813b02bd2b262d285411591366e6ac8cf69b3310a41dd4d9786ce0db44bc4d958d6e1ba26c9c3370df1364637c86f7030a14426c5c38b1b15363e1c380369b1b03245c74d8b94e603b46c4c697090935e622e80c30909316662c8492819303246bc4d87862a18fc3754393872610243404d85854e0aa43f34d83873e0f3a195c4ed065536062ff8d7f8a8216842b44d7d883e107437b4d7b8a8216842c24981832e0d2416c81c1049226026bcc17b021535de07484bf090d35d606c8043023935ce25384809ae3140c37d4d6f80560e4a6b6c2a706bd35ae2a681e103b20d7c2cc4bb190822ec26b4c39709e2160c34186e89acf11642538c889acb24443088623175929f60b98a7c9ac7244430e860d1759166e35685c7073e166a132c26104ca07326aec0151ab9358623180c509ad357e009800b01dd3576009800b07e60abc60a49bf896e26fa6adcad30d99356635c85fd0d9d355e2388d558d12159a6a9c565186211342384d51884e147262ac54318a9353e08086b1095a26aa6a6c2b31a971a1c3674d4995de1e4c1b94d47812e2a0a6a2c2c71029350e06882ba9a831c0c36c4d3f849a148c28f809f02e21cea69ec097077534ee1b580a09a731414354849a9a6f093c12585849a6b0b1c43a4d338e0627de35389f69a630acc345856a9a5f074439a4d2d8b6a2812695c61d0dbd34960d58d2496ff191c2a98b7e9a53191c2a985949a4f0a245484d25833e))) (q (q (ReplayFast.packedGroup 6 0xd2c15a8ccf0d0e1a2c37586650acd1ede7238860810b244447c89811136385c45a8003122a021471888411c92218460489050b5a0fa6488891518122414068834b069a09b40c483e902c2019c3db8e2f15ea17dc55889089c9338c470b88b500060d2c1a6827104de21846848e47120934261b280db103e035c06e841b081e10641b588e300b20f342618901031e1d2c39d873117163422723c91118122452718c44b1302226c2388ccf9c2e22d4001840f083a107c15a82bb06960d3443f868703860a7c012827104de2e1439a873b17fa2462042c8f9089624444c0889b1c2e22d448a830d010a11c4718886116c630244828ccf0f6e17544204e458c6a17a2667c44b08e20dac00185ad18222404471841908360d9402983cd0986207c00c8003081e107420f82b5057621fc5c58565170a1eb448c8ccf04e22f7a718c003081e107420f82b50576023443f81c3053e00945c2873517be2462042c98111360c3442080d701b602143fdc919011f38c443f408d832e330a042c81f01a20c341f08e17116a023c04283eb10fe0a9417487fb06a206247228901011a08940b0800900dd391618b840f09e2065c5278bdf0eb633523fdc30d10fe0a941748317103e000c207827110c22f7c046875b120203ec3fd49819c2e22d44bf829b1312008406880d710fe260418683131c6224624c0c8411222245420c841d06960d340c48981120214e40ad8705025a246436182da9303000c1378271081e063c3a589810ec21cc4363813303820b5a721c73d0f39390606980d90e7938ee35e8a7e9c3f106c20c85d31c3d388614280f09c3317fc5b649119222386269fc6cf0c062dee16d834b02ca1b442678cde9223000c488889b0d7a2dec53f890496f72dec48485bb1a7d2dee710891111361af420e841f0d9e1b4471d830d16f621fa71fc397091d38f6347854903a938ee488889b05361af40018165081e0b6c1a584cf173d3886488889b00062f3c48c49119c42246471e8317062a21fc48c8e3b1212294c48c80030c0617ec48886b70006103c5f983510da2132c5cf4e3989b62e7a488c919068e103c0c489111202065c4d984db1601244671c82c9122138f671089190d6e000c5e2890910fe38ee001841b03ea1abc6528d0f120938e636480030cbe106420e86b30e4a14e21f4c0d103120fa41f583e1176238de09d82f902b5388620f841d1c4138d6033815e9c6709443bf47fb89e2293a046c7fb011a02140d485d51c5a233a718c41d083e2dea716c06701ce0582715c3050dbd388e22e8360921b03cc24a47a784da309a001c41f0832388c48680030cf60a244304675858e21fa001ce2d000624543d384191c46107c48687190cea19f2714c2fd0dc11e9e0018e2d10c221fc3d389149afb080c15f47a787d60fa41f0890d12021e9c48c8d7d17660bec71186de9afb103c3ebc29b17f225fc4c483130d860b6c010834b069a02e44c047a78d5635f2001c8611c5a243420d840f1c7238a428a8e35123221fc529840100061f5c3d38e31057633c406e881f1c5623e2718c1d31c651f5e35b840f07d20fac20c841d07c20f7426684cb09ba2ec45798de90dd223e418b856b11fa1f5c29a84bb096e123c40f88e3072e35d432081911bcd1f5e0c481a9103e036408e801d057515ae20d841d094e389a001ce351232294c20086b710fe243433a85150b3e388c3fd841b07d2023404283eb083a0f842b58989056a0aec5d9868b053a0a7c5c581cf00061f6c3bb87a707ba132c5d88de90dd20be432081e9047a09142ec858700ce238c1cb88cf1a5a23f23d3c7c70d6e103c718456b9c6a24645298401121a103c1f483eb083210741f0856b11f2035c06d84dd1762207c0d48535096623f471b87a30faa2e2c68487348ad738d448c8a5308021adc43f890d0cea14542cf8e230ff60fa4046808507d60f843d383dd099a132c5d88af31bd21ba41898bb305f215ac0e782b1047a09143478067038a15744678607016a1cf43eb456b88ce0344159868b053a0a7c5c58aef00061f4c3ed87930eee181c320856b03d20d941b98587090e0e5c25388fc8f4f100435b890d081e1e9c1598b8b0f8e38c63d185df1c6e1bac374831709f51e9e2338401121a106c20782b10f4e207c715cd4f11fa38dc3d247a78802103c06984e70f4a1ee42f08e370f4e1a3a714ce290b3e24344808e390b9a17042ec89051212238c2a08dbd1c5638c271cc6d11c5338a443f4e378b3e17842ef85fd120a172c2da88e3195e242233ac419083a09b433a8351031214e271ace23121a106420e841f0e1a19f437e826d1c1d38ce2e689049c5b167c711890d0832107c45a85cd0b82176414989051212238c33e870f0e421c6c48c8901122a1adc2a08e2d1b7a38c26f5c1dd1bd538c62078d9b17160ad2717c7fb011a02143db88cf03ae08f2716c6b7160238ae26d8541081e36f46cd8d590d9e2e2c159868f03a202f446641098d52042246ec0e5029e23743db4e2987d20fac20e83e1083e1af435b8bb3170a2462713c6b11335388e486886107d2306c7118dd29c4b17dc5294e238bee0fa41f5841d07c2107c52986cf12321af45d98e21970a21fa70fc37f079535f63818d7c9a7f34fc0fa887e9c3b07d469f4e1b82ba058409d80ed0f6d386645a8e17858221fa709ce131221) (ReplayFast.packedGroup 6 0x6740ab4eb78dbe1b7430b87289d6b0e5c41e4b2f801a04ec59780909d670c1436e4c538d1e0b6c16f8543061e314c1094eb18f861f8427583dd0c81335617d8c0881f70c5c64d40c199aa03ec06082b49d5f13c45fa4bc388262f0a756c6290dbd3aa675486dc8f43177c4d9808d0f413aae03387ea9d531b7c30f87289d1303a47444ea780d205825cbc6b718c51e866f487a10dd116de2db8b969d13038407387ea9d07116c6e44e7b871200da24ec5551d05040628281010966127401f87051cf628ac1348e8913a13a9616388889d4704ec0674ea1876e293402348c9896a2322748c87105fe214259ac00b002a3a4247ec655067a1bfa464c101073e232463385b915122cd45d2845f007a07e40fb850f06c2024447e800a91bb0fcc46e4a678716299a74fc43f16493a762dc839f06f60f3a74dc4990dfd3a6628586fe9d2f0e2c0f1857c9d2b10841dd496f8b8225ba749c6190c162eb261bc50b0ded280e0738c368de3077c501441b8b7612d41cf805915121bc41e781ef01fe106a748c01310313a3e0d280909d1b002c00980150f9d1b6e17d86da9d17219c30a8e4c9d13265458b40b18cee02c433c4e878c4a15f2742c57d0c4e184c5368bac9d0707dc2cc405d83c2017401b4e819722392273fc5c50bb60e8a630c5df18c12d3622c8b4c9cfb012c01b4109895e042273dc7050ded232e08782d28b3b167446585949cf3170432585969b5b03946d64e778c2a2eb273acdc917a939ce314822482d70b0446140bf82d602fa738c2c1111139be308857c9cdb0b044424e6b858222321dfc481077e1212732c5bb0a9a29cc732869c83cb079410648eb91d625142d888ee9cd30ff41d94e67866e0a9415f48eb8b6616b44754e6583ea35b46524e6386ca29e2730ce490af5397e2858d2c9cbb073c4bf4e5b82b6057c0ba80a30371396617e82ea9adb0aa46b64e57873a0eca72ac4a71c9232f2729c4b714293946257853a82130e7c0844e4f8016004c00a87e49c9b004c005801510f1392e1ae857a9c930e2c1c283f31c8f004c00a835c9c631c3c32589e49c5f004c00a8e1f80161f8a509c707142538762a8869c9c370e14313857e9a3b192c68e4e178e0a1c344ab4e139a5e366a704c0f30235380e00a87ba9b9f0a9434e4db1854e36c26dfc3850909369e3818c2c9b0700ec01f84a09af7274437d86f90a1e357e32780909abb24542514d2582da046a684c24d19d9333e32585949397249c4318843060a272a642c523099613fa5bac37f1b8e354a5a6c3050dbe218423f8629071d19d622c86748007000c704427f800609fa59ec0031c05099600182648473000c11c4a7d800629f258cc0031abd2b1e0018d5c945f000c692428180060a02005c0030015004e0018012943b000c5a64a0780062b1a13dc00304f5005600180148653000c19449df8006277a4e8c003163126760018a2e8507000c141427d800609f24cac003132925960018a069233000c50e432580060c92048c003012124560018964922309bc1a5490980a60df46c149058c2a36ea480c06d047600c40b048fd809a0df421a83d291f303b4471c387090d23760018b4f169a002c60a48b583a2233244dc1dd041a00ac014848690ff153434e441d83ea171c2578c67073e29c42cc85530aaa2eb420e883a90c311fc0198480908311fc24089f919091fee06382ab0ff91ede2a98dce8ceb12a44b1441f88be372205fc0bf0266274407e441d86fa10c41e5441b87060d7220ccd1101ca03b43fe835f1339103e1bf848687d7147c1fc852087c3256c43789550c3e1b7a047c3130699021601d8da68007000c709402d8012089a001c41f1136244448a87b70bee00b420f889b0cea244448a8e1700062414312886080070c3400186b31222245432f83eb07c2156c31682fb011d00b60168675010a385c45a8003122224542078419083a12dc70f8533120a1c142d68919062a21fc20d890914ba18dc0e88d7b0cda07a4138877517bd1ede430856b85f61b7a20fc675061a385c45a83130ff500b642088610006238c2d98675061a021470b88b51222245420e841f060a15ac3db802d12321c1437e47b7810a244448a88e30cea0c3470b80030d66197c20e841f12021b7439487b70dfe23f426386930d4e03a4242890906ca207e1cb8dbe8ad7244448a83050006238c2d98675061a021470b88b50d66197c2b5808f8dba023c394456b9222245420c841d0a661c1448c802d862621fc016889a8837171c70e402d8ad623f420f841d170a24644888915060a0f8460489050dbe17dc36e80030836238c561890903ea1abc57a859d0a7e1a5c2b38c8906ca14c42428e1b005a08d446e4675810a244448a8e17116a000c4208861060a106420e834b069a09c4137818910fe19d440f818b032a24045ba856b096e14e447e88e30e0a16cc48c8911122a000c20d840f083e1b7c60485f7120a2b0c48481f50d5e167429f85691b7a0fa60e88cec810b244448a808510c20c14420408591f2385c45a808511fa0fa418687b712320c5418b887f058e207c06d8003081e2ac65728a850d1a070c238802519da26061388c4e8f6f107420f8b3c87d323e44c0889b1c2e22d4001886106960d34138826f0f6e24142d68ab11a120fa44204ab1800616b420f841d10fe2e1448c8e17116a)) (q (ReplayFast.packedGroup 6 0x4ec72d8d9d019e01b42318dc09def1b8c1a384670755307e017838c983b186c3404ad3983e2b4a1dac3b5077616ac1ce4adb849e25aa3d7cc1d12d50fde131865c875706741d58817117622dc1fb8d0d118911d609f8b8d05d50fde0ce83ab116e205c06d8b7307561ebc4608475039e0fdc186883905fa175442c89cd0c3e2d8c56d8244965709542c247af87562b341d5819d116e205c06d8b730cbe1ca43d74a478c522ee23d7ca1b10711d1e318867a88eb0eac45b819d150a205a217cacd11850fde1d58acd0756067445d88b7102e036c523819d1656205a04cc4750a46047404c83f7076210bc02487470f5d2b6e03387e6948f20e415a8a29148e224c28c8ef7022e047456d88bc959b0b2443b44579716115c34743ab87562b3276bc919051e2e6a618c1e7008208321d5c3ab18621df2612cafd056a13746124c31875630c476b8d0d19293916164888098630354566c88105920eaa06ac0d507561df616488848bd3185410e823c81ab0eac6018a291a2a03542a1c2fd042103561d580d50592090a06acf23061a0eac6018a291a2a035406d8acb15ca2a145f784df05321a1c345868d0dbe20fc1748aa30bee083c0128b8b1c8a1e8a121ceff11150846164883481ab0eac6018a291a2a3c8c18685d5033a036c06a80750126384411c8ead11ba1ff400c80670422073c1218bd5027e39640ae869b037205e46e4421197de2b3415b84df05321a1c3458b8b0dbe0ba43d185f7041e391206aca291a2a0c342ea80db17de0c5418b8e11047217a446e87fd00323c0444381d110fa0c5418b8bdf0e961df461882110e6a150c26f80d491bb3ab411c86a5054a2d4c72c813f11b917a65f78acd056e137c14c86870d161b7c5c182e917f617dc10785e913653c8e4c38c029e430dbc23a4ed7833a2aba601c19d155e0eaa2a1ccbb13662e0c2a185e8955f0b2440943ab833a2abc1d58821123a23dc493819506a2210c3eb8eef04da227415280fb130e294c60185f7039e218c17c823d1736085c51e89c087572abc0ce83ab104a24fc06d82b50d1a0a7414f82bb1546294c757c0250aca1cb21d5ceaf01b60eac26f8aca9d5f2e5c4174be18d5e07d44d24b2b81b62b2a557c19d155e209447f891d01b628a445082b505762b2c346888518222a8c0128b8b16562f5c1a68351023a025c5ef4b2b8f7a200447f86c909d2132c5238bdf1dae219a557c19d16562abc41088f7032a261c3eb8351061a22741368881054a210c17e8be110c5300e0ca82b3057633c414e829f01b22f7c39880971d9e1d64601811a955f067426f83ab1d5e203a1d5c19515be2b945578adb07553abe0ce881d1d5d2cae0ce8f2110862cac5654f21833a310c3eb8f23104222740ca898705fa0d44291830d04da108444082a51cb204fc79088629e4b0c341a64f23833a2b2c06d8c431d5f1f5c40a82fd1e452f8611c8e590baa0ba409f87eb11ae077455d43ab8d1a0a7414f8aa3003e1cc457787590f260dd41d883ab0a423abc5f04adb8d1a0a7414f8adb15460dc439887430eb201240388c031a313c8e75488109e430a9451e8a33138208e45a985d505d223543f586291b6a2e6a78fcb2f02c2019c40c4f1d83a22ffa77ac6c109de1bb2770c3fd1de9280e027838b140506760ce8a9e94cb03ac4de45c58b8a2992663c637198d3b660eb81ef04193b460f7835e9cdf153c737419d833a2f361638884833b0b1c0ce88768f430bec754419d9db20b1c3d0819d058e3b645e684591dc220d25e6c4ad0f43043c43e888f11061adc5808bcd09e23b4427184db062e0c5463987a114a53b661688ed89e37222444588831ad221ea776cc8719793b66163887d0fae21d476c8ea910a93b6617d8854979b03ec44184f110fa2f34377834b0d0a093c76784910e9e3b620cec2c7110206741638eec9c6b04fc71a4ac18b462b0278cc0dd192d113e06b844e9e2f105c20a86ee9e2b077c4f6419d858e21dc3f7887d106a21543eb830510ea08e41a287fd03ba039c033816115e206740488f1384f23782788c2ad0d393c3e11c82f90d36116c22e836105d223e410e800a9e1b0bec34d845b08ba3c1410e86df0c522ec2782c2e91e0a0bba785c4090c593c26155869c9777035c5dd4e059c0a011a783c30513b53c160be81469e0711243474983855a260a1a2c2fd01c20ab409d85d505de085c1a2815a9b830ab409d8dc100253c0617e8c089dff1c4c36e4ef789c23bda71ac0e71c693bf609b815a9df700bc1c74ef98802132c62a4ef7918a3ade17e8eb69c87390c1cd4ee9855a3ba21a2c17706893bd6200856c9de7027459d4ef18c4a1b6a767c09b1d9d3bbe4408eed972e223a775c31310e93ba62308ea29dcf07743e54cf399e61d2a501c1e314053b9602c8ee386fe174c1e74ee181d2120276fc2fb0db910fe2ec843e9dbb1d5c06f4edb88b6322221fc43f07a113560b6849088cb13542324ed98eba030276bc09312313ae609b8eb89dab0dfc2e583ca9da70ffc6a44ed18d6e13c458084e309b6361c6ca80fb0c7a26cc0cb83511d9f027c2904ecd870200da765c1bf0b0d3b2613c8ec7850e0242762c0e701c21f8a761c7310ee607a2683c8971a0e227a760c397076d23461b088d09d1f067474746e58d061b942c24ebf83ce161a75ecbdd11513aee4c488a89d73) (ReplayFast.packedGroup 6 0x1b4427184db1e9a074c0e88f4e9eaf343c42a888b09721c7c2eb82890d6a1a4c23f8861071e100c7aac6210d013d4e687888a9257261c4954f518d6e2fea7a7cd590f46338439a804501a604727a6c6b719dd3d2e70088849e933c3c79e4f4781ca03b443c4f3f81ca005a79ec2391e63120423f886101ca0d72795cecf184d2e9e25c8ba69e53132c228848e9e3f09bc61d4efb8412391261ac4370c4230d2532c37f0ba627ac5328c7a9db718a430a8edb17593ba61c580eb090d16a631b85a90b0521fe43f83a29d8b00d41ae4c259e6230925e8c5eb17a139fe38a8c2c954b1c5455286931aa51d8e22d8e49090e03ac1b0876300292e9e38f8ba69c5b11646b986a3195a39fc66449af8e3e26ba6a2c2a505f22d4c6ef8b34967b0394076881893ab2cf436f45f3945222a21a2c34513aa036c2f949d5862e0c544ea4be18d5e07d415f49d5868a2b94558868717f517ce1a2834f1e2e3bdc28a8be10d922752232c13b0fc5072e2f981cb0ab103360668464982b002c00a8c1497c3197c5f04b3b820a3ba21a2c65f1a8a3bdc28a8b3b068a21f443a86c31df50d163718ef70cbe2f8459d8347106a204c0d482fd10aa0d1411c8e2c8c031a2c2b3447386de180423946f18b761bc2578c80501223b145784efd85fa0bec4194b3b858e3bdc28a865f1a8a2cec40a86c3103a3bee5fb86ed02d30d341a5809b02d12cee32f8be1101e0bf477b85151a8a2044519823916753be620a8ef895b3171c56c4ad38d6e2b4a20cc4ab08313bce17c8ef29ceb0be473a45b785f216da597c2f9165d39963578e649af71aac6bd441d8d5e10726e2c2391b893a6638c86dc91bb0bf446e4e3585f238d2080c6ab02010176025805c95b312d456c49098b8e2422067c2a9019d2c5e0d88b169be30c147564dc185fa37c22f4c2fb0bd128f61528a3c976f12fc5db443f80ae10fa5bac2f91b8123f635588fc8b9f173c5ba4dcf8d56373a500c5bb14011d8e2a887628b8b1a842e24e678d523a6261bc6a9186d374e3558e66966f1a9c59b449d8d5e12723fdc2a50ff516f630f8dd2896312c42de4d1588163bea59dc811101e20741a5834d04e209bc0c48b3b1a2a2ff4068868705691bc62a686f09a8b2f8477b830d062635144098875106a06a417e88551de717545b18e2d9c5a1ff26a2c3131a8a2f8418682c7054a203c17e85d51bbe28f44088a3316c62d4c40c8b35000a07743148091050e2a42673c0d7189f0a7c15a4c478076041c0484c259de620b25f0cef70a2a030448989571732036c5f0834f13ab2b4c3768c0713a92f864898315062e2ac606d8ab0973303044dbc82f12db0b1c44747c58a921a3a060ca530182036c15a868d053a0a7c15d8eaf15450306060878590561d7e163888a88e31adc3758ef70a2a11c41a58661849e2e62238c6b715e61bac1a5834d09f2093c4b640c19b4a1adc06080db056a339c34684e517f62a142388cdd004a3092060cc4f062e0c540608a53136e17dc2ff88551112221c0ef84fb8b761e12060c315062e26dc58084dd14a6337435b8c471dee14545fd87a90f662f843af87990f8a16cc33080c107361ba458484fa97c31adc52985ff062a0c5c4db8bfb1602137466e8c4719be33841a8809d0ce218c4163882917c2209a4dbcb0109ba1adc6238bfb19be26da627c209121e3bf4627882c9dfb0824779c2c711190d3e0c88271069d39d611c880905d2175410b883b122a019c0b04da58d6e1bac79486ce9a2b3bf478f4ad38d7e1b0456949d58dd61bb431d89d495a71a1456949b79dee145431b85a706a23bcc33845b784723caa292c0671075082677b82090b6e3c9c77b82090b6e1c7c16485d10a4a1a842a689b7096232940fe8f47111d14961648525111116de29282091dee1b8c2338d150e2a0b2479f83a70b6e222268acc950a4a0b244448cb391163694529452584123bdc79e8f2705a20b24409888f1dee3cf438f8209059220d42e88cb30d221ad42928d149967036c2e88ce51e8d149677b8f3d0e3e082416485d10dc61a5c2a785251c4a32ca292c4370a4a39d27a3ce250aed3cf677b82091e7a1c5470886250db13cf679882c91116223c43e8f3c8db7187c36d4d6f8bae1c546b74f3f9dee1c5443d84c11e7d3d0e16888288413082477b82c91e861c5468a8f459dbe21527a1c2d110253cee26085c29adf130421d89c5079627e46b742099e6e3cec1048ef71e620b241c9887b09821c7c79fc5c3111108262eb8ef718e20b242c08f310bae3bdc38f8467074a3cfc26082089e7f3cfc43d8f4181b62ab268aca291a293cfe473839386d6292a104c43b07962714104805307253cf66278f349e773ccc79cc2c911153cce7998f378592221a79ac6b717893cce6878c949dff062c77f4f3185a22aba5dac6231769380e009800b1c053cbe3148bd48b6f16dc4db4f2d869a0624636416982d22cea61dc18b18753cae0ad81610276019c00b4f298cca0d2a634c2ed042e24540ae45b7896216da627c6b7062e313c6348f2919bd313e6278f2989ca339a627cc4f0d6e31a466e8ce09aab00945c5413599ba3092081c239002d033e0818135019d11ce6aa84729e4f1c646164b1789862c5a4e2c5d913892d562598b549e47112c71f430b86160ba2780c0c505e1322e014803319153bfe0c8874a9cb7)))) (q (q (q (ReplayFast.packedGroup 6 0x222c38f8855125610fa2a1c86b04722dd43f144b19e1e3cc220cc45d002d0f863898a188413309410482c9110a06541f083e9811e22a21f0c85505f220d21a7c3e1111d08260608209069e0fa420c8aa51e4e248a20cc3e9018213041a787150b8608242ed82c9195a1ad41d28693083226b4258815318da222a258c0c1184a043c1a3888b087f10ec21f89fa8833130438a85c30bb632b41d28d6f12450fa606084c1069e1c542e182c90a8622a477586c314dd0d3e64a83e901820d3c77d43e98592223c16483e908323bac20fc0c11e5a222a20cc3e901820b242608c25021e0d1c445843b0e3e12c442a843f05f227ea1f4c2c907c3343c443434f94a617dc2e740c1984a106406088a9062638dc1f0834f1ae6034475d80c18dc610641a38c25021e03041a7897d07c20fa4754886e87d311642538d730dbe11fc43084091ace35942808b95083e03ba1f0c97d083203043718347124a0eac1a28e9912a90d3e20c80c1069e25f4604886e869f1064498834f127a3af420c834f127a30940ca834d184a030420c88f112620d3c49e88410d92043c186888d054a0bac0648be1129e35a41f0434f8832251c612890f01821714454897d1d322554189834f181a0d2c137897f03a60fa24bec0c1083221bc182884e91bb36b429245c58832251c06089310b8a249446e86df0dba21bc76d86150c52149c5d68b87027e213a46ec0c10832210617d886e8b8b309420c8f4111e11066612810f01823bec2e28841059210647a9484189560b2471645c5883230947ac88410dc60e8477d8419018239fc2e282c911ba2d3445448dd85922372420c419184a3d6477d841901821c5425c82c9158a25f44548b4d1082175c34986b4969b1b0c4458a6f978a22224bec2c90a871c547a24419818230940878313115210642e8897d0d463bec22c85431ea125f61048e4505922374442897d0e2630b24bec3a10ba23c6c2a68a731e21237638a8ef110a9150e22c84ab0d460a9434e854d1a15106608784190d463bec25582c919fe0e8c5d488dd106910664be830d021e150c17e8ca90832220c1218885032a29ba2a1cb4d0a861b725a6c7131e721c545eb82c911062214537c4f11989237622c8d83169a0bf479886df11ba32f2420c7151081237678485571e15106635288dd054a0bf472c86df05d2032464c81c9057d030620c80c1111921fe30c857e8853294c580840109963182060c41912b629bc61284291b7e122443780c1124a36e443f88a90536261c49e84a7030121fe20c8c2512b629bc43780c1124a213c6df86b1021e0a9411c887f1b5a2cec41d8e7587162ba2060c1df018217345938a4b86ca292a71bc987127936fe20c8a6f074236bc4a78c250852256c35b890f1b1f0d341a5818b03222f146c3896a885329bc20c830d062622a421484891b1e24946dc884f10de08e47ae8dad1b7d363e186831311520d146c789548853106453783a11b5e253c4788c2512620c4c45482a5062a0c5c186895b121e38dc4928429127a21bc42782391b5a39d271bc31311520c344ad80c11b1f213c43781df05f23d6a5e8c4010f49149611c82f902c238dc292487f894e116443f8f4c88df11342374a6f8832223420c895b128e243c6128bd1184a1064537893d032a0d34612841914de043c3718347061a3d7c1d5886f109e08e417c8f5d00da36b459d815f02c220ec09b81b9014e07746c74f5f861a309420c8a6f021e131c77b884f124a21bc350cf5d047201b447c86a094df1064612890f12b6251c5378bd191520c4c35b87af811e30341a581911a1e1eba537c419111a10644a388f114de30944278489101221bc11c8393124a36e42538f3094df10644ad88f117a2213c687895510de29bc7a74f5b9a4e3d727a7c23905f20a244048f5b1eba0cd41998091088201844c78f4f02b93d7617c82a516a6377c5d64f5b84720be40368d2702ba07747a7c13b10752f464988c2510de0c347a08925054a343c4aa884f05f22d4c11c8ddf175a349c03681dd0d4320ec0728d9c8833106464a45c58ba21a842a68ba7194a2f2c2c981fd17a1106620c8c251df617147a788a906263d661648f53930e22127a7c5d1021e0b247a784590d463d4668083a30a9a29cc7a9869c9e9f0b247a888851e9e3d5e70088829e9f0e842e88317062a21ec44188351b1610a4444854d1e2110a635b819509e21b4426d84e3085218f46394da38c3215d2685c6a508b2360c15283a31a2226ac0618cbd10c21a742a8835c885310a44d949af8bbe269e2a385828b8b3bec20c8c25021e1b8c25c85d1059226bc350854d174e29cc7a78eeb0b8a11646c188351e620d2c4d381ef1b4609b40ec85eb1a1619622e2c5d10a9a29cc35084b905920e8441a85c5194a1ff401e845d1e613d3e2e8854d14e61a841648f1107423d3c7a9c2ad05560d7a788c6a10b8a3c443fe49af88323bec25c82c91ea60b2444589af0d2221544c5c1df13153d4e7a98f3511113d4e3f78855125620d27a7c4590d393d3622c8a7117223952788c45d1e21106620c8c949e6f03b40b0492b861a0c4c7a488a888333cdc77d892b184a043c1648d011e9a221441a89870dc60c347758855047210627a6c4b11ea524ae4958f369e973b3c4b5492b9df630941648f5710f63d347a5892a9e9b3d4435b8885032a) (ReplayFast.packedGroup 6 0x1c4c1d8893f032a300e15a8351053609344ff8d4715bd0ec65ca89330d56244c06d830d0a2a28ac2828e170dfe0ad4318868d053a0a7c5518c11150a27fc4be802515621eb43988aef049a0ebc3ac87930aca03f41ba81190b660ec43384bdd81e6293a5d4cdf117412e9e2f882630cad2e861f98ba080c7255c35586b3101612242338a111c2e02040d684410df235c43248063185d2e860098c1497332e5444741358e2634344a080db122e2bf457284dd09ca0a6414e829f10a62a14050802506ca04d44bc895910e6177461a82f91bbe36ea147c439051e3d525cac0db056a1a1c14e829f150a028475786ce96b3105452f4b4d854a2f82591c17109a927fe0b38c2280c7018c4ff8ba095b7367c4bc4ac59bbe002a1d6c58b0b0a0eb41cc4aa591f626ca537cd81128d297e2098a4397ea23ea508c70d0df61be42848d5e93ff13141408b2293bb065460949b589a626d24e4c631170919be57c86f8885b17c40e443af80e60964337866d075e10b24e3c4e506de2c323d7c4e519f11c4e389892b1dee14541a289c706960d3404d80db15a61eba4e3c317062a1c4c49580db150a2b94050829d004a25f46768c3b06a226b604b8ade92fb3554542492b97f61adc48947139dee0d143898a2910ff229c41b876b10ad1c4e43f8ef712563bf4389492b868a21b243fc6c91dee14541a280db150a2b9456580a1004a2e2c1fe87bd09d2132460d856a8f5f1bac3d786ec908307ac0e647af980e2b6a3c0c15f02b601844b2477d9b3a01b45ba476b8e323c1a3b4c0170e3f00147648dea8e271c6452186a3943620ca205c40b183d173e0f4858487d3051c1c4834507d21d7a2e2c23910a9149611c87e2828f0e244b681470412145435b83450b9d051e1c483131a6a08241c48b99061a03542e686e3058e1fbc42a861b03be0a245938147106a0be4693824500ce0e320a3c2890c361734261843b00b219ec4e289c904ce16444ca81fb0cba0e943fa8011055608e41f882f116b2141c0a34471858e21f21c4c6a307110fa606a8f2704110e2640e882f08e2203c1a2882b01aa08241868313102a204c40887e905f208e46a28c3500da0e241f483e283330dec43f40d5883e171444380d50b8a204c1a28209111620d43898525033221ea389c88f10fa11c235ac4dd18a1066606083450b620dac22785150331171616385c483330d2c1a68d31013607440e98aef0ed21e040cc807704e917162e286a3868a08244158719101e3c1c40845cf8dd60d2c1a6824f01362ff413a876b0331171616380d5103a20bc238c34508e1170e00680051031035606a841f840a220206ac0d504120d1420f8eeb11161c647a2441f858e107a292c7191421107e1a280d506260c34104881510560a94407871905fa38a46ef861d1bda2cd206ac0d504131b8c1a38c0281ab0354104841e897b0b1c4404209861a0b1c104441f90422e644098313102a0c34408880f1a8a08e417c806d186a0df440c800d07d304ec63440d581aa0e4644382c7104d035618680d5102608267758855106a06a477940d581aa0816163882081ab0b1c5cc8313061a207440a882f10221adc3678d9f101e18142fe8d4519c230d40498391000a2462060c205111a0814060893d184a0654104884f0dc60d1c06a808f11520a9450d86df0e52358c7928dde81ab081449e8c25032a082417e83e88183082406a8205109e030425b841f0dbe21bc20e8df10c2a22a45d68a9713b1107e1048205060a21ba06ac205124a0d144aa820901821b8c1a380d50e3210ec43785d913fd0f8638c86da848717dc6d5420987c2081412180c104120dfc42785d312c6107c24343e1840a082412180c1109e0d3e1bf88090ba6362c1a781d91b5a3684468434f86fe26c44f584850aa236b2104cc25040a0f8449e8195128e0d34104820510de090c1a7888c84130814612890f12b621bc12183e1127a2234060810f068e12a44988e0117ba0c5c18a884f115208e417c82091b5a01b40af8161026e06e40498dd887c30304102824307c212c41bf84b710de077c74244b1896e1a5c4b1441f9b5a1a5c4ee43e1840a22341028c25121e251c4ad886f0182090c25b86b707c2213c20e87af1151107640486a104720ccc6d689150a490f86102886f0182090c25b834f861a0c4c45486a1109d090e10289251dee0814492895b111a08141218931121e30941a28955018210ec35b841d129e363c102834512aa21bc14480c10bb21b8c18683131152213c10482f916a601b431082410cf6085c32e4243840a3094437834512aa112c446884f15460d9461a85f310123d747a7833312290826102830d06263d7445442058182081477d8675184a030408782050d463bec164820907c234041ca839f110e2224668888a8413081477d80c10cea0b2461282430182176c10282c918e20d3c4454205840a082465482c9184a090e44284b1130d08160608efb097a0b24447841f040a3bec1648ba71965081610482050592090c2e182c91106222452f84b1859221543f780c11df612f4104830d1dd62d8c25888348b8708241028ca90ef908160608efb097a0b24102841f910a223c3f78f57061a3bac42a8f49106908160608efb097a0e9420f8ee306fe176c10289c71aa5107e1648efb074a3ccc20f80c1097a309408783470fde)) (q (ReplayFast.packedGroup 6 0x2024048827904c61b3c2fb8a2703be08fa287c80912320a9417c80830102377c63685108403213c4ad8063124a116418689550d5620241a3810f0df21bec515850b0a1e0804454898901a21a842f8cb370be217ac329894f01220184143823f039e077c53746a191521af44aa8809175a01b435080830cae399453f89468d4302440dc8159151a05240658b988403202448c82a50d422d4c041849717c2195a0bcc86f111a018c492810f109e21fc100893d032a05e41a642018512202410089df035a11044c28b210dea140c5968bac84031aac6b884e910121be437d89df040219242848dad175a2f641538b9482f321bc446884f09d222a4188830f061a197c355890f10121be437d86490c9e26240688201127a05e464a809082f314340bf8179175a01b40ac42018d561be432786fb0512277c48a84411ae21424030815901662a340a480cb040121fe031887f127a0654654834c89d30cdc2744ca990de223418684e911520c44187806310fe24f432f890f101235ec64ac09312d6309a63cc0d3131113a640482a505f23d7431084e898e3014c7664c6d9012245446ec23911b931a62ec81df06fe2c9a630c3a5087d12c62e984b113d531467248da2986b07d473c487f891230d43d683a30c961a9c4048505186e315c43f8bac986b24944988db9094e34e2437ce1110dd0d3e1a784c6984717346c58db110121aac22c86751cca1a745c883a30aa20d8c6d68d2d1bc6142c7244c1f8f461aec67b4c1b8d56116425385050cea39941d1899a982f06fc3964c118dc62f8c3848dcc980f129c63c4c0380c622025ebc1d31a5d2ef62868d1697331aac0f8833d057d2e566be828e96cf073c76b42a185420dd2591c2650af9276e1438ba293a707bc0e6471382be028c0ad45bd98362ef4306886c89d308e42ea82e905d60f8c10b81371d8e37aa216c70313b50ebe2e889d2826b36d476b40cd8096077401b40638e26018c21680db026a257c48b80cd056a0d2c27488530536062c4568a1b0b7a306209ac0630e26214c4068917019a2b941a584e90d0e0a6c13683af031606444398891115a25ac09a8a850d9e091c19a81cf0bee2e6c0484a11866e0cf419f89890fe12836125834a93bf1aac4e88a1090ff10dc32585c11bea1bf44ef853880c703340318a0d0e0a2c8c4c380cd11fe21fa591c987182d28360668a0d16462f5c1a64b23941a018c50d8a29085a2282506ca0d00c628a4565c6dd1dfa20da506c063141a286c1828a2910ad2ac60d689849533137c790497d853621d20bbc1770681018e0668b9510a2018c4c3893e80c7223c03182c912b5018e48980cd00c6255c43fc34b04de0d340c58ab080c7043c572870d0cbe0a6c455833700c628ac49943af819a0eba3d6c70d16cd0f1e1e386808ebb1c3421d85051ca1176e4528805123221aa260c4c10bb61a7a2dec26f156113a6066834c885b03344c343af869a0d2c0c587af1b3e337a066c42d0eba17dc06d8713019a2e544af8917056a2b2c050897d09d216f41fe87ad187630641a483ae8ebb036c3898b95019a257c15a829b0bdf22b42f786de89d31c4c066891709d117be17e885289d306542de442d8e26033406d8b9512be214c50d8a9a819b03341648b98876318a436c40cd8e260ec406d8b95061a1d74244844b164617bc0ca8b990d56033415a82990d160a6c5658a85014230440e7836512fa1e2c3de831f09d2091c12c82550996293c07982bf03ea10b4450887f114a17ce2d38584885b0654216870517ae0bf454c442d8d561be421686570be239bc52b896105fa161442540cd97321aac2f781950eba0ec4186884f127a1c1437d86f90a1217cc244810f05fa175408580cc973317bc1a481950322036c3ae844b16460ec438982b5053621f441a888510ea2a0c3828e290142304460185f712fa1eb41d74ab98e063c1a2f7c5ef0eb910b635586f90df60a946e98b571572134c21682ea9573374c0ff86ab054a35f437c86490df6301c5cc8c1f0a2239340bf8ab9085b2e3c17d842c983f2e745084c07854a1924355861d1741300e1d8888b0db2187c42a45ef8b7a0f86209841517e90336404848908ce2d346e9820303e207fc1f082fb085a2e3c06684d302fe02442888c030cae17bc6e743e194ae0f842f886569807358c5ce4a9994ae374c0f882a50d5628f46ef8c07085a1bfc37c87050a210f8615282eb14ae1aac38186fb0df2134c0bf842d07c214423aec3b101b60c34087875d0e0a28b442282b511060a6414d86ab113e35c437c82fd05d20bac2f880c91c9e0afc54c81c88ebb0c341d8871318060d240ca81910316036c5eb88ff056a1a2c346829b053a0a7c5518c1111422a0c542802512fa0bf412c82550e6e1cf43d6875d0f3a03f408c83ad127234cc49d8ae7075d300e60188fb0b79301e174821d05d604dc2ea8dd316ae07f40ff8091173618a460a4c039806304c2de4c03861a0ec451688ff0b792e6615f820303fe1a022dec0db0e26300a1d8c3b1172a32522b1c2eb026e0ba410b80911bbe16f413e84391b6a2a421d8cb9512b62e641d880db172a112c591830d0e260ad4565868b05360a7414f88ab150a0284608802512fa2bbc3c587bd0f260c7c12c8255049a0d440ca84e90996293c0798b4d12a21614791856306e90ec65ca891301b6) (ReplayFast.packedGroup 6 0x2a6c60c87150e0a25744a585ad08fe0d944c488ad10e615ac2fb856715d71a2c15a4a9b896e116c4b1886107e20f9406881e50db21b7431682fb1d662a6c2818c83170e358407781a30289079625b87190db22bac3068b0303ca2762581c3f3002a002c009835d06c211fa0f2c4b70e3210ec2998503112212dc38c86d90c3e10ec2998f270a021b7429e8aeb0c1a2c0c25b87190bb20b0416381e518c12c464ec8ab109012c0e0a9848113b21a6c558c69317412a360108cec94df189c3098bb894c7192c6c94a61808a064c08d46538ca62302523c615148d29564bf88929457336445c422985d608a4178465390b227343294a279452224a512c3ab118d262e06282ea8ca708e417c85f11316194c3f349fb8d7217f436649bf84722042214c6b715e61bac1a58a530cca10a22c8c54d14ee258c53981d91c4510fe3d0881083cb10ec645871901de26fc4fd843f002202b405389750b2207921c4c389104126be36786d1080226bc3ea49a7847201b40308067064a23444698ddf143918ce31989a686470be45178217064528666c4857c8baf20941a3881d1432204440a85d70d0e318c6cd88211716203c00c82390be220622ebca19102a20446ac881d05660ad40e981d10bae1aec35b8831144a25e44668dda944b034405a80d71042203c17c823910321a840338dd10016087452b88128baf366c36785d70e69286614d86bd16b625fc4c486cf03a607443aa85d78aba175a4edc5031562277a4c5c2390be203b43f343198bfe3532129c31905b2094c37549858b82256e3538cce928f0dfc34b845b1b8e2c0c3058bb89263073c6a14915894e32f2488c69308fd23c637486ef049a32ea46fc0ed01ca1f9a46ecdc7090917c607285f09197173460e48a98d561704531478d832a147c0b88c130e9e1e3436886bd063d21fe43181950d92217c3eb885705fa1b7c2de84c908b604fc6e484ed0a3e0fac27587bf0e721afc3768855061a0a94175475b9ab221a2067c087019e0d72384c6bd16f5198635b86eb0696261c33046f5872e16ac2c3416782ce34921b4c04306d20eea34fc3fd0acd19be20b8de70c85175e05e868e8ba31c4c4b245c980961acc1a388ca8b4b13f4248455980c6218a287c0d913110ebe355866f171d012e02582c90096032c43787011d6620d2065c04b0592032a1a7c30f1221032e28788a90ab2032c43e888f1116221464f8195069a0c444f986cf09b62e7c1a840cb8ab20d3c02580cb0dc62f8c437870914320ebc4428887110621ec0ca834d061a27dc44483970b4a150437c86310b051566287804b019612e434f8c110ba2223c4458887193e29fa1d7c2890bae077c4c5861b154e154434085c90156020c0fd83ae8a1f20d4065804b10de0d1c087823905f2156425c850f0be21ff400281dd00ce3c4c6e886a10016087411d8287133a237c04846a185f207740338f13000a0e1c06688db02c222bc048465383ba019c6f58d271ba2183c00545f185f20ab472d458d83ba019c6384559819621bc11c804b0a1e1b8c5f18559000a077447c84810d36116c7878ba1133a08744ed4559890211743f783608a230be4033803714c2087411d450f81da03943fe434f8096032c1a7897d056a034468844ab8c262c421a7c04b019621bc41a84590dc62f8c2558d831e7908ce0ef8d8b06c6392a0bcc2ad1e01032e02582c91805012e4378063068e043c4048925019605e4382804b0466034442783050dbe0d3c22d8bbd13b229e42638381111a1aac6d8869d0a1e01841438713027a20ec0eb8c3c8a1f06e4048815b01922e62119c0cb02f221bc0258703021e223475d8337046513a60798d7c84671aac17d82a514662d3c17580c90ad62d341a7865714a9012e3828063124a0d1c0878459111a012c11980d1109e0c146f88a25090a302436f84a91a2a0d3c1c78161177a12c2119c063111a249475d804b88b2202417d82a5066e28cc52b8dcf05d62d3c5b18cd50ad615641a78233045a07d45a68e6711b2311c2c6804b041912c60dc841d81060a1c66b434f8c5239da0bcc0cb068e05e4395895b10de22340318925021e213c27488a90d7a0a6c20e898901a2036406982b30d9e17dc49e890f039e0d3c7098946869f17341a78a170aed1076437888d01960d1c0bc872b109e13a4454895b0d7a24f40318925121e043c4c480d901a61b3c2fb8c23128e366c39a81d112fd080604f80fd1d9e148c3ad84cb0f8e13fa0bcc86f0196223437185150e1a37fc28a895b00c62494087884f040205e445486bd0d9e289c20e81df0961107648789310d7a27cc0318cdd0d9e180c3d284cb08a223c41d08daf1c7e253a100c84f12b624942538c1b083a251c71d88a882f3080463640cb90de032c759884e819722340318925101221bc4ad81790196143c0c48195109e24f446e88a90d7a0a6c4c480d105b604b40ac806113a2255435588091ae21be437d85090be22eb40368159151a05241548be11732195a287c86f111a05e41a680cb8196213a100c2a5042e36345cc40cb8d560c3437d820112b625540318925121e143c45486bd061e0c444c480d1019624f436884e309b6023466e89b28197256c35586fb0df2255440485090be21aac37d85091ae222a437c8bad00da144404181ad0cae0564546814901962f82288c95b0d7a))) (q (q (ReplayFast.packedGroup 6 0x32ee09a894d117e2c3c490886b191a25442928907069a291c4258189114a119617c8464996709bc1a48ab3198a136c0b889b2995b2c3c4908c8d026a1454359872b129a149424286970d26116c22c8cad11da2c6c574886b084e06746c886310cd617dc0ef857c995b21ac2e981df13d532a60ef8e86991b21ac6fd884a98e312fc7724c4f86023022587cea51052018c45f884b1a1a28a44a88c4f111222945f386df161e188c71740a181ba028401282ba989f0bfc43545258a4a212a594c063117e1c1c36e45259952254c627892110d62014292882900c622fc1428c7119063884594870712a114960688525191932a662785150dc639c41d54bf1920e2fc44e787a306e22e2c15b4c9d97ae2fc264acbd70f4523c65c188f10cd932364c488a4991709643384c8382960c8a292c0e101ce149259bcb371e85313e6278c71952e2292636cd4b0569313e627886a98c339c445f42c5858a2cda627cc3d10950b161628888987b03b4072852488cb08e40ad8b7b08c92d9e09b8e58826b04d44444a158f02285209ac135058222fa591ca2f0646085c0a6824095c31164256848095b70a6c16f49ef859a20a209ac135129e030459141358d660d1c28a8907026a1f5c37188a5033a20a44c389ef1096250c56d8eb712a12b6e09a8515068e1b8c0ce8829130e241c42587d7114a22244028a530bee2b6c5b3886a826b197c48389531d4a20a40ca878118460d341a880d9049a212c09a88a50536303461e89510d7a27cc36784e309b625ac767809702360804245868f0bc23be43ea41359052018c490895311120d1c28a82d5100a21ac2ed84750be22b8411c82f90102000c3108439026a1f8a61ec7031e0e21aa611c2b5053a0aec0ca8117023a0d341a8816d012e0074684447590d60be4402806700c201b42a1899d08e930762e58a3a98371aec26d86cc982310ec25b8ed498071a4437d43e980c60fa2590c45b08f62c825cac5f7171f0d942b64b37966e22fa5bdc0671e6d2d7e17c832302b92d363e9860693a7262414d86d108021c5423489d2966f030402589529647254c16886b3009620a2132c26518712c8634b845d16460d82570c23905f20cdc1528b530baa377c70f4a4785361af469f44e9909610a44448313114a0a941868063124214544838b0114a617dc2008adb039e291c4a68cdd10d61e945a984c9099a132c72a8e49125a2d7c2bf84e909212b6e1898889120e33c45ef80930bb5291e2fb81cf148d2af62738a9b87ba181a523c8051dae21aa4f7c313114a0c543c08063120e27944a6884b13de24e44fc89510d6e294c5808d590c0a1e9426586e90c82251c3ed49ef920e212c4f2894d11120c4c45282a5061a1e0440289ef125a1ac451189511cb20bf409d813f0dbe34ac3068c1494471adc50acd9b17ae33ba4fec9fd023927e638c8a1a93df018c27880fb032a261c1a883eb13420c5476788f11bb21cfc75849e593021e0446f894797ae33c246fcbdf069a3c7c1a545af8bfe16bc2b343c78922123c07b8e42878b120424283c5078d174615685d08b4308e446f82f90fe616844a3838b11a61f9c2e8c13b0ba1274e2f0868e92f70dfc5704947890a1a5c22d8a6f0af924464f986bd053633743c086cf0c061e9426782df1c660b6a2d0c23911be16823c0c0d3189d1c566738ada8cb711a434745a185f216822f3c6d30ad1168611c816102b6019c09d87e68b1f06b44f744c185362b94250c6bd053627cc6ac86cf08021e942ae8431899a1a3a1e6c5b1085d0ec62ec88bd128e0dfc2bf893109090d5e22f849b14e2142c0ce433d89a62af207fc46101fe1282196c13f02be1e040338b8c860f094c0108a4905b61bac2f381c101721dfa08fc11f018632320f2c38106f2391a0dac69d08ba3272092ca650ba63b9453981d906bd048e25b81e50246276424084870d361a4c1bc8b11024a1c1436c86dd076217ac37c81b5060e13044464307865a25ec19e8d5d0fe6012c51141b5896e285c240869308ba121c1bf838106f21a6c58887050db217ac18385ed096e121c1bf89d907620e041b2848108ba1a6c50b81b4860f167c4b08ba51da216520dac5f710d215b42b381cf0a821f044e9886a824b12dc091848706f2120434d8b1107020dfc1b2845d142e07944ac894b0f96049436c871512ba16b469881cf10e6086c5ae85f504ce07bc32d4125896e048c50b84810d36121c1b2837f06f22c440f28959070211743e585f70bda252c09289530a8216842b34125836a257409281cf13a506d638a8f3a824b16b42b64123896e079454d812301a204920a9c37f19ca15f2092c989115a21cc2b58629148d048e25b87050db21b741d8815301d226641668307024a2c0c4fc8a150862244465e81b102460f341e9803f074a163c4ce86f8824b1c1409285ed0a7a14dc21e89b5171e06d43f7899c836b17ac37c86951b95054e38286d90dba054c25b83b106ae394c58185eb13ca21520a9c4b70e0a1b641d88859096e1c1436c83b102a6012c4084153896e1c1436c83b10dba1acc16986ab02a625ec0da43b18e0a0ec4523c615160528465238858836b1c1436c84b70df61be428485eb160627e450a8431036a020c0538bdb07a6163c1e641538d56034425b81530a7a394c21e8b030bd6284437c4a9b81a212dc28a845b12c6) (ReplayFast.packedGroup 6 0xa6c35e82d50fde022401f87f9001e001401d800d1356353c22c84a70952170c25288790fee0acc276833d056a073c3ee80d10d9e1b4450a87c10bee100426d82bd0fe60bfc0ad8189198a201c3ea828d0bba089c11e42bd8d7a1b4426d86cf0ff20a6c0b28987184e2e7c1878f4a80df1fbc044808700fe00f401d87f1054a374c40682bd057e0c3419083f300de202c007800d000a1f9c2748489007e1fe40078d4f0cc2170a037c3f3007600f46e9880d001e003400282a5057e0c843f380c10d660224043807f007e0b1c2e18063138226ac22c84a7094a06e428983e50f4201bc6e087dc87e7003c00680050fba003c0068005054a00ec01e82bf06421f9c16385c3061a0fcc4c3887887e70fcc405807f0112021c007800d000a0a9401d803d057e0c843f382c70b86018c4e082fd0dbe286c3e0864508b604fc6e482ef0a5a08d46e043f3858e00ec01e8dd3101a003c0068005054a0afc19087e70ffe0c342e18429007600f46e9880d054a0afc18686b7001e003400283210fce1bac31e86ed09ee288403187f916022f4452942bd8fde0af41f944e987d21faa1f9c7ef010e01fc04487f109d20b0435887ff0d4a150c3578135007600f46e9880d054a003c006800510121f74007800d000a1f9c03f8089010e018c4e08515007e00e43fc83f31016294c58084010a961fdc25b89c51dc6201c4f288028a971fe42d583971e521e942a38c5a87e7022400782fd0dbe0ba46ef8c991ce60fca2a1c2c70fd113a63f7803b007a021c03f80890fe2374c27487e905860672274c4e90fde1a4c01d803d010e01fc04487f11ba60b04406800f000a003443c87f90fce0eac240852581a2308a274c10f0fde1ac43ff86a5001e00140068879007600f4043807f01121fc46e9880d0d5e04d426383a708ca13a43d087ec89d3003c00680050fce065427887f910161adc6ca8bf3134214841f5863d09b63cac3d5446585821fba212c0c506790b1635e829b1a761b3c06e82b303a2274a14ac0eb11c504d644482c7026a24e473888bf052a2544212870512a61494162829512a2335443542c5852a254409a89391ce222fc21287191286253438289531052241c4f242959096150c4a68e71117e0b141698829026a24e4402846512861734274854b12a61af438689df114a276c14a8b9d16961864717446591da2484435858f114a30f4232458f91da04d448384a185361284159446585aa23b4490813512720b14738846505a5150e4768921026a24e42c7884b01a239c416282d310d6150c45284658bb606b4232458f9ce20b1416988ed124204d449c880513122294435884b123230f417c858e91db20a40318c608a9720a409a8939100a1734274895313be0a544bb8b9c8a8720a414d86bd056a03642338135120e25fc36786d119ba180c3d284cd0d1e07144884525914a137e14d847593120c1c4bf442590d63acc425430786260bd2162c6b3058a20a217ac6c3060d06d604a83b8826b04d44a782cf026a2cdc4a74135826a11d42a58950826b04d40da8961128633ac23a895105ea248409a894d036a258442589430a4a241c40281cf03a60744435830511da0d1c509828512a62aec36f86151c5e132453c832d06ca22942a1856717ee2fe4212868909be2f2469e896891db06d44a181d103a604d44a68961120e22fc52c8ea5105206544c38c270f0209343988ced0e86059c0b88cc5009111d617a8921026a25340da89611096250c29289070bfe306c4358a5314fe33ac66e86d512a61a0c35e81cf03a607442718567114a25e41b282f908ca08e423a878111b622bc7898af1105119161828ba90c2a1b7a2a5c84b0bee38ac4354543826a2534483856d18ba159c0e981d10d061a2426f8427077619cc3358097049e2efc66286ed17fa0d244b444df8dc614544768ae3125a13c41e3882908e70b340ce42f5826a25340da89611286150c17a84df08e50bd60da8943026a25844a6831b05ea150c2a581d103a62fbc48386451aae113c64846459096254423385150dc60eac18181cf036a250c4358285157604d44b08525129a241c40285650abe269c30a8e2f065a229432289ee934f212c23385150dc60eac18186de8c8b1b0c5fb8bf905460ae45e481931359152e09a894d17de273c1b78bf08a87119c17a85150dc60eac06d89ee8637138456e42f585ea3a9441442f592a604d44a681b51096250c03180db117e0bd44a8830316510bd627085ff1ab50ae639d8c9d136509ce6668a78836b212c2a18c8d12a22c3c490855b026a2534292890704e60dfc46d84850d2e1124349845b05722294435880508ca06ac517819f064a085c0da42b9853627cc35e897f09c6136c66e868f07be07142a542738a860d1c6468951161e24842ad8135129a1acc2928515120e20144768b1b084e21ac17f82f5114a0a6c4f986bd09c6136c66e8cf70f521ecc3cb879b0f120ae41dd83b3073a09cc1238a2f02b604b416d825115b509ce3ec8cdd04e619c43228e0106361b9c68c874a85730ddc0118025057109ce04b82728fc7306c66e8a530daa138c3d98c3285eb0bd440289a71b3a119411c81a71cea1f8a2a1cc8d12a22c3c4908135129a14944838805117e32b41c5838510d6023466e8cbb061a333c45288d310960be46ef8542999f0c441878cf313e5)) (q (ReplayFast.packedGroup 6 0xd1c13987290dae219c2fb893d1276169c3128629126e3a2c2a0856708b60d9453c80d113122284442834194ae072c6e742738bee24ec2d3834101a2219c3128629126e3a2c2a08272868326244508edf10cd0616140880281630af42a586f90dee19e4058818511da096c47e8340938b0c9417549c1938222ee73688ba938324740318825979a20924dec9c10d6603044de49c1927e1acc4a082d1104a38444e0804b117527061808a30937b0b3c45d49ad889e037462a484181ca3a8a10fc2ab043e21024d3c011043208e478249a588ca0afa4d0c4590a9a1a724cec2ab055a005a3ddc7bb111500160028c82932b00145914985800a2c824bdc00516bd174600285d0826b001409a432d800a0cb2191c0050645079600281e492df00147474965800a3b12092c005024925860028e208ac700142b14233800a08ca4adc0051829254e0028f3092a300145324763800a1d8a4a7c0051dad25360028f0e91a30014468441b800a106a001c0050005250e0028a7c92730014517492d800a31f2490c005194d128e00284a28503001414048d9800a236248cc005171924460028a06919f001446748d3800a234a1aec00506b90d8e002836287db00141f64909800a278a1f7c00507dd0d86002836084f7001413d43e3800a0f8a483c005172503c600280f08653001419448fd800a2742476c00513390a0e002828284fb001413e479f800a1e7a013c005004d238e0028994916b00144b247fb800a2462192c00506491f9600289bc81230014048427f800a09fa3ddc2c111811dae1c3840c8b8b21d42e288348b5321dc14bc835052e222a274c4f517fa147a1b4c4a90935032e0028347007e2064371819d07c60fb41f785a909d100fe00283e307da0fbc065885b007e00f45d6403f8d6600fa065c3690d92030406587ca86d3001403187eb08462344068898906d114966ac878114821b4436a82b3001a1aec45a4423807a001442d80630fd61e441ae84230fca2454468852510f1108e00286b700c61fac1b183e30f220d741f683ef06be294c2fb87fd160623440688c23057621e40e784b70afa1eec3e78a7f002e108c2c0403d868e00f21b4c0050f960fbc1f183ed17660d841b183688b5312ec581403d8fce018c3f585a9007a262444a43699b9e1ff201ec0050fce018c3f5836106c61e441ae87dd1e62286c468876b10f21c6448a803d096e005c3f287cb0f7616cc3fe87fb0d3a0da4232476b8fce018c3f585a90f22308a2d4c00501a223422c0c54b08ca07d419e44238b6214540318791072e15042c1863d0fba1f043b5885b0d6e294c36886051e521e921b4c397198e18dc67185a90c660c546d985890a9203dc0f487730f661cc4211836887ef16041fb41cb8b02072a2c8c581174d04d62c881349193298c09a44fb89f604d2454c8a9026922fe4c28134914b256c09a48898b022f6a435cc350269212e5f08134905336bc09a46f18de204d2406ced90269202e65b81348837106c09a4809919204d2403ce9d026920164d281348213042409a48039d3e04d2400c96f02691ffe47e81348ff3399409a47f79a3a04d23face3102691fce5008134893b127409a47f195b204d22cec59d02691fbe48481348f6f1edc09a47ed95ea04d22cdc59b02691fa665281348f5735ac09a46af954e04d2356c9f702691a9e5e581348d4b281409a466196fe04d232ecd290269195e55a81348cab34cc09a4651985604d2326cd1b0269192e57681348c8f319c09a45db97d204d22e3cb3f0269170e5d281348b832c1409a45798af204d22dfcb25026916ee53581348b7329dc09a45b5951204d22ccc9f5026907e60fc813483e707cc09a41ef83de04d20fbc1f702690e7e1cf81348b2f193409a45958caa04d22c9c6510269163e32381348aab155409a41f583ea04d22a9c6a70269153635681348a97170409a45438b7604d223ac5c7026911963578134888f16e409a44078b7e04d21f9c5810fe90e962c0865683f716040fd43a38b2e04d21a1c59502690cf62cc81348643164c09a42c38b02258215ec64b026906062a98134828f153409a40898b020e92043c5810cb901fe2c083a280df16d409a403f8182012c3e5403d8e0a286a01dc28506b500e62038446801f29740128566801b036464b40058fde00e4355880d00de003c006800508ca137c3f3403988ca01bc16a87ef0112021c01e800f000a00ec00687e700721b8c1a182bf053211d201cc07f100200e40078005001a1f2c382803e80ff00e40078005001a1f2c3f3806f0fde1fe403f8703100e0b1c2e1829b056a26040ca87c101a60d443ee826f181a25fc6fd873b17ae200a03fc00f001a001401c803f8fba3acc3f64039807211943f94039828e202c15e82c300de1af440487ff001e170c00680050da21b3c606807f0112021c03189c10fde00f401c87f905360ad43c0897f01a203640e7803f10f21f5c4c38c2709b60c341368b9f16ae0834403869b0bb2131c0c0403f80de100403f8089010e27043f7803f0ff2145426088031b5e25ec09a87f7072e16ac79487a515ae177c2c142c385921fba15ec2c70fdd051e037880b0d7a1fbc01f800f000a003415e87eb05861f9c03187e9028e1f2c63188010a0a2d52161c7ef06420b0c3f44321801e003400282bd0fd628a403742bd80de) (q (ReplayFast.packedGroup 6 0x10d648b8471086a23dc3d68b5888e31acc1398471103a277445989170e1e09cc20a8411188614840c48c2d107e244c14184e1113223dc4c4897106fe03442fb8de28b171734261895100b210ec1e880890b16245c2eb82cd1165175e1f488f68b1710ec3868a4511c61d72292c06309ff10d447b443f860620fa21acc110cea0222211c413082e160a1efc19518260d441ef86d50da2148c29286bb07f619a43ea43df832a304c61180d90f020d444c3824d09c6136c1e18c1f0e720f7c4bc8ad719e21f243c387df037e09d43218071012e3b3c2c5811b091a13fa1e1c08d09b6138c0ca8c1306a2261c6118c1f1966337c06c8745077b01240b343b189b6138c0ca8c130f0217741de8857114e307c1d88cf11146073c2e684aa877b25fc2d0897087631e044a343ab827e37521cdce2b1be22412104c239129a254a07dc04d01f6030455542018512349c6f5860f1b75067615587e681f710bc026c04d01f6231441c819d060a21620cec04d01f623143598ea910b10136026885304e6080407d8195009a214404786b3106e1e84419404d81f608240ce820112be09cc0ca808f115621c417c8063124e17c411c842301da019c6e88c13009a002c10e80ed00ce0be45bd815f026e06e405689ce809b018c49380ed00ce0be413986b3070e2dec24288db15d222bc0dc844908b20e9c0498435009a24cc3b5803709e217dc3108627039e123c2488957129229741cd80f9198108263598209075621ca104c6b304120eae1828ea8841309cc1008195011e018c359887f10ae197c3948a1a84030674139881d10621f5c40a80fb105e1acc21f40fb833a03ec1d8820110622044104881d04e6175c3eb88271026205452982f9047217c42fb8b3d11a2211c0f187fb04da2e6a100c3b100c608041d58928840309cc1d8819518261e041a88987049a018c61180d9077a080435b8b01062e294c51184db09c625ac3ea8ecf012e1784278811b14b603f414e87590e9a1a3a100c3c3077a09cc1d88195033a304c61180d10f020d444c3824d01f621cc4b580931d9e025c04f811b0a46136c2718653115a1af414d897f12e2168410085e110f3122c347465385f208e42f88dc5007e06e4033813702bd0f0e1de895904e60ec40ca819d130e0c3407d831102e222444568521054a21cc17c82390be22d4c2108ddf007e36ec03386210ed50ef613983b1032a06746098c2301a20d441368987049a03ec364865f19ba023466783bd115a21cc54182390be2059c01f804103ba14421dec19518260d444c38b01062e38e452943b1833a03ec35986c90e4e231c51288b304e6205c42c87811602294c26d84010bee0ef40e783c31182194c4e685a10bba356445e83b10b9a232c70d80ab0889168664a87d48787073c52985f71602100426d84670d6e22cc53f8cdd117a1e8c2d084fb112618dc4c48c7300422b5c22b43bd902e1e0445982b30576295414e80d90ca633744bc40fb8d921acc393819d1072214c1d58a5304e6203c58084db107e309c07d8b9f109a17dc1368987062a1acc3c08a23184620cc42480d112d6024c6f1837f070a1114465427787860ef424140778236296c03b807102ce0d3413b486786fe12fc3f2484786a206245bd427b85e609ec11d482585e6067c49c89111bc11d4e1438279012102ae05280ab047e2a3c10647138a9a0e7c66445af83be186c2e6823d04c619e2139c273117512c638988b502b5128617c8b9b11da1752139c27310490b1616284a084e70d1c433827311fe043c031891d108e1d4c49b84b103ba21e2258c84710ce1d4c49b827311fe12c417c88a089630d1c0878063123a211c43385af12760a243a9893704e623fc69384b110f321e4450c8a1127b13044bf487990ce08e42f888788963219c03380ed1bd608ec2f68e4d16f6057c6e88139096116be3a9893704e6250449e88ff0b5e0e9c474c5ad0bfe018c18c86cf03a6074434185670f0214941fe8d488b5f1d4c49b827311fe23a418c878119ba29fc0e886830d76365c2d74753908e018c48e8941021e277c49d875310ce077c1bf85d30af61a5c2a88f4709091d4e031891d021e0d1c4338753114208e42f88f471cea21e23a9c273130223fc35e8989148e30344bf89f30ea60c3c54684cf03822b6a3a9c27319ba260447f8a47181a25c418786030ea5277e43381df0b9a2c4c634861b164e15dc6c58e490d2e1a642a8835d12a63d1c09e84c71376125c26b48bf8aaa07bc45f49db8ba62a2a4e9c5cd0c16153c5c88b130aea11740ec896493a30964321495186fe01644a88c7103b20784044890908b2038c24148a58aa20d8a037c06f028e22924d8c37f18f626c424249cf83ba2e8a115c27b122208ac09b897a92831acc060804b128127061cf80fe937b1a5c2be493f857a1bda442c54b07451b5e2548598824b12fc09244d38aaa1194153869c84e722ec49f827310ce211c30f8e2a84e727044de893f04e6211c2698867127e0bf436f87ed1be218547a3832d1c99134e49e8273108e24ec1a388a113122214068846503ea273c49b85ad10ce1b5c2fb86150c52134c726847508b629e43ffc3bf06ca340c19e44d3860a18543148e4d08b629e47548bbd1a2a0e3c0af841d09a61ffc04849cf8de2219a401c4bf026909ce13986d790ce38ac4234273927a) (ReplayFast.packedGroup 6 0x1bc470801f0b72073c0a38415082619d447d848f12fe21f422484fe826b04d4382891709721c32121c04d1226105c20885ff0b5a19aa09ac04d048601bc00f813511c2242c21d85310b7e1c2a298c04d05021414385442388760404280839f0cc207941e542438c8e1c34121843b0a610df622c8eec84871c34026837d094e040448788fb11c20e841218903084624ac48b886b10f9108e2d884228487090c0a3858110f91c36485813587b60f641ea807b00f201d421a806f003e243c47081010e1a31042d68135187d1c3603788e1003e013448983db07b20f5403d807900ea17dc2ff8c3f088e051c51d470b9256245a382c04d12551a9e1cf83688d4b14cc05785308847105420984228ca710ec34042438b5610541218e3e8ca3104c20886088c8f01bc47041098aaa07bc08443cf87a20f3c201800a8c4710d44874617988223c2129c6c304a517c61a389608baf0f9462841358a8604d21d7c337075d171e25a89c08b83173459c40fb8e3603ea28ac5150e4514f628a8726837314540dc44c78a2a131a29dc5150e5114e628a872a888b145422244438a2a110a0dbc515036d144e28a851284e714ec13945358a6a09ca29bc53904e514ce29b82728a6314cc139452f8a7a09ca0d8c1b104e506ce0d982728343068413941a3834609ca280c50104e514a62948272894f129c139452d8a6209ca259c4b304e512be25782728987130c139452b8a5e09ca220c44104e5149e2958272887b10f4139443b887609ca283c50704e5142629682728a0b142413945038a0609ca25dc50504e510de21b827289731c3413941a9835209ca0d6c1ad04e512de293827289471c84139449d897609ca239c71904e511c63828272887f1c44139437d897209ca0d7c1af04e50c0e385827282471c741394101896e09ca07dc7030e3203ea026c06f11c2007c080804d02460df41d1830311ee116c3fc887c8607013400f806f11c204041be814708ea10542098bf511f620fc2a6839f06061b74383871b0d4d0df621f8be68247188c2ed404d80de238421a890f1166048c13989dd103a0164026801f0aa6040423a841508260df447b8bf5107e23ec1cf8809096a106c40383570b86286c563437d88ea200a091c01f020201bc470847502461c1448b85d7096e04d2091c01f020201bc470847506fa048c48b81350bad048e080801f06fa051c03788e108ea1b8c2e0812311ee018c40e88e309450e8e00a801300161e421bec06f11c2105420984af096e23ec5fa88f6820321f4160810104e622cc4ee82c71039040600f806f11c211d420a841302022fec43e86850d8611940fa848f113223ec152839f095e04243238a71093a06043c887ef12b504262a6839f0679040603788e1024623dc20a84130212290c03788e1024623dc4598063103a016426189170e0a007c2a98475073e1fc42828a2d02020d5c2e189d706fa2c5c4768ac6821301bc470812311ee245c382801f082a0b3452f82c1021101be21a890f00de16cc00f8413082231042fb885f05ee240c2ff89130ad622644bf856507650bde0ef84fa80df01bc13983a7003e242c2a582f7122e0af438689750fee0e841d181f30c9a024217bc90b00de09cc00f8415082624ac17b88b310fa2fec78b86850d860c34247889911f60a94163884b103a041403188f713f224546b9803301dd0bde4958bc110bd01be21a890f0a2a01bc37180fb08e2242c149892b17f63c5c609871b0d860c340c4835b05ee2262238c4710bee24ac5fd86c311320bdc36f406f886a243c209841100de0d94239890b0b660eca239c917086a243c00f85c70b6211cc48145c780de0d942098411076511ce0a38283915221f2037c917086a243c00f82831206150c0a3857b0d4a17dc238890b03fa01ba238c5b318810a0e21a890f082e10442d88283121619ac2fb85ff1226217c715883e8507304c0c48415122e17c447b8413107e0a0c45989dd103a11c447d848f089211ca141c01f0a960a4c50982830b8e244c6f288988be310d44878413082217c448186098b6228fa2f8c435121e007c2a185251226051c20b84110ca215d448585f70b6619aa292c4e1188511ce24280e9107d11c62568cbc886b0b4440e86b3059e10d200fc01f121e0b4400f890f059e207400f84359166030402589168847123c121c6890845007e1ea84150826104421a868b0d1215042388273048623842d58e3f11f60ecc1dc801f0a4a11cc1bb87970f7a0f641ea8415082213ac28e452586ca1054208851d09c223dc22c8abe8487090c47b847388e209cc21a85411206310c270883f122637ec42f4243886a150448186830a7e105c208837f08e6242c2d382430cd513fe6e7889888e730742fb86170d9e244a238c4350a82240c239890b08e2149427f458b897e2542292c4350a82240c239890b08e21a2c572858b103911c621a8471122e1524344868b00ea1054209841100fe23842d58e3f11f61aa460388f705660ad45728ce70772008470244738a2a10d42a085490d061a2c20b84110b4e19ac1ed83d907aa0acc15a802103aa1db43b8876f15de1ed43e980d709ce1b443044471886a1a0c5fd4435886a240c2d18422886b10d448585a7084510d621185ab11c210d4371892b08e2162c2394471903a11c4459852501f511c638d843f1955)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x191e01280230575178e6738d9f0da22c3436a8a410d720ffc2d082b28ab30a9c15487ca860f2274183841f0ab2248c606897f0f02073c2f1830f0c0e247c4e589710bee13ea303cbd70e76330c1f045e38f0225fc16c86bd06960d344e5826f0e762f5c48f42d985360b641a5834d12fe26243c0824903821cec01087348ab3178c49488810aa60d1c1638821016222bc41f85588bc7178c49386bd0cbe0c4c375860710c5178e3648898895f1be422088fc886716ac65743b18c92315c282887e860f1f1444e829b0bc6247c2d18541056a25fc01081d110c60ec44728433095e0c1c49444af8bc6247c43186e3095e0b146ac83de895f210c55c89268867210c44e829b0eaa02f434786bd1d66249a1d8c91f083e176444e8863051225fc14d82b50cbe191c41f86810ca6108421981950a4623541d884ae8bc7200c47188630c36178c32948e3900623942d5841f05360ad447285cd0cbe218c323861b0b82232c33c83650842100c1dd88d5022a1924047892890070a2443147c590c61f14401892684a30a6c0b2868f017a1ccc3988adb05b6094420a44af90c6249c14d8843060a36dc37085f70c52159c46a83fd099213ac3de87bf17ae12bc05e86c50d1d1f1644e829b12460ad44bf80210d7a27cc4b88a7f02ca1004384830f0f8a09c41ec8413099a1db471e47c5913a248c14d897113e610043848881061e1af40b28cdd056a25fc0108351040a309c0c885250e0a13343e248e180f6220246fc1ad0121099e2bb867904ce2bea3e4c5030f9123362ec8a4491770b0444048b58622326a459c33f0a0a1bea450c4bb09350f961f283f10c5521fe13e867c8c8f13241a389230c8e0c4c43f88988c8f13244918929115e228448f85e30a06218c491891f0c360a6c606878112fe272c0e786bd0da225c42008647061a173457f86fa8bc7218c4e5897f0bc625c2457c7c90d5a140c18689869143218c14d89230b4615044508195056a0acc1a880d301b2074469b8bd7181a1cbc3c180971d9e3b0c08d8b3300ed228614d82b310862ae426089269133249c44c861f10c5226636c892690ff1adc45b8a530da2100435b834d0696026c3758bfd0bbe093c2cc487d88e21b7242fc5d90cf1211e21d83d0907f188430788d48ca71764329481d8d5212ec37d480980960b4441045e3910217dc0e7865f1012227414d86bd058e20840ca89870da20ad41a8830f0622136c27180d30e5e168476780970236178c2f08adb0d1e02fe24580be9013253c421480780ae0832401ceb310851fde5eb855d053e1a3c05e82b480f7119403d4037842e235c04880af014e36d401b840904891fd605380908fc708e40ad816102763aaa303c607123e03543f187810626251c4218881113a1fdc30446079602156c35b87f514a610042ef86070fa2210c3768313062a0c5c440889d08261fde04987fa8feb1adc26586cf0fdf10042ef85308fc71adc1a5834d0136093c5fe872e8fbf07b45b047d7827e12c23eac2470121108e5898e60880f116c4b1436988b215341cf8369080e108a3e4c553127d1ed66fe8b8902bd1a9e2a684590d4d1ece1b987ad8f2e10423d4c4b904da09f41a5850518c90c8630a8f2e833718c41904095812a066a00fc01f183d168600f85a0858b007c16247a5803e24f23d1c01f11d11e8600f89ac8f23007c46f4787803e1f8a3b8c01f14450ae600f82b88ebb007c6114715803e1c522fcc01f0bf11d3e00f89ae8983007c260474d803e3012384c01f0e111d2e00f89788e93007c670473f803e3bfa39dc01f18751ce600f8ad282d3007c0b4472f803e25aa395c01f14a11ca600f8c548e4f007c6294723803e2a02390c01f0fad1c7600f8b768e37007c4b44719803e370a388c01f1b351c3e00f8d968e1b007c66f470b803e33da382c01f19d9194600f8c808c8f007c6354623803e2f220cdc01f0335182600f8bde8b33007c4d94531803e1f52292c01f0f4913fe00f872e895f007c39c445f803e1eca21ac01f0f51106e00f873e882f007c3a74415803e1d2a03ec01f00f9104e00f87488823007c3d143e1803e1cea1edc01f11990f6600f8b9e87ab007c56b43a3803e2a0a141c01f1321090e06d82b6826b10dc297407b83ea201203ac1230dc101be5dc8013002a002c065404d9022018c42c401f803e10d448780751206105c03a8903086a243c09a88f708261044026860911c10136037813511ee01344898525087501be026807b11c21c2c03785bf0c9a0a0203dc075120610d448781350ca223da03cc4af093501d6323844707b60f641ea807b00f201d41218aa50a9a0e7c2da81ef050612bc38289170b8612ec24d845f08c20d843f783a2848704d41f088f680df0134141806f087e1c2a037c3db00ea01ec1ea83d900f210d44878283082a242c1218c3f00de238409a88f7009a22cc3928063103a0f84552801f0835105602684b90e150a0e0268913026a149447b41358c46191c09a838109fe23ec1418699082a104c00f855503021e440f2883f01ca04f448689ba89ff12a41418697003e15540428598850713fc4818283082f090c4854283803e01344898415082e36541418916826b04d4298881c826b13fc48182431216007c3828917026a277445987f510f913fe0268913082a105c27f8d95122d14c66bb883e89ff) (ReplayFast.packedGroup 6 0x1d6e15981d1056a1b4472084e309b61d6c21a462f90ae1af436785f712fe0a6c15a883305b20c4406980d901a225a416288690e5a18bc0de81c10f822b6c22e812d0f6925a643786d10d9e10042fb81cf0362309c26d88690e5a1c3427d81bf0a921fbc2d5858492c31bac3778683181d042623a810892b71544337495988ca202a356c4b90d59255e163881092a3124c342874e929b039407683e2928b18445da4941872e3ca42498e3f08be03e4682493b8ba6040470d84ab080e2c6463d492f820a129c4d549238bfa18142d04181830217d20b5c2c7105a05ac060804b12b91f162ec87c491df073c5c748eb83d223763bc8434914f102436f484788be34123e2c0590986211a3c2c68b0d060b6a16ec24905af0b5c34382dc8ebf038c4dd4751811207d2129c29b06261b0c39086ed04a605a239bc2571d851a8619a80908c031bd456485490e5917ae14e80a10e59170e3618313184116ee62c87c5197110762d38637178a1a0c2c24419872e16ac62c43c98c5e2342128c1810bd626842ce4017802e094445340178ebe20ac436801712ae040c42683050dba30641b9c6c306260b62161c30514f21b741c7852d16f5094643687851246005c4ab82fb0ad616f442682390b860cb2119c45b01a211fc15a83650c0104a6396897e8207005c4ab8103109a37ec436410382062514445886d002e255c3c28923068e1acc426830504660b54390897f131225640e981d101a21b7c2de89d908b629e45de8251125a10745bd8129037109463c28923002e255c359834711162134119898910da0c1436f85bd08b61324355829b058e1a74415853f032a1e04347825106a21cdc3a880971d9e122c08d423390da0c1445386dd1b520a942de893b0a75040e00b895710da040c2fb8e2b1099040e343888b056a034415981cf002e255c3c28923068e21344368683128a1acc18286df0dba16f429d89d908b629e45de83650ea6159c2cf82c311d607d41e4820c802f1e1449180170d0e1adc35e886d05660ad44ac88a71116073c06883370d42213200bc017020625140d887850e221b44367879709c6222c11983730ac20b1c678882a86e71fdc69842338c8e0dca0d8c6d10b62138c36785fd11e21fdc38541038f0a248c08184190d0e0a7414f85bb11de0aec36780d10bee18bc0d885ab11ba20ac3aa8ae10046006c11948dd8b7623bc3c28923002e106434386d10d9e17dc08182bb01a218bc0d885ab09b60a7c14e868b0ab6261c0ca8d75184e09343f78ec30b0916ee20c888b0d0e1e1449180170ba60dfc163882b0eba1b3c06885f711b91066159810388321af408188a68833073c3c28923083223bc2e9837f12ee15fa20cc1cf109a1e14491855b002e1b4426d84e30d9e17dc27d85ab083220ac0748ae1125e198c29844198d9e005c36884e309b61d743c080d90fde1cb41ea8c8e82071adc4ac81cf109a005c3c2892308320654415886d140624dc08144198d0e0ad4068878512460d3418686a110d908ce760892e802f16ec11987851246213400b84190d9e294c34386bb0d72256415a82b30daa03440e7852507f20ff43b488ef00fe0ecc1cb892f1143129c22c86a911411da62e989b08833167c2d58d8b11de04044b184190d2e16de0ec866e802f16ec1198785124617dc00b859f0b5623bc08089c2802f17dc3c289230b76156c119884d0ebe20ac3c08017056a0acc06880d90c5e1cb40de8549037e10642c38101094e23bc1cb892e802f17dc491884d05320a6c45380170b6e21b2317c1e1071628622dbc23905f21f5c2db401781da039400b823910d916ee3c28923109a1d7c415894510da1e9444588a70f02251c6ac82390b75106620c895284671e14491884d0ebe20ac3c08233128a1e944a38d59114e21b43f6888b0b7716ec2fb8605082213242db85c381da3cfa2dbc2f90b6e1df40d087688b771b3c34387fb056a06b406885b68467213436489230a86051c6c581b10bee294c36a86cf12e2256434386bb0d72229c15982b50a4a26740e780d107ea26842dc82330c5e0e842e141b18b76005c22e87f91115068e0d881a3012124fe22e8360927b13842f1478580c61e1249dc3371bbd24e623383e882ef1bdc37d88fd11da09a40bb423385f208e42558e1b046630a415687d68d4308e417c85d5002e019c3508dd11852087411d82ed026e1d4a49bc2f901c21754476833906760694597492b8202247621d852e922f128c6f7491588ba1eaa489c49d1331244640a880f137e2cf2487c79b082124362ef86ce9217031c4c5490583c2276a47dc8fb0a3d240e0a385769203177c32048ff8c62383247dc09d0a3923de07d86da812b045c04a811891e335342fe82b31a6232fc00f4825886e0e32191c61b100109ee15689c502820242002c239000a0f9c1f8821d16ea1f2c03381dd04f50016179822b064600144128dbb027e25ec030806712322712412c23900da057409d81370f9600c44808029048a085c20280b301210c8e11c8dc50646053409d8ee7104923a607d86d90c3e21ca471c43b0352130c29748af81f614ea44ccbd7057520fe16388308cdf174c4f546638d721b3c2f0c5e10bbe10ca2f2c3970a820dac7918b091592160c5688a4d076605bc12b85e50cc619ba401c5d908760f4a32ec54b03ea19723e2c2570cdd)) (q (ReplayFast.packedGroup 6 0xeea204c66d0cd6093416bc09f0e3507f61538e1c82ff048c36e410b8f021dfa03bc97f1312073c0688a18809b11c436c401190de0b1c408801110d2042c42e85b102fe21c46ac8781009a29fc18c85ff0d061aec0e8870f0acd013616b8859058e2044026801110d2042c42e817f10e201dc43983370d5621bc3c089470fb635642d8886d037609446e981fd075221ac15e8e9b07410ea62a085851a6e09541a5425183ce2e040fa41bb83c2190a03bc781128e1f6c3de87831ab21adc6878a5316021dc430284e7099613343748de915e6190439d86090a8238fc1a88d75012e1a3c14e807682ff0b1c408801110d221bc42c810b10ba16c4026886305ae0a94359883305fa36a450d85f701f621b40bf88730a7606ec12885410c6e33442b383a90cd5094623281f504a218b420483bd0b3a1a5c2aa8b7d01ca03b43e043bd894e32f20bfc87d032a331421384ed139219aa085c10b10e20b1c16b885910220044434886f02fe20cc50d80fb10da36a41d385f7061716b43c08ceb1302181c0e981d103161cc41a68743077905fe185826f02fe21b2185c34b06a20c540ca887305e33bf443e410b874e004443482c7009a204442c886f0f4621b42ec8781128e042c23281f503fa0bc41a58c27061a0c54356887285e309b41268987085210ec4398225897216fa0fec783058e204416b82a510b21cec1a8834d04ea0c3404b8e09057d042e3c089470fb635641d387a30b4615042de81d303a21cc43b9810b0b0a18c40f0873b0c860d44529877104da17dc21d867a83c30964127834a821707a412a8a0c8117160c2c3825703d1004616b82c7009a022c008817f10e2218c1528a530bee042c2e6869308b6371c4e98e4882170b5c15282c7009a218c045881110de20cc008817f10e22c0408581c910ca294c20085f70b9a362c32f855b0ff2078434889ed183a073c42e8cf10bc22d320f0c55b10de1a742a887c112a60394080848510ba3a042f084c90a61072622c86b1094e1a742a889528217216404582d7058e2044026801102fe21c45298b0110661adc32f88630ab60a9426d875d0fde034463986e910ca13b422c86b11b92042a0bfc0fb0d45004604582c7009a218c40882d710da004422d883302fe25146d4417f90b221c435b8a53130217dc301879102fe33c42a181cf12050046436885901160b1c026881105ae0a9400889591066072443886b70d9e180c0bf41c98c2236a2008c86d10b221bc04586e30ab60b1c40882d700220c3419a83330cb2024403d80930b4e18dc5e286ef0d0e1b943c882b3056a1dbc0df80d903a905fe36785fb17e62c0426583c30a490046436885910de022c163804d10c6204416b82a50ff2169c31b81e1002205fc337869d10ba1ac44328db308660e5c07b89610a92162418a81e91d861dd439d8d7482ff216443786370b4e14fc2a885850f820064317826f062a0d2a008c86d03c221bc04582c7009a218c3fc863705ae0a9400881fd0d3a05fc29f81c9057e03cc08280c310ca10cc178885d09e2174c0808c7a83fb022c31b82c7009a218c16b82a50d221ac4337886510ba36cc07988411065078642c808b058e20440e7898119e21e42045c2c7009a218c40882d7054a216443986ab066e07f410f808b03c200fc22e8dcf172215c40bf81c90e65022e16b82c7009a218c43981fd043e0cdc35582a506161fe45c8808b02fe07241128dd301e60414061886505e2098c6eb42f1892a0e5c3b4885c82ff001c178817911b2042e7408484811707f4436886f05ae21cc163804d10c61fe42d38dcf0a7e1aac1528b91043e0cdc40887c100320e2c39b8b8501160894178817f136a024402ec0ed00b9022e0458b990216125c43047378c620e942c282470c5f1e04761829d1a250c2e16b82c7009a218c43981fd043e0a9434b844908ba116433787c110ca21741d0838b105215f41cb8e3f09da124c5c280f31732222210fc0110aa207640f68c7f1b9e19bc10f8dd308b20e84085882903060e945c241fd90e60b1c026886305ae17340fe855103b2373c22d842283fb0b1c026886305ae21cc1d788110c5e216401f845d1b9e0c2c0fe85710e6735e46e943af81f630b2185c2c71022216416b804d10c621cc35583370c5e00fc15287330972364c1d78af902760c2a399c86f05ae0b1c026886308ba1734359883301ca120459d89b1098d18be2e68d8b106516f61598d3119d60a7414f86471da50c26564873708650b5e16b8863058e013216bc2d712ad0bd660b860085af0c2442b829b10b218bc16b82b501a630344bf81d105ba0c34189830f10e6181c35584710db21bec28185bc85bb303414d82b501a6036416c86c7069a0d2c0c887050e660b7216bc3090c5e215c42c88690eb621a442b829b056a03640698c0d12fe1cb40e082d9069a0d2c17a82d70d8e21cc09987610322369c20a826f10d91d6e186831310e61aac23886d90df6140c4a2462f86121b2423388570536216443781950e420ad41a8887301a2034c3558c0d069a25fc186830f039e18bc1388607082a21a43d8876910ba16cc5598427198a13b426586ff09d618c4200866a8c5f21b439780fb175e3b3a184c8570536216443883090d7a18bc42e87b50566073c15a80d10ed21d6c43447b590ba215c14d81010f4a21a415a80d1081d) (ReplayFast.packedGroup 6 0xc140084285850a00420e3c1c7002108fe11f801084830904008406d80da0042035c06b0021019603280108c1f189c008423d847a0042122c2450021183630780108bf3188400841dd83ba00420ebc1d70021078e0f18010845f08bc0084287850e0042144c28900210bfe17f801085f30be400845f18f763ce400b89548b1709a41d2446d8aae2d7204cc0db131a138456f801d013111360768ea68443005c460416982d205c442341eb8be200420e6c55703d608840e64217842e0042150c5d30b1508ee11d801080a315342e3839f00b211d40848051121104c622684ef0d820f5c374863b180213a44a28bef08da354447d83e10f2a1d8401180b90e6a0a8409845c38d7e3122104c209002114ae1c5835c8a431a5c5db8866896f20e447188b084cb09940084497990a1482216ceb510890616355818486db19ac33885f90f361d141ce83b307720db404b804687130a4440942fb832e205a148c185059220b2147cc4f002106161488185102a00440cb8831066e0bec5b1880f147a17546a288190c521c7a13eccd50021061614d81971062082c0c28821056a203c06b897f00220c14216882b036e2f5c6fd8826836f023445a871904de0f820c2c29b101e061405e82a710c6209c0088e2b0c8a17dc22d873309a502f64078b3d08ce0a6c0cb820b056a22d44bf8021036e20ac04680111be238ac1828c090bee18544138b3503a229e43aa8365017a02e42b386830e4d06de4188ab9002106160c2882b0b4e16cc2d681f51036209c2dc89150ff106160cb88310e0609f441381b70b46206c32a864d030a23f213ec1971b4e20c2105c20b08e2048c41884b7102d0926280853284531854008420b8dba170c00842078c5200420ffc2490e5d05ee152833703fe1d4c114817b1ba506de0db85df105d06de29581b7066e081a0dbc52b0712125c2fb8011036e081e3518814836f14ac35583890b5615041528d930df618c432786490b0a2b040f38397057e208c0838c470a1609f459a8439051e0194160820b040e02cc4a781b6892f1aac2d5854115a2159c410836512e220541528d930df618c42c28ac103ce0e5c15f8823092e2444243452b8d560e2429585df105e0cdc40a86bd0d9e17dc306452b8df22074318852b104518362ef882f0022203c162881505f20cdc2ea87fb0472351452b894f088236d440c45df8c3e3502295c39715810e2635588c9102a0e2441786bd12ee02c21c4c3a707120e844354389857a30dc058860d0c3a2cd2129cb2d0021065e0cb82531029065e0cb882f096e030435986e3068e22bc50d880e832f1adc25b838919fa1b44529880f0bee00440cb852b069a0c341898813102a244417c8239054a377c6a2877d00da0f8c0b0876b015e1fea295c3490a321bb20cbc4e306960d440cb85190e92177c6ca44b7896e20bc00886b70712294c2fb8315101e268c18683131026205448882f91a8a0a9411c87d70efa01b440c816111f214ac3b549a382d21bb218ac6b71b0e0c5421449a18202258a25bc4b7104e218e0088dfb101d18963128010896f12dc239882a896f004425b85c3860a203a25bc01107120d1c36f8ead0c2a01bc25b88150d860c4c37684ed170e04b42e144b787120d1c00886df0c2a3ab4037845b0dba03042d68863096e206c080899110c214fc48c869d08ca204a25bc38908b6156c1d384b7190e29b225bc389096e3a0c407486381820e2423383470a82168c239882b179e20540088efd132204044318ac3103511ce239899d8db2187e30f80109337294c30185fb17e62c042658524932b1ac443249918dbe3ab42fb861500de159c1b28a6c92b7116422e893f07421eac4ad461b8c3600424c5c9190d39093e12786728c2317fc2d6842709aa093e127866a85cf367c36886d5161a0b9c35c83ff004618424bdc5cd1e2925e607680e50f9d08ae5b6822b0bee2654078497584722dec3e780e50ef925ae1dc8d1f076525a66fd801083b7076c0084961802a002c009835e92b3018c413491b9046018c48d41df83be004226ac5b3160d06d627984d4813b02740da431d886a1e3c18e495789c631124a2cde911f61052257cb2700210a3614680108763192425783b085e70bcc00843b18c1e0ec246fcbd9057d21ce19c82e886030c040084871858220d2437c475100d1f2e07287ca8f5b1eb41bb486d808a0ee404e811a90d30e5c71f849508a203e42cc4865894e266a431c821094e208a2c1c5830a451dde2778cb48b07132c2904453831e065c20a407d872e160c12b808b1d861ddc229807d092605bc71f446d89b211b242fc2591655217612a81e8816319342a982bd0a9602c413f867890b3068446f48258876209242bc1d912b5215670a884182d62232419c71d1023036c6f947c1808a1c6a3dac65f139a217a3bfc9bd157d1dc635b8a530bfa18141598b010fee157421884108eb717fc2d68cf48023004442a4743834614d239bc459094e1202203c101080d1cce2d18541199a2afa387c00702911bbe03180d48dcb164c37f46a38d7a06c2321c66b049e1c6a316c9fb0d9a181421a45738d1e133436840778d7a25dc03b456f9346241a0cdc5f70ae615bc0cd866a8c231eb41ba45bf8d72167635d841085af19b416b866a80230b0400845718946194a2aac4a3035e24aa298c3ff07f6))) (q (q (ReplayFast.packedGroup 6 0x1bfc44486de87a70a2432941b586a20d3412681b508290f4635588b2877b20d4438883900c60ede163880e851b1a2442f426984d2068a132c1c50e521cb2014c4e900523bd4277877704b223ec391402988222e2c274845f128a16845a38a1e8007000c01481950ced00a6014894b11d2257c00181891542231c429806312521e94456879504720be44aa87ca8053224401482c1118d076e0ed8264822708e445640298006214c4e1895d112200a4494867511d2257c32f85cd1b160a340e781d9057624fc4a980d1094e12141b28112851b22442e6800310a600a44948d8b0ab219d4474895f1386257432f828d0af61a5c2a88a3906c50a3642983650392044e0c5819111ea24d41d088290b560e5c33183b7022616ea145c4a7077a14bc1b28e9484cf07640f7820c8483039448a40038cbe000c474895f0132214c49487810482231c67e865f000a22b44b889f312fe138c2d085fd1296233c2e682930b82077c17f861b0d5e0e1458a828b047a11141fb867a8483270c00188e912be197c04c8929068e0d444de853d04da252c2e688cf0b82077c465861b070a099c4b98444840300144564003800624a4014c0630ced000e001894b005223d44e1895d021e197c30d8201118e0d44136834d1aea155406888530e6e24d414688ad05f20902146c34d049a1e0430d897f039e195c3178600848308e43ca88590ba2085c130806704810806001894b10a600144568a97035e0a3425182ff0e3e0f4c0ad806102fa16bc04840038cee00a41e8820111ea0d441a6830d021e197c2aa80d110a623a446d895f0f4a22b417c8795131a377c0d088590026085c03680028aab093408e89ff008a1cba100c9c312ba23d42d8855b06ca345423e8d31039e214c474895f0f4a22b417c82390e663744100835c87a706bc2aa43d19386257401488f50b62197c1e883d30cef2a84463455585fe05821e8cd3107a20aea1e9c78117ae1e0c2d88351069a093413a809f012e0eec08e83d186ca0f4a014c467138625741d3867512961764014848906d2168c2a087810b7a07440e987310f321dcc1cc808a805300a44af804181f62672014c0290cea252c080843b0082034465188530aaa231c3d2834d0fca22b2020c891057604740e7804105120f443a8820c805300a433a894b020210ec4e1895d0cbe02242d1854107a20f2c020836503ca279c2ee81d103a61e0408e8e410e6a1cc430682890fc21e0c3b9857101760ea4463402980520794448865d88ca1972014c0290bf218346dd43d381a2121a014c10108760f4c014858f0cee19ec251826d06a2231a014c10f1b7611fc243840d08ba00a403680ee8ceb040421d85cb06fe3b54203867514d236ec04486190bb5270e16789bf959a193632689be937b1e044de49c18c4e0be46ef8012937f1acc0608aa8937b251c388c7111bba16fa48ac13d02b11f9618683aa8aeb0ab44f081431d0100c630d84af0aea32c401887e48eab0b1c441464d85a219320f1c1e30fd502ae14481df104e186c46580ab088919361678acd0d66012c5574273905e018c4934177812214140bb82728c8f206c03188e48c8b21dc43a82f30b510ea62d185410751155e0e881d30a82168c14f8b8b0e621e0c3ed877301760ea61a5834d1a6e026c13a40bb93a221742c240158b4635642a08a5d13ce0aec15986050c8e0a7405d8b8b0e2a1f6c3aa81bb075218bc2c24013802a004a250c2f9122a191425088c905d204dc326421b8aae086c2fa49bb90ee22044d9c063102525664ac891e8027004c0058261807e206212dc26104b608ea4acc959117905ee3eb877c802305ec0084991932200424bdc97b002108ae115801092eb25d400843b18762004249dc93b00210016002801086470c8c00843218642004243fc87f002100de01b8010926f24dc00849af9d5a00423f1c7e3002126b674b801085870b0c008458d8b1a00423bec77d002123de47b80108db71b6c00847a98f520042100c2010021269e4d3801087570eac008439b873600424d1ce2b00211d4e3a98010815702ac00844a1894200422d7c5af00210bde17b80108fe71fcc00845798af200424c6cb51002126164c28010901b203400847ed8fda00423dbc7b7002120064008010807700ec008495596f600424a7cabb002124866548010922b3754008432d865a004247eca6f002123e64ea801088db11b400848cb919600422b1c563002114462888010819b033400848e39e26004246bcedf002112ae25580108b83170400848cf98d20042464cdeb00211d8e3b180108ad715ac00846f18de2004244dc94f0021219e6f880108bd317a400848639c6a0042423cf0d002120ae7598010904f386c00846af8d5e0042001c003002108e611c8010903b226c00847fb96e200423ddca9300211e566e280108ed72d8c00847619b6a0042399cd9d00211c9e49080108e3f31d4008471996ca0042145c28b00211b0646b80108d7f2874008465597820042326c8cf002119165cd801081e303c4008463b95ee0042314cb4f0021189e5a980108c432a44008461d9466004230ac7fb00210186030801080bf017c0084235846a0042118c2310021085610a8010846f08dc008422d845a004213cc2790021087610e80108437086c00846138c260042033c0670021086610c8010860b) (ReplayFast.packedGroup 6 0x80c0268d59017a1c4467e8ddd0eea10d422f87890fb2003c5808a410daa0acc2ff80ba801f08444278085109226f44078ddd19fa1c4403585a3077a003c36581b1028b1fdc2de400f810a2124108884f1ab2051403585410b460ef44218569001e159c3678bd706ca1ecc34280b7090e0e9c256834f108902f604288490422213c0268d59040601ac2a085a3077a02f40bc85670daa0ff429241798406013405e80851092084442788391ab201ac2a085a3077a17fc3028525086a117c58087790f121f6400a80bb8752074405d40bd828a08444278085109201ac2a085a3077a210c35d86d10996133434782b113ce16f41b28e3f090e129c422404d840608444278839010a212403585410b460ef44218851045e0d040bc883709be214c02685f7040e08a405e856682f33bf446b887d02f10d0641a83bd10862144042806b04220d8c77e884711ae0d044574363907208bc4268835010a212441b898912fe06dc01081d106da1cd2117c8511072187c47b883709be35044294203810a01ac1de884301a2262441b814510a223dc77e884711ae05e41a0883482f321341de88430422213c042884900d615042d188530a76264466884a7020210b20a2c835076e01ac108884f010a212441c82bb056a35643438a7f0aae0a7c5eb87830752182418a80c38e7627f2042c14501a202142fb862518da2142042c83501860212077ca530d6e1bac57984cb0fdd02160428853028a034441c84df106e0aec1b181cf153a2132042c853028a20e41de88430ab60844427806b0d22153c2a884df106e15ac42886b706c621342e088cf08fa392441e807f010a13242d589ab085a1d3a061c14501a220e41de88430422213c03586e301de14fc34b8551131220dc06187dd01d6203c2b5886110a20ad457e875d0d0e1a3425381010d9e211441e84010cc62502061c3370d560ef44218211109e05e448580c3045e374c0f382030afe0dfc23e883d00fe26ac37a884481df03441de8843135a262441b8dcf08ba2614393845d08f21d8c077434f9d6a124a0fec18b0e5d05161a7883503be20e41de884300d607f441b83630dc6051466e82c7101e0f7c49d8211109e1e0466e85a7077a210c41e807f11420e1c42280d91d6a03ec3688a410daa1a0c35d82b30c061bd41e2c1bf0e950e1e15a868d0d0e0ef44218cdd15fa1b3c30185250e6e132c71f884486c720e403583bd10a609f44288cdd14a61adc18a8b011e6a180c4cd8bf309b605c4046859883fb20d40358839077a210c4c4897f09be0084429836306fe07f21b1c3bd108636240ef89210afa379442841fd83be0ef44218385071624b40fe845b127e2ec40f6846c83fb0ef4421838b125a01fc41e86ab0ab608444278b911c9207f434e87dd0a7e02d41c3434f906a084442781df10720ef4421855b00d62134467861b0b9a2c542e0883d00fe25ec2bb8e49071614fc34b855106c6132405a834f106e26244bf84df0042214c1c3c72d037e1bd472f8844869f0844427883d0b5621341de88430ab623dc2ba885101e604144228eb512a106d60ea81438002037a0a0c2ad05d20bac10b81430282024435f875300ca09120a2c27d10a103ee794852507f239a205ece63176101ae07d88490422213c05e897f106e0ef4421806b10a223dc423884d0b5a051415b80d10ad62e5424241458d1615a42fb856a80d703ec4248211109e02f44bf88370b760ef442186c905660aec18c8687106a034442686cf0f6e17dc0358481090a0d9469885b1107a0a241df83c5020221ac29e406b8d0e1b3c2fb83bd1086116c49f8bb100320e1c0358b8b081a1c4421b40fb817a25fc41b86110b760ef4421814704fa214415982990d0e1b3c2fb869d135a24fa05ec3bd1086084442781cf017a03ec42485b90b8e29d207dc1b510a602f40a28211109e20e42d6884d01f621444b88837069e20d20dac0bd028a0844427883909be20dc529885104fa23dc42485ad109905162cf81cf0bee15844818848817b073c41c80bd0d320a640a28851056a19d40108835109207443b881b510a622a44264145817a1a6c14c85bb10721bc44248835054a0aa441b87dd09be214c07d884d028a06dc5eb836d8f020eda0a2c3bd108611c455f86d907a20e1c11481451762140c5c340bd906a073c41c80bd109a171c42482c7101e0d3c41b837310a603ec42889bd0f490d3e42682c7101e1e045eb87db03a6074447b88511ab226f41a78853066e1ab21a7c6b7062a294c58086410b5e0f6a05ec1cf0b7620e433a884903a6074430883bd108606d4428836d106e0b1c05e8781181a0d3c303461188ca20d21b6c3bd108621444238efd10161a7429f856b135e17dc5d8856706ca29e455f80d1171620d4163880f13021d743c88a0e836b084442783bd0bfe29fc6ac875b0daa1a1435d83fd0e96149422f87b30f02184404684530f0e109c0da836c8ceb16ec1de8843028e150c17b86f1095629cc41385f710a22ec449f8a5312e2214c41b85531315171e30d86568b7720e42dd884d0fda171c41b45d1861e181a2e3c97f131200840de8835058e203c606898105ba0c3c38245bb907222fc42988350fda0b1c41b8373101d16be26586e88a5f116436b44ef88ea016408485c71211026604c818901e103ee07d861f016113a63628a3487ef)) (q (ReplayFast.packedGroup 6 0x21ea085c18b002a018c3e3873b062a042c36786d50d0a1aec2df84fd07fa0fe424888e7023b16ac1dd410b8fa61f1c3de810b09fa04742df84e70da1047620086d10d0a124447385ab0a61042e1eb8a9a8187005403182b319e21a1c52087bd0fa61b3c2008abc817b171c32581cf000633c430484288177043c1a3822100fa0c241d0800f06a20d34126830d0176046c04b872f181a0c5c0b880030c9600d468340bb869a043c1a3822100fa0d44126826d001e0344359816d0e5e024c30d85c10716016c2e681df041a15dc16981f103da1a5c06780908163186c06980d90f3633c439a8b8b039e06fc32b8601076a0d943bf407d880e04041bf843b0b963b5453489610bae1a5c53d4015937a005405d800e802b3564031810f068e1a1c345829d148229fc36782210bee181405885250992132c03e8003002a12e42a982bd0f5219f421b801307621edc4be407d8d9e29fc57986e9062e0c5415d80d90f02018c4a387050fb61cec48083510b46025c2de811b00fa296a058c6870d9e290414e8d590f02074c158894707b6132c0588003062a2bcc061860881631a1c36785f7068e29fc1108d590dc612e42ab80b0817735643c087a500c60d1c159800d00921a0c35b86bb0006042c36a852507fa159c3ad85b10b4602f411087a90972089405d88970c2a21ea085c1d107b501266ac86d10d9e18142ae84310a4900d611c82f9006a1754130895510b214b42948217168a1bea012c4711055007635d8a7f02161e0436785f7003a0364012804903c2095417b85f30d16152439682b28233227417c87e2804b1aec368801d01b213344c0834b069a09bc0c5873b0e0a33c45c58c4a803b1aec53f86cf0f021b4426584cd13020ad415d868b053a1cb400e8025023a04640c58167069609bc33386650cd21cec39583bb0eea123c0f485851785059e35d8a7f02161b3c15a868b0bee01240f082550be60bda024c3dd19fa1aec53f810b0d9e17dc36884cb099a26041eb8063009227fc1d1899b05ed01263c0898100c60364260868b053a18bc57787410f260ddc382873d031605b40b3879d06a2124402486670cca19a41d68e5689831a3c15981c50e590f7635d8a7f0da2133c1ee829b12fe262416f830f01b20704109c1d504261dec3b644bb8976000a085c10f068e256408588a30d76132436785f719fa003c11c82f912f225d43be81a109261f3a085c4c112fe0c3c1ee829b0d7a1b4426784cd0a1e1a3c16f81c502151366260897f0d7a143c000c00118f21cb2000c30f06220a6c00081c109b20b7a277c9710802149226cc1330eca260420b44c18d7a0b6225ac4df0005124e3a988c880a312fc028422b868e1adc115413189b204c2115c22b001d11e622d849d090111b66ef800e88bb058400742ff801e0bfc0ad442d8c2626b21e8c9770cad0f3e35b8c72878b14042b784d683f307e41a143bd86120ad21dbccdd0f021b4457e86d514821a0c35d80d90c060acc1e2858687531524765430981a21cda0bac273118901f61cb8ac90b620c2403e80f710d9047e1d486ef102222c2086c175023e1cdc08643a9917a1bbc48f43a7938621021cdc9c305a50e1e32388b08707249418388b686db246c45c4363855a0d5a1a0c2ad05560d041abc2a50ff90d0617c806701ce0d040ab82e51d720d3e3a981dd04750d061a0896e80d301a473d434185f2019c165c1dd11c50b2643b8881068a222a161c0c11185076e1bf840703b5089621d822485171f2400141af896a01642ec86610a9a0e7c0d78357079d06a60d4800e84b7121c074c0e9001d0826007893f12a500d611c82f90412254c49f80ed00ce25542438859006a096a141c0ed0a2109e6114801284670bfc007422f9a420a0a108c1931a422b7a101c3830fe104961bf812501c6117465041d983b227a2100c4b5035f153427740059c1617fc49e4003912220fc55088c7035e257c0028003032a261c2f8898106a209343c68cdd07850726165816a835f2244160800511220b2445781139056003a01ec8290a8607d40a384650ff229cc4ad4005800a066c01e4043859205aa01ec891107e252c554895d007a000c2f880050b5a0acc675829b0bee17ba01ecaa912ba252c00185f1000a22442d6800f0582231c0318929007a04044d1839b0bee08cc4ec403d905626e402180d101da03944c481130079010e18281cf008601b44a7816102be09e44a1404387360b0c4ec400592be2aa44ae8a9f1062000c2f881af11ea1e0466e800512960c643ad8a7f17ae0d9c2ce4005953e20c43c0855b000a24a457285eb1509001600781af112200140a38543105229cc1d0855903910016007855b153e20c400185f112be2aa44ae81af19ba23d42d988910086001415d4043801e119c0688737126a0e5c07d89f3115a18540d68794800b000c2f8895f12ba33743c085b3056a2bf44c486870d1a0a7445686cf08022504002872d126a1c946ba804303120a2a0d7c00f12be2aa44ae8a9f1062000c2f883a7035e252c2e98aa1118e018c4948d8b13421a5c2db893e835f1e8c18c88c7001e1304100419b92d2003a0bcc1af001d02f62d185ad057a17c205dc59f0b4616b42f88441057a19fa042c29b0ee101ae4bf86bd0d9e1fdc388404d86ca2f1c0cd400f90e208444278085109201ac2a085a31072) (q (ReplayFast.packedGroup 6 0x184c009400180e607840c0807303c606140be81990c3e005c1a6835104de009431289810dc61acc22d84c90eba034406c89d9001e0c140bd88a3181a25fc000870508361b140de87cd086a10ac1f5849709da122426b84c7027a16341f6402583c6066430f80170bee16b43c08ceb069a0d441378607181a05c40128cc50615009601284711595078e0ca81e1804a003a039c1850302066430f80170bee000c0f085ad19d61e045eb879100e601c430341e182fa0664312800f096a0c140bd88a28333268c0074181831e065c0c08002831f270c41641858182012c4168be30711012e060804b000505f60be800e83030614409417d9346219c13c417b84720cb407280ed07d9058e0088063041601a4416412988e2000a054c239015a02f442d80671ba2087417282e3185e02a43b08282823308e413980ad017a216c033815f12aa05cc165809081ab019c11d8283042e1fd205ec2ad02f502b607680e510b502a62b1898d158902060088037010101a601b80bd0022018c08c80d50022046401b80a9068e003c1828875137617141a089370ffa02b44318069064201ba08cc939000502a6008800f12fe0fa46738003015202f408c81b717ae25a4443411980c6035635582c7052102f60408010815300441f4800300c617c42ef89b68103018c4db406580ca1034477824480df02043a9805f03ba0912034c09111da2d9a01bc01109c21b4467e8e0b161a290435c83ff006e117c159856505ce138449e85b31566109c1a48c8b08a500de67e8e0b069a0d2c0c783d912790046008888080570fcc11f4011858e2084034800f006e077c0088195017a24941a38383113a00ac03780d505360d442a488b5069a25fc18781c1015223942e98969124e14e435e83df0cbe06643478adb0bba1cbc46a8449025a3b3c27684d681ab227401b855b05360ad406c80d3025102a62d580a90cbe1734257872f06ca025c6cc40a992d214e2034c205005601a42f88011006e01bc00180a901aa249c66e83de81ab077c19b82a50d56189477e814109420bac30e89b507ed02a63d3801080d30044034826d058e309c410406981aa00dc0378003066e0a94054861903be01a206ac06f000600dc2a7860b0c9208742fa40a991aa01bc0018337054a0eac00740698942003a008c0370152220406a80690c1e077c0378003066e0b1c008817c81ab077c15282190fbd01a6007806f000602a44408337054a00dc0348e891381033e17c800e815300ac05e80370ab601bc0018347113a0e0c25c84710be2249c35e829b13121b3c2fd86030e1225fc4f9830f0042149426684cf0d1e0b7c2a4821280d30cdc11c82f900d217540f14069866e08e417c83ab131a18542ea88d50fd6183c03480a90c4100ae01580d5019e235206ac03700de000c2c988e0805700dc015860f0bb5033e03780030aa600dc06787e90056051c482844701aa1eac3f584fb0af60f0413388811ada08b45b040d5806e051c03780030aa6118c34e82a91101033e0fa88808057220401b88e5028e01bc00180bd124a22a403d81f50be218c42d98543028e077c3f984fb175600ac2fb8c4d041902f603780030d662022056c21710e500de20f806f0006012c48f806f000602f449380370e061b6c1834037924e17c4067803700de0bc40014037924e17c40678195069a16b477e830d0ed600dc06a826f04b22204336800f147a17dc2ea84930fd500de77e806f00060c343b582d5021e058c4ff888101a20a9452b861d001e27043eb80910232175403683e3015a00da06ac2d500de26041d140cf924e1acc0378003068e22741c18471032a0d343c0897f181a174205ec015123d01be060806f017a247c00a80d4817b033c05e8da500dd033e03780cf03be03041a386c90d661b8c05e865f0e4a0c1c08786b7061a22040f0899b00f6003c15282f90c4e270412e818083c30a940878195001e0d4417c89c104da06063078620817b01bc2ad80ef018217c403780cf11020a240ef861b017a043c186817d801e0a944e082f90c41042e35b86cf0da21004077831708261ee43e88abc81df1adc07786d0819f12f40cb406f801e137c44e89271dfa06040be806f00da253c471875310b2381a037c4df113a249c77e8181068e11cc2f8810b03c2089411c86c100de08a4067422589be22747078dde83c3137c44e82a51101060649384df113a030435986e3068e003c17e8167915e1b72085c92709be227408580d5123e05f4136816704e23bf44a788d5065a03443c88781113105f677e81d703ba032c156800f02760bbc10b823110b205720b3cefd022b08a436f410b924e137c13e889c819f3bf417482ef02fa1d4c00788c90276032a061c21d030102f605e891f002a030a05ec6c90d660d1c1c1889d0d861b4437187250cbe0c4c05e40c38d660d1c1c1889d0d861b4437186c90e4a197c18980d5017b156c07740bb8972000a058c0d301b203441a3822100c6043c03e8309074202ec0c481910316045408880bd0186073c158810b0e6a17040de81c5071609840b380b1019e1aec2b940cf8e6a06f41c5893f037e071400785a10bba1ae472486d108ae0904273841900c21efc43d8417019e1f52058c61b001e10041fd89f30161059e03e861b001e018c36786d512e21aec35c852507f202c605888971136) (ReplayFast.packedGroup 6 0x440878311062e22ac0018035001d0096479878107c21c145c583bd056624cc1d081bf0c02223c0fa87e8803b1d744c3830d184e09bc0ca89810cbe006400a86b300c600441a380d1001e02a44b4853903be00743b488f30b66109c662858309da05c437e84150c621ec4335840109d5007628f8ab309da23cc601866e803300644c38cfd184e093400e898119ba33ec3a483c30f19007600c87810eba03640688987061a003c3648063002200542ad86b3021e0d1c00b861b003a167c01281cf0e5a15fc5898577037a0dfc1c58e490d2e1a641ae89d9075604f405584c709ae142c29e402580321e040ca8cfd0eba03646138987049a00542ad8cf112fe0acc3c1878b19b61a1c14e82750d9e1cc403880970fde1d6418f811b079e03f200ec015002e1abc3c08019032a1d7406c801d05660a743988773002a156c67e8987184e33c466d86870d9e1fbc345824d0b9d007600b80190f021d7406c8015039e171c00e86830a92151c39a870a803b00643c0819519fa1d7406c8015002e073c2e38c27130e156c00e809f1d9e1cb429181bf0b0a1fbc37386cf0d720f7a00ec0190eba036400a8017039e171c6138987049a156c039862f07be161435c890c8033018c00880150ab6006400e801701620ad44c482bb0d0e1a2c0e783d10b5600941a8834b0322062c42f810b0745009600c80630022005400e80b1056a1a1c00b82bb039e0f442d5868b1a6e00940c881fc804b00540318011003a02c400c85550699007605f8019001e018c0088781002a156c087801d19ba040c0b382b5077a2a5415980d9039e00943bf838b0e5a06f40df81c506ba1df444f86f509f502fe00780630f0200542ad84c9017e06f406a8103056a0acc06c872c820733743438a410d9e180c29240d5802a003c05f855100c6004400b80b1056a0aec34381cf0d9e17dc54e40bf80c6004422d84c9003200544a984a7017e005c0588afd056a262415d8687039e1b3c1e885f7080214942f0889f1136220a05fc45b0992337406a86030a4a2c0452080bf0005035622d8a530d9e000c34380bf8a062e1c55f813d0a55006605f806300221e0400a801901a202c406c800f1302007466e810301aa116c242838b02c2225c0b3c4ef13e5058646982f90fad040e32f80630022043c0de87350e961e44301800312e2225c10f85c881ab02fc00a8063002200640588cdd003a003c068810f01aa25c444b802500221df41e440d5801e17dc30183c90a4a1df44f98896803302fc0318011002a0ad415d8687039e1b3c2fb80d5020611f461c857d0a9e0064701894d001d006615d81cf002a0ad434386cf0bee018c00880d5020611f42bf8c39017e2bf4200829d0f02156c264816107da00643a585fb13510586031801101cb0394007410380c6004400a82bb039e0ad434386cf0bee03540b080bf094e239c43d8989112e1a3414c848502060e2c34885511d020d7446c89e10656135a0b0c69708ee15f206ac2b50d0e1b3c2fb80bf10f60aec0e78989112e1a2c0318011002a035450b8487090227642bb83850716380c2cf893f044631fc2fa81e716de07da06ac0630022005405f8989112e0ad434386cf0bee21ec15d81cf05320354081855112a6003a0a9c5030005040e031855b0aee373c34e800308ca266c4d440d58d2e11ec2be40bf80c6004400a810112c6103c34b80d102a60ad42fb8d4a815f1ac40838507093d00560078063015e03bc00a8949017e1e0406a88a30d7a0a6c606898912fe27cc4b880d90e5a10040e082df099e139c09987670f8503560318011021e0be411c8979017a059c3e740bf81de00540078063002206544c38351061a09b43ae80d1017e228c17c82390baa040c3e781dd00ce0be411d82450bda3a342fc844d02be05cc06a40bf81de00544a4875d01b21e040ca8351130e093467e86bd116a0a6c4bf84d90e5a1cbc0e081c5012e3b3c16f868f017e046a081c2f9047217541d58dd11bee1f3a00ac0af01de003c0318011002a05843ae80d102ee116c5de810311560be41964103802a1d7406c819506a20d34126830d0f0222d44bf81d10c0e223c38281030d56024c767809109da193c37f417781de00543ae80d9032a0d441a6824d061a1e043718063021e05dc45a829b12fe07443038bd7111e1c143de87c70fb6336c355809f012e3b3c24b8583023613b4246848b09d613a41fa81bb00262b043724177832a0d441a6830d04da03bc00a80a682c3005405780ef001e018c008810f02c222ac17c823902f602b43be885b02cf255442c83390069058614d8063002202bc0778015068e0ad406c80d3181a25fc0e8873105ba1d643b9830d061e07a4447873f0e0a181c35583510126025c00b811b097203f40b08101087623340bb416191e6180435640af80060dcc00780630022060400a80a901de22ac17c8239015a02f40be885a8153000c00786b3068e06541a8826d069a023c18680a7060a059a053c00f00c6004408783471156223c3ae82f9054a03444e084b100da04dc0b081b9015e029c05482e88303000c0078063002206040ca872106a2228c13682f901de08e44a4897914a602f42fb88c90f9d06060078063002212d445182f9047225e405e87cf02fb019c4aa82cb10b103be0318011021e0002039c31501de0c5c39740258c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x179c67486cd13f6073c0e881d306ca0d9c35d874b016a1f9c076806711b6017c4718308843f00d4113821f017608b42f842238222200210fc227052227344608035064e205c1c988b10bb210ec1e9867f0c1a17e408d8bb902a6087c1118536864f230421784b70b620dac22786b51a62248c185c36b0d6a0c2c2728b1e852300d4113822d852222c42ff803512e2224c067824104b208b440b8a85138e07440e98d590e2908b60d4822d02b50c5e71d881484a7055c1298012862b10dc00942698bf2004a0e2c12909760714299826903810c4e261891c8623082c41741599412090a0a5c14b012103ae24e825b01d206a405d892b026a14cc0758d15071e06d40a980cf0e1e0562187c0bb12390c2e1b585b11be61e842b3430983020242061c181030a030c22e42e982f2049417989168557042c314414b8ed6085c0c282ed055a05340a588db12ca08ea075c49d01d203aa113c227117a00541c84241855602b2103c207048108d609f819d02ba0c9411a82ec844f0b0444340098012089c1a741b7836e0ba40e0859101b1045e036845c812b02545fe8116860f06ac04842e7861a07020c0c181060906160c282e6860b033c09b82ea81870184048408f8186023c04d40c38cba21da047ca530bee163c061865f011e197443a430389f213dc5a1841b0c0a1a7c31642fd836a09fa172c06701da0774144823b05ca057a17cc01511710bd6076845c81cf019c073845c85cf085c17442df92da0a52101c461120a0d82100c20304010a5641781ff85b20054462416582760baa039c07300c2019c192876b10b60ab409d89c48197223c04d82c11189026e0658015136d023e14d86c30626023c1a581651492026c0ff4115893a03a40d480eb85be096a065c0c101960d1c0758041044103ae06086b3068e197c102811281970d1c00a82fb00e2032c24e82e6819701c41a3801505f6244c24e80cb01d60a546518b1104260452178c015058e0bea173c0e90426276447c4183890a120468a852d08b90146254805103050b7e68a845c85bb04ec0ad42d98582223a0cbc1970023018c00841c5897603540e242cb8976035443241bb819a06ea15ec17d02f60242009c01317710abe00482ae85770c0436e42b186021b82153c2a701a202b45b94291917a0dac56688c30bfe16c42b3868314fd0a0e0888884817f116425380d5097602fc483419d80c20572063c8d3018e0672019cd1502be00cc453838e80471a0429b81a10501006e011801b017909f6076893e84f317dc0ef857684eb039407687e68433207c45c41bb821606ea056c0cf043202b409f82ee83c7180c47540038216000a0c1c4590a5e1a9c389818313b2078a139c13b07c509c610c87e684db0aec15980dd053a1d2a133cd0d102d09760d6805780ae10f403080b284b3033c09b813b027e1d4c05687e700a6019c1658091035a10f4059424180da091211cc0910ea6201a118c1c50b160702116c0e701c21f9a0c3c335026e061a112c5330d4a088e0d08090843f06b429b41578c1a21fa007c157001d05760ae800e82b30564007415f82be003a0adc15b001d084e182800e8343068400741ad835a003a0cfc19f001d0186030800e80cf019c00740e781ce003a076c0ed001d052e0a5800e82a30544007415582aa003a0d5c1ab001d06960d2800e834f069c00740e181c2003a036c06d001d04fe09f800e829f053c00741398272003a09bc137001d05360a6800e827b04f4007413b8276003a102c6e30a7507f6371851483ef1b8c29e41e98dc61c920f1c6e30a25021e371808683c31b8c32c40038dfe000a0e2c6f70005070637d800283771be400141b78dfa000a0dac5050005066621f800283230c0c001418b8a1a000a0c2c3390005060619d800282fb0cc4001417b865e000a0bbc33f000505ce285800282c316540014125864e000a08ec6f30005046e3278002823319240014111857a000a085c3370005040e381800281fb1c1c00140ef8e02000a06cc553000503563548002819b1aac00140bf8952267a05ec5b3159d02c635b86ea815b0aac4d340ab852615c2054c2891195017e02f80cc814f153c21640a593863a4a04fc61b12f501ce1808e9080e31bbc0084039814a00e202ec3e9002100d600888b6804b231423985f0803b14840924019853600540db82b505661d5c3b780210369005600a804a802f21640074015804a006401a819506a20d34136830d014e00d40ca8351002a006400e8017004a0d341268063002225fc45a81cf0e5e171c46785c1013e025c4798365023900d600a8019003a005c0128781001e018c008855b00fa23cc01a88ab053625fc4c483bd039e24cc2e380d905e900d60318011021e0be401a81ad0231009600e8017075e005200ec025003a260400c806300220d2c1a6800f01de09bc0c4818b08361f3401a88ab053626241b982d9077a044434286c70b4a24ca01ac23905f202b44aa80bd11a100960318011006a003c0c4830d003203bc01288ab05f2255438c4025802a006407781df003a018c0088035031626044c48313061e009201ac035002a03bc1a8826f003a260400c80630022077c02e8989011e009606880d90006223c3b486ab0049017600c801501de0c3403180111156003c44787190c2a0e2c02e403581de0c3400e801900c6) (ReplayFast.packedGroup 6 0xaba005c0e9006e030c00588d2808f03bc36e4037827e030c0af80671231002600280090be2302c4ce4009844e10bc01b80090a82043c0028047006a16b410986dd0dbe17dc5088d7f0ace116c0e7836514f2039407687e710ee03346c281ed0d3a072c03184d7023a062c0b988de80c704e40a787530475017e079884a8013089c01c842f006e002406c810f000a011c01a85ad159a084c4d786df0bee284422d805f08ea21dc0fa84d304ea1ffc242405f898e3222004c039006e011c01a800508b2043c10986df142208a40b98b87027e04f409c887709a61f9c03382f50012020c0dc4047800a00dc43b810f144e084c12082a502160434155832d05d628440c78012806f2dac40b4005800a00544db80050072089c01b806300ca0e9c2d88047103617c42d1811101b2167c144881303ea0a0c1a1869700be17dc2b0867b12fe244413b405f92e224441df40478be216c4023856112fe0b1c43d805f10e9011e07489711a6a033c02380c280cb018c1d385f10512019405b80c708ce18142fe85f70b7a073c0e981d119fa1c443a587f7016a1af40468814818f17c41d38065016e119c06386cb028a1c42063c0b70bee0a244f98a410566073c69a80cf011a091415680c6816f119c6a686d50d9e074c27184db0d061ae43d9856680cb17c41448065016e18142fb86a30e2223c440a8bd7039e02d404640b780ca119c0d280b6818f018419640b78bee17c44f98afd0da2290434182b31b7a073c38882890eae037c05a8d35011b0904067824500c2019c1ab832c80cb01944b888150482244460d8d4d03a235646ee8a87039e074c3a58567102602d41b282a510320cb40338e7c80cb119c36a8a870ace0d9412d84ad1ab21b3c34382b50d0a35340e984e3183625c420884350eae1e3c06f80b70eaa124428c84f306a20d34126831e80c702041d3404785ca234a01bc0050072089c61280370cbe1acc29c804708ce16b42ff8d4d0eb61b3c56e897103a61aec35c84e3102620543d988ff0375011e2ff8e0b006900de2d685ff063600dc56e875b06321b3c03184e309b6074c35c85bf095a1ecc3a284d5084e0234137866b008e1e1c6698754800b00e411388c5000a031c09685f1000a043c462806b00ca0f344588acd02f9019608789cd0be22b3403288b102fb0b4c06782ab054a04341968bb903ca01842fc825e80cb10bc0678191034a05f415582a5021a0cb45dc85f9087201920d2c6cb036106460678241045a17dc0be810b05560a9408682eb065a2ee40c7c13b00de0f8a096c039159a197c29c842f044e16b44628005018e01ac067812d116205f408582ab03760a9430e82910c620cb41d28251050e21ba0bec10f02f72b3416941498c8619ca096c039085e089c08785ff0b5a2b34213866b0c6206ec16940c7807200d40638035139a0262063c4e115ba089a002c12d102e001401a806b018e17c2035c8c500d6224a063c0cf01d2030c17280c6825b001401a88c5159a197c29c842f0bfe205c4b888930b5a017c45884270cd618c40dd887680bf090407484bf09021a6c49f832d0702017a002c00511890436085846c81870434061403f81ca03b401f41298a7e150406c869c821b069419640c5833204a417e810c8073031401c8199057503160628039033202fe14280be818b00e40cc812502fa0af40bd812d036603142208536818b0184119827f033a1174062814907e20f940e3412d80720d4c15e81b3024a01840ce842508b904a60cc82f305d2070434a81b6821b05e4179835a81d71af44c482db01a204b417f40bf82f208cc1ad404b894e12ec05f810d0a65010e0cc8125007500e6089821f002a089c01c804b105e204c02182d5058a0c5c40d85f102020c3c2ec843b051202ec00b811b0cfd010e40a8911054a033c19680610085012e4b68039093a012c113806301d617c2031c75b14fe0d943438a95090d012e10f81910096063a021c1ad08b900e6021821f006a018c10582c70086087c01a8063041600e406a84b3038900e6113821f006a010c031820b110600e42618129042606a4370853302a60c8201cc473025221ec55680d1042606a422e86e100720c840a98536832307241844043843e00d4031822700860c441958043043e00d4031822703220c9c1884191806a018c0c74043844e087c163888f00860b1c168888d006a064405d83270be1064625d84b3035214ca021c03500c6010c0c880bb0be2088c188882d0bfe0c2c4b88647102a26cc08582a5060a0cb43a9825c84470b1c4468327111d010e01a806304460c4448d828b00860c4c195c5e309ba139467380a11ab209b40e8874a8627033403185ad0bfe25c440a810b054a06ec0e0863109da09445f28a4e851726cc01a4223806a0b1c184888f03520c9c2f8832b0b4616c4111860d0bf20c4c1458e0286570c9c195432d819e06040c28090865717c419585f707a6088c44185e510f50cae6738ceb0daa1b3c5eb84e50b7d015606781a9030206143a9809100c210f402a43278bfe16b46738ceb14fe1ebc5eb85be86130b44446421f843e2314089c1290225087e10f8467044e21dc184804991260a6c35e804912fd0c2612080cf0c3a042c152818105d6024409d8061035a0bd43f342918482033c49881dd11a605960b287e6845b25c44498241019e)) (q (ReplayFast.packedGroup 6 0x119c1648227012a011403a8285000216b406d8a9901c604c4060821102b2355c0e7855f01be21d43618bf717f20a8c15c40df8602081c2f480df17a9038e024888e812b00042338071012a032e5b582fa812b0b04000865f08ce2d04164407588ce03f2024c0010d6e119c02282271c320432022c001008a01c4024842f059e2104024c049008a042a024c00100ea01140388049044e02544e680f10352005c0428893019e187435982d2812b01d4193822680eb0124000804500e221dc03a82c7062101d60248001008a01c443b88c50426009403a809511260a9430e80c1023e09640ce86a105d50306113871d0d1a2a8c2b28a84812b0004022807101b6089c2d6873905362fdc5f58f1904861c7404a81d11aae2ffc62f407580020114038804901b621dc01282270b5a23141098189002e2b7c123861d11260a6c5f58f190e3a20cc117404985820004119804500e216a40248233000201140388075058216a203ac2c1059a0c4406081790466223c03a82350641030600082270b5a011403888750d862fdc4478123056202fc2fb830d0b861bb40608c6f06e2036c0ac896717d63c7404a40c1844e132c3a6836f01b6355a05bcbbb156e11bc3a588b90bba07842cd406593fe03d42e1874a808b00040328045011f03042174045800201141138d0f016e0194000809b118a011411385ad0202084c36f85f71422116c4ec8a6d04ea0d942b3854109a621da032c065011d02de0228001044e02dc687809a8193056c22e813b00ce098205bc065011e231443b82130dba02dc36f818308b6284205bc2a704e902b607280ed10b5023e00080cb011b0c040bf4065808a012605b8226808b17c44e18001044e0a2408e82c3008a127402485d900b21f14401839506ca0de41c08065101a0d74071808f13b22582032c5410b46279c0e78ebf04190126024804500ca00041138771022a033c4be4049858e011608e839b0002047417d80150be2019408e89c300020b0c02280ad0bb2040421d828908ce22e406481f500920a943f680cf011a207418681648193000435b82270a82168c04483cb06ca279c2b385f70bfa181433d86310162161437481bf09ee237442e40ad80020bec00a822706d2168c2a086b10bb2040421d80010512021444982a5019e0234186862901920e542c381e7057e207408280ad06bd023600086b701621bb431884ed0a6a005c0f8808c8193040469183cb0a020792022c11d1386011416940af85f6028e00a8876808b000408e89c3058601942f8828908ce011405781f501460e842c088850d3218c4058830d0092269406480cf05d5028e0fa854b00020bec1448467094e005405180490fda033c40e87e701ca0b72057c00105f61adc11384670a82168c057812d05aa0be400a88b1086636f41cb863f0c7a03ec5a4860501f213dc181841110da2e2c43c40f9872e2bcc71f849508a203e418e40af815e000417d807f0d6e119c25386b11356389c07984ed0a022bcc6f4830d0092005406780950c52034408b8012815f089c2d180010a820bec03f86b70a5a1424713812d02920c3419a833305f202c437680910c7e18f40498302808b000408e89c3058601942f886b7008a197423281f5015e04a41d08581110a1a5c34c863101621ba418684ed057e032429b84d7062904a625381350492004a057c5f100ca04744e18001058601140fa828908ce028e02480170b2e02361998138808b000417d82890d6e089c23385410b4601fc051808d05f200544588397159210cc12b86310c7a03ec5a485f70c0a19f421083b9008a0c0c434408d8002129c22c86b1026a02bc24d84ed0a021ba40098631011a055a051c001044e168c03f854105121adc094812d02920c3419a833301621bb4048863109da1104051825308b6135c17082e30f750526113812d0002150417d82f9002a22c45648433002e079c3188139842e09aa096c4670093000417d8227002a0122094c001094e116435880af093613b429385010dd218c433e815704d1047603283470582000411380850c8904360078b970001042e45d80348207187c36f400f800201c400785f10082231207ec00100e22152077c091042e0bb206fc56b0dba0d6411a40c784c6021a05bcd0f0001023665e840306f90146440805111050196000809b004a17c423982d88073294c000400f8582223c18085a8801706340c9851b0291000600582270002018c119800f033e06ac1aa809105820c640e7806511c6085c0a682ec801f0004160822700160e9c00080630632073c32f82330d920a140328241001e0184122823b043a18ac202815d131e09ca007c22700720004005806504820a142ff85ad0636197c11986c9065a0ab467581cf001e024410b88e3047a01b403383ef0c55003e12081370ffa2204033800e80cb38ec43a4063858208cc14b400f81da003a023c1250466067c0d5814a806f03444c489108017002c000803381fa0aea005c2d9000100260cf8306800b00544094001800a00042f8861f02061b62000c009000a089c01988410b5a002c00081628017089c109803900d226bc07486df0bee08a401b83650ace150406c82c7001500de53c88db15621212019c213008d002e10986df045217dc4d7822701d2002c563845b13b229e41b28567025212fc019838f027a) (ReplayFast.packedGroup 6 0xb0407740558322015203cc10900f1037e2fb818a805301ac01440d788c209041b0405581be015409c80f9026e223c00081110be200d408a897d05660ad401080d70f5e367c1328875193e196c4f94111822202ec0a74115834a003c00b813b019e000409880e70229056e00080cf01b200d204ac0cf034a0a643438181065a1b3c3a98061012904de00080f91375036600080f10ea604dc0ae840b046e062a02ac0df027203e402a80d903720b7c4be8001006a327c441844b056a1b4406e80d709ba139434782651bf1015609d813101b20164261824100aa0ab40a4890881b300044dd407981b204c425d839f038201e202bc199050a02fc02b82bc8273000407c805d10ed03e600082cd01f225f44408ae5102503e606f8179068e00040c18285016e034c16f80f901e2235207cc2f30121037e44680df000203d2065c0cb01360d942fb84e116162db206fc0df006603e2022c04500e903e600080df001e220407c888e801f03640b0800e825f13840f58d5b0312069c06d8ab3103503e600481ea81bf000406f80f580d221da06fc0df033a013406f40ef800200d404088c50d6e071c5b640df80023bba048c13f046a06ac0cf832501dd00a607a840b048900060c880290001003e0f981388003223c0078091026204ec000897110e9024606c81310276037c0d2815f0fda07244c1835c801f003c163815a801f270c007404d86021b7a007c029001d012e154892d054a021472e80f8801f06440ad804d0096001443b81cf001e37e2028c0510be1012e026815b05a6066409780d90262012c1d0813b01be057c048833d03de0d72026c15b034a04bc43d888d01b206cc44585b3084e060c026815e839720b400a88c282e724fc4ec83ed098e04f40b984d68393032c092810482b7056c44741c78bee060a0adce2503050246072815f0276049408282850262037c119813d02b6067c0d5805b012207cc106400184f200020e2c8a500010706101800083730804000419b83360002053ca7b000101f60538000803301f4000400d801a0062026c04d000106de58a80008367171c000401d803a0002018c031000106c60ed8000835f076400041a583be0002052c0a500010676312800083231bc4000418f801a25aa0c5c5790001027e04f800083070bdc000417f935a00020bec82700010596147800082bf1fcc000415990ae00020abc00d0f5901de03b8000829f0c8c000407b80f600020a6c4230001052e3b48000829324140004147854200020a2c9b1000104ee2a1800082732014000413590520002098c147000104be2dc8000825b16d4000412991fa0002054c0a900010496255800082471704000411f919e000208ecb130001045e7748000822b2eac000410d94ce0002082ce490001040e3fd800081fb27ac00040f99996000207ac4af0001038e5c8800081bf29cc00040d38c260002065c57b000103162e58000818300340ea40bd801a0dd205bc60f000102d61c2800081470e2c000409b8aee0002042c57d000101d62bf800080e31544000406f8a9e0002035c61b000101462e68000808b0dec000403d86fe000201cc5d3000100a601e8000801f0494062400d8ab60006000800d011e003402280010d6601d401c800d001e00041788227001e17dc00680510bfe088403785a30a82011414486050bfa000435b86b303ee02140358071017a36f406580cf001a17dc0228001044e00a405a829f01a60adc0e78245047a019c138406f801a0114359800103ee20043188597001a01140288001044e0f3c45c806b019e0a943f680b1061a212c623810500de1f9a007c6b3001a0114000800f00eb084c36e81030409003e01c800d00a2089c00785a300ea0002038c2270c0a17f42fb8001008a22c43da86311582324c6ca400f801e00e6006803900a1003e00680510002003c17d807100eb02f4580407180a2089c2ff85f10bee16c402886b3000201140fb88010c620f3c43d81af11050146000809b1189003e051800d858202dc0068233111a1c5c36e400d801e2204000822700ea011405b80c10b5a08cc1a3807101c6037c361829b17ee2fe400682d70c6e18d407a81d100a2064c20a871b0e62188c097845509a101460228ab300a103d61138b690ada03441b28a7906421b7a06fc0e301bd01c6000822700ea011405b80c10b5a0d1c071800b01be1b0c14d8bf717f2003416b86370c6a03d40e88051084e33142c1867309e201c2028c0450002003c43d805109e20fac32883c681eb089c00080450b5a00340078b691dc215a42b680d3143e15146628d4881bf089c05b80c10b5a03d40e7828501be21d207acceb044d01c63e0807081c702dc1198ae6818319542f840bd808a138c26d80010d6e003c11385fd034a051420840b78582223c00086b7044e08cc1a38a7f0b5102562fb824480eb0b045a04071808a109c11383b9017a0e741b3890e8093045c024815a80cb03b40728818809304fc59a400f88ce01240078227000201d402285ad012a119c02480e301ea01c446280db153204c432f8213018208440ac811f1aae03e40e881d30abe224c032861d1706185c33582d704a219b428b8d37016d03e60008075044e01142d68bf917ee04c423380710e362fb42cc4065844e00040228a99026202540c6806481eb0b04071c0010cbe))) (q (q (ReplayFast.packedGroup 6 0xcb41528032804f00240cd88c5035a0a1c07840198002002456688c30b4e119c00c807f11620b2c45c83970c6603ec0008009159a230c2d3819b076e2312005c009102e002c01a80db033600244f888c4801700040048025003222c42138acd1186066c462865f0a72069440b85a70026009c0668041007613b4662851d001606340c984db09c617ec21a85990f021d9c123863902660e9433881bb049a34dc3c28892808303340698001001201f4037804b010a038c1b28459043100ee00080130461009e004817a804702ec03580c50876194c01181b5050100960048817004a00d44608a4b0245009600488c100d62b340098051034a048c08f8125007a026c051810504ea1a5c0e28173027a054c26b40198012056413a805480270024012819b02ea000400481a5004a00d417d80db011e00642f88637032e1acc36486b7016226240f486e9061a224c27680cf004e26ec152862908da04a4009804500da238c1228017044a1d4c2628107030d009e0048001011e036c31b80b113fe26242d38a0b15aa0a3439140258002002417d819b03fe023c00c8221004a015c03f801b002a00240008637011e169c35b86e909da2f142338033132a0be46718397086618cc2c480fb0a921b4c12a81e2804b002417d808f0032088400a80090002023c0cd81ff0c6e0f3c17c84590d6e169c37484f509da21dc358802500fe006c252842701e619c45308072804b00240ac827515c5006600482fb003200d40cb80db004e26244498009019e01ac32f8025034a0a24078823d042e005a013c0270cbe00ea00cc00905f60064013c04103fd006600482fb008e009c004808f0012000432f80510032006c2d5807f00d6048c04f81a5051200f41b280a301360d7429f892f05f23b0461886f4808f002404786c90d6607dc021c0010cbe014403580a902460694144811f016a06dc33c84450106021a01dc289013100ce0048876804f0024057401b801200544584009859e39ac160800900360234447401b858200240bc801b033208cc021803b12fa0c34075887480370b34004808d05b200cc00d80090002009c35b8bf309f213dc31b85a701620d1c0bc81eb0582204c43d83971b6610cc319858901ee15240b382551d861c8c04e8d7480670b3401982c1110500ce0048233011a009c142803305b20a140bc834701e222ea019c00100fe129c22c80a710c208240818b030a02389c1e2401b8be2002425180a90882014416680bf04660ca40264009801205ac44680098582002401982cd00c6002414281a5046601c403a882f008e091400d80610579011e1198285004e17dc069812f12e2208440a8047006e012200dc233050a069411e820f0036019c40a401b905e1af44c48cdd16b61c2c56d801b01723b7203ac001084e08cc14281a50b4e197c013834700ea0af404981ab00c209142fb80b70ce6093c00584430e3602cc0c6816f132501d6447800100ea327c43a8957131225fc5148cdd19fa1e04385801b02ae099440f845680eb08cc03380b701a602445ea400b8002109c2d38cc500161472033c2330ed60a140d282450282019c0e2835d0109014e052810500e90136029804c80e71c6c000824b049a1072004c16505820024119888f09c208ac5984071804e21ea026c0270be20a4c014403d80e2075c04d400985820024180803d00120004013804d0bee28dc43d400980122202014c1a50be201440144009859a002202dc397031d002602d888d0cbe07f44478001034a0a1411986370eee169c01383470d6e3cd46ca8957061a13d401d8009048e0b5c2fb85fb047a09142158bbf042a0544338805f012e0d946cc887a80b717c4028805380020a4c013823300d6048c0d28245014608f403083f300b6083201ecbd30be1009e0b28026806312fc01e80c50061009e167884105b2009c160817903d6014a02bc03d020206c4243827d08fd014e000817900a617c42d3834700ae1adc31b8f350dd205c403985f7081101ce0d2803900ea00f4440405380d602aa013c2c100a6009c5bc888e80a70b04179807700e6000401c8285034a18ec47181fb041a201c029827b10b501de0138285034a0114000803905e6032c348869900ee04fc03c4027804e22ea03cc2ef138a0fcc4034045834a00e405b804480ef1a640378ba080bf1214349848511b61a5c22d893f02fe01f405b8ba080ab056401e814b090a077449f402782b200e401e8233034a03f40be812500ea1a4434c8ba10296024407680ad01ca01dc44a4001800226fc167800180aa05ac0cd8055058e0002007c0cf0185000607c802700aa017c03c8001006a05d41c381110be216cc09a800f072a005c03d87af19ba339c6cf80a104da10443a581c30e8a0ad4750846b06ca037c36a407b800200d400880db02b62dca03cc00101f200d40ba806904cd017e07c802700aa01ec000847500be00d4232813103ea04d403c839506da2c2407981a501b20afc0bb823881b305246b6407b81f2000401a817500aa01a440b81f5025a28aa02fc465026205840fc402781de00040cb805501f200d446282fb01b62624449805f019e07d403d813b01b206940d080170f3e009c471405f80aa00040cb803505f6036c4c48893054a07d403d8135025a18c41ca82f901622c24186805e81f30b0402a40ef80aa) (ReplayFast.packedGroup 5 0x8fa004c0130011005e00888e7112e112c14d86bd0d1d004e16380028013003400485f1002603d423940138002000c00685f100d601440d282890246004c00b835d104a02a433d80bb0032016426187c5035e02240d1812b093214d200cc00d0002102c1c6823f07ce031a00bc00300020694027802f00560832009c01100120034034893d11890046085800d801a270c0b589c3111a003600180e90002004c2d380010006051c008800d08f212744cc81170e6e121c2408ca311a21d541b281050892075c1cb83b31c7e073421084ed0e85004e001800d093a004c0eb81dd127e1202009c00904420144001800d08f212740db814d020a31da006c003138600340cd896c801b210400180e9001a000c0008cfd19f633742d38467002e004c27f8793132e0004213805a802f000c1638ae11105004e00e8002801b000c074800c8023265c001400d800617c4035800d0022014409181a5007a028c0db809b1076014c34c89d9027a04843af40118be20044009801700020e5c2d5806b00a20a2409181a506ca026c1d9853f08421d1c2194017800617c4018899680271d5400140118002000c018807f00d6035422c84ad021a03fc4ec848306ba041408c821a801b002436481f7008617c2005c00916d6000a002c10f00070024000800b0032193400681630102004418880350026005c2d38ce71b3e33743d7841104da005400d839701420db41ea87151716035425d81bf056a16143188005000620544f986bd0cb500560008d9f08221dd4673826d07521c5406e801480370004188800b0f5e367c66e84110f361e5c673826d0b4e004c05083d50e2a2e2c05e81bd075206fc15a8b0d0732161406884690c721a3c0b486bd149e205406780c903120d441a6816d0e19005e004800b0032193400681630102004c1108017017601ac0d2812305120144054840b005219e4412823f019e046408d802c802f004c011401595d6022a006c00108ce0064005801303360a54006805700fe0b2c00a881b104600dc00d88150482033c064805f002e028c4698184803700041cb897113e617842008f290a49005600a800a80330024005864d0395003623380190036002c67d8cdd003e1dbc3ab8013001a205404a82b5056600840a180c08037002400581950c9a00640cd865f0a72004c012801b198a13b400280cd05ce261a012c1a50016056401c803f02890066004800b0c9a088400c806b002601440d28123023e00f40db80a3020a01940b9401980120884005864d00d6002c0098051034a048c08f811d007a028c082803f02e5002e0048025102e004c0058019006a036c4c48893004e)) (q (ReplayFast.packedGroup 3 0x17cc00b80d10c72130c02c816917ba04aa004c011001a000c00580690352001c1a280cf0482039c007800910b5003e00680110006002c03481a9019e039c00383450482025415a80d106c6003a009c0030eaa00440068003058e002c03481a9000e0d1425984bb0026223c001800d0002004400580070b4e25f415a80dd1bf20d1406a8069097612cc67387af1b3e33741328015072a126c64f8f028027000c06a8b1d019e090407380d706be126a004c0e1019e0ab40614007801a002c0348009000e17c400980bb001a048c41280a88027003402e4009802600242f880510006000403581a50512049c1f9823d02aa) (q (ReplayFast.packedGroup 1 0xe1a280108003000c009896d001a000400280030022002c00385a70142122403481a919ce0d143d78d9f19ba1c541ea801504da0a740df8397056a) (ReplayFast.packedGroup 0 0x74e00040058005000e000c089400180120002002c00d00d1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2486094 : (runProg 6 (evenMask 217) (s2486094,get4 s2486094 0) p2486094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h26 h27 h30 h33 h44 h58 h59 h64 h84 h92 h110 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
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
  have u140 := (R Z3437 u213 213)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2486094 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3926,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u92 (R u84 Z1004 84) 92),(R u37 Z1913 37),Z2765⟩,⟨⟨(R u71 Z320 71),(R Z4041 u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u84 Z1215 84),(R (R Z2166 u110 110) u122 122),Z2911⟩,⟨⟨Z529,Z4119,Z529,Z529⟩,Z1541,Z2409,Z3291⟩,⟨(R u71 Z748 71),Z1753,Z2594,Z3545⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3951,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1062,Z2011,Z2795⟩,⟨⟨(R u71 Z361 71),Z4058,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u57 Z1253 57),Z2220,(R u121 Z3027 121)⟩,⟨⟨(R u92 Z582 92),Z4135,(R u92 Z582 92),(R u92 Z582 92)⟩,Z1580,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3310⟩,⟨Z788,Z1813,Z2648,Z3663⟩⟩,⟨⟨⟨Z141,(R Z3970 u14 14),Z141,Z141⟩,Z1126,Z2057,Z2829⟩,⟨⟨(R u1 Z401 1),Z4075,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u92 (R u84 Z1425 84) 92),Z2266,(R u57 Z3117 57)⟩,⟨⟨Z637,Z4152,Z637,Z637⟩,Z1600,(R u57 Z2490 57),Z3351⟩,⟨(R u1 Z817 1),Z1848,(R u84 Z2680 84),Z3747⟩⟩,⟨⟨⟨Z287,(R Z4007 u22 22),Z287,Z287⟩,(R u71 Z1169 71),(R u121 Z2106 121),Z2860⟩,⟨⟨Z467,Z4103,Z467,Z467⟩,Z1476,Z2341,(R (R Z3210 u110 110) u122 122)⟩,⟨(R Z704 u110 110),(R u101 (R u65 Z1703 65) 101),Z2554,Z3443⟩,⟨(R u84 Z906 84),(R u101 Z1889 101),(R u37 Z2706 37),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3934,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u92 (R u84 Z1013 84) 92),(R u101 Z1937 101),(R Z2778 u22 22)⟩,⟨⟨(R u71 Z328 71),(R Z4045 u27 27),(R u71 Z328 71),(R u71 Z328 71)⟩,(R u84 Z1221 84),Z2170,(R u57 Z2926 57)⟩,⟨⟨Z540,Z4123,Z540,Z540⟩,(R Z1548 u90 90),Z2418,Z3295⟩,⟨Z758,Z1757,(R (R Z2619 u59 59) u179 179),Z3551⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3955,(R u65 Z63 65),(R u65 Z63 65)⟩,Z1104,Z2029,Z2799⟩,⟨⟨(R u71 Z366 71),Z4062,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1277 121),Z2251,(R u121 Z3037 121)⟩,⟨⟨(R u92 Z591 92),Z4139,(R u92 Z591 92),(R u92 Z591 92)⟩,Z1584,Z2468,Z3315⟩,⟨Z797,Z1819,Z2653,Z3670⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z3974 u14 14),(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,(R u7 Z1132 7),Z2064,Z2834⟩,⟨⟨(R u65 Z424 65),Z4080,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u92 (R u84 Z1429 84) 92),Z2276,Z3158⟩,⟨⟨(R Z651 u69 69),Z4156,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1614,(R u57 Z2503 57),Z3382⟩,⟨(R u65 Z849 65),Z1859,Z2684,Z3754⟩⟩,⟨⟨⟨Z291,(R Z4011 u22 22),Z291,Z291⟩,(R u71 Z1175 71),Z2124,Z2875⟩,⟨⟨Z479,Z4107,Z479,Z479⟩,(R Z1495 u125 125),(R Z2353 u14 14),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z714 7),Z1725,(R (R Z2563 u58 58) u178 178),Z3469⟩,⟨(R (R (R Z938 u3 3) u20 20) u27 27),(R u101 Z1895 101),(R Z2722 u181 181),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3941 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,(R (R Z1044 u5 5) u22 22),(R u37 (R u7 Z1962 7) 37),Z2784⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4049 u27 27),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u84 Z1225 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2936 121)⟩,⟨⟨Z547,Z4127,Z547,Z547⟩,Z1556,Z2430,Z3300⟩,⟨Z775,Z1762,Z2639,Z3613⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3959,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1108,Z2048,Z2806⟩,⟨⟨(R u71 Z370 71),Z4067,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u26 Z1296 26),Z2255,(R u121 Z3041 121)⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z4144,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,Z1589,Z2480,Z3319⟩,⟨Z802,Z1831,Z2661,Z3697⟩⟩,⟨⟨⟨Z182,(R Z3978 u14 14),Z182,Z182⟩,(R u7 Z1143 7),(R u57 Z2076 57),Z2843⟩,⟨⟨Z440,Z4088,Z440,Z440⟩,(R u92 (R u84 Z1440 84) 92),(R Z2299 u173 173),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z689,Z4160,Z689,Z689⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2523 121),Z3388⟩,⟨(R u26 Z873 26),Z1869,(R u84 Z2688 84),Z3810⟩⟩,⟨⟨⟨(R u7 Z304 7),(R Z4015 u22 22),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1202,(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨(R Z490 u90 90),Z4111,(R Z490 u90 90),(R Z490 u90 90)⟩,(R Z1499 u125 125),Z2388,Z3245⟩,⟨(R u7 Z725 7),Z1732,Z2577,Z3495⟩,⟨(R u84 Z948 84),(R u101 Z1901 101),(R u101 Z2742 101),Z3908⟩⟩⟩,⟨⟨⟨⟨Z35,Z3947,Z35,Z35⟩,Z1054,(R u101 (R u71 Z1988 71) 101),Z2791⟩,⟨⟨(R u7 Z341 7),Z4054,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1235,Z2214,(R u121 Z2943 121)⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4131,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1568,Z2439,Z3304⟩,⟨(R Z780 u14 14),(R (R Z1787 u3 3) u33 33),Z2644,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3965 u14 14),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1121,Z2053,Z2813⟩,⟨⟨(R u1 Z392 1),Z4071,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),Z2261,(R u57 Z3110 57)⟩,⟨⟨Z629,Z4148,Z629,Z629⟩,Z1594,(R Z2485 u110 110),Z3324⟩,⟨Z809,(R (R Z1843 u44 44) u164 164),Z2676,Z3742⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4002 u22 22),(R u84 Z187 84),(R u84 Z187 84)⟩,(R u7 Z1149 7),(R u121 Z2093 121),Z2856⟩,⟨⟨(R u26 Z454 26),Z4096,(R u26 Z454 26),(R u26 Z454 26)⟩,(R (R Z1469 u30 30) u157 157),Z2330,(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z700 u110 110),Z4164,(R Z700 u110 110),(R Z700 u110 110)⟩,(R u92 Z1651 92),Z2537,Z3424⟩,⟨(R u84 Z894 84),(R u37 Z1879 37),(R u84 Z2692 84),Z3820⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z4037 u27 27),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u84 Z1209 84),Z2147,Z2907⟩,⟨⟨Z500,Z4115,Z500,Z500⟩,Z1534,Z2401,(R Z3259 u125 125)⟩,⟨(R u71 Z740 71),Z1749,Z2590,Z3506⟩,⟨Z961,(R u37 Z1907 37),Z2754,Z3919⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z3928,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,(R u92 (R u84 Z1005 84) 92),(R u101 Z1932 101),Z2767⟩,⟨⟨(R u71 Z321 71),(R Z4042 u27 27),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1217,(R Z2167 u122 122),(R u57 Z2923 57)⟩,⟨⟨Z531,Z4120,Z531,Z531⟩,Z1542,Z2411,Z3292⟩,⟨(R u71 Z749 71),Z1754,(R (R Z2615 u59 59) u179 179),Z3547⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3952,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1067,Z2023,Z2796⟩,⟨⟨(R u71 Z362 71),Z4059,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1254 57),Z2221,(R u121 Z3028 121)⟩,⟨⟨Z583,Z4136,Z583,Z583⟩,Z1581,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3311⟩,⟨Z791,Z1814,Z2649,Z3665⟩⟩,⟨⟨⟨Z156,(R Z3971 u14 14),Z156,Z156⟩,Z1127,Z2058,Z2830⟩,⟨⟨(R u65 Z415 65),Z4076,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u92 Z1426 92),Z2267,(R u57 Z3118 57)⟩,⟨⟨Z644,Z4153,Z644,Z644⟩,Z1603,(R u57 Z2493 57),Z3352⟩,⟨(R u1 Z819 1),Z1849,Z2681,Z3749⟩⟩,⟨⟨⟨Z288,(R Z4008 u22 22),Z288,Z288⟩,(R u71 Z1171 71),(R u121 Z2109 121),Z2862⟩,⟨⟨Z470,Z4104,Z470,Z470⟩,Z1487,Z2343,Z3211⟩,⟨Z705,(R u101 (R u65 Z1704 65) 101),Z2557,Z3445⟩,⟨Z909,(R u101 Z1890 101),(R u37 Z2710 37),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3936,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u92 (R u84 Z1016 84) 92),(R u101 Z1938 101),Z2780⟩,⟨⟨(R u71 Z330 71),(R Z4046 u27 27),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1222,Z2183,(R u57 Z2927 57)⟩,⟨⟨Z541,Z4124,Z541,Z541⟩,(R Z1552 u90 90),Z2420,Z3296⟩,⟨Z764,Z1758,(R (R Z2620 u59 59) u179 179),Z3609⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3956,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1105,Z2031,Z2800⟩,⟨⟨(R u71 Z367 71),Z4063,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u121 Z1279 121),Z2252,(R u121 Z3038 121)⟩,⟨⟨Z594,Z4140,Z594,Z594⟩,Z1585,Z2470,Z3316⟩,⟨Z798,Z1822,Z2655,Z3689⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z3975 u14 14),(R u84 Z179 84),(R u84 Z179 84)⟩,(R u7 Z1135 7),(R u57 Z2067 57),Z2837⟩,⟨⟨(R u65 Z430 65),Z4083,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u92 Z1430 92),(R u37 Z2278 37),Z3166⟩,⟨⟨Z679,Z4157,Z679,Z679⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2511 u33 33),Z3384⟩,⟨(R u65 Z856 65),Z1865,Z2685,Z3756⟩⟩,⟨⟨⟨Z292,(R Z4012 u22 22),Z292,Z292⟩,Z1177,Z2135,(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z481,Z4108,Z481,Z481⟩,(R Z1496 u125 125),(R Z2354 u14 14),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z716 7),Z1726,(R (R Z2565 u58 58) u178 178),Z3472⟩,⟨(R u84 Z944 84),(R u101 Z1896 101),(R u101 Z2729 101),(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3943 u27 27),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1046 u5 5) u22 22),(R u37 (R u7 Z1971 7) 37),Z2786⟩,⟨⟨Z334,Z4050,Z334,Z334⟩,(R u84 Z1226 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2937 121)⟩,⟨⟨Z551,Z4128,Z551,Z551⟩,Z1557,Z2432,Z3301⟩,⟨Z776,Z1763,Z2641,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z3961 u14 14) u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1109,Z2049,Z2807⟩,⟨⟨Z386,Z4068,Z386,Z386⟩,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z2256,Z3052⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4145,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1590,(R Z2482 u110 110),Z3321⟩,⟨Z804,(R (R Z1839 u44 44) u164 164),Z2664,Z3699⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z3979 u14 14),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u7 Z1145 7),(R u57 Z2080 57),Z2847⟩,⟨⟨(R u26 Z443 26),Z4090,(R u26 Z443 26),(R u26 Z443 26)⟩,(R u92 (R Z1443 u90 90) 92),(R u101 Z2317 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨⟨Z690,Z4161,Z690,Z690⟩,(R u92 Z1633 92),(R u121 Z2525 121),Z3390⟩,⟨(R u26 Z884 26),Z1870,(R u84 Z2689 84),Z3813⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z4016 u22 22),(R u7 Z305 7),(R u7 Z305 7)⟩,(R (R Z1203 u20 20) u22 22),(R (R Z2142 u58 58) u170 170),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z493,Z4112,Z493,Z493⟩,Z1528,Z2389,Z3247⟩,⟨(R u71 Z733 71),(R Z1734 u33 33),Z2579,Z3500⟩,⟨(R u84 Z950 84),(R u101 (R Z1904 u69 69) 101),(R u101 Z2745 101),Z3910⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3948,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1056,(R u101 (R u71 Z1997 71) 101),Z2792⟩,⟨⟨(R u7 Z342 7),Z4055,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 (R u26 Z1242 26) 57),Z2217,(R u121 Z2944 121)⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4132,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,Z1569,Z2450,Z3305⟩,⟨(R Z782 u14 14),(R (R Z1788 u3 3) u33 33),Z2645,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z3967 u14 14),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1123,Z2054,Z2815⟩,⟨⟨(R u1 Z395 1),Z4072,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2262,(R u57 Z3111 57)⟩,⟨⟨Z631,Z4149,Z631,Z631⟩,Z1595,Z2486,Z3325⟩,⟨Z810,(R (R Z1844 u44 44) u164 164),(R u84 Z2677 84),Z3743⟩⟩,⟨⟨⟨Z189,(R Z4004 u22 22),Z189,Z189⟩,(R u71 Z1163 71),(R u121 Z2096 121),Z2857⟩,⟨⟨(R u26 Z456 26),Z4098,(R u26 Z456 26),(R u26 Z456 26)⟩,(R (R Z1470 u30 30) u157 157),Z2332,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z701 u110 110),Z4165,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1656,Z2541,Z3425⟩,⟨Z897,(R u37 Z1880 37),(R u84 Z2693 84),Z3821⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z4038 u27 27),(R u7 Z316 7),(R u7 Z316 7)⟩,Z1210,Z2152,Z2908⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z4116,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,Z1535,Z2404,(R Z3260 u125 125)⟩,⟨(R u71 Z742 71),Z1750,(R Z2591 u122 122),Z3517⟩,⟨Z969,(R u37 Z1908 37),Z2755,Z3920⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3930,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u92 (R u84 Z1010 84) 92),(R u101 Z1934 101),Z2770⟩,⟨⟨(R u71 Z322 71),(R Z4043 u27 27),(R u71 Z322 71),(R u71 Z322 71)⟩,(R u84 Z1219 84),(R (R Z2168 u110 110) u122 122),(R u57 Z2924 57)⟩,⟨⟨Z535,Z4121,Z535,Z535⟩,Z1546,Z2414,Z3293⟩,⟨(R u71 Z751 71),Z1755,(R (R Z2616 u59 59) u179 179),Z3548⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3953,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1072 u69 69),Z2025,Z2797⟩,⟨⟨(R u71 Z364 71),Z4060,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u121 Z1274 121),Z2222,(R u121 Z3029 121)⟩,⟨⟨(R u92 Z584 92),Z4137,(R u92 Z584 92),(R u92 Z584 92)⟩,Z1582,Z2466,Z3312⟩,⟨Z795,Z1817,Z2650,Z3666⟩⟩,⟨⟨⟨Z159,(R Z3972 u14 14),Z159,Z159⟩,Z1128,Z2059,Z2832⟩,⟨⟨(R u65 Z418 65),Z4077,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u92 Z1427 92),Z2273,(R u57 Z3123 57)⟩,⟨⟨(R Z646 u69 69),Z4154,(R Z646 u69 69),(R Z646 u69 69)⟩,Z1604,(R u57 Z2497 57),Z3353⟩,⟨(R u1 Z821 1),Z1855,(R u84 Z2682 84),Z3752⟩⟩,⟨⟨⟨Z289,(R Z4009 u22 22),Z289,Z289⟩,(R u71 Z1172 71),Z2112,Z2863⟩,⟨⟨Z473,Z4105,Z473,Z473⟩,Z1490,Z2346,Z3225⟩,⟨(R u7 Z707 7),Z1712,Z2560,Z3446⟩,⟨(R Z915 u90 90),(R u101 Z1891 101),(R u37 Z2712 37),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3938,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z1019 84),(R Z1957 u110 110),Z2781⟩,⟨⟨(R u71 Z331 71),(R Z4047 u27 27),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1223,Z2188,(R u57 Z2928 57)⟩,⟨⟨Z544,Z4125,Z544,Z544⟩,Z1553,Z2424,Z3298⟩,⟨Z765,Z1760,Z2621,Z3610⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3957,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1106,Z2033,Z2802⟩,⟨⟨(R u71 Z368 71),Z4064,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1280 121),Z2253,(R u121 Z3039 121)⟩,⟨⟨Z599,Z4142,Z599,Z599⟩,Z1586,Z2471,Z3317⟩,⟨Z799,Z1828,Z2658,Z3691⟩⟩,⟨⟨⟨Z180,(R Z3976 u14 14),Z180,Z180⟩,(R u7 Z1137 7),(R u57 Z2070 57),Z2839⟩,⟨⟨(R u65 Z431 65),Z4084,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u92 (R u84 Z1437 84) 92),(R u37 Z2281 37),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨⟨Z680,Z4158,Z680,Z680⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2516 121),Z3385⟩,⟨Z859,Z1866,(R u84 Z2686 84),Z3757⟩⟩,⟨⟨⟨Z293,(R Z4013 u22 22),Z293,Z293⟩,Z1182,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z484,Z4109,Z484,Z484⟩,(R Z1497 u125 125),Z2382,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z722 7),Z1728,(R (R Z2567 u58 58) u178 178),Z3488⟩,⟨(R u84 Z945 84),(R u101 Z1898 101),(R u101 Z2736 101),(R Z3902 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3944,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1050,(R u37 (R u7 Z1973 7) 37),Z2788⟩,⟨⟨(R u7 Z339 7),Z4052,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u84 Z1227 84),(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨⟨Z557,Z4129,Z557,Z557⟩,Z1562,Z2435,Z3302⟩,⟨Z777,Z1765,Z2642,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3963 u14 14) u27 27),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1112,Z2050,Z2808⟩,⟨⟨Z387,Z4069,Z387,Z387⟩,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2258,(R Z3099 u122 122)⟩,⟨⟨Z626,Z4146,Z626,Z626⟩,Z1591,(R Z2483 u110 110),Z3322⟩,⟨Z805,(R (R Z1840 u44 44) u164 164),Z2674,Z3701⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4000 u22 22) u27 27),(R u84 Z184 84),(R u84 Z184 84)⟩,(R u7 Z1146 7),(R u57 Z2083 57),Z2850⟩,⟨⟨Z444,Z4092,Z444,Z444⟩,Z1447,(R u101 Z2320 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z695,Z4162,Z695,Z695⟩,(R u92 Z1638 92),(R u121 Z2529 121),Z3412⟩,⟨(R (R Z887 u20 20) u22 22),(R u37 Z1873 37),Z2690,Z3816⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4034 u27 27),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R Z1205 u20 20) u22 22),(R (R (R Z2143 u44 44) u58 58) u170 170),Z2903⟩,⟨⟨Z494,Z4113,Z494,Z494⟩,Z1529,Z2392,Z3257⟩,⟨(R u71 Z736 71),(R Z1735 u33 33),(R Z2588 u122 122),Z3501⟩,⟨(R u84 Z952 84),Z1905,(R Z2748 u125 125),Z3914⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3949,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1058,(R u101 (R u71 Z1999 71) 101),Z2793⟩,⟨⟨(R u7 Z343 7),Z4056,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u57 (R u26 Z1244 26) 57),Z2218,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4133,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R Z1574 u27 27),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3306⟩,⟨Z785,(R (R Z1791 u3 3) u33 33),Z2646,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3968 u14 14),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1124,Z2055,Z2817⟩,⟨⟨(R u1 Z396 1),Z4073,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u92 Z1374 92),Z2263,(R u57 Z3112 57)⟩,⟨⟨Z632,Z4150,Z632,Z632⟩,Z1597,(R Z2487 u110 110),Z3327⟩,⟨Z811,Z1845,Z2678,Z3745⟩⟩,⟨⟨⟨Z284,(R Z4005 u22 22),Z284,Z284⟩,(R u71 Z1165 71),(R u121 Z2100 121),Z2858⟩,⟨⟨(R u26 Z460 26),Z4100,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R Z1471 u30 30) u157 157),Z2335,(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z702 u110 110),Z4166,(R Z702 u110 110),(R Z702 u110 110)⟩,(R u101 (R u65 Z1692 65) 101),Z2548,Z3427⟩,⟨(R u84 Z902 84),(R u37 Z1885 37),Z2700,Z3823⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4039 u27 27),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1212,Z2158,Z2909⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z4117,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,Z1536,Z2406,(R Z3261 u125 125)⟩,⟨(R u71 Z745 71),Z1751,(R Z2592 u122 122),Z3519⟩,⟨(R u92 (R u84 Z998 84) 92),(R u37 Z1910 37),Z2758,Z3922⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3932,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u92 (R u84 Z1011 84) 92),(R u101 Z1935 101),(R Z2776 u22 22)⟩,⟨⟨(R u71 Z327 71),(R Z4044 u27 27),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u84 Z1220 84),(R (R Z2169 u110 110) u122 122),(R u57 Z2925 57)⟩,⟨⟨Z538,Z4122,Z538,Z538⟩,(R Z1547 u90 90),Z2415,Z3294⟩,⟨Z754,Z1756,(R (R Z2618 u59 59) u179 179),Z3550⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3954,(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1075 u69 69),Z2028,Z2798⟩,⟨⟨(R u71 Z365 71),Z4061,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u121 Z1276 121),Z2250,(R u121 Z3036 121)⟩,⟨⟨(R u92 Z586 92),Z4138,(R u92 Z586 92),(R u92 Z586 92)⟩,Z1583,Z2467,Z3313⟩,⟨Z796,Z1818,Z2652,Z3668⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R Z3973 u14 14),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,Z1129,Z2060,Z2833⟩,⟨⟨(R u65 Z421 65),Z4078,(R u65 Z421 65),(R u65 Z421 65)⟩,(R u92 (R u84 Z1428 84) 92),Z2274,(R u57 Z3124 57)⟩,⟨⟨(R Z647 u69 69),Z4155,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1606,(R u57 Z2499 57),Z3359⟩,⟨(R u65 Z843 65),Z1858,(R u84 Z2683 84),Z3753⟩⟩,⟨⟨⟨Z290,(R Z4010 u22 22),Z290,Z290⟩,(R u71 Z1174 71),Z2117,Z2872⟩,⟨⟨Z477,Z4106,Z477,Z477⟩,Z1494,(R Z2351 u14 14),Z3231⟩,⟨(R u7 Z713 7),Z1724,(R (R Z2562 u58 58) u178 178),Z3449⟩,⟨Z917,(R u101 Z1892 101),(R u37 Z2716 37),Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z3939 u14 14),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1023,Z1958,Z2783⟩,⟨⟨(R u71 Z332 71),(R Z4048 u27 27),(R u71 Z332 71),(R u71 Z332 71)⟩,Z1224,(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨Z546,Z4126,Z546,Z546⟩,Z1555,Z2427,Z3299⟩,⟨Z768,Z1761,Z2626,Z3612⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3958,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1107,Z2034,Z2803⟩,⟨⟨(R u71 Z369 71),Z4066,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1282 u90 90),Z2254,(R u121 Z3040 121)⟩,⟨⟨Z618,Z4143,Z618,Z618⟩,Z1588,Z2479,Z3318⟩,⟨Z800,Z1830,Z2659,Z3696⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z3977 u14 14),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u7 Z1139 7),(R u57 Z2074 57),Z2841⟩,⟨⟨Z436,Z4086,Z436,Z436⟩,(R u92 (R u84 Z1438 84) 92),(R u37 Z2285 37),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨⟨Z683,Z4159,Z683,Z683⟩,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u121 Z2519 121),Z3386⟩,⟨Z864,Z1868,Z2687,Z3773⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z4014 u22 22),(R Z296 u69 69),(R Z296 u69 69)⟩,Z1191,(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨(R Z487 u90 90),Z4110,(R Z487 u90 90),(R Z487 u90 90)⟩,(R Z1498 u125 125),Z2385,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R u7 Z723 7),Z1729,Z2573,Z3491⟩,⟨(R u84 Z947 84),(R u101 Z1899 101),(R u101 Z2738 101),(R Z3906 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3945,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1051,(R u37 (R u7 Z1974 7) 37),Z2790⟩,⟨⟨(R u7 Z340 7),Z4053,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1228,Z2203,(R u121 Z2942 121)⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z4130,(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1563,Z2437,Z3303⟩,⟨Z778,Z1773,Z2643,Z3635⟩⟩,⟨⟨⟨Z87,(R Z3964 u14 14),Z87,Z87⟩,Z1118,Z2051,Z2811⟩,⟨⟨(R u1 Z389 1),Z4070,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2260,(R u57 Z3106 57)⟩,⟨⟨Z628,Z4147,Z628,Z628⟩,Z1592,(R Z2484 u110 110),Z3323⟩,⟨Z807,(R (R Z1842 u44 44) u164 164),Z2675,Z3703⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4001 u22 22),(R u84 Z186 84),(R u84 Z186 84)⟩,(R u7 Z1148 7),(R Z2086 u33 33),Z2855⟩,⟨⟨(R u26 Z450 26),Z4094,(R u26 Z450 26),(R u26 Z450 26)⟩,(R (R Z1468 u30 30) u157 157),(R (R Z2325 u110 110) u125 125),Z3199⟩,⟨⟨Z699,Z4163,Z699,Z699⟩,(R u92 Z1644 92),(R u121 Z2532 121),Z3415⟩,⟨(R u84 Z891 84),(R u37 Z1875 37),(R u84 Z2691 84),Z3817⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4035 u27 27),(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1206 u22 22),Z2145,Z2906⟩,⟨⟨Z497,Z4114,Z497,Z497⟩,Z1530,Z2394,(R Z3258 u125 125)⟩,⟨(R u71 Z739 71),(R Z1737 u33 33),(R Z2589 u122 122),Z3505⟩,⟨Z958,(R u37 Z1906 37),Z2753,Z3916⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3950,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1060,(R u101 (R u71 Z2000 71) 101),Z2794⟩,⟨⟨(R u7 Z344 7),Z4057,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u57 (R u26 Z1245 26) 57),Z2219,(R u121 Z3026 121)⟩,⟨⟨Z573,Z4134,Z573,Z573⟩,(R Z1579 u27 27),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3307⟩,⟨Z787,Z1799,Z2647,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3969 u14 14),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1125,Z2056,Z2824⟩,⟨⟨(R u1 Z398 1),Z4074,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1393,Z2264,(R u57 Z3116 57)⟩,⟨⟨Z635,Z4151,Z635,Z635⟩,Z1598,Z2488,Z3328⟩,⟨(R u1 Z814 1),Z1846,Z2679,Z3746⟩⟩,⟨⟨⟨Z285,(R Z4006 u22 22),Z285,Z285⟩,(R u71 Z1167 71),(R u121 Z2102 121),Z2859⟩,⟨⟨(R Z462 u14 14),Z4102,(R Z462 u14 14),(R Z462 u14 14)⟩,(R (R Z1472 u30 30) u157 157),Z2340,(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨⟨(R Z703 u110 110),Z4167,(R Z703 u110 110),(R Z703 u110 110)⟩,(R u101 (R u65 Z1698 65) 101),Z2551,Z3430⟩,⟨(R u84 Z903 84),(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u37 Z2703 37),Z3824⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4040 u27 27),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u84 Z1213 84),(R (R Z2164 u110 110) u122 122),Z2910⟩,⟨⟨Z523,Z4118,Z523,Z523⟩,Z1540,Z2408,(R Z3263 u125 125)⟩,⟨(R u71 Z746 71),Z1752,(R Z2593 u122 122),Z3524⟩,⟨(R u92 (R u84 Z1001 84) 92),(R u37 Z1911 37),Z2764,Z3924⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2486094 ok2486094)
