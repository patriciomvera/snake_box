import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2445857 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 12080242740) (lf 286739) (lf 286739)) (lf 8707709976289488486564) (lf 123709622509721) (lf 3162371)) (node (node (lf 46730922074131) (lf 16107823216) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 1843297) (lf 3522869)) (node (lf 10404369013426501148690) (lf 140200551866551) (lf 66527500738633) (lf 3440993)) (node (lf 2885984291) (lf 15906611405) (lf 9372026984762366017742) (lf 12214255623))) (node (node (node (lf 581639) (lf 117659958689846) (lf 581639) (lf 581639)) (lf 16040468655) (lf 14967087323) (lf 3178761)) (node (node (lf 14295474325) (lf 136353804124246) (lf 14295474325) (lf 14295474325)) (lf 3691421721) (lf 6913040483) (lf 3547567)) (node (lf 8117414157133615939732) (lf 55530505183301) (lf 13355938164705535475754) (lf 3506535)) (node (lf 1876133) (lf 62128917192777) (lf 132507192107185) (lf 102264782405656))) (node (node (node (lf 11611119757) (lf 131953878499386) (lf 11611119757) (lf 11611119757)) (lf 1450157) (lf 6510321693) (lf 3522841)) (node (node (lf 118209782210711) (lf 139654620758136) (lf 118209782210711) (lf 118209782210711)) (lf 9224227824150619963546) (lf 13134568224772871192612) (lf 3244363)) (node (lf 12819112095) (lf 57729796874311) (lf 7584194605) (lf 3359091)) (node (lf 11879637157) (lf 14698602707) (lf 2039929) (lf 102265050841116))) (node (node (node (lf 3288604689) (lf 15301640264) (lf 3288604689) (lf 3288604689)) (lf 3959840787) (lf 1826911) (lf 3309861)) (node (lf 84122774184073) (lf 69823216705591) (lf 131407277777063) (lf 3473749)) (node (lf 10625756950164884619280) (lf 1925325) (lf 1080994218401956012) (lf 3416479)) (node (lf 58827831877675) (lf 1761367) (lf 69826438225983) (lf 11543273516)))) (node (node (node (node (lf 1351817) (lf 123157382692916) (lf 1351817) (lf 1351817)) (lf 1433647) (lf 136903762026649) (lf 3252619)) (node (node (lf 29139004497941) (lf 17047347326) (lf 29139004497941) (lf 29139004497941)) (lf 4228309015) (lf 1585320401457348688) (lf 3506487)) (node (lf 119859250970779) (lf 1564861) (lf 16175145191) (lf 3309923)) (node (lf 87650737709102135901454371) (lf 647239) (lf 62129856946281) (lf 14227767303))) (node (node (node (lf 1188989885118226438) (lf 131953610063926) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 16040452263) (lf 16846119067) (lf 3211535)) (node (node (lf 1237015) (lf 131956428636256) (lf 1237015) (lf 1237015)) (lf 171527438237720) (lf 6913024035) (lf 3162439)) (node (lf 1302559) (lf 11953940565911115702338) (lf 16040943787) (lf 3457387)) (node (lf 15369412773) (lf 101553901283135817486237712) (lf 16175145169) (lf 13892780056))) (node (node (node (lf 647199) (lf 1695811) (lf 647199) (lf 647199)) (lf 16174686381) (lf 123709890978005) (lf 3277083)) (node (lf 1253401) (lf 12685107357) (lf 1062977070778040484) (lf 3457357)) (node (lf 14966579351) (lf 57729796874249) (lf 59930162339885) (lf 3252619)) (node (lf 15637733513) (lf 1531274456545771540) (lf 17114816747) (lf 13892812828))) (node (node (node (lf 10805715081) (lf 17046683720) (lf 10805715081) (lf 10805715081)) (lf 102266796671155) (lf 53332690001951) (lf 3195179)) (node (lf 119307280507017) (lf 69823216672799) (lf 1044962122311188646) (lf 3408215)) (node (lf 123705863954585) (lf 128657491869900) (lf 62129856929895) (lf 3539325)) (node (lf 102266259734699) (lf 1540278906820018198) (lf 17114718399) (lf 116559775957036)))) (node (node (node (node (lf 1613965) (lf 136351522422836) (lf 1613965) (lf 1613965)) (lf 3154468903) (lf 1117015867454570648) (lf 3326211)) (node (node (lf 10182981046451145187346) (lf 126458065109076) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 105015642841255) (lf 123710025212065) (lf 3277113)) (node (lf 10478164982626875768844) (lf 1450145) (lf 16712081641) (lf 3424613)) (node (lf 55528894275619) (lf 1695943) (lf 62129856716849) (lf 15435874311))) (node (node (node (lf 1155085) (lf 12482838586) (lf 1155085) (lf 1155085)) (lf 62125695688749) (lf 53332555816989) (lf 3440913)) (node (node (lf 47832447000599) (lf 131956697071716) (lf 47832447000599) (lf 47832447000599)) (lf 1414164371814629418) (lf 15772475619) (lf 3342663)) (node (lf 2080595991) (lf 56630687899719) (lf 7584194667) (lf 3285391)) (node (lf 56628540203047) (lf 5839167571) (lf 679987) (lf 125354526933016))) (node (node (node (lf 1433745) (lf 15435874371) (lf 1433745) (lf 1433745)) (lf 1466419) (lf 123709890928797) (lf 3440927)) (node (lf 2214797335) (lf 12685058221) (lf 1062977070777794724) (lf 3260753)) (node (lf 18144022470681) (lf 12101532530700077023240) (lf 132507057873069) (lf 3449251)) (node (lf 127554490237064) (lf 119311307530437) (lf 16846119099) (lf 125354795368476))) (node (node (node (lf 1543675923) (lf 14362992726) (lf 1543675923) (lf 1543675923)) (lf 3557072917) (lf 105784551419033653416149022) (lf 3359023)) (node (lf 972865490711134344) (lf 12819325087) (lf 62129454243941) (lf 3359067)) (node (lf 123705863938201) (lf 7315529805) (lf 69826572574767) (lf 3441023)) (node (lf 1417261) (lf 999917878962176198) (lf 17114800353) (lf 126455380754476)))) (node (node (node (node (lf 882795696851353736) (lf 12214403126) (lf 882795696851353736) (lf 882795696851353736)) (lf 7449600047) (lf 6376087635) (lf 3482023)) (node (node (lf 12147957909) (lf 123159664394326) (lf 12147957909) (lf 12147957909)) (lf 104465887019174) (lf 15101304993) (lf 3522875)) (node (lf 121508719730837) (lf 680003) (lf 7315742819) (lf 3359079)) (node (lf 1417381) (lf 53331750395977) (lf 111225344864161882050265136) (lf 85772107743256))) (node (node (node (lf 1207006484530167821) (lf 117660227125306) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 11879702701) (lf 6510321749) (lf 3326231)) (node (node (lf 84023517546408279781031942) (lf 136354877866086) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 105015911211163) (lf 59930162274341) (lf 3457353)) (node (lf 6375596055) (lf 14362984647) (lf 7584194661) (lf 3408241)) (node (lf 15503581351) (lf 5839151123) (lf 1859795) (lf 139648178307096))) (node (node (node (lf 1187857) (lf 1695816) (lf 1187857) (lf 1187857)) (lf 3557187603) (lf 1008927827197329564) (lf 3326241)) (node (lf 1677893641) (lf 851282596235411612) (lf 13208364209916567371814) (lf 3342675)) (node (lf 53328528777241) (lf 876623) (lf 132507057627309) (lf 3187075)) (node (lf 32438747504683) (lf 990910679573217428) (lf 25502253148) (lf 139648446742556))) (node (node (node (lf 5570256915) (lf 15302516836) (lf 5570256915) (lf 5570256915)) (lf 103366241173652) (lf 140202699612375) (lf 3375413)) (node (lf 32437539397651) (lf 17114325175) (lf 62129454243913) (lf 3318163)) (node (lf 123705863905425) (lf 100344827939109294114897932) (lf 110621361574202983892762670) (lf 10200743943)) (node (lf 11068532859376786243596) (lf 123709622509781) (lf 2040049) (lf 100067638165556))))) (node (node (node (node (node (lf 1161964990027153414) (lf 13893009460) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 8707655931444491223180) (lf 136903762043033) (lf 3187075)) (node (node (lf 29139004465171) (lf 16643981391) (lf 29139004465171) (lf 29139004465171)) (lf 4228309043) (lf 53332690051153) (lf 3359031)) (node (lf 102815008792731) (lf 140200551833775) (lf 66528037642313) (lf 3490145)) (node (lf 6644080675) (lf 14832738445) (lf 8855513644349823500462) (lf 12482723847))) (node (node (node (lf 1122313) (lf 123157516910646) (lf 1122313) (lf 1122313)) (lf 11745452199) (lf 14832853203) (lf 3227913)) (node (node (lf 117110136348821) (lf 139652339056726) (lf 117110136348821) (lf 117110136348821)) (lf 8120623157) (lf 7181475939) (lf 3178821)) (node (lf 8117414157133615939724) (lf 55531042054213) (lf 16040960235) (lf 3539303)) (node (lf 12148121765) (lf 53331750363153) (lf 16175194289) (lf 10201096216))) (node (node (node (lf 13758603405) (lf 136351925076026) (lf 13758603405) (lf 13758603405)) (lf 11879686289) (lf 6241820749) (lf 3162395)) (node (lf 100066162573463) (lf 9224227823600260169882) (lf 13134568226422339960868) (lf 3260747)) (node (lf 10671579287) (lf 44535120453641) (lf 62129722466349) (lf 3391859)) (node (lf 11208532105) (lf 1744981) (lf 25233924200) (lf 10469531676))) (node (node (node (lf 5436088337) (lf 15435874376) (lf 5436088337) (lf 5436088337)) (lf 12282405043) (lf 53332690034775) (lf 3211559)) (node (lf 119307280507029) (lf 69823216705583) (lf 131407143526599) (lf 3490133)) (node (lf 88521357631641) (lf 1794255) (lf 1067481769849749676) (lf 3441021)) (node (lf 10994736874783114616866) (lf 52232641470535) (lf 210015244632158) (lf 11543314476)))) (node (node (node (node (lf 1613961) (lf 125356405981236) (lf 1613961) (lf 1613961)) (lf 3288719399) (lf 136904298930329) (lf 3260675)) (node (node (lf 46731190542357) (lf 117661971955796) (lf 46731190542357) (lf 46731190542357)) (lf 3691307031) (lf 1585320401457348640) (lf 3522871)) (node (lf 1286173) (lf 1564849) (lf 16712016103) (lf 3342691)) (node (lf 1351717) (lf 778319) (lf 62129856946257) (lf 14362001415))) (node (node (node (lf 1187977) (lf 136351656640566) (lf 1187977) (lf 1187977)) (lf 16040583343) (lf 1810525) (lf 3244303)) (node (node (lf 30238247673875) (lf 136354475212896) (lf 30238247673875) (lf 30238247673875)) (lf 171531867439156) (lf 106993846205060452603936802) (lf 3211591)) (node (lf 2214846487) (lf 15369609413) (lf 9224444023324234498218) (lf 3309933)) (node (lf 1368103) (lf 123709085556881) (lf 8892402629997261095088) (lf 116558433779736))) (node (node (node (lf 647215) (lf 14227767363) (lf 647215) (lf 647215)) (lf 1450129) (lf 123709890977949) (lf 3293467)) (node (lf 18143619768341) (lf 103916399665325) (lf 8707908163813707907236) (lf 3178833)) (node (lf 14966841503) (lf 12101532530700077023300) (lf 7315497005) (lf 3375481)) (node (lf 15637717129) (lf 1531270608053633044) (lf 17114816731) (lf 116558702215196))) (node (node (node (lf 11879456905) (lf 14227767375) (lf 11879456905) (lf 11879456905)) (lf 1482805) (lf 69825498701855) (lf 3309867)) (node (lf 720660063086346376) (lf 11732412989545260630046) (lf 1071984270166769830) (lf 3424599)) (node (lf 15100813471) (lf 1679437) (lf 69826572574827) (lf 3359103)) (node (lf 128654538801323) (lf 1540282755446259734) (lf 17114587327) (lf 117659287601196)))) (node (node (node (node (lf 1351829) (lf 139650057355316) (lf 1351829) (lf 1351829)) (lf 4228243499) (lf 1117015867454554264) (lf 3350935)) (node (node (lf 10537345173) (lf 131955623329876) (lf 10537345173) (lf 10537345173)) (lf 105015642841239) (lf 123709890961617) (lf 3359035)) (node (lf 88521223397525) (lf 104466222547104) (lf 1117024664621465828) (lf 3457381)) (node (lf 55528894341157) (lf 1827023) (lf 62129722499121) (lf 16107044871))) (node (node (node (lf 24740957921293) (lf 12482895930) (lf 24740957921293) (lf 24740957921293)) (lf 62125695672337) (lf 6241869909) (lf 3178773)) (node (node (lf 47832447049751) (lf 136354743648356) (lf 47832447049751) (lf 47832447049751)) (lf 1414164371814629402) (lf 1876069) (lf 3375433)) (node (lf 4228112411) (lf 98530627489893313900199942) (lf 62129722712109) (lf 3309935)) (node (lf 10846928735012479320070) (lf 6107603027) (lf 203416228479026) (lf 126454038577176))) (node (node (node (lf 1433759) (lf 16107044931) (lf 1433759) (lf 1433759)) (lf 3691421747) (lf 123709890863261) (lf 3178785)) (node (lf 1677910025) (lf 12685058205) (lf 1892455) (lf 3195219)) (node (lf 53328528793629) (lf 12101532530700077006856) (lf 130307900350637) (lf 3473785)) (node (lf 127555161342088) (lf 121510599237829) (lf 25502253148) (lf 126454307012636))) (node (node (node (lf 1812111379) (lf 15033172047) (lf 1812111379) (lf 1812111379)) (lf 1387137825643986964) (lf 105785658228184424664121374) (lf 3178801)) (node (lf 972865490711117960) (lf 17114325179) (lf 66527500755045) (lf 3211615)) (node (lf 10805813393) (lf 6241755205) (lf 69826438324327) (lf 3473791)) (node (lf 26941055131685) (lf 972895731106496662) (lf 2089209) (lf 131952938975276)))) (node (node (node (node (lf 73735) (lf 12214460470) (lf 73735) (lf 73735)) (lf 91277957943850287122169894) (lf 6376087579) (lf 3514795)) (node (node (lf 14295441557) (lf 125358687682646) (lf 14295441557) (lf 14295441557)) (lf 104465887019158) (lf 15101272273) (lf 3211583)) (node (lf 121508719730829) (lf 811075) (lf 7315742763) (lf 3408231)) (node (lf 15369347237) (lf 62127843418185) (lf 13577312605488510795824) (lf 94568200896536))) (node (node (node (lf 10537279629) (lf 123157785346106) (lf 10537279629) (lf 10537279629)) (lf 1450159) (lf 53332555767837) (lf 3408153)) (node (node (lf 100615985504407) (lf 139653412798566) (lf 100615985504407) (lf 100615985504407)) (lf 7010609527555859234970) (lf 13134568226422340206660) (lf 3490121)) (node (lf 6375858207) (lf 15436726471) (lf 62129722662989) (lf 3441009)) (node (lf 15503646887) (lf 102157552558725185994768402) (lf 1859763) (lf 94568469331996))) (node (node (node (lf 2214731785) (lf 14227767368) (lf 2214731785) (lf 2214731785)) (lf 3959873587) (lf 1008927827197264028) (lf 3457315)) (node (lf 2214797321) (lf 1564735) (lf 13208337187768711561254) (lf 3375445)) (node (lf 53328528777233) (lf 12175328519692063703106) (lf 130307497500845) (lf 3219847)) (node (lf 58827026571307) (lf 972894631594852500) (lf 25502253148) (lf 98967589650476))) (node (node (node (lf 1220629) (lf 15435874383) (lf 1220629) (lf 1220629)) (lf 99517749035156) (lf 140202699579551) (lf 3424565)) (node (lf 50031738724379) (lf 17114325167) (lf 66527500755017) (lf 3342687)) (node (lf 15100813465) (lf 14832771277) (lf 140203907735783) (lf 10469212167)) (node (lf 130304812884139) (lf 136903762043093) (lf 2040033) (lf 102266661453876))))) (node (node (node (node (node (lf 1155209) (lf 116560312827956) (lf 1155209) (lf 1155209)) (lf 8707709976289488486540) (lf 136904298930389) (lf 3195139)) (node (node (lf 46731190509587) (lf 16644694136) (lf 46731190509587) (lf 46731190509587)) (lf 3691405335) (lf 53332690051105) (lf 3408183)) (node (lf 120407194837147) (lf 140200551833759) (lf 136904835916005) (lf 3514795)) (node (lf 2886000675) (lf 1695823) (lf 9372026984762365821102) (lf 589831))) (node (node (node (lf 40133852274697) (lf 125356540198966) (lf 40133852274697) (lf 40133852274697)) (lf 16040452267) (lf 14832853147) (lf 3178765)) (node (node (lf 14295670933) (lf 125359358771296) (lf 14295670933) (lf 14295670933)) (lf 8120623129) (lf 6778806307) (lf 3195205)) (node (lf 8117414155484147122316) (lf 55531042086981) (lf 15906726059) (lf 3359083)) (node (lf 125906229502117) (lf 62127843385361) (lf 16175177961) (lf 10201137176))) (node (node (node (lf 112711552966797) (lf 139650460008506) (lf 112711552966797) (lf 112711552966797)) (lf 16174686381) (lf 6241820701) (lf 3195163)) (node (lf 117658348617879) (lf 12685107381) (lf 128108474425541) (lf 3293515)) (node (lf 12819095707) (lf 57729796874309) (lf 7315693645) (lf 3424627)) (node (lf 11879637129) (lf 46734814781461) (lf 16712016089) (lf 10469572636))) (node (node (node (lf 5436219409) (lf 16107044936) (lf 5436219409) (lf 5436219409)) (lf 12550840499) (lf 69825498701915) (lf 3227943)) (node (lf 88520954929289) (lf 69823216705567) (lf 1071984270166999238) (lf 3539285)) (node (lf 10805829789) (lf 1925327) (lf 1080994217999302828) (lf 3473789)) (node (lf 102816082665643) (lf 1540282755446358086) (lf 210015244632126) (lf 11543371820)))) (node (node (node (node (lf 1220749) (lf 126455917625396) (lf 1220749) (lf 1220749)) (lf 4228259887) (lf 1117015867454570708) (lf 3285391)) (node (node (lf 46732801155093) (lf 123159530176596) (lf 46732801155093) (lf 46732801155093)) (lf 34638307581975) (lf 1585320401457250336) (lf 3178809)) (node (lf 51129237069845) (lf 1548465) (lf 16175145189) (lf 3375461)) (node (lf 29140078338083) (lf 909391) (lf 62129856946225) (lf 15033171975))) (node (node (node (lf 1253513) (lf 139650191573046) (lf 1253513) (lf 1253513)) (lf 8781505959783715651750) (lf 53332555817045) (lf 3260687)) (node (node (lf 30238650343447) (lf 139653010145376) (lf 30238650343447) (lf 30238650343447)) (lf 171531867422744) (lf 15504023779) (lf 3227975)) (node (lf 4228128799) (lf 15369674949) (lf 1941613) (lf 3211631)) (node (lf 30239724199971) (lf 1080987069898670284) (lf 811091) (lf 117657945423896))) (node (node (node (lf 9961593105864873607174) (lf 15033172035) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1974449) (lf 121510733455517) (lf 3326235)) (node (lf 1677910037) (lf 103916399665309) (lf 1044961022799544484) (lf 3211601)) (node (lf 8191210140627843104918) (lf 12101424440460528091144) (lf 110016382146554406048989228) (lf 3408249)) (node (lf 96768164659336) (lf 12544200348022960848916) (lf 17114816699) (lf 117658213859356))) (node (node (node (lf 11879587985) (lf 14228774996) (lf 11879587985) (lf 11879587985)) (lf 3557187621) (lf 69825364451415) (lf 3457325)) (node (lf 972865490711134356) (lf 12819325111) (lf 1071983720075411622) (lf 3490135)) (node (lf 88521223381137) (lf 5436448837) (lf 69826572574823) (lf 3383707)) (node (lf 128655344107691) (lf 122610110881943) (lf 1148555359906676926) (lf 123156845821996)))) (node (node (node (node (lf 1613973) (lf 102266795671606) (lf 1613973) (lf 1613973)) (lf 7449468971) (lf 6376104027) (lf 3416479)) (node (node (lf 99516339658901) (lf 136353669906516) (lf 99516339658901) (lf 99516339658901)) (lf 100617327796375) (lf 15101305049) (lf 3391803)) (node (lf 121508719730843) (lf 565315) (lf 1925227) (lf 3506533)) (node (lf 1315106069726666786) (lf 1958095) (lf 13577312605488510992464) (lf 16643981319))) (node (node (node (lf 42334217805837) (lf 13893058618) (lf 42334217805837) (lf 42334217805837)) (lf 1369121227842879504) (lf 6241869853) (lf 3211543)) (node (node (lf 84022336846697872777953286) (lf 139653278580836) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1414164371814563866) (lf 57731139264581) (lf 3408201)) (node (lf 6375596059) (lf 98531217785703672605851654) (lf 7315742821) (lf 3342703)) (node (lf 10847144907794593103878) (lf 5704933395) (lf 2056419) (lf 131951596797976))) (node (node (node (lf 1695919) (lf 16643981379) (lf 1695919) (lf 1695919)) (lf 3959857203) (lf 121510330736797) (lf 3211553)) (node (lf 18143619751945) (lf 12684992669) (lf 61029942616135) (lf 3227987)) (node (lf 53328528793625) (lf 647245) (lf 132507057823949) (lf 3506553)) (node (lf 127555161325704) (lf 121510330671253) (lf 3113068) (lf 131951865233436))) (node (node (node (lf 5570207763) (lf 15034081376) (lf 5570207763) (lf 5570207763)) (lf 103915996881045) (lf 105785658223678075989245982) (lf 3211569)) (node (lf 1269787) (lf 12819292335) (lf 57731273498697) (lf 3244383)) (node (lf 15100813469) (lf 7315497029) (lf 69826438291503) (lf 3506559)) (node (lf 11068532859376786292772) (lf 999917878962077846) (lf 2089201) (lf 136350985551916)))) (node (node (node (node (lf 188423) (lf 13893025846) (lf 188423) (lf 188423)) (lf 11879702695) (lf 6107586587) (lf 3547567)) (node (node (lf 117110136316053) (lf 126458199326806) (lf 117110136316053) (lf 117110136316053)) (lf 100617260679318) (lf 8302034753247350751392) (lf 3277119)) (node (lf 6936696433977169445004) (lf 1613893) (lf 7449960547) (lf 3424615)) (node (lf 1482917) (lf 62128917192781) (lf 13577312605488242360368) (lf 98966247473176))) (node (node (node (lf 11611021453) (lf 125356808634426) (lf 11611021453) (lf 11611021453)) (lf 16174686383) (lf 6510321741) (lf 3473689)) (node (node (lf 118208171548823) (lf 136355548954736) (lf 118208171548823) (lf 118208171548823)) (lf 9224227824150620029098) (lf 13134568226422340206628) (lf 3162443)) (node (lf 86441664369572614550798358) (lf 44535120453701) (lf 62129722662957) (lf 3457393)) (node (lf 127005875364007) (lf 14430150867) (lf 1728691) (lf 98966515908636))) (node (node (node (lf 3288473609) (lf 14362001480) (lf 3288473609) (lf 3288473609)) (lf 3691405331) (lf 995415378645057692) (lf 3522851)) (node (lf 10330320810210796666888) (lf 34638576148527) (lf 13208364209916567142438) (lf 3391829)) (node (lf 53328528744465) (lf 1695949) (lf 1080994218402152652) (lf 3375485)) (node (lf 32438613270563) (lf 990909030104334484) (lf 25502253148) (lf 100067101294636))) (node (node (node (lf 15944596496403) (lf 15436734566) (lf 15944596496403) (lf 15944596496403)) (lf 846776247694688404) (lf 8265145767599913156766) (lf 3473717)) (node (lf 32437673615379) (lf 17114325151) (lf 66528037642341) (lf 3375457)) (node (lf 15100813457) (lf 14832738501) (lf 131407411994799) (lf 11543085063)) (node (lf 130304812916909) (lf 119311441764505) (lf 1974497) (lf 12080144436))))) (node (node (node (node (node (lf 1220745) (lf 117659824472116) (lf 1220745) (lf 1220745)) (lf 8707709976289488437388) (lf 123709622493337) (lf 3227907)) (node (node (lf 46732801122323) (lf 17046683727) (lf 46732801122323) (lf 46732801122323)) (lf 4228309031) (lf 53332689952801) (lf 3424567)) (node (lf 120409073885339) (lf 12819341489) (lf 15638257893) (lf 3228003)) (node (lf 6644129827) (lf 663631) (lf 1974385) (lf 1695751))) (node (node (node (lf 1188963496839159814) (lf 126456051843126) (lf 1188963496839159814) (lf 1188963496839159814)) (lf 12819226791) (lf 16846151899) (lf 3162383)) (node (node (lf 954862087519273109) (lf 126458870415456) (lf 954862087519273109) (lf 954862087519273109)) (lf 8120606745) (lf 7181492323) (lf 3227973)) (node (lf 8117414157133615890572) (lf 11953940561512800755778) (lf 16040943843) (lf 3441003)) (node (lf 15369347237) (lf 62128917192721) (lf 16175177905) (lf 10201194520))) (node (node (node (lf 647185) (lf 589891) (lf 647185) (lf 647185)) (lf 11879686289) (lf 6241755165) (lf 3244315)) (node (lf 117659959279767) (lf 12685107373) (lf 1062977070778040516) (lf 3342667)) (node (lf 12819095703) (lf 44535120437257) (lf 7315693613) (lf 3539315)) (node (lf 15637815463) (lf 1531274456545771588) (lf 16712007896) (lf 10469629980))) (node (node (node (lf 82209907429036952849055752) (lf 16643981384) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 12550856883) (lf 69825498701911) (lf 3326247)) (node (lf 119307817394327) (lf 69823216672815) (lf 1071984270166999206) (lf 3359063)) (node (lf 10805829785) (lf 1925339) (lf 1957999) (lf 3506557)) (node (lf 129205167038635) (lf 1540282755446358038) (lf 210015244501054) (lf 13892943916)))) (node (node (node (node (lf 1351821) (lf 131953475846196) (lf 1351821) (lf 1351821)) (lf 7449485359) (lf 1008925627905638552) (lf 3293443)) (node (node (lf 46732801187861) (lf 125358553464916) (lf 46732801187861) (lf 46732801187861)) (lf 11437260579116744491030) (lf 1585320401323032608) (lf 3211577)) (node (lf 10478164982626875818004) (lf 1548449) (lf 16712016101) (lf 3391845)) (node (lf 55528357404707) (lf 1712335) (lf 62129856913457) (lf 15301640199))) (node (node (node (lf 10268844169) (lf 12482797626) (lf 10268844169) (lf 10268844169)) (lf 1450033) (lf 6510321755) (lf 3326223)) (node (node (lf 47830836387863) (lf 126459138850916) (lf 47830836387863) (lf 47830836387863)) (lf 1531963) (lf 15772459235) (lf 3293511)) (node (lf 6375612447) (lf 1630279) (lf 62129722712165) (lf 3244399)) (node (lf 56628540137507) (lf 1728595) (lf 811059) (lf 123155503644696))) (node (node (node (lf 1302673) (lf 15301640259) (lf 1302673) (lf 1302673)) (lf 16174686353) (lf 123709890928845) (lf 3522845)) (node (lf 18143619768329) (lf 103916399599773) (lf 1062975421309026468) (lf 3244369)) (node (lf 1318945) (lf 12101532526851584983048) (lf 132507057873125) (lf 3424633)) (node (lf 127555161342116) (lf 1531274456545656852) (lf 16846250171) (lf 123155772080156))) (node (node (node (lf 7674638256168252833928) (lf 14362001487) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3557187605) (lf 69825364418591) (lf 3522861)) (node (lf 972861642219094152) (lf 12819325103) (lf 1908841) (lf 3539287)) (node (lf 10805813401) (lf 6241787981) (lf 62129856897071) (lf 3408255)) (node (lf 128655344124075) (lf 119311441649815) (lf 17114800369) (lf 125355869110316)))) (node (node (node (node (lf 1613989) (lf 12214362166) (lf 1613989) (lf 1613989)) (lf 4228243495) (lf 6241869907) (lf 3449251)) (node (node (lf 117108525703317) (lf 139652204838996) (lf 117108525703317) (lf 117108525703317)) (lf 105015642742935) (lf 15101305041) (lf 3440955)) (node (lf 121506840682637) (lf 581699) (lf 7449976939) (lf 3539301)) (node (lf 12148121765) (lf 1712209) (lf 13577312605488510992432) (lf 17046683655))) (node (node (node (lf 1207006483456327693) (lf 116560715481146) (lf 1207006483456327693) (lf 1207006483456327693)) (lf 1369155862660497452) (lf 53332555767885) (lf 3277079)) (node (node (lf 84023517438318590189256710) (lf 131956831289446) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1414162721943142426) (lf 57731139018789) (lf 3424585)) (node (lf 4228112407) (lf 98531217821735768159698950) (lf 7315742765) (lf 3375473)) (node (lf 12282355879) (lf 6107619411) (lf 2056371) (lf 136349643374616))) (node (node (node (lf 113261375897744) (lf 647240) (lf 113261375897744) (lf 113261375897744)) (lf 3557187619) (lf 1008927827197329612) (lf 3277089)) (node (lf 2214797333) (lf 103915996946589) (lf 13208364209916567371846) (lf 3277139)) (node (lf 18143888220177) (lf 745551) (lf 132507057823917) (lf 3539321)) (node (lf 1400875) (lf 990910679573217476) (lf 3113052) (lf 136349911810076))) (node (node (node (lf 1812127763) (lf 15301640271) (lf 1812127763) (lf 1812127763)) (lf 103366241173668) (lf 140202833862815) (lf 3326257)) (node (lf 32437673631771) (lf 12819292319) (lf 66528037642343) (lf 3277151)) (node (lf 10805780625) (lf 7315628109) (lf 110620845065368920025317422) (lf 3539327)) (node (lf 11068532859376786292748) (lf 999917328870719638) (lf 2089185) (lf 139649520484396)))) (node (node (node (node (lf 319495) (lf 116560447045686) (lf 319495) (lf 319495)) (lf 12819243183) (lf 12765570287955625000986) (lf 3383707)) (node (node (lf 12147990677) (lf 131955757547606) (lf 12147990677) (lf 12147990677)) (lf 104465886920854) (lf 1859683) (lf 3350935)) (node (lf 8117288054694580748428) (lf 46734412161093) (lf 7449960491) (lf 3457383)) (node (lf 15369412773) (lf 53331750395921) (lf 13577312604388730732592) (lf 100065759117336))) (node (node (node (lf 95118293082253) (lf 126456320278586) (lf 95118293082253) (lf 95118293082253)) (lf 16174686383) (lf 53332555702301) (lf 3490073)) (node (node (lf 118209782161559) (lf 139654083887216) (lf 118209782161559) (lf 118209782161559)) (lf 9224227824150620029082) (lf 13134550210374361710628) (lf 3195211)) (node (lf 10805829783) (lf 57729259987013) (lf 7584194637) (lf 3482023)) (node (lf 126456052433063) (lf 14698586323) (lf 137454121795762) (lf 100066027552796))) (node (node (node (lf 5435957257) (lf 15033172040) (lf 5435957257) (lf 5435957257)) (lf 3959840803) (lf 1008927826794610844) (lf 3178789)) (node (lf 88520954929301) (lf 34638576148511) (lf 13208364209366475784230) (lf 3424597)) (node (lf 10625473221738958618640) (lf 1794253) (lf 1080994218402152620) (lf 3391869)) (node (lf 58826892337187) (lf 990910679573102740) (lf 2089087) (lf 102266124582956))) (node (node (node (lf 29138736029715) (lf 16107044943) (lf 29138736029715) (lf 29138736029715)) (lf 103366241058964) (lf 9371954918371161129118) (lf 3506485)) (node (lf 10404368998033204142098) (lf 105015911309487) (lf 62129454227529) (lf 3408225)) (node (lf 2617548835) (lf 15906480325) (lf 140203773452463) (lf 12080021511)) (node (lf 6936768500368374268044) (lf 136904298930391) (lf 139654621692128) (lf 12080185396))))))
set_option maxRecDepth 524288 in
private def p2445857 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1386270829f001629be05f8a6d881a03ca535c8290a8217743af87610e9a170c281881894d320a42a08a678bba185630a875e94cb0e042b0836708ad117e4b8829f01d606ec017887d00ad045617c816f01760a7c22f80eb038a04541894a638742167a463c2a7118e1eba530c4ad09c9117e0a680ed08f6103222cc45f06be1162463c42b0bea0a8c41182f9115215042ee875f0ec21d344638a571149231e43a8a5f118e170a52fc507037612b414f84e9017e0ce252ec5b104de0f2a366c52903d51af60d084c88d4b1a94351875b0eb21b3435e83a906b6018c217848a94b70edc23183e494b300fc0b681268d4f1d243534a5789fa170a52ac74f0ea21cea32ac15f0d4a1d6c32a46238e92188a4b0c34b07ca279c35946eb92c21baa1e0c3f307ea0f0423f496392c61d7a529c8e90eb9294628885c6949f0f741ef83bd0821293622085d68d8f1b1c1ad4a4b84ca0b2c13e4141853a0a6c1138140949306dc14c4a2f945e02b2523c5cf13c92916131827a948709ec2de83da94830b4c13f4a3f8a72177251ec0230316073251dc713097928e625384a911c102b621c83c8815702b405588e4946f067c2664a078646281a51ac31d0a5a133a519c3b114630f24517c6e30e0a1d9c2eb4a2d8bb628ae4db83c8944b14442878a25117d28a62ea8a279262167a512c5391169288e28784cc94430cc426d49a3848e268a46bc23511ae013250fc7130975260e0ac848e8e27260c389463f92da18fa50ec5390ba9190615388c08c3b18743204a1b8c52013250cc2a70f71285e1988a158942135a509c09d04f128460518278941f06ec14c49cb854a23024b5c5c312d6272a506c19f04ed26b605489ac94170e842474a09831609ea360c6c106b5281e25084ba940b02fc1f94a03864613fc2614a018806171a4ffc08f13f9255e4ab84be92bf0c8c4af49fd887627ee19183ce93f302a414d49f7817e0a6a361c2b303f20b6c117831281cb03940e6460d86b6183436149f5844607ba4f9c143021127c6382863e8cf719ec30bc61713df1d8c2ed49ed8342074400584cc93d702fc14e499f85c2267c2ea49e98a0e073a4f3c76d0dcd279613382ed057d278e1c0852506d12536162894c93c318b4398869c93bf13f44eec53913b7170c46dc8db0ba918ce28781a103a1024600180910c021d6431949d9833e1f424ebc1a1065a13324eac0bb00ad243e487869293a71a0c3ae49d1837613a24e7c57b139b06ec273424f849e08fc02b46038c061af41ad49cb894212f24e4c75b0c09271e1d3859e938b095413989c391e617524e0c3b107cd26fe1a7805f069526f625084d8937310e44dc49bb845208840e949b9936609cc2d885d7079a26de3b189b58ea21b7a4d9c67b1363185c3b185d6935f15b42ca49ad85b60a6a4d5c6bf06b526a6081814c934f0954139461f8c3e1a4c159497585de25d24d2c4670bcd268e11c805693430c0414d499f8bce2676495875c928710e4247471992861c624cdc25104a609543cf87a113330bb414d4997836e015a486c90d04e5265625684c6932712b426649918e76263e30b874f0b8526360dd81d09317171c45542c38b9a0b0a4c4c5470ba9261e22285d6930b0b4413b466d83f219b42ea49838e7e1d924c0c241032e07524bfc4a109e612fa4bec4bf0c331864389497b8546207a4bcc26304ed25de18982f90bfd186e37185c30c361d524bac2f100ad25ce389873f0dc125c60db896f85ea0a7a4b6c7050ecd1c3e38786158c2a1d342e1421f843e05060a080568cfb08ec0db81d28c3309cc30c867c8c9f1874327466d8eca1cfc336496b91b21c3a4b4c23b00ad259e39c89658ec21c3a4b1c6150dfe123a4b0c6170e01257e1d883ca92bb11142ed495b8c6a25663ad864492af16b41e54955848209343f9495388760f3a4a8c19b0fb5253e0cb87ee929b099413b47118ea21c424a5c19f04fd252630b86df079d251e2f1894592561bf24a1c76d0e6d250617085e6927f15bc2b4893d809a0d6c314875b0d7d24ee14c829d028e03121e8c5b907a21332381c7050e0524e620485c6926f122c49ac75f0ec21bfa499c3bd07e524c64778738925f178c496c92b0e6d1c763a8871c8d171874345492b8eda1daa494c71d124f1d443b849258ea21d3a491c71909b12486256850709cd247e474874a923b119c24546878ea21a1a48dc77112331d4437549178c3a1a0248ac3bd07e1244e29685d4922316cc2eb8741121f1db43ae490d91e219fa485c18b03a924263a085b2920f0ec422283c88053013401486270eb21882482c0a304f9240e01f82069203027413f462f8d62184e02686130c5d23fe220848a91fb06ac0e648fb885614b42ed48f9849a073a47bc31d079523d6201885c91e7237c3b148f18c361b8a477c7610ebd23b60cf827a91d71c34474c76d0e311a0e3b6868291cf043c07c80f711cb000c02686050eb618a2304c0030c0f182430348e38e7e1c4a36ec7610db92386001835b0c0e1d2436048df8c2e19ea46ec0030c26184246dc75f11b31d843a648d78c4e1d6433948d5832e09da469c2cf05720812468c4f30376218a467c5090376074a466c831107a20dc19183c6919706c42b784d891930e7421f848e918f229c27b88a8918b231445784f71161231627e84f3116d230e41284fd1051) (q (ReplayFast.packedGroup 6 0xfc091810906ce06640f781fe8c0f00ac0e641c985aa07244ba418185aa07c408a80c905460c4c16d8607071e1e1c424881d13c6060412a88750bfa22044ef885910f2140c0cd86930b85181e16a83130c8a181c53f49278d2a1d843b746458c8a0b5418982db054607c43c08817102a09540c088230bfa20a416a89df104a066c40c8ab50d271d2c3a7876d0ea21a4c3b182b10baa075c29682008303095421c85d70eba1d7c3b487630eda1d8435087510d261d3434086df05660ac407a818100f60482322c2d5062619144ba490988860d6a46cc56d0e9e249c2f248d18bae03d43b482b30d331a8434c48cf8eda1a4a10fc06d043d197e3af88d912d9072601f81c90026049a0c0c439134e02b41e785c303020ed425b86018006065430087590cbd1afe27d85c28cd31db44844611800612ac308869f0e15191616786078126296224cc0ff0006181c323449786b615dc35f875b0e591176495874a83930b3c0918117857207fa08ac3c303922ac408b87e7022a116422e82a70f362a1424a824b0476015c05d845f805a03c222ec115078611643f3842b04d617f424b8499092a175c3af87610e9a234422e8a7f132e0c4c13382d888bb00bc53b800d01e50456334811506221f9c0498644822b0454334411988c20fc208ac42b021611743f385d70eba1d7c3b687610dce1dac3a681150bee17f452f87f6822b10ac085845d07862a1418985d70ebe1d843a681190b82233c3f985ff12da00b408a8a6f08bd233e06488ce8cd30a9c3cd4645849608ec02b80bb0c5300b4075445d8fce1f943be82db05f20bb453f87f70fbe016412a85d70eba1db4349876b05620acc2f285e70a3e085409a841b009a18a43ad86450cd203fc00081e2822f2ac408b824108b929ae060829a88bb11741e18459154e1d7c3b0874d0bfa234615388c30f6911761e1845d08b22344553875f0ec21d343ae876d0ed61b9c2fe85f7157a297e2e18a8313be140c5438a5f10c123461e1845d14fe0be41e18459005e17f4553875d0ebe1db43b086e70ed61d3455e85c311a2140c5354abd917e21a454cc5030c29045e558811704822a62552c0bf07e92a6616a817506260b540ba842b05b60a9c2fe849713c609542eb875d0ebe1db43b086930e9a0acc15880f503ae2a6401f8a7f11022acc42c4a99823a08140ff807b0a5a062c4e249e385da20d43d08a9914fd045e1208abf0b0e0b541e18aa51562170455e8313022e05cc0b285ff00ae06dc14c85b70332081c0ff89e3044a10842f64abf84822ac41e182a705aa2af41898a85119e1ed255ec2a70b820be446785fe9577155c2684ab9805e03aa55bc19b040d2ad62fe88291567140c2e1446f88de11b449e4a9d953a0f1a558c42b05460a9c40c85d70ebe1d843a685c30a06233c4144aaf89120cf41f24653809a057c31387590ca52ab62ab8aab83361342554c2e1117d2a9e21585d693c314940ff445d86ba0d8c22e462d93c20132160c7310c590aee16085b705752a961ae836308ad2a8e41d884508ce20e2550c2a3054e1e7a54fc19903a9248e3b68922953b16b41e284be8c2f185c3a74a9b8a5a13424c9c19b13252a6601f8a768997066c25684ca83930a9c46781c8952f0ec41e448cf849a10ac2eb875f0ec21d342e182a3119e1e9440c802d11a313bc0e981d511a2068443048cf8856175c3af87610e9a170c27782a3049a13ec28088cf0f3e209454ac02d152706840ea4a8d8bfa1032467c24d151a1ecc0dd88cf152300240e74a8d849a00b4546426f8b6209bc1e44a8f872a0e442754a8d919e07540d088ae951713ec4dc499785360a6405d89968d4b0bd414c451d88ce178c244851d06da1a941934a8582de05ec22c41c983920a9c2158a850f6a22fc2eb875d0ebe1db43b086e70ed61d34541c86514d7170c15184ef09f6140441488b7116206ec53584ad15052a160e482a7085615042ee875f0ec21d345428a898b862a1e27b850310c52a162a085dd0ebe1d843a685c309de15042ee875f0ec21d343ae876d0ed6170c15184fd0a06218443488590f4a206425681bb14be2a0e2738a8185b6159c2f24423884610841f84a7f85ee0bd402b4a7d85921efa4b4c24b12d10c16181830500ad07262fb81c894f715042818a6694f30a8c40e4a77805e01ba539c54f14cb12bc26441c98bea10ac15381c90f6a15042ee875f0ec21d34461496d89ee170a461c5c30a061e920e4c3c303e2299421581c90316230c4b682f914e613441be845706ce0d8c2e584210bda297c2c182210452073a539c4ef137318542eb496d92da0a8c4dc496d9186062c268831d054609c441483cf0a821b8e371896d0bb926c64d8874e9187064c46385dd0c2a29cc45841c98856072446182f9118e17743ae875f0eda1d84373874d0b8613bc4628a6b14eb13f4539c50310c129ae0dd8299053e16ec05480bf09d2227c1978a6987620fa2463c5470a8222c2461c2a31052230c270c54113b5072621582a314d6231c1e1845902de07c453285c105f2068427085bb05360a6405f809314d213440e4816f012629b2534c00b14d913861e181f114ca13841be84ce937313bc53444e188560a8c1e1845902de07c453285c108ae0d9c1b185cb0842133c18e89b900f613242778a6905f217b42708583044208a4538c00b0399) (ReplayFast.packedGroup 6 0x2c0a582c3a702ba250a0a8c0f702a2043a581c3a1160305644a1493f8b3e165c1d3839d127d032e21c83b108ce02b41f380cb09152bfe21c83a10ba60d4c35b876295fb0b7c16e860e95f703ec55e494992921d8a481c763136a0f1a123c24712052be61da83ca95ef1cb42bb426184c20ed43384af58b5a136a579c38d0712127c25684d710f52bc636084a50c1129663548acf14b224f2577c09f04fd26160d2898495b32b64189472b85c217922a6c54d06b61caa099c2b7056204cc07f4aed8f26214c49e4aeb8ad61792574c2d305a21eea573c13105652b9604f87ce95c70e1c1c5848895c30c6418a83c695bf0e1c1c6859495bb21dc427878f12792b6e2b484d695b3240c53f4ad785f20a6a56ac53b0a5e12e436388dd076a02041e54ad388c2179a568c1ab09b12b3e17482e714352b360ad848e95972a0c12d8816885b10b42454ac9870e0e342ce4ac786de0db41e74ac58e061232561c387071612321bac375079d0dce1e483730795198e3028662957f2afc2384ac186320c541e54abf876610541e44abd876610b4232841e9563106c558476b82721daa55ac12d025e179a558c07709312a161c6838b0bc52a0e18c831b0cd129be235876a94bf0b8c52cc5710bc928e608883cf00620c7400c49e3834609fa4e4c53b0d8126ae2b6874092b71c9c485c2db0625242623088d98ada178a3e1c52f094612f23b6c3b3085a0f223b5c2e50bcd1d8649685968e8f1d1c1f9475f865e159c272475b8752180c365475992ca1ad23a8c80306d11d3e29185808e9320741b44747818211fc1f84745811610ec1e44743895a1414264422989ca13a411484b68e83178c48d83e48e7f0c8c25f473d885a10dc363473187460e6438447298e06123a393c56d0bc91c9630786ad06691c7e25084da8e171adc3b8470988ca11ac49e4707876a0f22382c53d140518f635c863c8df30e7449e46f1800619ac0f140b780ee03fc4ad80b68ddb0764472462f871218bc19b46e78286031a36fc2cf007e07fa36cc02f00ad0c0617682c7058709041894205858e0ae4185820484b3099c18082c284af095c12c86088daf0e041bf83dc80df00ac03746d588ca119c363860d0c6223742528668857725d402b810305751b4e07980eb07fa031a34fc5bd07b90ce61c8833886770e4419d433787120cda19ac38906690cce1c48332866f0c5c19b4335862e0cd2199c317066519de34f86768ccf1a7c33346598d3e1962326c69f0c9918e634f863886b71be41ad40038df2000a325c6f90c951abe37c86ae8c171cc430546d18e621b4232dc7490cb50eee3a483ba8ccb1d2433246ad8e921ab2315c75b0c551aa63ad89aa8c0b1d6c302404d8eb20132321c7590c851a863ac86a883131a840c4466f8d4219ba340c7510d011ade3a886b68ce31d8433846958ec21a52366c7050dd91aee38286ba8cbb1cfc32e43798e7e0de2313c73f0c4d1b2639f873c8d8b1cfc38f46b98e7e1ae2330c76d0cc1107e3b6841e84371db410d45b38e8e16ca340c7450b6519c63a185b28a431c9c29046618e4a148232ec7290a4112ae38484aa8cb71c1c25546518e1612aa20fc6f1083d0eee36a83ba8c6b1b641dd46318dae0eea315c6d307750de6364837886b71b141ad421b8ce2086a0c4c65d0311189e32d8188827b194409e40678c62019a026c6270099183e315804c8007183c001460b8c16000a055c01d0155125e1c6849680530c6c51c401b803600a2265c507099506ce00f81b2816b007405a41b5803e06d21ddc319077512ae18d84aa87530e1c1d44327862a0c9a2bbc38d0aed15e61c6857888eb0e2c23a4471871611c2239c38b08e50ca618a8328804f006c013433780420cda19ac02106690cce01083328173007405c40b7803a02da2c2c30113c50eb61c783ac8b07088c0df4581872a160a23fc39308fd14761ca8580896f0e542c2447d872611f20c1c2250d9906060c08635030509be2b689bc83070a9c0c18445011e26c42e184ef04de1e842eb87690ec61a843a886810dbe269c1e7818b096e0c743d888c315761ed2137c9b10bae1da43b186a10ea21a0436f802d04dd060e15382a30f821e643df82550306175c3ae875f0ec61db43b087510dce1d043b586ff0e9a1b7c3a787d90b86236403d851d0faa277c330819b0fa114763e387c30b0e17f43e7851d0f9a02fc314451d8762119c2d983c7096a2abc28e48d98bae1d7c3b0874d0b8613bc3b187510dbe1da43508681134e0f3c0c584b7063a19843e884d10aae1f523a7c02d0bea1f544b687d3037606640e6418384aa1f1c3e1877b03e210e421984430f9e17f43ea89df0fa2066c46c87cd076219843a5876d0e8216cc0c1808714721f4c0dd89e883071d5c350868104aa060c4d346618b8625b427787d30376073a0c1c3b10e961d3c3b687510e821d8c2d985d50306146433089090df21b1246cc401032b02fc22f4183876216cc0c181948c8b23642e1463583020b1c151831305da0bbc1788aa1103a1efc02b8445011e00bc2eb875f0ed21d8c3b086a10ea21d3434086df04df170c13784ef121609ca160c2c10099072600189c90c69060608a82d503020a9c55083130f52072432249e38b9a17b2484c433121118b631682ea8c8b0b5417a82f70c8a29fa349c4ad0991181630280028c8b))) (q (q (ReplayFast.packedGroup 6 0x20ea145c28b107e142c2f7883914022e6c2f98b7894032e742e345ef851620fc2858a0085170a2c2878a01051617bc41b89ab88122dca2f7c839066212041d885ef108217cc41c8845154626aa2f7c4810bdd0a2e05a8815107a13d45aa8a0110720cc449c883708722d245ca86db0516279c5344b558a222dd44208b7710722d545d64b7788060e8427a8b77173e2eb62f988448eb312ec3ac834a9733296c5cc85d6919b13fc29c83230872233450fc5dd0b5a287a5bac5110a1e2dd44204b798806102c2048b78975721142f285c71753142c288883f0ada21025d3c16f174b025c0764ba38bae17541bb842f0d812de65bc883697430b6c0a78312973f174c49889ae96ef10e441b83bd16ed2e7641e83e10816102441d88370762233442085ef8bde2de25cdc5050b8d24a62b68928973323bc37446eb8dd612225cbc46908c624f25cac4b309422d2426d86c50dc12e4e2208a27944e17725c8c5410bb9233629c84b3078610e437188cc9633098c58c4b8d804a2dea517c5310ba924de2f9884515462362352c5710ad624f22c7c3b1087228ba293c9370bad036e003801303a102d62c785f30bf217ec4228841107602d42878b55107902d62f988450bf620ec05a87a10b1e17e442083e115462e345c887750e061aec418833907422d8c06d8b7b107e2e0c27485270b761a9425b4b918bce2c7c16d85670ada0a6441f85bb0a16139a5aac53909de142c41f883109420e841988b54971f143c0cd81ce971b17cc42285fb107617e4420858f037620fc2b68b1f0ede1dd447786bb0baa150429c87df107a0904287819b03aa008c41883a116f52e2e1d08b8989f226ba5c3c1990082081c0ff852503dd2e160ac88fe964f14b42a085390fbe2c9c41e4b838a1613aa2c7c58f170317e44204347868e03641e7492f835613722c7c92f0b1e20da5bfc3a10872174c3b187650ece26d436487030b2a2c1424785710ad6035c0aa8b1a95ff14e419184ff1616036457f4b7d8ada2c72497c8390be621142fd883b07f6171c27788310742143c285883d107e0cec29c856d122a26bc230892e939b143c34ec2410336075400584d08b1f17ec41d84390be6211405a87a10f0620bc41985d70eca1d9c3648703160a163c41883a1091e1224317815508ca20f4287869d0a5a14fc2988541127a1f7c2b8819b0b3a1d0c27c883e8d3b18bc41e8a290b3613e42b3883f095a2732317c53909fe28a22c7c0b50f4217ec41d84390be621142eb87670e062c143b186b70eba24ac1408783105e20cc41883a1091e12240aa846516fa0b0434e82eb0bca1c9c2b5858f0c5e24f418f834a96fb15c410685e494a723bc2ea4a17933a175205ac5fb016924a6393892909b91d7e29c8a170297294c2ea40b59076052c20185c5081220c441c883708720ec42f985f9108a2a8c42083a10912251c37e86ff0ada1b7441f8b49095a1d7a038c0710169274625689d096f713e4198835096f320e41d8883b08722a8c2eb875d0ec61d9c4f389b516971c0c55783c68bd702fc50283f50b7a17ac14d414b8b8e052c5a54a518ba624d649a8488829729440a546eb8dd60f920a5c8410b8e20ec0a5883096ef10ac22083d9012e1f0250ac4f10ada2852137c4f104dd285e2b68a1696eb14e441e4b738a1e171a5b8c46112292dbe38985dc923710ac2fd883b163e10e42208839106e1f041de83fb01460f620a5c4810be6052c422856d015202fc41c8aa306622c7c48d83ea829720c40a5814f02f605bc41d87c1074211042478b6d8dfe1c2e47785d68297134c0a58839106213bc2e2833101e217ec2f98023107621141d0856d06a21c2c58f414b880620d42fd85f30676052a2d9c5b30cd2245c36d875d04e60f3425c85da96d70fcc1f880c38292030a1e0c6870ee226920a5c3f507e60f042de814b14d52da619884dc898f1d0c00b84c6806f0134312803696cf142c2e34b6589fe12b441e4b63874212325b0c3b107c926f641f89bd10792d7e1a584d711d21aca4e4c52f1391259e1de83d68a770e84250853b064226bc4b384ba96bb119c384862f06420d2a5adc76f0eea1dcc4b286bb0d9212fc1a9859d0316008c11781cc96b316b426b46f9874e1be25abc5ad09812d562b689af16a71c6426b4b51874220c25a7c4d70e3a1dc458f4b4d8dba1ba25a5c50b107d2d261d883c311992d1e1be84d0968b1b3439047618ec22c7a5a1c32d14852d0625684e8967b20ec1fd8b3c967f16f41ec4b3d9546122a13ec27d0b762cee19684ce8bb31764498859a96731a043b14b37811628ae2228a2b130d2cd61fd89148d570ec41da84db0c0a1aac1994459892a1162599c22303d52cc60cb8265059609da597c263053126661338998965b0ccc35686c0965700541ec49d594fe0a6414d81bd13a92ca61db83b911c12c9e4c281a505a209fc2dd8015099d2c9616987c0925b178c49685949647175449885969643238c3b285d4963f119c2f14b1d8baa24c42ca475f93ce24ac1f2875f0bc52c6e1e7876d063e24f24a4c08b088a25244c34b1985a609e2326c4bb0b5a0f1a28dc2b300ee0ac4159851b01fe19343634b17876610cc481c9030bad251e4a38488962b1fb416a87ce96271ef416a87da962317ec4534b0f813e1f4a586c09f0f892c2e21c8b099292174a583c987126a) (ReplayFast.packedGroup 6 0x1e0440d80c9074210e421e842f17f62ddc5ef846718ca1d743b3892b0e062c7c246815502ba1a92632c2a10baa318e29c88250a5a15043a1819b0fb931863938bb30edd308e064850f0a16311c3a08bdf18c20a84611882498c3142c623874117be143c064880b18472ddc57f8bfa96b712843b98b5b0d8a308a3a0c4f90ada1d020fec1fd0a46158262fc00701b600540ea84cd043a12b40df4c5d933a1c9a38fc4f50e3d2b4e56983f698b706745228c59800e075239fc4f509421cfa5decbbd0b8d315e1d1848c944313d42508a2098ab0674629c0a51489314619088e0989f0a740a38298989b0c8c3264c4b813e1f42624c81905421ffa623c80d0542209a290c56903c21482622c3b11805310e3668714988314f40c9861917cd19362ed8763136a1c443264c3f832609ca61ec7cd05aa1faa61dc4ff064626d43888bab04e2280a5a9cb530b2930e60ce85bd04f530de0c58c0c985b275c1968c2d095e11542268368986b0f6c1ec831d08562dbc25d4c3387420a2a618c27f04ee16ec00a84cc85170564220828a97df2fbc503414b8a7212840a584da985f073c00481d2985b275c0508c2b8b720f7257acaf507d11c6638c8596985306ec14e4c05980a28c2613c2910616074a612c5410ba9291e12a808d087226ca0f5c26705da0b2414d8299036e302c120824b00ae0aec0a18a4703d5308e0d58bca926314e421c85971262174a3b0c4f10ada1d82610c43904e2307e2ee89b70159307621c84670ec61c043b885d30912162c58f4c158ada13c460a4c1b85a6306604f80d0819b119c0664c1785c2269260ac5391645304e16682789807022c2228a2c81a3067413f40cd8762033406b80d1180602b2066c43909161bf437f89e70dba27040668a9697a72f4c3b74c118a722dbc5f64c0f8a82285a606c53916422fb2605c2c90c760c4a604c5f91161301e2fc88b6980b16c44d9c9b304e5300e5a689c0980317e444f4bff91de174a5fec2e10e4d2fee40f82a110092fe640482a110452fde4d989a697eb119c5ea4bf3936a2fc63b18bb097df10e45b74bed8a722f9a5f5cacf14362fa623585e6878b174c3b1871109820f144884be7894213c425e459188ce279c49589c1051226922c6c46717ce2c7c2c8858d14a12f9e3b7877511de1c0c2e9859309112f4629c8bd097cb17cc2fc88be97c717e44544be18bf2224a1e0c0b105c20f045e74bdf90420a844034bd197a2174a5eec803054220725edc2d704fd18fe31f80dc97b320a45ebc2a1101d2f5622081590a4d2f4e477898897a315b43ae88e917952f3e12d82e1051d2f3629c856d02962f2e25084f109b12f2618c831507992f1e37c85910cc12f060a180c48b4713a427585a30bd101ae0e7806b03a12eee0dd850b17762f0414c85bb17852f1604780890f552f062858bc1037608ac2718bc3867213a2271c1bb0a16138c2f48baf0b46074a5e0c1bb06722e0a5dfc4410a4d2eee28585c7177a06ec5dd81d31376168c0dd85e909d20fbc185829e8bd316ec25882990bd212da5dec1bb0a162e0c27383ef0b760a725ddc50b0b8e06ec5478baf07de0a7c5dcc02b14fd2ed645a8869112e27fc4094baf8376142c5478b8309d216ec14e8299028e08ac0158056969f1f241b447418662119c5a785ad0e812eb629a85d497570f2c2d684ba95ab12e456a83b307952ea61d0848895e3128c5784b81849608ec53f805716f302ec14f4b3d817e0ff44994b27816a210c59e883b164e2d4622089b8964f02d45938842947728ec4c44b3d816a210c4ef85fd10812c9e2808830954710d42eb44318862119424449bd817603c24b1c0f3027e03ba49bc20d091e122c032813b0c1d247e332860e923706443044833810618123c1c08f12bd18ee0b9816500ad017e02e805f0b3d016e02f805b091917be48f84dc816b02d45d6428b92c6177205ac0b5102a0a2c15087fb0f0620bc41985ef05d20b9c31d822f048209343ef88410bf6150441d85d50eba1d8c3b28767125626d43648703126e20dc21c8baf160a20c41d08b1b119b15ac2cd463b816a20542f78287164e1c6c31d84ef0a16143c5d489bc8c77171c05a8815051617bc16d8b270dfe17ec41d85f910820a843fd863b06260b4c3e0815908822d44247463b816a205414585ef164e1bfc46685fb107617e4420876f0e7218ec17382e905120a843fd8833029e246c41b8baf160a250c06e83a10035246e05a88150516053c2fd883b0bf221042ef82a10ff603245bb8b3d126e2a8c5bc891a919b02d440a828b054223343fd4b27816a205414582a10ff623bc59345ef816a205414582a10ff617bc593c5d5119b2c9c5c045ef8bbe1d743b3892b0e06179c2f28bab0bde177c05a881505160a843fd8783105e20cc240846b08ca2a8c1fd8837106217e421c88cd1082123c2b88bb4976f0fec2e34b65877a0fec1ec4937816a0a2c06485fb16ee20e441d8937163e20fc2b38ba910620ce41d084e516ca167a5dac56b0df12ece4778bb18872175a466c28b02b21f04577883d0bf223344204baf851601ec04587c1173b06745204b958eba17525bcc59109192dde1fd85c70a160cec5aa4b7593ce0faa49bc5fb126d2bbe16981a915dd25162f3894509152d561de83fb16d52d26210847e940301f4304428b90621e8414585ef8bf6)) (q (ReplayFast.packedGroup 6 0x13c01780c701e121263ff8741100d164e2c98bc68edb22541de88a08e7b128427a84bc8dc313e419886748d3b018c030859a8d370b5456c467593ce23a45ac83e88cc706ec1c246078496181a31ec52d163917a617685e88c73066430345e984ce0a6229dc46708ca2cb2297c2ab090b12042c385df0bfd0e162838b4085d713fc1d085390ba629443b187650ece11ac35b86c90e061654247856b0ae205745ae42ab8bd20e1415586630d3a12042ef84f90cea26ec6368c2309a6212400f874109f215b41d08281011a1b8456082eb094214ec191895713f62d6c1e58b5f135e16741da83890a5e082c2f1873d0e1211ac2428639004a02e41a9863d01b90bae046828110ee02b41da808d15821db400f84f90ada0e8421c8c6116fe14c429f8947042e1aa4363846b0d362374175817f17ed1b8600f84f90ada0e8437089b50d72238c3648701135e1674117820b13a221dc4a1815502ba0134339854104692746250832306a628f425f49578e721cec36e896512ae30ea4ddc38513761a7233ac663070a0aac34e867513a226ee28789bb0b760a641858c2e93a31d0427c8a9113a2226c427878f10ee2edc4478b7f0a821fbc1208c2e93a31d0427c8a9113a12b16125823b14fe015c060829e952313e41d08c6a93a3134c19d84810bbe226c611856d111e023405683af0b5a136438e87710bc611842e283f08ceb198c27c856d070a0e8434e86db0dc223a449586c909ba1674197822f0bc6179423082db053216f433a83f10b8a30ba4ddc50f13d923de24f85ad11ee13324abc4a109fe02341918ac116be255c010838903222b52424c3a11122223c27c8c6a870b0e1434e81bb0cc60cec0db83a10902177c5e186750bd2308c2b68c6b111e21e4427878f10ee10e46308b7f128e14b4298853f0a8211843f7824103321e1c6318059007a1c2410382e3058e02d23c3c5bd052a0fda1c2c69d0cc6143c5e186750bd22edc4dd83850f0e21244368b7f0a5a15040d087e709a2090463249bb8ada143c0dd833b036e0e840d0893118c616ec2de829509920fdc296846112591a3e33e81b704762a422f4c5e90cea0aac331869d0902177c611889115fe22bc28789d08bd319d434e85870a1606ec5478bbd0b8e1a3c2748baf137617a2347c3ef053a0a7c5dc8c268ceb1a74064867506721a3a33acbc30cc61a74623850f18da21443c8887b113a22bc23385390cea1fc41d08a51131224b421e842f0c5e1d9c11987030d4a05545b14675913a119c43d8851074207c4528892d087a10bc2b585710d5219d431785d5046a1d9c0ae8ac498db0e843a0889b18d715b429c8b1c988f0e8424080c90b8e103c623856d0e822c7429685391136068419684d0988f032424085c7081e0e84428879110f6227443e846717aa1f4c0f58c2d016a22bc29c892d14a217542b58571087a10bc3ae876712561c0c5378c4716c52f0e331869d09f213fc5e18bbb115d131e25684e50452148c2634bc38cc613e427782ab0d3a274463581bb095a2f0a635c66301921a7427785c709020aac27c89d1081e0e8444e887d08ce31ac2208c2d0fa531ae5288589128d27465db89d1037606dc43e8891011a31ac0d084cd09920c742968b0a98d716ec6318c67834224c2631ca7f14d6015a4e8c1a113da073c2dd830b05310aae331869d055613bc27c84ff101a202c0dd8951895a27b2155c2ab1016032434e866312a212042ef8c2315fe201217fc267036e0bfc14c4951900e0ce43a0880d0d1f142c0dd84e90b7624ea155c6630d3a143c155880706721d044e8880c8557143c5db88050d3a1dfc3fe88010cc60e842e0828108722dfc298853f12a20aac406868f0ada1aa4232894698231c0c5b14be78532285e2de83f08cc71a7433187fe91cb064c29e8be68cc72eec2ef8481142e2174611885b011a211c3c282810676218c33188610a1e23946084c4984822e3a608c56d0872216458585d3063a1d743b1892b136a178c39383c908c20b6c1d783f70182068426685bb053206dc02b8931849600ac0ea46638ada10e4278853917a23044498820b02fe30840d983b50cc5308e5db83bd07f6142c19d8747966a1d1c5efc42116ca00541eb4a1787c20ce44728a17163e159c2b6886303762e0a472c52d0a72150443089cd0fc51a76466869d1891233646682a1054e20aa466c811054a1fe234ec0c91846318c3fc869d119a2fec5bb8bdf06722394405853911ca202c27f84670efe1ff440083a1125a159c2b5857109ca127c2dc8c6709760c74528842b08820f74634c0a10f79319e05884670e1a1c544f3892b0e060f9c4d28489091a105c174843d188f057449e48e5895a275a466c77f0ffa20041d08aff0872202c25689510ba61d743b187650ece24ac4da86c90e0612242478b0508ca11ac06b83cf07920c7418f85ad076a133452c86a50336233433085e50fb608340ef88e492a314b42a089510e851a76631877f0ffa20046118c4709f21d045ef8bb717f62bfc5bf880b0a5a150434e87da98c7308c150881b0f02205c6318c4709f21d045ef8bb717f62bfc5bf88250a5a150434e87dc98cb002c0ea4c6398ca0a8463185d318460a841d087690ec61d9c48b89b50e061224247846701ae2f7c5db8bfb15fe0f241e788250b620c7425684cd031609ca632c2a1102e) (ReplayFast.packedGroup 6 0x67c54787a900aa0a944424a8f87fa31ca440c35d00aa277c442436580aa22141ae836510fa0e444ef887887230e441ca84ad0a0e13921b2c859051b0d742b68055110a13dc198896d0e9623a449586e109ba1c9c05481ab051a0b6c14f881c857b0e8427c8439173d0aae2018b7280ab0aac4408879033e143c1ae8365057a21f402a8a8f0e4e1dbc47785d50a5a00542684a8f929a20d4170881d12f20c3462d488186ba0af443e83650ada0aac29c8c0d0baa062c3ae894d11d224ac41a8bcb0e4e0b840d582db165e2072155c2ab06cb17cc44442ab85560af443e835d0e4e22043b781ab11de175429c854110f231243f342ab951e17cc4448881050e207415e887d06ba0aac3d48c7906ca21c2440c2bd10fa0d7444087a905562a3a440c881151f17ec43a488186ba0e441c9836510e22cd4201886d16e610e45e8887886cb311c1ae42bd86ba0e441ca8881151e2e0c2858879103a139429c85b50b7617cc2e388890bf6175443a875d12562bfc4388591134a21b416d82e1106a0af42048bdd0f510af61b28b31058a2ccc15e4aff8722142c2fd88750b8e220443c835d07262cd4201886d10b22bfc3d44a6186ba0e441ca84ef09ee298202ac19f0a1e09ec2dd805513d9322e2b68b229913263c3b84c8792da21f2642c33107c92a3e0dd850b151d09f6051827c990714fc22385dc98ff0e441c98c7e990305bc1894c7d88ce270263cc3910726100c5524c7183522d0a637c09904fd314619185390dc71b8c1e34b4f812a2902440c50518dd158e05483ea86bb31c41ca838f0ac622041ae824d0b55292e0cb8a4a8d7f0e441c983f912290d7644288810a1a1424126887910fa21642fa85fd111221d435f874b0e9a1d5436e896511de1c0c1ae880318f231f44368439064627ec4bf836380f6062c13f435d92560e441b1836506ba0a8c153881d0f5226242eb87e7088210e45a7886d05aa2cf4628887098ff02fc1fb4baf83322eba63ecc7918f702940684c7985a226243f34c7787fa245258cc0a3163131464d282db174231441894ba188ce26945d0848a98eb025458c45639102158c2fc888492d7062c4b545639102158c2ab887918ea1d342e1850110b131d647789128ac722046388563110931ce04e8b428ac71694296839106ca0d741ca85630baa1d8c49286bf14c3298443e4055872201541ca85bb04c613940df4c718bf22202637c391072a2982636c50d033e23e2635c2a70f5125ae279896a8d7f1afc42c4c6183762a3a628c36306ca0d740bd816f10ea11045a74c4d8546200a623c74110b1309e50387e2978f2edc19c490b91d224ac50a88d9065e0462110c221096d072604687b680e3021c0e4807091a722cc29c88bc8d2f14e4261461f88060ce21bbc26504f1089e0408706828f051c0b785f910562a8460c87f8828f089c124831306ee089c1248147103a25d401f812311a6041c2ac85510e910dde0a3890b024203d41138127007e205430f87f904aa09240f88587103a206c40b85f5062620b42fe85f905b60514411882b0566015c34b88cf0d2a0824492875d0ede17542eb85e506ee10bc28b854d092e2dfe27985c29217089c30f87f9049217e4415818116fd187e5e380f5044e0924485861e978f051c31bc123001a048230fc147044e20542fe88230c6e01ec051881f0872175c518875d0b62187a31bc041024d089e1138147178e18da611c43914cd2f1e2fc882b013e2f1a5fbc32317552f2621c83ce844f2074113881512ea2e5a113c22700f61f742fc882b179220944c48769122e2fbc04f87f897df095461f4bc98a1a2c6c5e3c7f901262a825e1c6151311089e5e1881d00ae093c0a38127000a003c189822703992f0e0a38121028a2e5e1268312828f051c3fc8b9701a12ebe02082068db3179c10c85e2847f151c6264147847e17e44158115103e17d441685fd10462ebc5cb842b0bae1d74495881d1542093418982db134a20841fe8ba701e6051c36c423f8bf220ac08a881f0bea20b42fe8823175e2e5c215823f0bae1d744958aa106260b6c4d28821177b0ff45dcc02d01e52ebe135816f0f3e17e44664b97813e1fe42fc882b022a2dfe40f809715412d762a3819316b719ec4d3463782e600ec09340b9858218dc05c4a33888a28ca061c0c312292d6635d834a8dab2a0c36a414b89e2052a355c3190d552c6e0cf8c308a770c5c29d4aaf8a162ef22b2c4390bae1d744958b1f13ce0ec423383e50ec626d41e387670e062abc4d28219138204dc1c6801d09161224031860f0d5a0cd41b6804d0d9615b41d4455f8abe0d842b246d587161b5252cca8514b1164e1c3859295932f2458d493f959224fa355c5ad0d5524de561893696830c54628473187161cc2594c4f517dd1a961c686a48df30e1c37c4aed87162e5a237c38b08dd1c261c587088a770e2c29d463986322ca22d0c87f15d90aee16482ba8487090c31c41fd8b4207f2503c4f5140d091e16a8246965b17ec5f14b1395d22c4a56dc88506d1210e05a884295b30ecc1da88dd0d621b1c1998ada95ab053c07643cb86620ec425084f5064612fc386871513ce1aec47883e9069e0f2c054802300f603ba319c02d0c66075410e81be9523026451ec19d04f5031e4b180c68e530e5c39449d1874213e41a549bb90d2255e2a08c3291c7)))) (q (q (ReplayFast.packedGroup 6 0x14e4628844301012b661d88ad88c67068431945218a6614821cfc38d073d2e662178b988ebf13e43af4af186362bc2686c5bb1479087e283821e98bf068462f472580421c924c9c50713252ae60bb8ab893c70b444f14d0b805e0732684c0c100ad1a4e283869299ab143c0cf80db19aa27b2683c2a11031020619184ff175612ec0408af09a0b06ac13741b5830a06d2681c315063612ea680c6fb08e133fe2a087e299fb001c0e64cf589fe33d267dc539064617543b189b50e222eaa67cc4ff031633d267bc02f01e533d6191853916421a5a679c5c311652f6e0cb8bda99e30c5c18d84d699df0ec4642464589ee19122f7c9d509f60cc42f085ef0b852d1651987d6883b0cc45348b4509b9040620e83b5020102e604f87d6803b007405c4ccd864633342e946e58d321b92676c31b062a13044274ceb842e1362674c257077619a2673c3b50cd133962fc87b499c70ecc1da80fe99c30c941e74cdf886e0e7424748dd91ba1bea66ec4650bcd336e512893897b702545ed4cd98132252a66bc6bb06a133562dd827a99a724ac39346338a1e18ca668c501131d333e41488210e822062595cb2b12cd33363b18b578e2226d45ab83c69997140430d89fc996732cc3e64cc98a02170a663c1e10e612be60438af89753119c5d4439f8df215dc24b8735073e184a662c6a50bc91c1e0438706982702541328c12995f01846574cc386461f8a660c01707b532fe1e588b4997b098c54846b98d721d4a65dc92b11b1093e288824e997313bc0ea49d589f60cc44ea498d8a0e06844c64cb7901614043ff424f849e074a65ac4fb0662119c4eac5c30e96158e4f3856313a932ce3e987d50e821f12658c7eb0fc61d043f94141949a1f32034c0bf01de03b40348140995f019424645ab8b560e5c247442d88ca10b2650c1ab194132b63a08892909321244074cab836e07324eac92b13a932a62798614994f1c0c3aa4ca5949a1f2a651c09904f527564f388e907ca16b42f389d509b5058e016809302c5322627d8c8882db0cc41a7416381d6058c0b64ca183160742577caef053d2b4e1d78ad2993f15cc3844c9d8732122264dc7d708121f2a64cc8a10812222a64bc46907d52dd61988b74992b0cc43e24c93803a00841f5487190e2051408e42b588760ad2648c74b0b85315e0ad8c5696c3119c5b0472587121c9254ec32312ca1b7454e89fa969713a427584b104412b9e1d8876f0eea1b743668b4a898f1414263451b95ce146a13cc279002609da60fc34f137e009a4b7c5bb0376307a22fc0bf07fa117a0decc73037a25ba647c2c9108532360dd89748b9706ec4ba81d288f3172c23c85ec834f0cb40d384ce990f008c03d80ea98ff06ec14f4c79805e03c2639c17702ce015a637c0bf133115663fa855918d7154456d4c638d6a0d2a2adc55b0aa62b6a630c0ed01e602f4017805682db05b402b4c5b8af2000c3994c4d82da024c0754c4987421d62616c57f09d9302e1f08439112a1db41fe8c0a860b015c1828a6a8bd7100c2f546a1866a1a84351421f805a06ec14f8aff01b6087c0754c1f8a0e27b2608c50b0675302e215844107b2025c3eb4b81837620d2276c33909d915ee284857b09d52bfe0dd8c2e94eb29d4458850110c92bbe0db80569343099c4d04acd8872307a562c6050de611d24b4c31d12d129fe2fd8a798be622b2530c0a913ab06ac4d1c2db053d25a621583de81870ef406183f281ab03541a6405580aa25a234dc0550d35265e02a8c0a92eb01545c041eb80aa07aa4a8c05518c5222602a8c2c8c77015431d488580aa27521b4c05506d1220602a89a28577015415d487d80aa29fa10fc055043d0c1602a830490f301544cb414180aa0502127c055049d21d602a897480af015402b4871823a049c212810890db0c741ef48358a0e254240ecb2b07ad200e02a8ac48fcf10e429c8c1e8f932dcc45747a9829e30421cac89d16ca22421b7c48b06de12321c9c8b90a2222da1c8c50b12710e3e19889d086cb15ac32e435d874e2b3215ac3b1011e0f22146c16f058509f60ce8c6e80ab29841c7874d11de1d2c467836510da0d7402a8885051a09f43d485d713be175404b816f085621e429685410fce09040cd82d50586080409082db03ae03d415a428d871e0a344448055110a0e4c1ca88350b0a0b2440e8c4d06ca0e44436438f8e9a23bc1c78875149a1f2213ec74d11de0d94436835d00aa22144ef85d510f214b42a087e703360b5413e82a71005216603f88dc8723028c068438f851a17dc444436586ca1d8c492835d00aa2214643835d00aa22141b28763124a0e4452b887886cb175c1468889087217dc43a428d86ba01544428587071e0e4c2ef85ff11022bbc0bd8aff10060d944368115093a10044388859051a21f42838c6114f12bfe577888106ba161c02a85df0bfe067c57f886d080e31ca57fcaef15fe2202623c615130d2bbe440836510da29843a688ef0bae11143e48c4715de200a623c05518d622125eec1c50625298602a888514c222025cfc24103012206440887895ff0154442819f169e1f244c38763124a29862e1805514c2221235fc53909fa308a1b2c36510e2220443c8aff100601544428a7906ca21c4440887915fe0ef41ae8c7f0d7e1ea4297887495ff067c57f8c5310392cce052827a95ff) (q (ReplayFast.packedGroup 6 0x2fc0b14a89849a2a2433e81d315260a5c0b14a93849a2a240e9867d095632042fc82d511721fc44c481630ec60a544928d290b852a2612684ab005e218c43e8c810bf20b5445c87f112bf14045e146ed85920bb464044ab800620342fc88b909560a9c3d944ab805a22bc286824d15250ade1de83fd07b101a612a82b68007257c16887f1180e22dc2a08003117601a42f88a89117101a600188bb180e22dc4af82d30fa6229c6c68d8e80071bb460388b712be0b443f882d30fa60b1441f8069104e0b8400188a71ae626744d2400380d2209c4af82c5107e2c3c37682d10fe2301c45b82d30fa621ec42887910006224404e84070bf622e44ef8c71115d000e170854104b611141d889871222240c4cf890f0eba11b407c88cf0562097c0f0800311c20c942554b0f92be1ecc6c188bb00d2209c162883f05c21bb416987d3161e229c220846702b22512587c7b300d22c3c4134d8b8a1e22ba6c1cd830bee229a6c1c95f05a21fc460388b70a820b4c6c187d28ddb1bb445d8d8b1b1f17cc45c4d8b92be0b443f88c0717d322dc2a08a898baa1d8c4928a888ddb257c16887f1180e22dc162883f00d2209c12d82d30fa621ec428879105c2362c6b9875d119e24ac5f482b1042a0acc2f281e101f60e7c6b9875d119e097c3b387030882123c0ad86ec9b1b2a1c5a84d4f9a9e2eda6c5c8510f223626170854104b617544cf890f0eba03dc07c80fb119e11c412f88dc980f301c6c3c5fd114d36162fd88b8997b111411f4c0792be0b4c3e982d10fe20b1441f8069104e29343b387030eba24ac46784410b0e096c43d88510f2217d445d82e117d20ac42f382150bca07842328577073e1cd4247815b0c25257e60388af033e301c4578d8500d2209c13f82770b76005465e84cc8e0b257c3824c758bf222e2603cd871172361460385fb114e31d46a3886282af055c0884d8780d2209c1528d8584fa1eca6c1cc3310c52c3e2fd8b0e9a4f029413f4cbd8a1e2c3a63acc190fa52c3e15288b8923b26d448e4069997a22e45878763136a24940348cc910c501a6034889d04c622bc50688ed05a601ec3e98907014a2242587cb0f032e067c3f88989115d2c3e1318b0f130e2ccc4484b0f8fa62c3c5204a2b84be1bb2034c0690693098c51e4069961e004c0348891088a32f445c89b909de0d241318b2f053606dc4988d08869324c443e406994560fe44538b190fa6110465e88b900d21ecc0ac833b077a293429387690ece118430e870307ee123c05489b910c632f445c8501069222bc06e807b11d928ae05283bd140b098c660827a80d3098c502889107fa02740344a05940a10044538d271176098c4fb887d05b602fc63a87d308720cec526875d0ec624ac4da8ad3079201ec55c4a0584c601a403d80950fa60cec50283af145534662b2889c997b098c13c8b11197a224416982d10fa61fc421d85f9116e34644318b070f66100c6c0c89d0aca35fe2f988ba9a33171c3e484ef047e218a65ec2d30fa6218c65e87b31a3a22bc6a38c06921f0acc48785d48ba3010468c45cf8ba2173c1b44d7d806207da68bc5d71a2e1d726bdc2a3101935e629c84ff09750d960f083649aef09543344d758a122bfa693c2f91a4d35ce2208b908ddb0acc15880f701f21bb25e9cbd3134935c64b286390ce135be6b283da9adb26946a5cd4b0edd35ae4f187f29a232f8420485f30722301c2fc85fb165a34446008bb7077a304449983f1017a2f7e5ef847e9a2310245f289a50ede1dd447786cd10ca0cc46b080a9174e29343ea463987720edc31c8b411a211cf651088eb0e792a86466879d15421eda6b4c4450ba61d9c04588f1079d04f623480f707d6246409e491d8e0224726b3cb2d0aca2f926b2c00b018d358e19581fd03a9318e3858c629ac3119c1f54a4f865a293a6afc2e5056604d42f34ccd8a8e333268dc5691a3530ae61584ce91db098c4764aab8a1e2aaa10ac2e3056208542f2497384c6313a4afc97312bd2f9e474892b04de285439388d903560cbc16d846117cd273e28489ce9abb06744bc40ef87b216f454840c7818e03ba616c1b91859356e09f80c49ab31c4c2614d57833e14340ea4d55936225b26a9c33109f6136a6a8c39b074a3312532c50b0376283c2dd84e88aa7154c5324d4f98222cd26a6c1971489352e4778a4c9a9314e44474d478a7230ca2bdc1bb0af535161c085609a8722341fd88989a83151c69fc1930e7926de0c98c0c810314e419184ff162e12ec2d68a1d136e020269ec08b120d34ee19d83f69a731fb442f88a519c3064c5014437886e3382239c60d0dee11ca46ac26311a914a660c87d6844b14a411285809a6f0ecc1e44d358876043a699c25917822682698c55b0fe934be045858e8da313e443346498da21922696cc190f75097e12f81dd056134ae215870a9a5313cc2808a0f10c5349e13189f68cbb07842b9865c9a4b2e6c19d45378a9614dc3634d2388660ecc5184d21814628f268fc1931475045e08b811c9a3b067c6294d1b894e135a68cc0a1024d284600883de859b09941668a108e8f0fec1de87469477151c51d45bf865a026c1ef44c587ae13142df4d1792561b6268ac7410f59344e04c88ec8043008400f84da9a23151425d401d826201dc00e482f959620ba687c3150636213c27e84be8103) (ReplayFast.packedGroup 6 0x111404788630cf609ca431c5b11459060621c84ff064614e450f818089a70b14421422589a60892001cc2d00051a4e349800290a335d4001483f939e000a3a7c4d30e9d20d62698d3a904f2994001457b8af6000a406cc2900051fc650780028cc7198c00147d389a632ca319c4d30c651f265a580028f67263400144c7898e000a3c8cc8d00051d0e49080028ddb25bc00146c79702000a33bcaff000518a663f8002837b06f4001461b9326000a2e5c5cb0005087e10f800289db13b400143918722000a2f0cb670005173e41a800289c7138c00145a3955e000a2c1c5a300050e161c280028b032eec00142298452000a2bfc995000515f65c180028a3b2e6c0014513910a000a285c7430005132e26580028a1327a400141b98372000a283c57f000514162be8002837706ec00144eb8a0a000a274c5090005139e283800289cb142c00144b189a6160a256c4d30b0106fe26981be895713ac001445b89ce000a219c4e9000510c6272800287ab134c28e43d389a623121c9c4b100050cee25680028577134c28941e589a60cea0c0c43918a1048e2198d36822f093453a405d9a3611ba001c0031122045c04d805d114e045c0bd83931771000e02e88a7022e05ec001880d03ca22e41ea883f07a622dc09187f1060231d2091c05d114e045c0bd8003101a04540c08055009e014c11785410baa1da43b1866f136a10c43e982c902060aec09181d71af9060602e88a7022e05ec001880d03021fc42a085d50ec626d421887d30dda31d2218c1170006203404782a3120e31bc41343d59172017445383d50bfa045c02e88a702f6000c406818117d21fc21eac003101a22e408a839300ba229c08b817b07aa1fc412688b7184a10c43ae8397125612742fb830b08c222ec02a89410292209c07881c5053d10c61178541150e28a21eac003101a0174453811702f62e7a1c9c003101a01744538117081622e4203889102f62e7c3f883930e9a23bc1e98c25116d0f4e02e8d86872701744538117081622e42e18a870bfa22da1c1c31d1555079602e8b10822f1ecc02e88a7000620341538d8480bb000c406805d0f662a24255405d800620340f28827054622e402e842b072622dc431811711220e0c45782ab113a17cc45d8ba90b221bf21c1c393116e01742158003101a14e41c1411790c60cec08b8003101a079441382a3117217cc204805d0902227459a8933017a2d2208bc003101a079441382a3117217cc45d8393116e0e8402e842b08ce2ea452886fd0a5a14e42a0892b115e1fc44a0819b022e20fa0f2c05d08560e4c45b81e511722a1c4dc43958a72185c52b41e580ba07941c988b710c6100c44e842b072a1bfc5e143959a5601720f2c393116e1f2429c8863072a079452986fe872b0e4c45b853900ba10ac001880d11220e0e61d89ee83cb218c19d805d08560e4c45b85f3167a079445d423587a60f5407941e59752227208bc241058e01742408207022e08041c1845b03ca173c2128c7313ca0b0c2c18d0b10e9045e12082c702de0a340498041022d017602e88b91512017445c823511222a4c20483d9075e16f41ca8393116e17cc49c88bb086217443ae8a1d1b15174623389e712560f9c4d689a488632a4c02e88b9046a2244204835387be2d946b2423580ba08d44138a93117218a46c0423580ba22e4001880d046a1f4c0478c06846b017445c8393116e08d416a87f1176215043b18d81000620341558863187622ba11ac16f00062034549805d1172094c21c812101ea08d416d814500aa175c3ae87690ece1a642f9892b0e060acc45d8ba1107e2274177840318c108d60b78a9300ba22e463885f301da22ec2018d1880bb000c406839300ba23142e1874d11de08d43e988af0b82120415382a30f66209c0b78b0f05aa09044bb43378b861d344778439147d08d61c9805d118a08d445742cf874210c45d48467087e123462b81530d4a178a11ac393116e14e4109c44114cd017602e87d30726363445b405d8c3622442598393116e000c40685c11526120443d88510f22218c54383a10b861d2c3a68755119e23bc35d8c250fe20b54167883f04aa175c21e842f145e2e8c36386a90d4e1ab433b832906a60d2c19b805d041218ec09080f50566084c034405d8e5a170c3a688ef145e1d4c36487550e061d2c495805d0b3a15e44d282e50bc2016c50d405d80ba08d2167c2cf02de293a167c2cf0ba1039e63980e712e1186e54983c30c3629b43e94c7182420c4c0a1805494db17042408003101a0a9c15187b3104e00b4314816f14d9186e1c988b700062034549843b011e0a9c15187b3104e18a444e861b152d18a605f897118e618a2549c393116e31c445c8a87152631c445c85c311222ece5d9874c9903246c3604c758546209a30dca870c3531c6549889118e22a22637cc6f113931c603d8c078872218c1c988b707421c2c37f848908c20cec2c78a31113a0ebc20183f097872ea46bf4a898f660e4c45b800315112a4e001880d01361ecc153809b0f660e4c45b800311722a262978d7e872731d41c98827000635ea1c9c3930f66000c40682a718e912ae15388b8872731d425588630a020e4c5a887d28727093425585870bea22ec54484ef0726170c3a5874d125623bc5498c8105aa2c3e4c487f095270b6c17a89a5113a))) (q (q (ReplayFast.packedGroup 6 0x128468f43e9817e217c19c895f0cc622921b9c07111561234143882306e60fa423989ed114911ce1f4847313be22a2239c3390af50fa605f82f90c510dce03888ab0fda217c27d85f509c222a209cc8db156501c6596848d050e208c3f6884d0f1a161c2b188a510be01c42ef8b730c3e100c263805d113101c61438823091a158c45288ad027201c44d5888c8273100c69285ea80e322b42b188a50fda1504246828710460324439884d0f1a226419c83b10baa1d743b189e711d226d433184f9066233bc68d83e9015204e44d0883b04aa19a4254807102460dcc23945638fda123442f8193181a274a246c7ed0bce22ac36f848d0ac622940c988a5115230342f045639156143c4c5448d8bce22ac2e287ed050e179c36f88a911561ebc4118563114a217c47b8885111a123404683230e2a30fc4788a5c910b217c2a083fb06722c8427f81930a8234fc25e849f110923de45485411385158e143882310be158c47b49ed8672198a47bc33b037627b22b1c5e711561fb414386df115215043d78823109a1e3427c8563031629fc2ea856d191601743ae8763045e350c47489b5039e023447b8ad08ac722ac45485410f5e158c6a1808d10f627143e781eb1075158e45488ab109a1e3453c805d866213e42a085d50ada322c3ae8b1d046208cc474856307360172143ca4f050d1bbe2c38b2c850f287c37787ed14a6295c4528a7f0556226445485410baa1d742ef8a6d0ada23a41438a6494db147430f84c694cb217c27c8b6894a71fb415082a30f5e22ac52788a90a82294c4528a57832622a46068391111a22a467a885e94a729fc28785d50eba24ac2f287270ace178419d861f0861293e15186df8bf222aa15cc7cf10ea05cc164803f149e047415c81990dbd293e3e782ed10462b940498809143f0a843d74a07965a28743ae88e9125629fc393828704dd247e50385e0816b02d43d7891f04f9281e5b78a06923f2f8c05a87af123e328c04c8a450b76217c50f88a5055618cc287802d14460ce43498d630861287e05a87af0132287c1878bb8943f13fc29c80b50f5e102444683230c9a111416987ce923f02d43d7818b033e22945f1891f10be274e1c88cf51119247e0cf88a5186e2f8a05ac9d3114a143c0cf8a1f016a23b41868c58816b247c4468a1f05a21fb460d87cf033e253405a85f3115a1e3442688230bf222a46c485411889287e2878b1a93a7247c446885f0bf204dc454491f943e22944e98a7917c615b429c878d10e631ec16282d1182a175460680b50fda08cc118875d031e23a4495826f0e4e1cac46c81b30276247a4e9c5e1143e22941e183fb1a86217c19c8a4f09ca31ec0528b2d06120b1413d89e309fe1fc405a818b0fda208c51d80b1093e274a527c3fb06720f0c6a185bb04c6099441180b5016213944e9c823143e229421981ab14fe2cb450e89d3179d287e50f84eb147f0cec4eb43d183520f4250fc3c316e6350c42f8331033e347466a8823035629fc596894d09f202d41708928941f098c68949ef854a208a4f4c01714e116862d08898939f160c64845a18b8616843a549ad805e21f443c49a38b7a31cc0bb82f510f124ce63980f09123079459e486d90ea0afa377c2a31155179e15387ae8b43217c2c1c8e90ada13dc198892f1121146e05d8056891b07c429c84b31a7110165408298869b06e402b41378f1a21cc4268081810204ae3898a1c8187030c2f98bb7182217ec3a340c387f60ef45db812d1822030c59a80bd025617ec5ef412b8bbe2f92057cb350bf604b42f981490e8e11fc5bb8421013a0ada02dc3c30152016c0968409080a1ed443283390b8a02a4096889f016220a44cc884112e22f940578b19101e14640dd85830ced02be45480a9025a227c3ea80af0b01016e44980a9025a178444f85c709de21945f28b2d0662119c05787d500b604dc2b1812a825b0fec5db8c11126504ae3da80b1105102be2338865066202bc49586d90bc615cc09640af8eba293202dc75d0dfa21941988be5165a119c02d8c8519de358452d85b10bae175421e80a91126042c09b87b5016202bc095413788122e9a02dcbe5165a119c48c87710bc615cc2f381370eba21941988d671126175c23389190ee21b6437e86b3085610bc21e848d0b421ed402d83a30812025c436834c8a330cc45968be508ce2f5412a8d671732268c37e875d0bae175421e80af1ac21bbc48c86990ee2357c10a85e30ae61232057c7d50662119c43f8853015202c441489ad0eee1dcc34c86c50a360b6c171829f015e06ac2b9851909bd26b623386d90bc615cc05749a39ace224c5f28b2d08ce2f543ea83311256305c414856309de13d444488b0891b119c4f386fd085e10f42d0815d091a0e8c432413785d20b94095c82903d62102057c85310fe1aa444985c1025612341d185a1015e04dc4bb412b815221fc3c9814f0256286c0ae87b508122e92096c44108ce2efc6b68a4d173204b40ad87670b421c0c64e499593ce23a457a499388c2119c59a889e80db01b402b498d815a2cb24bbc8bd1a221ed24b7c2a711792486151880e918b0a943da48bb854620a245cc2a3117922de15387b4915f0cec27584cc914f352444941478f7e051c414489d88d62ad424542298bf2171411448918ada1b8405489a319a522160dd843290f7) (ReplayFast.packedGroup 6 0x1aae28083230bf70d2c35d87550b851686281898e89930e2c1c686b31256178c264437384ae0dcc3d3858b8b160ae615c886a8b1713941c58389178e2edc437854b07d602a4058881b03760a742dd84328a9724643b88a8509910ae62e082b900e210e457185f30dfa221c1c1c92b15090dce12b84e506e5095e12b8883070613262f9888687070e0c43b825711060e242fc887f142a1c743b88a84897317ec038438384ae220c13583830f4e17e42f9887f110e11be2fd852f00e10e0e12b8883055621bc2fc838286e70dcc2e3438390fe17ec2f98071110e1d0442b437387160e241c384090806102c435886f00e210e41d886ea86030e341c4838709de1444287887f10ee14e42508b52857317ec441426d871a0e241c384a109ea0c8c5af424593ce23a41f285ad0489095e136888704ae16b415382a30f4e206c2fa82f910fe215c27b838b071a0e244b6874b13ce23a464284dd10de06ac05f829e84db095c2508877150a1dc449282a70f4e152c4b6887e84af095c43f84f7048a23a43a5896c84af17d44438a850ee61b1412284fb10ad09161c4838d09ad05b61fd85e0826f0e6421e848e821b32042a640b58bca178c173846e810316ec196869f11f6133a038c081021a1ebc0388245115501c60b6810d0f5e01c405a85f90be62fe442f88a904822e3c4528137111a095c272867684af2294456885f03ca1d7a0b6c07104ae22ac120816c84af04343d78081048b0a9c355880882db04343d780810f9e01c40f880b50bf217cc5fc88a9115a06dc0dd8b150c760c4c16d887d0e4e00fc3b788ef11a1043604087cf00e207c4086816f162a0c4c15c84c8821b09040384081821a22ac0b68be3114a1bbc08688ab0b020794040898b111a10242f9874711ee22620b6c10d115602d44048081055626ac1c1410d80e21704120810d114a066c0b68245039e14342ff424582da22b4377808100e2090408688a50336039418081bb141e20245cf888d1122217c27d85a11152155c122416d81021bbc0388241021a22940cd80e510e621342fa88a9141e20245cf888d10be140c2e189b90e961d343aa8447086a23a447786bb0baa28bc29686c10d261a9c4488329113205b41988023069607342c5892e81cb31cc0db80e512e104361b9810d13ba22a2086c85f0dde02041b98071048221cc426878d0b861d2c3ab874d119e23a448b88ef188e223446d88090bae17545518bad0856111c3608851094222441368899063a12e412b8d5304e635c403d810d030a0f7c03480e7060220ea136c0810dde0dcc2e1874d11de01c4439885f188e223446d8809175a25943c684a112fe224413681911ae22262377c08100e2208c37788ab0546202404c89e28ddf020447c8391111a1bbc4528b2d1317111429c885f064613fc32646ef8dde17cc53648f990460204503863311490e0e4468899011e28ca040c7af0102208c5fc82a5016a22aa040c7af00e223e445585f90be6160442f81e5115222b412084f90ada02044468383114a1d7e3a3875f11310e0e038819b0a1e2dcc5c781d51a8606ac011833109ba1c6c39088ef0d7617541a7852d070502062b684f900e20904439884d0f1a11140408b370e1622942d6871b15a22e3a47cc7af00e20a9c46d880891ef23dc42f85e10ebe29fa47bcb7311490f3619183cd0b5a35e246dc2d11ab923460388a1d0baa22942968ab68fdb066c10046ab80e22b944f14615835e12622f3c255024e047421588d08993024c020887082db217c27d816d11310916122850d14e62aec0e7801113ea080a038c4c90c2a01c440485e70cbf13a40ce88f8899301c4404861509921ebc05a88ab037627ba30ac61500f601c440480b50cbe223445587ed11b622942a384f30d561d3436e896517ee217a355c8db00e2202405a88ab16fe22920c4c4a10a8e1114406823f145a176c431871b0ed21aac0ee818f0311236e03888090c2a179c12680071aad221618e8948901b23bc4ae461589921ebc0388809016a22ac5ce87cf0c2a01c4404865f111a11143f6818b033e22942a385dd0ec62d5c191885e8cbf197c3f68547114a179c0388809033e143459986df8b76275a32fc0711012029432f88a509921ebc0388809016a22ac15288ed1045197e038880909921ebc05a88ab0baa1d8c388865f0316185630a827a8cbf01c44048c39016a22ac32f831d07ba10ac1b98a668cbf01c440480b511560dcc261406b89de13dc0dd87f100d621f230ac26313dd179e454885f00e2202405a88ab0a0613843f645a78a82197c2ee44c980e2202404c84c88ac70c8c58444c98fda132445285470ac513260388809016a22ac3f6819f04f616ec016885f0bce13240ea85eb0b4e22a22f5ca991849179e0388809016a22ac3f684e70a1a22a42bdc65f1849158e2ea8071101202d445583730c29123612d866887d305dc67b43738a02217a143c263101901c63f682871046123403888ab06e622b41f48563114a262423987690c52245c4cc887d10762ae403d8bee8ac71fb4143848d00e222ac1b9885f104622b41f4821f09f6170c3a688ef0baa1504454854b8a1a093454a43e990e621343c680a9017e22641f4847310be13ec19889d50b8611b43a5874d0eaa279c33a88ef0d7629a42b985750baa152c360846f0d4e0ca44df447389e6)) (q (ReplayFast.packedGroup 6 0x26ec3dc42d7815e1ee416b8897183631ec3ec82d10fee0f6453f89bb17c90f6641689cb0f710b5e05787b9105a306c3ec82a5118229fc5f28b0710d1046e2fc88bf030221a2057c86902361d3447780af112e1f3c45a89b1088a1f645ed89890fed046e08d88c10f9e332445a411b823609f405787cf10d2225c45a8b4f05a217e43ec87f7117e11142a381810816247a08dc27d015e1f3c4348897116a065c3fb82d30bf21f6440088be815f067404e87cf116a00b443480af03aa08bc02a824d12c622fc31783a1080d02be3e788b5015e0e4427488c113be22fa057c7cf116a027413d84ef187200b4522827d0942079408d831d07b20b5c46080af0e1d0b5e5a885c30fb21d3416b89650fee151c25d43d9880e0f646b780f30922285a08dc09d04f61a7c52180190812101c08d881b11811f3e0cf827d0f9e225c04e8b43101209ec204840709de2304196802d0d3e006408d881b96a21f623e7c81b0f9e22fa40dc81b104608f60cf802d152a283c0e8823d037d208e2738809152a225c3e7824d117d1f3e3e788c104fa0b443fb85eb10d1206e277850d0a1e22fc46088690bd61fdc4dc8bdb088a1f62404c19f013a1b7c13d47cf8ebe10e43e7480189fe32f23e7c2ab1146359c2e087cf102609f443482ab1146161c1d08a6d18360c3c3ec87e514991f3e46088690556228c5f283a10f9e1f64047858e8f9f23042fc8a6d17ca21a415588a302de1f3c2ee87e586621d743b189e70d6e26d45348b7b152e02a464347cf97ca143c2a087f704822a523afc40b16e519d62b688e90cea334c53084dc843b1d7c40f406d8676139c0cf84cd0016005454a85cf01e6258c10e806c8f8f0b1441b47af867210c23d3c4cf0b7628323c6c35f06ce15723afc2a50f5505ae0b5817d00ad117622e85e28eb70a9c40240378a7a064c317866d07360e9401b43ff87fe0ce23a9c72f0aed1d2605e847e8e8f027466080f30016290a357c6af0e6501f607c807d021d1bd63538372818f0adc063410d8c120d62023c04702191bae0238a2a8c73011c31c46c1808e2722355c0470eb514de02385368d53011c470401d808e0072329c04715e118b6023862c8c27011c329460f808e2b62306c04711ad180e0238b4085d7011c175458b808e2faa01bc047006d15360238ac88a97011c57e44c9808e2b3a214c04712790f96023854c86b7011c1ad438d808e180a1c5c0470c190e2602386a8870f011c30942c1808e0b021c1c04714350136023804c86e7011c3604359808e183a014c047005102ae02380aa8037011c00d4357808e239a0e4c1c911290d560dd874286970a8c3a4430785c21912180c2a70f4909b623388d884af10a40844245833e253a0d2c4391721033e2b782310b39012e23a80470dea1bcc35686a90666346a024c4391371011e42b8359008e012c1aa83570092033c43581a511060c041368add09f6095c400838d07120e1c0cf824510fe31b412681ab1aae13740118cd70e410c061808877034a220c067886b0d56215a180c857070620040d288830602206c15287a709ce067c1228a95049a21fa180c8570706200415cc26309ce067c50687f103760c1c0e74245834a220c281834a834b0ae4067c85706021bac067886f0f4e0e2c1c483e51106152c1f580b110360dcc400858b1a3a13d443b40cf87160e240d28857060221bc1f288830dd61e9c2a583eb09920e1c1a880cf1586162c12286fc8dd7069442b830110de0f94441837310020e2c1c483870812027449c84ef0e1e0ebc4b089690dd51c3e04e8409140a35ba180c3e511060fec18085c687cb0e241c3870f10ee215c1c185011002170c1f28755063a2d62387c753065a0f9442b84ef09f60cec51b43e5834a0e2c1c483870b861d2c3aa89e70e06122421584410f8e028c1ee83af077a0f9443741a586b20d5c1aa804b0092011c1c5838d070e17dc2fe888710fe2a143a3870f125a1dcc400852d0a8214e436287e515ba2bcc0d28b3a8e1f1c3c25c88828ea71d1c400434b871a0e241c385c30e961d543a988e90d761b24579834b146a16523abc3bd16551d1e1c188568e1f140c42b424587160e2412246ab87120e1c35546ef89e21c3a09ec15302791ae627f8cfa845317cc1144301860213922ffc53d19c112762868aac890312042ff440d89021032209c4810825115e240845688231204208440f8902103a1d6c481075911fe240847e88fb120423e4071893a01c20bcc17900e105f60be807082d305a4038416b82d601c2225c44b00e11126224807082f705ec03843f987f201c2200c40100e1124e249807087570eac038449b893601c2248c49100e111de23b8070889f113c038445388a601c2228c45100e105c60b880708bfb17f40384495892a01c2203c40700e1102e20580708bef17dc03843ff87fe01c20bac17500e117c62f880708bf70e045a3438386e6220c12b85fb070621fc12682a310a2206a1c1c5030b860e0c3a545fb86e6220c1c483870e8e0c7435c887f0a0617ea35cc88706e6220c12b86b90a021d5c43b46b98e8e0c741c483870dde1ae41a54757867620fc151881a8e8f221c1b9888304ae1d1c43b84e70afe14b43ab85f510fd1d5e281899115bd1d1e1b98883071a0e1c280874710fe170c3a986c90a7216523a3c5f5110d1bbe1b985c31105) (ReplayFast.packedGroup 6 0x39418489f7061a17040738003017603a407181cd035606dc11a885b1126103444585f702ee225a11ac407059a08d426782910b6a12bc24084ad0bd90a46210847c845713bc0c4c52d13b505de2f7864481cb000c2dd826304ce00b40bb81cd03aa03940db8295052213bc18980f101d6171400a81890a1a133c296874f0456276c149c09b112908ae296807b045610044ed8093168a2282130c4450e1508ae1e18481081a11e402480930ab60b620c4c5c504c6000c0ca8189102222cc04d889501261f5c4338bf313fd0626277804909de170c3a688ef031106562fe82ba8313024c04d8ca482ef00b4133826304a216ec001805512ea059c05d81ab038e03ac0bb85f3002a1334049809b00f609041268195101e1fec3bf880b0fb620143de84f103110656120824d032a1e4c420895511261f5445888bd07a606220cac195111e22cc27b80490bed065662084f10fd21fd419b85f682ef01540b3802d017603ac03d89bd12ea071c120824d04c609442dd80030136024c00a84cd02ee22fc40988b518821fda0bbc26312ea06ac120824d045e000c0bb880f10161f6c2b684f104de14f438c417792ea06ac120824d04a2000c0bb895511261f544588193094209cc33c867f0cd223c41d8889f080227f44324177800615b40ca81770e9a1dbc115840308162c7c44d422b916613dc6794195800615b4133825117961284391871b122e2594472877d0fc21f7c3f482610ce209cc1d9891b0d82309a001c1bb0f22000c01681cc80071e4400181cb0ced000e0ce800282ef23bc11540519022210c46989c4800706ec0ca89eb0fe20be414e82db000605dc02880590b96139427787b303161e44428881b002e004c007819900de03cc1498567096e0d841b383ad13e6101c249811f05ce0d042e1874b12560db42f288b486db17941b643419022219c45988a1112a1fd41a087d686db1f6440988691146225c3fb8341811e1c12173c79310a6219442088b1101e227c44987f30faa09543c186e50dd50a4e0bb80f30b9613943c88851037613b414983ad09350a4e2dc837b07560f742064195800605dc0ca80bf059d06560018177032a0a4c167c01301d5065600b800302ee172c272879110a218a40078a77032a06f600980f2832b038c24d840d075a0dec34f40038b96139427787b303161e4442881bb0a2621f42dd85bd04c618a400b80bb017e015c27680030ace06f40ca82cf10ce22cc00980f3090233d42038894859f170c3a688ef03322874115c7ef118e17520cac79110a206520dec0bf0152172c27284ef0f661e44428817b02de037c07383db037a06560ca88bc837b06f42e1874b0e9a1d544f3892b0dba25943818d0f04562ed43ec422b84561e243e5885b059e222a115cc7d100e1f3442e89ff113506f646087d710ce2254450846708760e844a3419590ca087c2e1874d0dba065419c866311621e440dd88ef005a07340cc89890fe506560dd89eb017e08ac13186ed12e206f4449880f116206540b1840113fe1f52115c0bf037a117a10fca7509f6198c3d98355043e1bb43f88339005e08ac68442cd83420cb4615416982f205a402b428985120a943cc428985461ef404c89e30f761f14016895f0bd61f443ea824d1aad045e1518116850702843cc41178682045c174846707b20b9c16683b1054a0a0c14489c10dd2279c37e874b0b861b7421c867100c6122c32a836c859b0b9c1a083d9022e0b841b782a505990dbe1e3836f0f821f2c1328a1286df304c41842cd8f561e84166879885cf0b9c1a04335858a284a173c2a5022e0a2414183d905ce0ba4233844106de1bf437f870113ce24ac477892507d6178c2e985c30a2e162426a83350d5e15da1b7c44108ce018c24484b513ce24ac5418c9307ce0fac2f1804d076e1c94365836f09aa0ea42e183710c2d12d63ae85d687b3159435084b5022e0b843e382c508820f645a887cf09de28fc41e46a1896a045c17082db08ce177c2e08c7b106e09942408b97141a053c44788ff194e332225ac11705c212d43e08591833a253225ac11705c230641e3c2c516490d062ef85c109021ffc08b82e10ff60b6c2338289054a1e7412683410626053c0b78bbf0f790d0623382c90f7a11045268b510eba1d9c4f3870307d60d04244406380c6122a1b7c56b0d4a1be41b78489087e184a142cad50915045e08b82a5054626943228771191224942e187ff0f4a13cc2778865047a218208bc1170762119c4d285910ede1dd436d86fd0e961b342e189c116c20a14338843907622b9c350836d878e122425a836d064d045e1518117100a1ffc42b85c3199213bc51f880a90af1d2c49589a4822f0a944d2876f0ee223bc49285c3022e1eac0ce8b4f1949045e08b819d149a1e640518a40822f13bc04e8d0d033a00b44eb811703a9018e0318488909b0e2c37b41a38346349a41fc7f91077306c3df482389420e4444b811b14fd206e0dd85e890130904287819b0402073c258850a900316f45b547cf8a0226e2387c2a305af204c057cc1b0fb202bc16b865f94fe230216bc7d9015e0b5c2fe88be892321f4524895085af197c3fb8c250ec6249416b896d0572124232fc2d704c62614248c9df116902be16b8491015e236c3fb4491917e2f9416b88c110d20f640dd865e87b313ec5a840af815e))))) (q (q (q (ReplayFast.packedGroup 6 0x6740e74239917a08d627481bb049a30ba115c2b5011e24320dec73d10cd06562b38b2282f306ec27640f1865a068400c40ed81f603dc21440e98b5e0aca070c02f02f203c205fc239195502ee11285ed0b0a17244fa4009805a2a7a001c0e10012038400180bf0469000e070801301c2068407680f302de037c0748195052602a400180e1031602ec2fa819d037a201c3e6808f045506f60de8cb5197d06f63ff88690f8a31f45a682b4832b0384076817b037902ee05d824f00aa074c06f80030b820aea076c0bb049e01540e980df01d20f0c00185c101c206842068194817702ec07081b7002603b205dc0df0b8203a41e180e103820a5405f81b70176015c5468c73053610342fb429b81be170407084810936003c037429581c208d6009823484df1f342b287d8845710ec60240e981d208ac33e8c7301be17040708013001e08d407680bb017e015402b806f081a126a115c0df01c2062c0018891033a06840098199046a02a405d805503a606ac115885d11361fac27d84a1147508ae11587ff0fc611cc430424f85ee2de2125c2551881072e37788e481d3038406f85c1000603a40e581a100260aec11a85f5017e225c4458cb50bf9072e00181e5167a03a406f85c101c206740d08013057617d40e181cb100e32d440941cb81be170400180e103420aec2fa8199039622d43fb8cc9049e1d320e5c00301be03840d0819903ca2cf465a889b08e61faa0e1c17b080e03ca074c0e1033a06843ff80e10006037c430819908e61f8a06fc0e10316000c06f824b01d209bc42d89ab0bf22184606886481d303840e581c301d2171a137c24b04de02fc201829392e224ca137c24b01be21742f984b90aca21a2125c0df10cd08d64b88c7301d5037e07080df017e092a06fc23504de03840d088b3114202ec02a818b000606643fa80df118217d445e82bb0a7a30bc0d5873c81bf08d407081990fea037c001818b04de02a445081a111660a4c44a8407033a20441988d610dd2093e4b28d40846b03840d0826f01be17e400185f30816102405480e10316093c14e823505270cc45348c430e7d093e06f840b01c2062c0018c9911360c8c25084f5097e1c445f840df84de02ec070818b00060a6c149817b134631cc06f81b7052a2dcc1278cc10be60b34445889f0302226a166c29d079608d214ec8b50e8222c214ac29b052609bc06f89a301c2062c00188a1002e06841ed829511650a6e00480e0852b0f2c44a4293837a0382137c0e1049725c463982cf038703840e1802f10fa0a7a11accad112d05de3e987d881cb23d443340e389ee273a070c0e501c605dc0d581b718e603b403d823501c2092c13785f70be6163c149426f81c605dc0d581b701da0394639823501c2092c001829511822f9453f80930bf22dcc3ec88b5088214e42ee875d11d22884137429581c605dc0d581b701da0394639823501c2092c03d829509720a4c0498b44852b038c0bb81ab036e03b40728c73046a0384125829505361594149429b80f6026c5f083b1131a174436d429581c605dc0d581b701da0394639823501c2092c23380030b0e1d0446c84810ee62dcc362826e8497000c45080930be6300425c8b730f9a228c44d844117a108d605f8c79092108ae19884fb0529038600180e302ee06dc07681ab045608d405480bb01c201540ea84ef04960cc414ac9951921092e0bb81b701c603b404d80e302ee06dc076823501c202ec02a81d509de000c11581ab10b602a403d85c30e961d344ca86dd0126092a11ac0e302ee06dc63980e5046908ae11580e302ee06dc63980e5052a03c405f885c852b00bc248885c8457038c0bb81b718e603941158235935a03c2115c00309f6038c0bb81b701da02fc049809b0f9a311c445421f84c21d32076cc7307d2146c076417781ca25d44d681cc828317f445e40e38282000c0f2817701c60b6c43e82f9061600bc0e681d5052e17146268ab911821f5c03d809b052610ec20682611462039e3b78ad281c705dc0a080e701ca000c4fb821f035606dc11580a9017603a4071805503aa1714433840d00aa075427785c511420cc44ca875d052a1c843668d61118217542fa852d046a234a14ac05503aa17144508a2111661434489823482ef05040728003081610042fb85fd080e219c45088c1117a225419884f90ada05dc10f81ab13f2107210fc975053e03a40e6417780060b6c43e830b125200bc47e414181ce050410f849b02ee0c4c43e802f14ee073414b800d01d5092e4838c9482ef03940bb421f8b82039c072821f00aa092c4ba80bb09220714075809b0819087e10f81410b82039c18982f90901087e0a080e7049a2e5c43e802f039a075414b85a901d6003453b417784960c2c43c414181ca0c244fb80030b8205041e1840d0bee17f40bb886510d2217427b896d0e961d346aa867511de111464a85d505aa33fa0bbc9f7043e170c3a5874d11de17542eb844502ee227c2a08c3c82ef279c001833113f229a20a0c0e5061227dc18680030b82039c0bb8295017603a40e681d5035606dc27781950576015c2fa85a914ee170c01d803d0e961d3447488ef02820a6c43089890fc50a6e5108cb5116909be432886104de21a214ac3090457039414d417786120c34072817703aa00bc43c417781ca0c2414d822b0a1a) (q (ReplayFast.packedGroup 6 0x1d8c3b2818d125626d436488d90392110c112837308521aa4353823315f20c9c27c8596844b129c1b241c9952e089c46e8abe826715b41308b370e3616b436884d8823f0c4c16d82ed1086095411c81330fe9039e3db81b71022023405385f708720be445e83c301ce18ec18982d50fea163c518854111420ebc43381e508260e841f8846114a1039e3db84390e161bfc45e87d71606219a053c5f50f6e204404688c10bfa10e407385fd08721edc4608811011a0f0c0db85651462175c60288a1075e1da43b1818b0c9e26d405387d70c76265c189884305aa1fd408f89311a12079420983f2814f10e404683c3021605645ea80a708c228e401581e50f0e1242073c2db052e07942b28a310e16039c45041c7859a1fd208fc25509de143443388b309420c8c14e4051806e035c0e3881100a2225406f81c9023e0a643db881105da210c12a82f910fa0b6c4338225048e22cc25084f5064625f40c58243039d091e28685fd039e062c5234225918222f411c87270d721fd43b788b311de09840cd85d50fae14b412341fb89ea347a0bfcb370fad047e0e380511022037c0e4889501ae00dc3db85bb04a2099c4218c2f13d213bc433822510fa0a7c14d8243034214340e684cf0046001c002817f03e214b405485d50ed2187406e814f06260b6408f814302120d7c1b3856082ff035c4f48037038e2044028889501be07241288267108630bc3db886709de089443e829b048616ec0d084cf0a5a07340028007004612cc14f80a90f2a21543fa82bb16b6176c51687670eba16b41d883b513e223a4450860101ba34240bf814f09b20c4c2b381fb04590aee21c84450fae05d416a812684870aec12184390bf90b3616a87d6853b064c4be422584a2089214dc42b0f6e22540e4886703ca27a46178267108609442dd879510aa0a7c0548243034214340e684cf004614b45ad85db145a1da43b183b107660ed430e89b5114203741e7814f063e0c4c14d87f51a8a063428a86a88537156c16a84590845090e43384ef0f2a215445982bb09422d7419185870b6619344be83b3076a14d42a28046844b089430388b303161284191897c844b0684303407f918214bc45e4051838e035c01b80df00fe0894028413385da210c16d83090bfa22f409987770ede1a6447782b10baa075c29687ed11a508963fa824310f9014603f87f510221edc14f80a9053216dc2de8c2f033213bc0e68023000e002c002805107b6219c24a841107da0a6c46085ed0bea159c11288bd04060e8431e429b8bbe03043eb82d508aa11345d78c6b09010306044819480ff01fc45980c105b60be44608239053622f211ccc5d1849030603f88b3018208e414dc50d185d08e645e829f11421e5442a82990b7616dc0d080c5065a219c0298149099e01743a785ed118103060f883bd0342073c0e6850d117a15042ea875d125604cc14f82990182001c19686070b76015c26783dd1a8a1494291822c82670b6c17c8727118101fe40883c30f6e1e5442a84a10a8e08e42f4884304aa0a6c38687170e22233c33489170ec62fbc2ed808900fe105c67486350c8e21640ee81328537204469f8866847320440c9829b053a0a7c05482cd118217d411c42cd8a8e12842338d1f0baa1d744f3892b07d613542f1429d85b60be45e988c0853720440c982958bfa08e660688bc838f067413180d7039a001c13d419582b218fc52640d790ce08bc01b80df049a090402a87f505ee035c40881c7053e052462788bd09f216dc45e8541191623040ca85ec838f093445e84f904821fd402a822f035607040e382390b76150464588c1052a22cc26689d7063a22540e48b0b0bed0a564db88bc84730bdc53588a1066222f427c85411916230456b80a9132a1cdc16640d7849a22f402a82f704821fd406f87b704c629ac45089730382035c44a8541148a04ae62280b881af07046294037806e219a028c69f002633f201bc0df04721b1c459812b0536314c14a87f50d8e22cc29e881b1086161c0dd87b7102209540c9829d0fe216f406b803711820b3c1ee807b00a10b3e27f831d0016130c0e68711045e1cec166ca630bed00de42188111166064c12a80368537037c36388b3025608e414a87f503761edc1668b2f0fe2204412885bd002e004c1ee80d7885614f433d8c3f17fe035c04486ff0fae282c22840378a7a2e5449588cf0bbe210c40888b309fe14f43ca829b138630fc10a8d5f0466022401b42cd8316037c3638239052a1fd43db819d053b206c17c887d00b222cc27f853d053722cc408884304aa23042c3879510aa0a6c2ea8051094a1d7403f88cf1256182410a8d5f06b104ae06f87b7112a08e414a87f51036210c14e8811025601ec04587d719f22902095c12b064613fc29e8bab136a1d8c50e429d912a09540c981c90c3217fa14ac58703761edc120829509ce219c459829d10fa2cbc3f888110b7a06640e6800b000e0014166820705aa234c16742cd853a21f43f88241037606640e68005000e161c14a800b09ce22cc5978811053e16f4433881b0f6e14b43c689f3059a0b54167c7d7186617543b18c3b112a0f6c24a83dc859b14b40ff85250baa0da43b183810dae26d43888125112a07241e684450fad0a760dd8242853722cc2c388d3164212f214ac2410ced0a4e1c984b6849f) (ReplayFast.packedGroup 6 0x13c078843917fe1d342e182a5054613bc3cd87db0232067c05c8763136a0f3c18e84cd0b76328a08cc03d0fde14043f1407f8b2e01fc2ca40f1807a00ec3ee80dd007a17f43f980f104c21d3455987e281e317f43f980f1007a00ec3ee87bb169e039a078c03d13be0912073c2a50f35037615187da81732d3c4c387ba809f013c29c87ef007a029c3cd852d00761f7415187db048a02e45a7896d043e1eea027c0a70f3614b401d87dd007a1fcc02785350fde0a8c3ed80b901af143411e40bb84ba339a027c7f30bfa1f845f98123009e2f2466183e48173091434940a780761f74152803c809f110c1ba403b809e00ec0ce87da809f013c184803b12f21f6a027c04f12f2098c3f8803d014e09ac5898445137213ec3f140a7814e1d34477803b0fb61fa405c87f3143a34743f740b980761f6c3f480a70e9a23bc58c87bb149a17f2053c03b0fb61f8c01e85c30a0213ec15c87ee80ff0194306406f8fe2341414c404f80761f6a025c465085a1b64031889d0c2500ee01e82a7007500f6037803d15d234b201ec07f009600f40ac8441009e1fcc3b3870314161f8a03fca4d007901be01e804b009e1fcc3fa85f30a5e1fda02ec58d0ec10146275857e8097012c3cd404f8bf21fd2025c7f5009617cc3fb404b809e1fd4025850f0fde144460884ef09721fcc2b687e3074232c4201853903021fa45b8892c80971fd401e804f00ba012c3f48bb700a1012e02581810fc501763f7804f0fea0aac01e80518bf217cc65887f6809f1fd402787ef0be617e4536404f8fc61fd41c887e9007a0604025c5f90fe500f625c87f48077000c3cd40378066096c375402b806e00ec015803d0316067c14a88b2807b0144015803d118200ec13181ab006e037c3db804b1086013c50685fd11662f3445e404f84c6013c450849100b2230462988950f2a215416882d30fea1f5c0458445130e1d743b48765119e24ac327815110ce2cdc4a48d230b6216b418f8215070e10a429b865c809f314c44a83b1009e0b4c0bf404f98a622541318a0d0bfa09fc469812a805700f4460803b00a200dc01588a1009e314c2b28894809f22840d5818b032e067c3fa88b30a8e06f2015c03d1182012c421803b006e01440d580df0f6e0674131849118a6225421c85d70ece1c0c3b189b50eba24ac47488cf00b21e5442a802b12620174277807b017228c45c28b010b6216b45638215193e1362025c03b04c60b1413c403d807600dc06f87b70bbe17dc037803d07c20674015893118a613bc44a85f5009500f6037804f007901be01d82f901ae01440db85f704c62b5c06f87b700ae0c1409f88a1033a0c4c62982d3112a34bc3eb404b917a2ec421c88550eba1da43b1876711d2193c4da870300ba01ec05c8d3702b22e145818d35119204d4025405d8ec626d43b4864f14821f5c0458159147100f601d826315ae037c062403b80a206dc06b803701be1edc03f889500ba0be42fa88bd007a03742fb80e7017634cc17c85f700760c4c0a7863b014d00ee2fb803b05aa1f5c0ac806e807720443fa803b05b1039e027829108fa0efc208881c81bb037c3db803701ae014403f889500ba17d401e88bd036e015c43380dd08c2052423b8ad708220e842de881d085624d42eb40dd806e037c3db80d700a201fc44a805d0bea00f44508867066222f427c81b700ae04a417c81ab0bee03740d0832d01ce2b5c2dd85b7099e1d3c2f640e791420be40548d5b132a0c4c3ae8c25149a071a06ec0df006e035c028805d0bea22f445984f1102212843db807f112a00f445082f903561e5442a80bb11a603745e0814b04b2210c12a85d5181a1d743b28767032623a433486c90e062f2c1db83e3127e15bc657860c81bb0be456b85b70bda17542b389230eb900f60db83bd007a015c684847b106900f617c88bd036e00f4189814f0c7605ac053c7d700df11042eb87670e06282c433403d814e0b5401e87d70bee0c3c5268159088201bc3948766814f22f440887f50bee029c01dc02b014200ec07889b71165029e3fa85410fae0226619886680bb037c01b80d700a201fc44a87b711820174044850d0bfa029c06e88a117ea22243eb40dd8dbe1242053c50d18cd022640888b3014e128446081ab10ce17f404481fb038d029e40888b3118206dc0d585fd0942225443381fb0fea02243eb863b01420c4c16d887d05da00fc2f388428113219c0f2808917ea11040ac8bbf149a22843b684610eba1da43b383f711d2187438180a90e3e03741a1848e80bb037c01b80d700a206ac0db807f117a23043db80a705da265c3eb80e7058e1fd443385410baa1d7444a879510aa079402e8c3311421db41fc81191975039e189848102d5029e40887b71086095407387d7023e1d7443381e5014d047e45e85d5184a29345178c83154614b43fa886710aa0e2437988c1117a2f34459856d112a1e5427c81e5014e1acc08f87230e3a1a643b882151abe23642148471074a2e3208fc4d9093e069a073c8c1117a2f34459863b10ce0794053875d0baa309429687f503361a6a053c8bd09f223042b6889511d232ec26e8461066222843b6848107f20fc203fc811036e06ac3db80a7117a039c460807f02d6047c046879510aa348c09987d705aa1fd464785410ada023411c824b184a0b8c17289c50eba))) (q (q (ReplayFast.packedGroup 6 0x159c2b887430c2606e402c88751352015a0eec7a30ef20b8412f8499121d07463d885f90f6a06043d241c58a82165a0e0c4a70a4106ce1aa81bb0dda10120c1cca91311050e01d82c70ff5048e091884d157d039e12d82e10561006600c85f9101d006625c85870be6204c0a1879d0032212420180e6803317cc0a1879d0b0e1ffc00c8409100a29b40c0880a82c714b42a08145939a00ea0a1c5f30a5e204a00cc51d003104b6291843081ab03545e441298a1e090430d819b18c904262968541101200ea082c4390ba5039e5b9801881b714c40d340b58a72298a055c2490075010e163803a8033202c3ff85f3097217e4409880f0a72060440285e1101e1ffc5c58849001f1cdc1de890a800b14e425084f101ce28743ae876511d224ac36480050ada179452f802105ca01fa002c005181a128450e875d096608f44098255032219a425c87970a7213c450e87630e22340c25084bb0eba23a4112889710d207941d7831d18660e843dc8b1d081215a41eb8639114604b459a84230e91001608580e7043200ec16a84b3047a090c2c382af021207b401d855f09ca02ac002800f000606ec61780db06160c44401811d17820a7a007c23d048607b41578587021200ec2af80ab000a17cc29c85d50eba1da43b28767122e1c0c02181ab037218ec0078255187e01ec4388127062610ac00c400f8baa1d7449588cf0d061ff4409883f179e0b843b5825f001d010e49584e5007617cc29c8587185e1f2406d8055047608845e3812902ca116c08e8127093e12e407a8105028610ac22b816306d6010c3bf87fd102620fc402879d157a0d945828a58808700ec12a819316ba0f145fd87aa803308f402a8165025208bc29c82430baa1d8c38887690cde1d7434185f3035607040e2804319da07d40ee800f16ba01ec08e8127003204141be8368801f1dfc00740438a7217543ae86830326063c3bf87fd001f204c41f8bcf04b60b844cf8ab1121d00162728539006200340028043001e0da40ea822f00aa05940828121089611343368193100a06043ff40ab807613942f982af06c20d9c28a8393030602ac2b38505016a00c4002800f03aa074411781bb184a00ec29c875d0ed224ac33781f90326051205ac63b097213942f98539055e17543ae87691256245c0d98871023a049c18989f30856115c117812d0bb22f1c1d383a1073a209c565878510d2217405a8818836701ec06d8bef03760516409872b107d02ae1c9836706c213942f98539055e10c422d852b178e06ac0dc81bb0b8e18ec1ff861f08ae17543ae87690ece1a0c48b866f0e0618dc12b8145062608bc0558031024e01ec5f788130a5e1e72055c53903ee07e40ec81dd03261ff4409879d100a20fc5e78b050155060e0c181e90446116a084c241008206640d9810883db17cc0f680e7007609040208199036727845d740e789e2128429c82450ada347c11c8a3b182a2f3458e877f042e0b84172818f00ca039c0d941ed8be6161c15783d5021200ec0f6822d048b26dc409422d847230545e682db045e06ac189822d0c750426120804103322ebc5c381ff0f1a157402989f5070204240e680070249090e60d823d83f61f5c25c81fb047a1f443eb824318f62ba410f8a1d0eba24ac474824505b60b843df826300dd091611c89a509ca2edc3e642438fa21f2c0c087c4847b07ec3eb87d1043308643de422589420c8c192860e8433086427f87c4843314e42ea87630e22086401d88e50b021efc150879907221f2c2ff87c48433090410c821f8be61f6210cc1f10a7217543b286c90eba24ac46782550ef6357c52f807f0ada160427287bf054200243cc41fb93be1f420e4c2e10471071e15382a30f32000c3df41bd854e1eb20d4c2a7101d069e18a86f5065106261fc891482ff106420b848882d711942f14151843233aa0a5c003103104ce18087fe81e308cc4e340dd8ada0ccc35880dd135e165c032838705d21c9a06ec5330a8614ec2f1404f87ba013c1ef40c78372073205cc8431072211408b8814814f00ac4154081874a167a027c3bd082100ee01d804f0fd100f62418594807703743f1803d0102029c3cd803b018e1eec2158b510f9e13bc05c87ee810303c43ed87e301ba00f41d085030b861d54381874d11de04cc3cd813f0f76028c57489df0fde067c0408904827f11044c14133807629343dd40dd8fc600f42fe87f30a06037421589b881bb03743f1412b82b6054c306403b80761f7401e82a30fb6047e0ce8b4e81df00bc43a40e78cca0d6206ec03b0fba00f406380e680bf0e842ca820f06a2017c0138621009a02cc64b40c7807a03bc3f980c713be1fba063c0ef0fe604fc06380dd0d25031e08f87eb01de1fcc099831d007a00ec28185c30eaa1aec095833113a20d3c2038023018d04fe01e8503031104ce07787f3007a140c2e1874d11de04ac1ee85b901ba244c26740dd80761f7401e81a901b903be01e803b0fba0a8c01e811f0fd600ec3ee87db013a17d43fb8117080e03ba08fc03b0fba00f408f82b6825700ec3ee803d023f027406e404f809e1f6c078c03b0fba0a8c01e404f809e01ec0788b9d0f75046628085c3153a1d32078c44501e200f408c89b881e309ac027807b007a252c589808b088a1e6c3f189b909de140c05cc9551529013e01e803b0fba) (ReplayFast.packedGroup 6 0x312c6048b0710c104a60b38129049600540b388af0972027c064807b0b76133426785c503ca14b4400829708722b345ff83b10dfe1f34581885c8493092c0b38015052a0a7444782490b76288a14ec2950496027c3e584b9096617e45f088a71866216a14dc16702510a5e2fc805a852b03040d14129818209da01dc12900750026004803a817f02fc01d4291949600ea0d1c1a300750a3646d803a84f3132c01d4269955600ea12ecd4d0075096646a803a84af154c01d4255893a00ea125c9e3007509264c2803a84870b0c01d4241910200ea102c205007508fe4c0803a807f00fc01d41e783ce00ea0f8c1f10ac10106020803a845b090401d4203840600ea022c04500750806100803a840f081c01d422383e20b620fec55100750666165803a832f066401d4167832e00ea061c2d500750306168803a80db059c036880e80b7016c45e80c10f6a07f4061880e83fb03043da806d80da06a6162827c8183016c45e806d054e1644407406d80b622f4036880f018207f441440c180b622f4490806d8352030403682230faa016c45e8441045a1ed404e827b033e22c43e78864845b088c3ea80c100b622f45268763124a0a9441485c300b622f411f8a748353016c45e81a910522314121805b117a06a4414806d045a0c3463d8920848706a40ce8268845b00b4060805b117a088c3ea8cb916a1030612180c11052016c45e8865045a203c46d88ed0076257c4584243818220a4036822d014a203a116c05b117a07f600188b6818301b402d88bd0182203c0fe805b117a01b446281c3805a070a0fec09d118901b6036824b101d01b602d88bd04862314124822d0132224c4f1803b04aa067c34984e70676252c266806d152a0cac20081fd0f5d095602d88bd10ca088c3ea88b114ea32f2124c24300b622f415287b51126016c45e82230faa10ec4dc84ef14ea09f41868a94845b016c45e822d0492224a125c05b117a0a8c121424980b622f41118c470fa9090e449882900061ed412188b110ca0c8c11189490fa906a602d88bd00061ed413181a88487224c41482230faa000c3da805b117a111415389b9101e08fe15c822d89f62192111c2231836203a111c2230f6a016c4b74223844602540b3880e8447000c41482230182203a111c05b117a2f6c169803b129622c44af8864830b2e7c01d416780b622f4061c0031175030645c805b8446016c06087b50b8206143ea88650186059c458422380b603043da85e10806359c44f40c386461114111880f09ea030c1e7807b047e35aa061c9b50ec6261a060c05b0b820324061880f183603043ea40c380b6170406480c10faa12e402d808d04d61704061884317b217cc45f8865087203345d88a47113e1d8c0c589b5179227ec18e88b10a1e288c34785bb18ce2542061c26b03d62f6202dc5c1045a210c121859117b22f945f080c3113e12e4233805b0f6a06141c887d5149a1d745ba886484871704116884317c2030c44f800303d61ed43ea85f3048622fa116cbe1018608b441480030f6a0ce42f988bf097209244c9880f16322f543ea424981860ce4432889f0a3213940dd87c90ced091e2718432845b2f9411687d517c2030c44f85c105c225dc121cbf5097108b660d8bd7030b17043da80df105208b41648843030a25dc2f98aa8830b170411682c910861ed406f88291836203c0858be5030a12e2116c4b90be622fc60d880f045a17043da80df1052094c0b7810b0872061442182430aca175c44f876908060aac48b88b1187e01ec02983e900aa091643a8312848700ec4aa828d10ea024c00485c507d1061621c82530f6a214c3c982e1176215943ae8763113e1a0c467892b136a0aac15980e71abe337445880b7179e061412189fb10c9090e0438498845b1ed40b78be1012e10245dc40c1917a12e4060880f045a26d43b18a4c84732cc401d422d8f6a022c25c84390e8a0f3c2d6831d10ca27f4458850f033e335426888af035614b4406828b0e360d1419e84da81831ed404588bd097229343b189b510ca03044fe88b08447088c5268763136a030445889ff10c9088e25c88bc818322f4047826b088a059c3da8d3d113e12e443283c90e162f545ec8159075e1bfc2308581091e07941a383f7015203020b3cd670556227a029c05302ce31820c8c1910de107fe0ff803a844315b427b8216810308cc04042198aae00ea107c59f041e165210bc45d0b850586160865702c107e6200817b077a1d1a09bc11705c2096c2eb89b90eba1d9c27d8503119e24ac381825f05620acc6af8cdd0bca08540f084970aee04dc397872d0e6a196c4ac83870cd2056c67180790c5507de42183c706ed07b61708bd283d3151c2ed41dd8872216a0cdc19b0075017629c805c83a333940e8879d0f4a06043d8819f0a1e17e43d28c310f6a0b44186803b03aa150415e800b115d07461e181dd0f3207442b287ac83bb10e41e18bc50bae1d8c4da81dd0f6227ec3d241dd8872175c3b286c90ec626d41e18bc50a1e17e43d287b5074230141e7818b063a1344457852d171107462ef87ab087217043bc810b03a217e45b987a50f6a0e840b18a51057a174c230846b08ca04a4263875d0ec61d943b3803b07de233c49589b50d921c0c4cd81b30e0e250c3cf81dd108607a42cd869d0462184a0f4c14f0216)) (q (ReplayFast.packedGroup 6 0x1dd44e0807b0e0602a41424005804617042fc80050812100c30f840b10b6224c64c83a108ce1d04536888f114e13fc528892d0882159c00784e50862127c08f80191a3e01761168008807b04ec03f40058972008c2e085f9007a2f84002884300ba29b4155888b0e82216a02ecbe100ba000c40f87890bf2223c4538a1d0eba1d8c3b288e912561c4436485e10ada13c425088d911ca232c235807e80bb06a400c4005804600f45f08005003204a413e80030bc20b4c40f856d001e1cac220899d17210016011803d17c209ac42d85e1000a1d0444782ab111500f62fc8023000601b41c8856d007a017404685410bae1d74495826d0bc611846a7829d113602e40218108811b174c1c885f900da1d743b2892b0d9209b45c5885d00bf0aac430405d800610ac220800f012e0d4a01ec56d0a721284278805d09761c34388892b0ec61cec2f1803d0ba5017602f84f1094214e42b6831d062a036c2e98bd10eba1d943b3801f11d224ac364870300ba227426b85e30e4e05ac2ca893f0666121c356893680bf128429c8b8b0e7225944778d790ba60c7406d40238f2e02bc4098023011a23042fc88bf05421ee4069889712720e44204886909de143c6088a7f116a336c411805f11460ef41f98b35017a11fc211875680bf0e841988759063a036c2ee8a270eba1d8c3b289e70d6e1b2402f40db885611041ef80d9812e003a069c0af1026008c15087b9011a23042fc88bf04a6036421c80db116a29b428782ab10d2228c27c83a106620ec40698c63001e0c74115818b1536308206dc0d9011a046c46040d9811a197a061c0c3001d034e04688c10bf222fc0c088b5074210e41558a6d114605bc19887e518c6177418e852d0a8209a2046c70f0047023401188df0ec60512046c1c7105a000c3dc82cf00b621a41d08177015e204c3cb8897087202340c0870b1a4622d437f873916e6250c58284890d8e103c0aa84f907c2058c23a820f0365008e0bb882d00061ee41678023037613943478bc708660a4c2be40238786087c0e3882d00061ee4167805b10d20e840bb80af102613e40f18bb711460cc45cc8b7b071e008c06c80d301b6003c0f58145108a1d744d38ca11329036e6198d470a7e036a10fc6b511de05120f1c86902ee071c41680030f720b3c02d80af0a1e289445a8c33000a078a0a2c21f02ee20b400187b9059e016c2ea8a1d0a5a051445a421f905a000c3dc82cf184a016a0f1c84503d6003a0bbc0af02ee204a0e3c0af102612e40bbc8c102ee28620d1c451001d05de001882c82eb2944247812f0c2501a60ba800e8027078c034400f8346003c3eb8177038e1f5412680130f32143454a41c7801e1f5c0e381a28027003c3eb82a50f7e068c00981778fa2151c2ea876319a21f12009c0130f9605dc68e87bc834705dc3de80130f962c4c0d141fb8a5a08020d9c3870df504660528a088027004c3cc81b30f8205dc3de8119001e1f5c1628cd90fa214e43e28ab305ae1d32009c1b30f82004c00787d7054a0a220d9c1b303f61efa0d9c1b302ee1ef408c800f0fae0a9435f87990fa233640e380c0836706cc2fb87d883f70464009800f0fae06ec2e781fa8367003c3eb811903661dc44928ab30f8906ce00787d7043e046400981b304790b5e27e89650dba280c1b18bf68513206c3df427581322ee208cc00f0fae046410fc2890f7d04663ea824d002613a440d800303761f043cc87c5039e17f40c5800f0fae10e4523811913b21ef2009c00f0fae004c2ea8763124a087c2e1401382ee1ef400787d7002603042a085470faa1f4413a80d70f320a9447687be84eb05dc3de80130182151c3e885410faa14b403d82750a1a134418e85fd17e62f22009c52d02ee1ef416b87d50a72004a16bc52d02ee1ef416b80138fa2252c0bb87bd002600543d342d78a5a05dc3de8547049605dc3de816701560034103421f89f61f120e3c5eb0f8905de00781c70fad037e0eb820081ab17e42f883ff098d003e25c821f0f8a03543e885f90faa06043e585390b82037c3cc8c9b07221f4c0078b8a81bf03542fc87d5047a1f143e881810f9614bc1e38c7a81ab12e406f80d50f95037e28785f301be17e45db8bc702ee09be19d851d045204b428540d58be61f642fc87d501be1dec21c826f0bae0aac3e2875d0ec61d943b38799074224ac35b89b50d921c0c5058b0502aa0b5c26388af065e0c7406a42d7874215b427c82bd0e4e16742a0820d0c19037e2f987d9033e17e43ea85c105ae1efc06f846f0f310b5e0cf80190336177c2fc87d50a821754150875d0f3224ac53682ab11b21f34233875e85ab026c1ed8cc105a3004410341ad835a189a167c2d70bf21902166c0ff12b20e0a165ca7d028d0b1e15087a48587159445a42bb800620820e9c1dd088234843e241bf837e074a15cc77900061e0203ac0750c610ade15385f9005502161da808507910a7658f872b1041066648e8a9682530a5409480c10332096440f41998bf2016c0cc8129097209ac146883f160e2062124c099049504a6094819984960a5425c80990f5617cc0e887b8825317040b38199108604a414b419984ca066413b4129825212e4124824b00f617cc21c853903021f9c5858bff108e1e1443483b3064a1bfc3b782e1160a2274662412985020924094824b0972) (ReplayFast.packedGroup 6 0x10e41128843042208f413282bf02060154068811306250896278853d0942309412d864d0eba303433488e9031e0892133c2bd047a084417f89e504ce040c179805505ed0c4668387a485b300ac5504213856e0b620d7c285035e08ac02d806b0a7a13cc0e58213068201aa0d7c06b050a072c115805b09e214f4250834706960e8410f87950302225413e809d187230941628c350eba1d8c3b2876710860ff4474848d0e221b2438188a1144212ec2ca817f077206bc188434b843e219a0e5c06b06960d0c0e585eb0ffd0d2e05c834b06850d3e0168cc103a90d2e4db806a868f001405340b5816a219a1a1c22b00b50cce054833286830adc4b582d8867b08943a242138a8e084a19bc58705a6219c1d08b92866706ac147432f8302219a195c16712010c462b48602860b10e43e743038f9e1e9214fc82b0bf220a2062c0c5053d0bf615287a082fb05f420388e285f706144bd42f98bd6046a14cc08b088a158a13dc02b119909a609482490f6d04b60db8268810f14e4533406b80d6021c14c827b02590b26297829685330a641644087904a01ac40582a1010e1ec2173c2db048504b6035880b043e04b4459426f8346101c06c826e859312e4459429980d604b4405427b84f622cc2fc88b1000614bc3d8427b80d6202c15382e680d70a64459806b11620b2413d80c085cf000c3d84095856e0254068406b845601ac3d882991166213c3c785fd0592030416282b7107a11040018825026e2182164c06b04fa1ec2022c2ab008a049a035c299116601ac2fe82e70592223c623829914ea22ca164c06b0bfa0b244128299116631ec18482f907a6071a17cc06b053222cc63d85fd0182231c4ed42e7856e312c06841c589ee15b44b68a55038909ee2f5886080d70b24412819d00d60b9c4bc406b833a0b24412826304f60b24412822b1162067414c88b3014a223c035804885ef05cc18942f390da040c02b42e7853222cc15b82c5107a0a94412826317ea226c24880590036315444742e582e6015a164c0c905320b244594299825212e417282b7000a0a643d842e5897217e409488c704fa1ec406882e5013d0a662fc88c705310b962fc8299853222c216ec6e7001d0a66619886084d309a414c42d9812a09fa01ac39900690b5e16e854b14020d5a169ca7500b622cc27f886685272844093426f8526004409340db85c2036a136c26f04da015a0f4c867116602e40f487131a810b3e42188a10782066a166c2a50f490b2615287b0806b152421f803506420de20a8c2e1119e24ac10a80e704be1cac0f0860515ed04b615382a302a21ec2028c4eb025a0142149c0d903460f7a01ec56d0eba1d94474892b0d92232c46c803d0e4d07de04b81f68447098c0dd893a82930fcc0a48292829b040c0a6411d812a2ba4068410b8216088a007c11d001d0496092800e8243048400742c388a6003a0b2c165001d00fe01f800e8083010400740938126003a050c0a1001d027e04f800e8227044c007417382e6003a0b7c16f001d0af6164800e856f0b4c0074095812a003a022c045001d0aae22a800e820f041c00741038206003a14ec5df09010a4e2ef847e8513177c25b40238bda008a142c5f7004509be17e802284db0bec01142698606008a130c47b004509062838022847b0bcc011423b85f2008a115c5f50045087e2f980228423173401141239582048a0c8c1930321083618d861080d7098c0354171887605c2101c4eb04dd02d627f80b4828b059c0a241eb8bf215620f1ccb70171037613580dc836b08440da41c784c61fc2002c5f3000906ce43385f910c906a63ca85f90f25066e67287b6832b21542fc885282ef31cc1fe809b18c105c60458159022105a6258820282c71d6c3d54157854e1eaa098c0ab09d2002205bc131016d055659c85d4810f000c412880b02aa177c002808682ab000c412880b004617cc043c2a31165007610a82cd0565006e21c85d70ece1c0c3ae892b113a1d8c4da87690c9e233c59b808b02b216c4043810f042a007400d4151800620920a5c25b006e055c3754145818208b40ff4127824e003a08fc44d001d046e151814a8213037405c40ed82d2100463040dd8bf20adc46640db85620acc0ec80ec81a72b6c1a587508173006440840af84760c4a051c241032e07fa04bc0a3001d02362a0899f08ce12e200dc01b0329021e21d82610dfe1d3424785c3068a0f3a02fc6d90ea500a6433802188723332002c5f900b600a4002802300be006425c8539020a1d743b1876511d224ac38886c9010e1284278856d11ca008446c8727135e165c2358151074e1832043c023000a00a425c85c10302159407285e080db05c4007405f80be12e2030c1f308d6164a02fc1290a7a04143b286c90eba17042b2818101ca171c27784e510ba1e1449588e909422f9c50a872702a2037440c4029800a00a4201840b00be0b0c44d405f8bf229b40018632805312e42f0800500460794030829700be15b421c82bd074214b42a0853f128e04a4230846500320fc455285b9075e01b43c7882504a628c44888087005101b621c8903063a066c26740618bf2016c2fc806d087215b415e83a10e8213e42a089470f1611ac5b689430bae1d743b2892b0d921c9c2ce820d00c21832036c43910ca217460e83b108ce09b44da8919015a)))) (q (q (q (ReplayFast.packedGroup 6 0x15c035808310ce161c169879510aa14f41d08085017231ec03a8c25058a0cdc3ae8765163a210c11988cf006a15ac12d80da810b006c1d0805700d614f40c98d1f04a617544e1862f0b5a128c252875d0ec630fc118823312561c442c584c306421c241c48605085e03a2041c06b0036219c44a858705a632f4035801b10ce225404180750171020e0c98cf480fb022c2228057003601ac50e87690c9e1d7446782e1029501d615b852880c31644421401d88ca007201bc0570eca1b243b187110eba24ac474801b00d614f42b684a109e22fb446c88cb0b2e16540b580608067006c29780568053111c1908d590bb5008620082748037016c2fe8021005201d400d806b08821f3c01982a510b6315440c403380d6015c52687670e061d7449584410f9e09ac42d8113014a00cc08b846705720aa468b8063113a0134346403398721e94048885c803701d402b802100d610ec01b81590116332c0cc8547149a35a4601852705160a943b4832508d6193c0b8810f0066006c1d48649020100de03a843b004201ac3e787a5005209f4035802100ea10ec3e78003103200a403a843b0042015c03587cf03060b145268763136a2b843b387030eba24ac44e88cf0eca151c4188afb05c2039c39581d90a3e125c3c28037073e0c941bc4075805201ce04f82b701a1008602d806b00ae01cc4c487690c9e1d7449588cf0042066c5fa844102b217e40d481950052029c042889518f60b1442182e100fa337401b825f0222020c30584a100ea1232042c05700d601cc4c487670e061d8c4da87690c9e1d744958765088200840cd81590a8e06a40ca808b18060a640b88b01085a089c44e8863086e16b401983a90d561b3c3658609009a063c0ef81ac810706a40ca884304b60542039c029056e17e4294402180b617e4053807300ae11042eb875d125617e4014824d010613a404c8021112a31ec61c834f058a024464c8c1710850086014805700e601ac22085d70eba020c04c8763136a151c0d481950366008419186e3010a062c2d8827f02a2134a041c24d00ae01ac2a385f90942020c44a8c7b013a30e4162884303da22841fe8c3507b606742778c64810717e40358b2910cd01ce04a802880bf17f402d4029805201ac2a3805f03c6276a033c2ff01f900960ae80250746019a02fc02900d626243b1892519920a9c3d2806b13121d8c4928cc9023500a614b802b1542022405c8029014e094c45e85fd00ae01ac03988950a8e064c0d48195149a11043ae87690ec61d943b3892b122e1c443818c3f00f6020c0d9803500be28ec0aa84c1068a294444e817f091e119c0a7815b11420eec1ac83fd0412318202fc92b00ae01ac25184a50ca61b54304805f02d5022601488bd0bfa11040f440738a8e023c4ae88f3187d00a602d85fd0172015c14b80a704a6016c015806b03262624550875d0ed21d8c0b788cf1256245c3888c3f005222540d98d4100e6210c15e8b9705e221d401781ae80e70b840738d5f0e5608541598cdd03c215dc03980ff0c961cca014c02900d5015e142806b017e084402b8089013e092a05fc08900ae0304094828500d631ec44a822b117a04a419740b5812e0972051c11d0f56021e04b824a80af0a1402b8441016a02e4035822b072a203a02bc089010e02d40e585870186006411688cd0476099c121816502e6015c5778041032e028c10380bf0a4a1e34003855d13e60e0409241cb8456203a05ac087054e021c10f827a810f0a1403580870882072c05a42118882072e1ca834282571f3c08d40b5810e0d0c0448285088201ac29c85dd0ece1c0c3b286c9043e1e540e58867016a0e84107812b091d072e2c382d2810f0224142806b010e072c11589df00b5072e061821f04561edc44a822d02de03641898045075a09b401f8a76810f01ac142843903960844115808700b508461158a74839701ac142821f0395031e15288c281230ff4660802d00a603cc02a80c718e50226035822b00b614f40448a7513b50226142806b0456016c29e82110122087c04487b681230a14048822b00b60844035853d04d603241568691043e1e542208d73044a1d9444a86c918f602741878c390e8e219c169833707fa0e84078823114a2228423482c0844b0a14197806a842308ac02d8091050a01ac15b821f18f60cbc44a40fd82ca0b92048c091045629d4270805a81ef000c40f40e980e6107a048c0b90122087c035819301ee0a1442a8795014e151c129822b00b635cc3b487630eca245c38886c904e6020c43382d3066e0e843e184bd046216542528c5a8123087c05c82d900d6151c05380f7050a05bc108889501b208ac43382d300b60e840488843047a0af4189822f00aa289c081842b0241024612981930a8e270c13980c90f2a21542ea862f163a1d743b182310466233c38887c3097a15e4252873501220e1c07e82df01d10846142806b039708ac197805a835f026c36940f781ee044e0c1806a81ef072c0d7828500d608ac250805b0a7a13c4089821f10aa1e543db8d730eba1d8c07b88e9136a1c444218bed09760b140c7833d18f622520e0c1c10e3a346a07bc15909e214f425088550f2a029c6b9844104b61d743b48765181a23a432786c9031e232c03e80f105ae181448780f70705044e15b821f10aa1e540538c7b112a) (ReplayFast.packedGroup 6 0x10402b809100d6128400d801d001a011c3d580a30b8213cc146879d053a01142e189b90e961d34217843d119e24ac6bb88ef011a2eb41c5835b0cd6000405b86308003000403c8012816f003402b8cb50f49011606187a1050602dc03380448147003402b801d0f5601ac3db819b0a721e943a08b8b0f5a1cdc1fd8be6808f000c020c09100360074020879f008e17040518aa0816f08b406181fd03ce065c100404780ae01ac3bc84a10036066c29c84f1008d010606e80570036007400680050082028c05b8117054603640b78bbd100d02de00d80c3001a039402b40418122037406c800502de006c061801d001a015c134806f011202e41298243053a0b6c0208843016e10ac090829301ea0ff464c82b3124e305a05bc06b04a6003402b84a10bae24443ae8683119e24ac1598a6f182e337405b80790c2a0a3a020c0d902de030c0208875023e00fc0f58205001d037600e807d0f550276004800c812302440068057013a000c06e85c1046a0a7206ec0570f6e02fe2fc81bb09ca1a3c5e3809f886612ac1c98288813b0244140801d0139024606e85c10036007405180911541011604f8045017e0482048c0dd0b82015c00d80c3001a0244072c485028d024600d801d0146003402b8117054601f406c8807077a024203ec07d0019037602b801b01860034035800901ba1edc0cd84e50a722edc5e387a50f5a0e8427f8467125a159c218849f0b7202840358539001a0e84528842b07ba0c740088d79024e1ea438a40dd801a015c00280cd853a006c09840bf820e0da204fc2ab023e0da2044c795000a1de2037c82b000a1e7a00ec3c300de003600e8089001a12e444a400d8972033402b80890036029c0158aa1013e092c06e80bf088a210c2ed875d119e039c0eb800d0289037604480cd005601d455040cd8112006c12480b900d617f404288d30baa1d8c61d8866819705ec061824300560bbc43a809301da00fc16e8ab8817f022400d80bf047202e205fc089014b0a843db409f811201ac29c8084813b03dc3d5408d85c615d42f240298a8a00a2042c4b9028101060208126803b017c2c3808d09720b4c203805700d6021400e808911a621543ca80a710ce02e41298a1d0eba1d8c467892b0e22027442182e101ce297c4878aeb01f203ec0c880290ca612f204ec01b02f6000c021824305de21d40bb817c811b006c044808d052a12e4550408d897200aa044c08900bd005659f801512cd02264ef806a810b006c036c0c300da09ba03ec01b00de002403580c901ee0a8c40280a308821f3c42d406f8872002403587cf001201bc03e801b059a1ffc146881880fb10e403582a7060501be004806b060a01bc00d82490ffd01be21c812b00d50186211803382920fc2004c00900ae006c0198129052e022400d81290106015a019c06b112a0cbc00d805b006613a403080b90496001c11f403380ae225400487b7019a2284015801b03ca104c01980b90182059c400827680c3016c004803581ba1eda019c0090f6e0a840534009803608b4019803509ca002201ac06b00660a5c29c80570036128427880350f1203dc023c03d0ba900d603584f1094214e4001801b00ae10e40c0810517a2007c01e88188067006c03588950066219c0c0813100b500ce00d82490172029c12984390f2a215403584a10066219c1918b290bae244458b85350a8a1d8c1da8711008e1cfa019c06b0942015c00d853909e200f4082401d80062a440fc809d0b7a35ba00dc01d00d6277c00d401d806a12e400d805700d600cc01a853d003a0014612875d0eca1d9c474892b0d921c0c030806f07422e2c2f083fb04461e7c09f883a80df015c035881904c601bc16d89a50e4e05b442e406180d6006c02b8033006a007461287650d921d8c38880050a7a0a045bb833900c213fc1d08b8b0b2a13942b38431093e16ec08c84bc80c300143d2885d011a2fd40fb401d806600d400d806b003a13fc1d0818100c2207c03e84e5038e06ec185824e80fb006c02b806b0a7a2df2030c06b003600740c0878910960e8427f803300ae14f403e80850f560bac217843d00c2267c5148b1d08d608cc3524085806a015c019807d0bc201ac00d801d030209f42018c9903da1f1a03ec01b0066015c01bc1c900c1007600d8057006600d4035853d10b60774082875d0ec61d9c4f388e9125626d4381801d1032000c13187a500de032c16d82f510ba1c9c2f084e5050e06ec2d183ef048d0076035801b0a7a015c08287670e061d8c4da875d1256211c3c28033006a00dc2f0889d010a1e945828227003a210c162837700f602b421b8d370d4a296403e85ad0cc101f60ed81df0219007600d806b0a7a015c08287670e062c143ae892b119e267c12d807d05c20072042c56501c900ce01a84b9006a01ac02b80b90326006c606853d000a00cc04284ff0742347c58e852f093e159c3cf85a302f1021629787a4806701ac00d853d0172064c2ea87630e2233b4140803306221de427f8084811314bc3d540838a5e074201ac01b00ae01ac04188670b0e0b4c3ca88550a7a029c01a8c7b00ea0b142ea88430eba1d8c170825b119e24ac388890f0562097c5758d5f01f203ec6a886030c5e07cc34b4035806a029c015801b00d6020c29e80b91542094c4e18c3f00f6070a01ac0a70036)) (q (ReplayFast.packedGroup 6 0x2f22007c00d0082225421c88550f2a02e405b822b117a2a8402e81a50a821d8c3b389b50e06219c1d0870712861224097800f011e21ec15a8030801f2a84007830d0219003e02080b9016e08ac45e8aa1013231cc02e800d112a06943b189b51056094c0628439001e228419c840d152e0274471807b04da2f74079400f917a22540d287670e06219c21c83a10912250c0978763136a1c1c42a879507c2003c4d980319a460634562400f80c6210c45e8895034a1da4337875d119e150403d8271006201f400780388063048409380f500621b0a01cc0cd08ad003e1af836703e200e4008800f084a049a05bc0b7154102fe42182e104be126415940b782320a72020c0b70082003405a80c5003a016401680570a5a0c7405e82b7017e207c6b4879e817f031405e82b7088226c40638342817b01ac06840b7801a010405b881f08721fe4006881f01322a846398185017a206205bc2a3008202da05ec22b14f6016a05bc7ff001a2014115805b17662aca04cc241017d018e0b7823d0626015405e8261029901060208063018a00b600680e5037231cc13a809901b200b42068055017a03aa031c0590a5a003410e80c5016a007402b831d0b22041421c875d0ec620bc4da8bc900f6092c06882b701161de43cf87a501fe1e8202cc01d016d010608880590a5a2a84020805b00c604e408d4063801a20143ff850318450106020806301a5016608b800d1542031402c811302360a8c2f5811d105101660628aa1001a016408d82a3103e10e42eb89b90ec6140c4da82cb011e30144a9818b063a00e202ccaa1022e1ffc02c8b510a06046402d40598efe1ff40068805018a01643b88925023d01660628059023f2acc02d811d849a036202cc2bd087203243a6875511de1c0c082804b0a8214dc02d8659113a05bc0648b97049a0b6c43a85e500b2159c0af85aa81f3065c11682d101f104461af83671542044408b81f102330934086411780ba2a82089c8050ff21ff43bf87fb0ffe10e407f4111816a0314044410d818a036202ec0c500b902fe0dc80be814317ac40c404f902e20bc541825104a60cd43fe403d807a02840274025804a016a085c68b0665014608582af0c590006028800081ab0354000400980120832083c203000103fe0048136807700ec00040fb9a62000207cc279000103a600481a681af035c00040e58b9e000206ec3d10001036654a8000819b17ec00040c589ce000205fc743000102de3498000816b0cec00040a39862000204fc009065102761c280008137142400040979aae0002048c2570001023612a800081131af400040878b7e000203fc4c5000101f60d0800080f331b4000406f951e0002035cc5f0001019e004865080c7153c0004057899a0002023c009064d01062aa8000807b0cb4000403989a20002014c219000100962868000803f143c000401d833e000200dc6c70001003600084e7147d0026259800180120074425802510aa0654000804080130094006800900520006012801b00ae0004006806b00560a5c01c856d09e211045268c15179a14e43ae87650ece007c105892b0d921c0c44e807e8073015c01280bf005500a6012800d0012015c012800d007200a4037852f053d00a60238025007202e4014806b052e13c402b800d09420094000801b054202245268539007900a60128795007202e4129806b008e128402b8001003a00342208a4d12221d743b383af119e24ac38182a10f6e219c27a8063164e0b8410a80e70e562504159857301f2064401486d480c70094000800d0882015c00d822d00860a7403183fd0036010c04d801b045a0d3c2d282d4808f011c012882b00ae01bc000800d09ca2edc5fa8820808f009401c80b9004a00040068441149a1d9c38182a1008e1edc02b80cd0019018e5d088a0808f015c0068005052e1e942728ba9176e1eb201cc01b0529009601c807d004900e601c8025001a00040358441025500e6012801b007232dc0008b51001900e6060832a804b0094006826b000201ac22087cf02650096006801b004a0004220828d03c626e2012c5c1003a006c55080c118f60872000c05700d6000418b802510aa06540208539007213c450a88eb1a0500e6035801d10960c6c18a8317001a00e462488468083006c0948019102e094c035831b062a2a0c3868d79108d0096000801b003a212c01280b50ffa000c15387a2804b000440b801d10960c6c18c801b00821d2c334882f04a61ff40128290808301ac6648846804b025c634401386260594062400180020094009802b001a002402b801b052a0b2201cc5f900ae13bc5e3868f0376027a012c01d004a004c000875b0036030c12c402580020a9c009801b051a015c000800d00d6170406480c300f20a740f185c30e961d343aa892b0e06010402287fb14de0234023802514ce151401c842902ba018c2478731026500e6006801b00ae119466e848b05b6053c121402580ae000400681e30b861d343a5892b0036032402287fb008e023453789250b0e10bc21e8429071a1894339823700720094099404581860bb403382428083006c11688508027004c0208045107d01e6043877e808f01ac4778bac808b0a940004041854e0002009c01b0002027414a805701860034009852f028d004e00d8001013a0a5415080b88003) (ReplayFast.packedGroup 6 0x1ddc08581cc807b0004415817b10ce02142b684f9007a30940e485410eba210c591892b057a08bc4ad403d80020214415817b018608b40cb824301960b6c42187270eee1dbc34c88ef01ce01042ea403185b2009e00882850022009c018805f007a15ec000403d82f6017c01e8001030a000c27b856d019225b432282210e961d343aa82db08da23a447786bb048633c40618a2f19060dcc3538623013e0a8c40c8331183d00f601e800080630004013803509ee170c3a58031154200040718300806300042b687ff0f3a1b8405885830ff1009e0088031006a009c02382a30575011e0238401000205ec06484f70ada150401b8c2500762c8c032875d022a08bc11882a3125603dc15c85e511b2068c16d813b00a20c4a023c17b008e000c024800109ee15b42e182170c8a26e43a5874d027610d4223804f11de11c4517884c809301b40bd804780060bea013c031037a00d40138c250ec624945598132807700042b68541006e17541cb875d00e224ac4844027804e00d4018803b000235542228156807700d40088001077a0fe46aa842b1039009e0088027006b016c00885fc8063004402f803500021ffc27d80110efe00c201ac001002200d4403805f007605ec01ec03d0c89010629680de807b000c3fc82db05c2050c121403b800200440f2879d0442006c2308189100900d6000805f0ffe13ec3bf8027006300042a081c50c8a08845338231046604ec20a83871a01009e03480010186005e17386448027000427c833103820e8435d86cd16f60e3c52d802701d2188431185430a96004c026823103b215bc0d8821b0e6e1662009c0b30279004601a8017002602e400880010062219c0f28a4d0eba1d8c3b2876711d21adc4da86c90e060004053844101920e8427c8795091e12241ae815300760ad41988b7b071e118c68d80e9004e14fc310820f009900ee00084610f2a228463b8895011e348c05684750b5a1bdc46582c080630004018854110ce0e8427c80a7184a1d743b380371452279c381856f0ad208cc00080c910aa1e540ba8c0b085e10f4450842915da0cc405983ea806300ac018403585b2004e000801712da1d344778a4d0002005c01a896d0eaa1c0c008803b0bd600041d080030476079411680c30626053c07e848f16c604b40db842b08c216f400983f1007a104a01dc035000604ca01ac017002200ec5508035023500fe27b8b508077005c0088aa10ffe00d6559874d11de17ac5268031800208b40cb816f0186090c136802f007e073425881fe802f016c1158011890a00ec02080b9002200ac00084390bae219c45e80350ec626d438387670e061d7449588e9119e21543ca882b004a093400b808f180a348c5188bc9031606342d6831f039e1aa40d5857309be0cfc26c401784a6032444e804b017e00040b782bd00620c4c07781be8023004400b8041808200ec0238001009213ec08d40118006000402d8025049a065c0468029039e00440b44047808e0002020c0010076010409940478ffe010621c8a8a807700ec001802b02c6000401d8003005604cc27d85c30e9a23bc52685d7085600f201dc485154200e602d8025023900de2a08b1c805b000401b80a68037000422284f70c8a08844b68a6702761d34298853f0dba006a010c2630af60a6a00dc08b1a7a048a00bc7b7021222f2006cd7300b5002e2d3800080132ff4000c00909ca02d42e380170012139400085c7043e03542fc800d00b604a4005800f801e04a46b985410eba1da43b3892b0c9e1c0c0e8843b06ba022c0ac8b371ad230cc5c28cdf1a6a011c3c2846b0d46190c0268a5f0201003e42d89570f55000600484b90002006c01080010012003c10f4021801600242fc800d10b61eac4498541186612e200dc03b0011005e30f84310452148c044400b8036002c00484e5056e0074051400b8012000400584b88003002427280b50b8e187c1148107002e0002005c009043e002c007c00901060a5a005c00d0012006440f82a10f55002600d8041001200e400780b5018a007402c805700160dfc05e80c103e2148c01687b702f600843d7402d8072002406280b5003a015c03a800d110a2252004c039017220ac006889510aa1e5403181110012210c550802d130e23cc029402d85c2094c02e8541184a267c487875d083604d434188cf1256039c12f8aeb093201dc05d8bcf00ce199c0da40098072031441580b904a6003444a8795001e01f40bd80990a8217543b48763122e19bc4da8053057a00b4018842b05862b6c28a809301da22841d881550e0e00240c6818703ea08bc06c4053807203144158253001a2254007808f146609cc450818b08020154035805280ab031402a81d5013600bc1a6402d801e024c0bd82bd006203b40164099808603ec07c407d807220ac05280b880c700e40078084807300e4062806300fa02f400580c10142016a03ec0590a5a026422285d30ec6249406280bd0016016c559807d0599002e00e80b5018a015c126800b012d0266062800d043a02f403ec30d01b1018e01c80c5056e02f2020c00f050900e60078aa1007201742fe82f900b500e63ff805d0bd6017a018c2ef015d00b615e812102061b9c02a8ab90489003e0068041112a10e405a80c5001e007402c807500ae00b4296831d0f6e176c0458763136a))) (q (q (ReplayFast.packedGroup 5 0x219c13e80c9001208ac1878309117a0e842a08d7309f21d8c3b28767136a1b243818595019e03c42b38569003a22843f28012803b0074124854107421e5403788951286294409784610a9a008c03d85b71479006e10f882a802f0024142801900220014004821f04561edc45e8867160e30cc44a85410529004600482850002004401c8005003a00fc10940118002004440c84fb00120014135883f16a20a12008c00900220a14063874d11de293400c401180b608ac004c011000a002425c8039002e00b41244017800a0024008803902f6005c0508248802f000400285910072005c61281c90ec6168441840178002001401c80c1002d002600080190022001400f801b0b2212e4421886710561e5442a825b001213e43bb876f0ee61a6447786c901ce261c6418895052a15040f0808101b5006e00f80190022001401288190f3e006c40f85eb0529009600080050b220c1c17e401f80be00460008011003e00642208039004e0924002401f8002004400c8441003e0094013cb910a82009a012c01f0b0e0014094829c803f00642208011052e016c00f8029053e00940cd402995160002012c001054a21543ca8159088200140f28591004a01e40d58843059e0b844a2846100522f3c05483f5082603741fb402982b21104170894504b61a1434486870d2a1c0c3b880e7042a331c09f401f800200140b380c1005202ac10084b100f1006603980048023206400080050022219406b80188023004400285911062352c00440198f4a0a940d94011800a0adc58680d0800b004410f8011000a004425c80190022007c0e887aa803f14bc0174019800200440f28015005e00ac000802f00320794008801510ba119c000856d181e178a00cc00103ca004400a802f0056000400881e500320054017856d0f4a21745fa8b1f0ede23bc0618011003e011411681970d1e02440f781fb0ba900be14b8010802b2cd41de83fb176e00cc0308427002a01fa00cc001002217e40f28b5500b6333c00c82c700571d0429787ac804f1d943648b8a802300441428027005600440138867006205ec41580b9007a00d40178001017213e42b680c90f2a30942a080370eba1d8c59183a5073624ac4da82310e4e178c174816105821bdc01d8895011e28cc55f403b80021e54612875d12561c9c26482e90ada178c3b4864f0ec6094c42a8407007610ac227844915b6145452c841908361a0408784a9106500be01e882b04a6010444a8445011e28cc2eb88a10eba1004495802f0012210a020c0010ada101c01788430e561dbc4778aa7010d00be0008197045a05ec021824305b621d4393802f01c2) (ReplayFast.packedGroup 2 0x1e00080070b82079400780150022004c68a819a80270064002800904c60a6c4ab8296802300040f28007001e005400c87a517ea2172007c0070032001400482630536003c14b4007800a002414e824d012e001c1a4400980120a1400880090036002410f80010022005c00285911086025422082490f2a)) (q (ReplayFast.packedGroup 1 0xe001821f00120a04053800304560004002800904c60a6c00384fb0b861d34477800d0031001e002800904c60a6c0e9800b10c9000e00380030011) (ReplayFast.packedGroup 0 0x612e40048281014e0004001805e8003000400280210011))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2445857 : (runProg 6 (evenMask 217) (s2445857,get4 s2445857 0) p2445857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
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
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h30 h44 h58 h59 h61 h62 h64 h66 h84 h92 h96 h100 h122 h123 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2445857 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4023,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1124,Z2256,Z3317⟩,⟨⟨Z444,Z4125,Z444,Z444⟩,Z1341,Z2435,Z3570⟩,⟨(R Z625 u5 5),Z1592,Z2661,Z3760⟩,⟨(R u1 Z817 1),(R u101 Z1939 101),Z2853,Z3905⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4042,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1165 71),(R u101 Z2304 101),Z3351⟩,⟨⟨(R u66 Z484 66),Z4144,(R u66 Z484 66),(R u66 Z484 66)⟩,(R u28 Z1397 28),(R u57 Z2490 57),Z3620⟩,⟨Z701,Z1724,(R Z2722 u61 61),Z3791⟩,⟨(R u84 (R u66 Z906 66) 84),Z2028,Z2889,Z3944⟩⟩,⟨⟨⟨(R u66 Z290 66),Z4061,(R u66 Z290 66),(R u66 Z290 66)⟩,(R u96 (R u84 Z1219 84) 96),(R u62 Z2345 62),Z3439⟩,⟨⟨Z538,Z4166,Z538,Z538⟩,Z1497,(R Z2566 u58 58),Z3665⟩,⟨(R u71 Z739 71),Z1824,(R u62 Z2768 62),Z3833⟩,⟨(R u84 Z997 84),(R u121 Z2102 121),Z3052,Z3964⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z4108 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u57 Z1254 57),Z2382,Z3495⟩,⟨Z574,Z1566,Z2627,Z3712⟩,⟨(R Z783 u32 32),(R u101 Z1892 101),(R Z2803 u126 126),Z3875⟩,⟨Z1032,Z2170,Z3231,Z4003⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z4027,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,Z1129,Z2265,Z3322⟩,⟨⟨Z452,Z4131,Z452,Z452⟩,(R u28 Z1347 28),(R (R Z2456 u44 44) u64 64),Z3578⟩,⟨(R (R Z651 u69 69) u73 73),(R u128 (R u96 Z1636 96) 128),(R u84 Z2680 84),Z3773⟩,⟨Z833,(R u37 (R u7 Z1971 7) 37),Z2860,Z3921⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u20 20),Z4046,(R (R Z164 u2 2) u20 20),(R (R Z164 u2 2) u20 20)⟩,(R u71 Z1174 71),(R u101 Z2322 101),Z3384⟩,⟨⟨Z493,Z4149,Z493,Z493⟩,(R (R u28 (R Z1415 u20 20) 28) u32 32),(R u57 Z2503 57),Z3642⟩,⟨Z705,(R Z1737 u2 2),(R u101 Z2742 101),Z3806⟩,⟨(R u66 Z910 66),Z2034,(R u128 Z2902 128),Z3950⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4082,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u96 Z1223 96),Z2356,Z3446⟩,⟨Z546,(R u96 Z1529 96),(R Z2589 u122 122),Z3675⟩,⟨(R u71 Z749 71),Z1837,Z2772,Z3854⟩,⟨(R u84 Z1006 84),(R (R Z2140 u44 44) u58 58),(R u121 Z3142 121),Z3970⟩⟩,⟨⟨⟨(R u71 Z365 71),(R Z4113 u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1282 u73 73) u81 81),Z2389,Z3519⟩,⟨Z581,Z1572,(R Z2644 u123 123),Z3718⟩,⟨Z791,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2807,Z3879⟩,⟨(R (R Z1070 u69 69) u81 81),(R (R Z2194 u44 44) u59 59),(R u128 Z3246 128),Z4008⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z4031,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R u7 Z1141 7),(R Z2274 u100 100),Z3327⟩,⟨⟨(R Z462 u2 2),Z4135,(R Z462 u2 2),(R Z462 u2 2)⟩,Z1378,Z2465,Z3585⟩,⟨(R Z678 u30 30),(R u128 (R u96 Z1652 96) 128),(R u84 Z2691 84),Z3778⟩,⟨Z873,(R u101 (R u71 Z1997 71) 101),Z2869,Z3929⟩⟩,⟨⟨⟨Z247,(R Z4053 u100 100),Z247,Z247⟩,Z1186,Z2333,Z3394⟩,⟨⟨Z503,Z4154,Z503,Z503⟩,(R (R Z1469 u30 30) u61 61),(R u121 Z2525 121),Z3651⟩,⟨(R u7 Z716 7),Z1773,(R u62 Z2755 62),Z3823⟩,⟨Z935,(R u57 Z2067 57),(R u57 Z2928 57),Z3954⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4093,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1235,Z2368,Z3463⟩,⟨(R u28 Z552 28),(R u96 Z1537 96),(R Z2593 u122 122),Z3692⟩,⟨Z759,(R Z1843 u44 44),Z2783,Z3861⟩,⟨(R (R u84 Z1020 84) u92 92),Z2145,(R u121 Z3150 121),Z3974⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4117,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u28 Z1302 28),Z2404,Z3536⟩,⟨(R Z597 u92 92),(R u96 Z1582 96),Z2648,Z3733⟩,⟨Z797,(R u37 Z1908 37),Z2815,Z3883⟩,⟨Z1076,(R Z2217 u123 123),(R u128 Z3296 128),Z4012⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),(R Z4038 u100 100),(R u66 Z87 66),(R u66 Z87 66)⟩,(R u7 Z1149 7),(R u37 Z2287 37),Z3335⟩,⟨⟨(R u66 Z480 66),Z4140,(R u66 Z480 66),(R u66 Z480 66)⟩,(R (R Z1389 u92 92) u123 123),(R u128 Z2477 128),Z3596⟩,⟨Z697,(R u37 (R u1 Z1677 1) 37),(R u37 Z2706 37),Z3784⟩,⟨(R u84 (R u66 Z902 66) 84),Z2022,Z2882,Z3939⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4057,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R u84 Z1209 84),(R u62 Z2341 62),Z3430⟩,⟨⟨Z519,Z4159,Z519,Z519⟩,Z1487,Z2560,Z3656⟩,⟨(R u7 Z723 7),(R (R (R Z1813 u67 67) u97 97) u100 100),(R u62 Z2764 62),Z3827⟩,⟨(R u84 Z950 84),(R u57 Z2080 57),(R u121 Z2942 121),Z3959⟩⟩,⟨⟨⟨Z334,(R Z4104 u100 100),Z334,Z334⟩,(R u57 Z1245 57),(R Z2378 u126 126),Z3475⟩,⟨(R u28 Z560 28),(R Z1551 u126 126),(R Z2616 u59 59),Z3706⟩,⟨Z771,(R u37 Z1880 37),Z2795,Z3866⟩,⟨Z1025,(R Z2166 u122 122),(R (R u62 (R (R Z3182 u30 30) u61 61) 62) u64 64),Z3979⟩⟩,⟨⟨⟨(R u1 Z405 1),Z4121,(R u1 Z405 1),(R u1 Z405 1)⟩,(R (R Z1337 u92 92) u122 122),Z2420,Z3563⟩,⟨Z605,(R u96 Z1586 96),Z2653,Z3756⟩,⟨Z802,Z1931,Z2832,Z3895⟩,⟨(R Z1102 u30 30),Z2250,(R u128 (R u96 Z3308 96) 128),Z4017⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4024,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,Z1125,Z2259,Z3318⟩,⟨⟨Z446,Z4126,Z446,Z446⟩,(R u28 Z1342 28),Z2437,Z3572⟩,⟨Z628,Z1597,Z2664,Z3762⟩,⟨(R u1 Z821 1),(R u101 Z1940 101),Z2855,Z3907⟩⟩,⟨⟨⟨Z141,Z4043,Z141,Z141⟩,(R u71 Z1167 71),(R u101 Z2307 101),Z3353⟩,⟨⟨Z485,Z4146,Z485,Z485⟩,(R u28 Z1398 28),(R u57 Z2493 57),Z3632⟩,⟨Z702,Z1726,(R u101 Z2729 101),Z3792⟩,⟨(R u66 Z907 66),Z2029,(R u128 Z2894 128),Z3946⟩⟩,⟨⟨⟨(R u66 Z291 66),Z4062,(R u66 Z291 66),(R u66 Z291 66)⟩,(R u84 Z1220 84),(R u62 Z2346 62),Z3441⟩,⟨(R (R Z540 u67 67) u73 73),Z1499,(R Z2567 u58 58),Z3666⟩,⟨(R u71 Z742 71),Z1825,Z2769,Z3835⟩,⟨(R u84 Z999 84),Z2117,(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64),Z3966⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4109 u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1265 121),Z2383,Z3500⟩,⟨Z576,Z1568,Z2632,Z3713⟩,⟨Z785,(R u101 Z1895 101),(R Z2804 u126 126),Z3876⟩,⟨(R Z1046 u5 5),Z2181,(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4005 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z4028,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u7 Z1135 7),Z2268,Z3323⟩,⟨⟨Z453,Z4132,Z453,Z453⟩,(R u28 Z1349 28),(R (R Z2458 u44 44) u64 64),Z3579⟩,⟨Z652,(R u128 (R u96 Z1641 96) 128),(R u84 Z2682 84),Z3774⟩,⟨Z864,(R u37 (R u7 Z1973 7) 37),Z2862,Z3923⟩⟩,⟨⟨⟨(R u84 (R u66 Z179 66) 84),Z4047,(R u84 (R u66 Z179 66) 84),(R u84 (R u66 Z179 66) 84)⟩,(R u71 Z1175 71),Z2329,Z3385⟩,⟨⟨Z496,Z4150,Z496,Z496⟩,(R (R u28 (R Z1416 u20 20) 28) u32 32),Z2511,Z3644⟩,⟨(R u7 Z710 7),(R u66 Z1757 66),Z2748,Z3816⟩,⟨Z917,Z2052,Z2908,Z3951⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4085,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u96 (R u84 Z1225 84) 96),Z2359,Z3447⟩,⟨Z547,Z1531,Z2590,Z3689⟩,⟨(R u71 Z751 71),(R Z1839 u44 44),(R u62 Z2773 62),Z3858⟩,⟨(R u84 Z1012 84),(R (R Z2141 u44 44) u58 58),(R u121 Z3143 121),Z3971⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4114,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1288,Z2392,Z3524⟩,⟨(R Z593 u92 92),(R Z1574 u32 32),(R Z2645 u123 123),Z3719⟩,⟨(R u96 Z794 96),Z1905,Z2808,Z3880⟩,⟨(R (R Z1072 u69 69) u81 81),(R (R Z2195 u44 44) u59 59),(R u128 Z3247 128),Z4009⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z4033,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,(R u7 Z1143 7),(R Z2275 u100 100),Z3328⟩,⟨⟨(R u66 Z477 66),Z4136,(R u66 Z477 66),(R u66 Z477 66)⟩,Z1379,Z2472,Z3589⟩,⟨Z679,(R u96 (R Z1653 u92 92) 96),(R Z2694 u100 100),Z3780⟩,⟨Z882,(R u101 (R u71 Z1999 71) 101),Z2875,Z3931⟩⟩,⟨⟨⟨Z261,Z4054,Z261,Z261⟩,Z1198,(R u62 Z2335 62),Z3412⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,(R (R Z1470 u30 30) u61 61),Z2541,Z3652⟩,⟨(R u7 Z719 7),Z1787,Z2757,Z3824⟩,⟨(R Z938 u20 20),(R u57 Z2070 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z3955⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4095,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1239 57),Z2370,Z3469⟩,⟨(R u28 Z554 28),(R u96 Z1538 96),Z2594,Z3699⟩,⟨Z762,(R Z1844 u44 44),Z2786,Z3862⟩,⟨(R (R u84 Z1021 84) u92 92),Z2154,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),Z3975⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4118,(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1313 u30 30) u58 58),Z2406,Z3545⟩,⟨(R Z598 u92 92),(R u96 Z1583 96),Z2649,Z3752⟩,⟨(R u96 Z798 96),(R u37 Z1910 37),Z2817,Z3884⟩,⟨Z1077,(R Z2220 u123 123),(R u128 (R u96 Z3297 96) 128),Z4013⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4039,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1151,(R u37 Z2291 37),Z3337⟩,⟨⟨(R u66 Z481 66),Z4141,(R u66 Z481 66),(R u66 Z481 66)⟩,(R (R Z1390 u92 92) u123 123),(R u128 Z2478 128),Z3608⟩,⟨Z698,(R u37 (R u1 Z1678 1) 37),(R u37 Z2710 37),Z3786⟩,⟨(R u84 Z903 84),Z2023,(R Z2883 u64 64),Z3941⟩⟩,⟨⟨⟨(R u66 Z284 66),Z4058,(R u66 Z284 66),(R u66 Z284 66)⟩,(R u96 (R u84 Z1213 84) 96),Z2342,Z3433⟩,⟨⟨Z525,Z4161,Z525,Z525⟩,Z1494,(R Z2562 u58 58),Z3658⟩,⟨(R u7 Z725 7),(R (R (R Z1814 u67 67) u97 97) u100 100),Z2765,Z3828⟩,⟨(R u84 Z952 84),Z2086,(R u121 Z2943 121),Z3961⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z4105 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u57 Z1248 57),(R Z2379 u126 126),Z3483⟩,⟨(R u28 Z563 28),Z1553,(R Z2618 u59 59),Z3707⟩,⟨Z773,(R u37 (R Z1888 u5 5) 37),Z2798,Z3868⟩,⟨Z1027,(R Z2167 u122 122),(R u62 (R (R (R Z3183 u30 30) u58 58) u61 61) 62),Z3999⟩⟩,⟨⟨⟨Z440,Z4122,Z440,Z440⟩,(R (R Z1338 u92 92) u122 122),Z2427,Z3566⟩,⟨Z609,(R u96 Z1588 96),Z2655,Z3757⟩,⟨(R u96 Z803 96),(R u101 Z1933 101),Z2837,Z3897⟩,⟨Z1111,Z2252,(R u128 (R u96 Z3309 96) 128),Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z4025,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,Z1126,Z2261,Z3319⟩,⟨⟨Z447,Z4127,Z447,Z447⟩,(R u28 Z1344 28),Z2439,Z3574⟩,⟨Z629,Z1598,Z2675,Z3763⟩,⟨(R u1 Z823 1),Z1958,Z2856,(R Z3915 u100 100)⟩⟩,⟨⟨⟨Z159,Z4044,Z159,Z159⟩,(R u71 Z1171 71),(R u101 Z2311 101),Z3372⟩,⟨⟨(R u66 Z486 66),Z4147,(R u66 Z486 66),(R u66 Z486 66)⟩,(R u28 Z1404 28),(R u57 Z2497 57),Z3633⟩,⟨Z703,Z1729,(R u101 Z2736 101),Z3801⟩,⟨Z908,Z2030,(R u128 Z2896 128),(R Z3948 u100 100)⟩⟩,⟨⟨⟨Z293,Z4064,Z293,Z293⟩,(R u84 Z1221 84),(R u62 Z2348 62),Z3443⟩,⟨(R (R Z541 u67 67) u73 73),(R u96 Z1527 96),Z2570,Z3668⟩,⟨(R u71 Z745 71),Z1830,(R u62 Z2770 62),Z3837⟩,⟨(R u84 Z1002 84),Z2126,(R u128 Z3095 128),(R Z3968 u100 100)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z4110 u100 100),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u121 Z1268 121),Z2385,Z3501⟩,⟨Z577,Z1569,(R Z2641 u123 123),Z3715⟩,⟨(R u96 Z787 96),(R u101 Z1896 101),(R Z2805 u126 126),Z3877⟩,⟨Z1051,(R (R Z2191 u44 44) u59 59),(R (R (R Z3233 u59 59) u61 61) u64 64),Z4006⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z4029,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R u7 Z1137 7),(R Z2270 u100 100),Z3324⟩,⟨⟨Z456,Z4133,Z456,Z456⟩,Z1358,(R (R Z2460 u44 44) u64 64),Z3581⟩,⟨Z659,(R u128 (R u96 Z1647 96) 128),(R u84 Z2686 84),Z3775⟩,⟨Z869,(R u37 (R u7 Z1974 7) 37),Z2863,Z3925⟩⟩,⟨⟨⟨(R u84 (R u66 Z181 66) 84),Z4049,(R u84 (R u66 Z181 66) 84),(R u84 (R u66 Z181 66) 84)⟩,Z1177,Z2330,Z3386⟩,⟨⟨Z499,Z4152,Z499,Z499⟩,(R (R u28 (R Z1420 u20 20) 28) u32 32),(R u121 Z2516 121),Z3645⟩,⟨(R u7 Z713 7),(R u66 Z1758 66),Z2753,Z3820⟩,⟨Z928,(R Z2058 u100 100),(R u57 Z2926 57),Z3952⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4089,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u96 (R u84 Z1226 84) 96),Z2362,Z3449⟩,⟨(R u28 Z549 28),Z1532,(R Z2591 u122 122),Z3690⟩,⟨Z754,(R Z1840 u44 44),Z2776,Z3859⟩,⟨(R (R u84 Z1017 84) u92 92),(R Z2142 u58 58),(R u121 Z3144 121),Z3972⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4115,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u28 Z1290 28),Z2394,Z3531⟩,⟨(R Z595 u92 92),(R u96 Z1580 96),(R Z2646 u123 123),Z3722⟩,⟨Z795,(R u37 Z1906 37),Z2811,Z3881⟩,⟨(R (R Z1074 u69 69) u81 81),Z2203,(R Z3263 u123 123),Z4010⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z4034,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u7 Z1145 7),(R u37 Z2278 37),Z3331⟩,⟨⟨Z478,Z4137,Z478,Z478⟩,Z1381,(R u128 Z2473 128),Z3591⟩,⟨Z688,(R u37 (R u1 Z1666 1) 37),Z2700,Z3782⟩,⟨(R (R Z887 u2 2) u20 20),(R u101 (R u71 Z2000 71) 101),(R Z2880 u64 64),Z3933⟩⟩,⟨⟨⟨Z267,Z4055,Z267,Z267⟩,(R (R Z1203 u20 20) u32 32),(R u62 Z2339 62),Z3424⟩,⟨⟨Z514,Z4157,Z514,Z514⟩,(R (R Z1471 u30 30) u61 61),Z2544,Z3653⟩,⟨(R u7 Z720 7),Z1788,(R u62 Z2758 62),Z3825⟩,⟨(R Z940 u20 20),(R u57 Z2074 57),(R u121 Z2939 121),Z3956⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4097,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1242 57),Z2373,Z3470⟩,⟨Z557,(R u96 Z1540 96),Z2600,Z3701⟩,⟨Z765,(R u37 Z1873 37),Z2791,Z3863⟩,⟨(R (R u84 Z1022 84) u92 92),Z2161,(R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64),Z3976⟩⟩,⟨⟨⟨(R u1 Z396 1),Z4119,(R u1 Z396 1),(R u1 Z396 1)⟩,Z1331,Z2408,Z3546⟩,⟨Z599,(R u96 Z1584 96),Z2650,Z3753⟩,⟨(R u96 Z800 96),(R u37 Z1911 37),Z2824,Z3885⟩,⟨(R Z1098 u30 30),(R Z2221 u123 123),(R u128 (R u96 Z3299 96) 128),Z4014⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4040,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1161 71),(R u37 Z2294 37),Z3339⟩,⟨⟨Z482,Z4142,Z482,Z482⟩,(R (R Z1391 u92 92) u123 123),Z2483,Z3610⟩,⟨Z699,Z1712,(R u37 Z2712 37),Z3787⟩,⟨(R u84 (R u66 Z904 66) 84),Z2025,(R Z2884 u64 64),Z3942⟩⟩,⟨⟨⟨(R u66 Z285 66),Z4059,(R u66 Z285 66),(R u66 Z285 66)⟩,(R u84 Z1215 84),(R u62 Z2343 62),Z3436⟩,⟨⟨Z526,Z4162,Z526,Z526⟩,Z1495,(R Z2563 u58 58),Z3661⟩,⟨Z728,Z1819,Z2766,Z3829⟩,⟨Z961,(R u121 Z2093 121),(R u121 Z2944 121),Z3962⟩⟩,⟨⟨⟨(R u7 Z340 7),(R Z4106 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u57 Z1251 57),(R Z2380 u126 126),Z3486⟩,⟨(R Z568 u44 44),Z1564,(R Z2619 u59 59),Z3708⟩,⟨Z776,(R u101 Z1889 101),(R Z2800 u126 126),Z3873⟩,⟨Z1028,(R Z2168 u122 122),(R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64),Z4000⟩⟩,⟨⟨⟨Z441,Z4123,Z441,Z441⟩,(R Z1339 u122 122),Z2430,Z3568⟩,⟨Z611,(R u96 Z1589 96),Z2658,Z3758⟩,⟨(R u96 Z804 96),(R u101 Z1936 101),Z2845,Z3901⟩,⟨Z1117,Z2253,(R u128 (R u96 Z3310 96) 128),Z4020⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z4026,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,Z1128,Z2262,Z3321⟩,⟨⟨Z450,Z4130,Z450,Z450⟩,(R u28 Z1346 28),Z2444,Z3575⟩,⟨Z635,(R u96 Z1634 96),(R u84 Z2677 84),Z3769⟩,⟨(R u1 Z830 1),(R u37 (R u7 Z1962 7) 37),Z2859,Z3918⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u20 20),Z4045,(R (R Z162 u2 2) u20 20),(R (R Z162 u2 2) u20 20)⟩,(R u71 Z1172 71),(R u101 Z2316 101),Z3382⟩,⟨⟨(R Z489 u73 73),Z4148,(R Z489 u73 73),(R Z489 u73 73)⟩,(R u28 Z1410 28),(R u57 Z2499 57),Z3635⟩,⟨Z704,(R Z1735 u2 2),(R u101 Z2738 101),Z3805⟩,⟨(R u66 Z909 66),Z2031,(R u128 Z2900 128),Z3949⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4079 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,(R u96 Z1222 96),(R u62 Z2349 62),Z3445⟩,⟨(R (R Z545 u67 67) u73 73),(R u96 Z1528 96),(R Z2588 u122 122),Z3670⟩,⟨(R u71 Z748 71),Z1831,(R u62 Z2771 62),Z3841⟩,⟨(R u84 Z1003 84),(R (R Z2138 u44 44) u58 58),(R (R (R Z3102 u92 92) u122 122) u123 123),Z3969⟩⟩,⟨⟨⟨Z360,(R Z4111 u100 100),Z360,Z360⟩,(R u121 Z1274 121),Z2388,Z3506⟩,⟨Z579,Z1571,(R Z2642 u123 123),Z3716⟩,⟨(R u96 Z790 96),(R u101 Z1901 101),Z2806,Z3878⟩,⟨Z1058,(R (R Z2193 u44 44) u59 59),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z4030,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,(R u7 Z1139 7),(R Z2271 u100 100),Z3325⟩,⟨⟨Z459,Z4134,Z459,Z459⟩,(R Z1367 u59 59),(R (R Z2461 u44 44) u64 64),Z3582⟩,⟨(R Z675 u30 30),(R u128 (R u96 Z1648 96) 128),(R u84 Z2688 84),Z3776⟩,⟨Z871,(R u101 (R u71 Z1988 71) 101),Z2866,Z3927⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4051,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1182,(R u62 Z2332 62),Z3390⟩,⟨⟨Z500,Z4153,Z500,Z500⟩,Z1447,(R u121 Z2519 121),Z3649⟩,⟨(R u7 Z714 7),Z1765,Z2754,Z3821⟩,⟨Z932,Z2064,(R u57 Z2927 57),Z3953⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4091,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u96 Z1228 96),Z2366,Z3458⟩,⟨Z551,Z1534,(R Z2592 u122 122),Z3691⟩,⟨Z758,(R Z1842 u44 44),Z2780,Z3860⟩,⟨(R (R u84 Z1018 84) u92 92),(R (R Z2143 u44 44) u58 58),(R u121 Z3149 121),Z3973⟩⟩,⟨⟨⟨Z386,Z4116,Z386,Z386⟩,(R u28 Z1291 28),Z2401,Z3534⟩,⟨(R Z596 u92 92),(R u96 Z1581 96),Z2647,Z3724⟩,⟨(R u96 Z796 96),(R u37 Z1907 37),Z2813,Z3882⟩,⟨(R (R Z1075 u69 69) u81 81),Z2205,(R u128 Z3295 128),Z4011⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z4036,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,(R u7 Z1146 7),(R u37 Z2281 37),Z3333⟩,⟨⟨Z479,Z4139,Z479,Z479⟩,Z1384,(R u128 Z2475 128),Z3593⟩,⟨Z693,(R u37 (R u1 Z1672 1) 37),(R u37 Z2703 37),Z3783⟩,⟨(R u84 Z901 84),Z2011,(R Z2881 u64 64),Z3937⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4056,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,(R (R Z1204 u20 20) u32 32),Z2340,Z3427⟩,⟨⟨Z515,Z4158,Z515,Z515⟩,(R (R Z1472 u30 30) u61 61),Z2557,Z3654⟩,⟨(R u7 Z722 7),Z1791,(R u62 Z2762 62),Z3826⟩,⟨(R u84 Z948 84),(R u57 Z2076 57),(R u121 Z2941 121),Z3957⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z4103 u100 100),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u57 Z1244 57),(R Z2376 u126 126),Z3472⟩,⟨(R u28 Z558 28),Z1543,(R Z2615 u59 59),Z3703⟩,⟨Z769,(R u37 Z1879 37),Z2792,Z3864⟩,⟨Z1023,(R Z2164 u122 122),(R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64),Z3977⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4120,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1336 u92 92) u122 122),Z2418,Z3551⟩,⟨Z602,(R u96 Z1585 96),Z2652,Z3754⟩,⟨(R u96 Z801 96),(R u37 Z1913 37),Z2829,Z3886⟩,⟨(R Z1100 u30 30),(R Z2222 u123 123),(R u128 (R u96 Z3300 96) 128),Z4016⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4041,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1163 71),(R Z2299 u61 61),Z3341⟩,⟨⟨(R u66 Z483 66),Z4143,(R u66 Z483 66),(R u66 Z483 66)⟩,(R (R Z1392 u92 92) u123 123),Z2488,Z3613⟩,⟨Z700,Z1723,(R u37 Z2716 37),Z3789⟩,⟨(R u84 Z905 84),Z2026,(R Z2885 u64 64),Z3943⟩⟩,⟨⟨⟨Z287,Z4060,Z287,Z287⟩,(R u96 Z1217 96),Z2344,Z3437⟩,⟨⟨Z529,Z4164,Z529,Z529⟩,Z1496,(R Z2565 u58 58),Z3663⟩,⟨(R u71 Z736 71),Z1821,(R u62 Z2767 62),Z3830⟩,⟨(R (R Z969 u67 67) u81 81),(R u121 Z2096 121),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3963⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z4107 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u57 Z1253 57),(R Z2381 u126 126),Z3488⟩,⟨Z573,Z1565,(R Z2620 u59 59),Z3710⟩,⟨(R Z779 u32 32),(R u101 Z1891 101),(R Z2801 u126 126),Z3874⟩,⟨Z1030,(R Z2169 u122 122),Z3211,Z4001⟩⟩,⟨⟨⟨Z443,Z4124,Z443,Z443⟩,(R (R Z1340 u92 92) u122 122),Z2432,Z3569⟩,⟨(R Z621 u5 5),Z1590,Z2659,Z3759⟩,⟨(R u1 Z814 1),(R u101 Z1937 101),Z2850,Z3903⟩,⟨Z1123,Z2255,(R u128 (R Z3311 u126 126) 128),(R Z4022 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2445857 ok2445857)
