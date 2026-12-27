import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2287717 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 1695916) (lf 286739) (lf 286739)) (lf 1062946280693907620) (lf 1540278906820018198) (lf 3195139)) (node (node (lf 3422740499) (lf 1695811) (lf 3422740499) (lf 3422740499)) (lf 1482900) (lf 139103053717709) (lf 3391803)) (node (lf 8117288054694580748428) (lf 12953452704) (lf 131407277777063) (lf 3375461)) (node (lf 2751766563) (lf 14832738501) (lf 9372026984762365821102) (lf 2031751))) (node (node (node (lf 40133852209157) (lf 116560312827956) (lf 40133852209157) (lf 40133852209157)) (lf 16040468655) (lf 136903762043081) (lf 3244301)) (node (node (lf 116558702772373) (lf 16644636744) (lf 116558702772373) (lf 116558702772373)) (lf 104466155389082) (lf 105784551419033653416149022) (lf 3227975)) (node (lf 12819112095) (lf 14228750533) (lf 7449976939) (lf 3309935)) (node (lf 1324083581899038754) (lf 53331750395977) (lf 1085498367919587504) (lf 123155503644696))) (node (node (node (lf 147339658502148) (lf 15033876576) (lf 147339658502148) (lf 147339658502148)) (lf 11215908654132681310224) (lf 1794139) (lf 3473689)) (node (node (lf 18143619768341) (lf 16913129596) (lf 18143619768341) (lf 18143619768341)) (lf 106115691405495) (lf 53332689952801) (lf 3244369)) (node (lf 10625612834976808763408) (lf 1477220814650114056) (lf 68727060930637) (lf 3219847)) (node (lf 26940786663433) (lf 123709085524113) (lf 8389615723) (lf 14228357204))) (node (node (node (lf 5436088337) (lf 16644522042) (lf 5436088337) (lf 5436088337)) (lf 132503030800529) (lf 68725987057741) (lf 3408169)) (node (node (lf 7969714099905612644488) (lf 126458870415456) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7084410014100092207262) (lf 1892515) (lf 3178845)) (node (lf 123708011454617) (lf 1794253) (lf 62129856897071) (lf 1278087)) (node (lf 1400875) (lf 1531274456545771540) (lf 16980476124) (lf 13892911144)))) (node (node (node (node (lf 1409359877) (lf 15436447846) (lf 1409359877) (lf 1409359877)) (lf 1062946280693858444) (lf 122060287959238) (lf 3293443)) (node (node (lf 46730922074131) (lf 15435874371) (lf 46730922074131) (lf 46730922074131)) (lf 104465886920854) (lf 8265136760400524181660) (lf 3277119)) (node (lf 990879889489035404) (lf 1613893) (lf 132506789404841) (lf 3506533)) (node (lf 2751766533) (lf 14832738445) (lf 62129856946225) (lf 92369177608216))) (node (node (node (lf 40134926016521) (lf 131953475846196) (lf 40134926016521) (lf 40134926016521)) (lf 12819226791) (lf 136904298930389) (lf 3244303)) (node (node (lf 17044108140563) (lf 14228774996) (lf 17044108140563) (lf 17044108140563)) (lf 12550750362) (lf 140202833862871) (lf 3424585)) (node (lf 14966579355) (lf 12027736546106405347394) (lf 16040960235) (lf 3441009)) (node (lf 100617059377319) (lf 53331750363153) (lf 1085497268139327664) (lf 138548666662936))) (node (node (node (lf 1216014783430770704) (lf 16912924796) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 132503030849709) (lf 8255168603) (lf 3195163)) (node (node (lf 10330320810210796666888) (lf 123159530176596) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115691372719) (lf 1585320401457250336) (lf 3375445)) (node (lf 123705863954589) (lf 128107132035271) (lf 139104127639725) (lf 3441021)) (node (lf 1333088032240467976) (lf 5839167571) (lf 8523833435) (lf 16107405424))) (node (node (node (lf 11879456909) (lf 109964048269376) (lf 11879456909) (lf 11879456909)) (lf 3557187603) (lf 123709890978005) (lf 3195179)) (node (node (lf 972865490711117960) (lf 139653010145376) (lf 972865490711117960) (lf 972865490711117960)) (lf 35738356162593) (lf 23891640388) (lf 3211615)) (node (lf 2617548835) (lf 1925339) (lf 69826438291503) (lf 1491079)) (node (lf 129204361732267) (lf 121510599237781) (lf 1720444884832075870) (lf 126455112319016)))) (node (node (node (node (lf 4630683653) (lf 17047060606) (lf 4630683653) (lf 4630683653)) (lf 4228259887) (lf 122060220711062) (lf 3449251)) (node (node (lf 46732801155093) (lf 17046683715) (lf 46732801155093) (lf 46732801155093)) (lf 104465886920854) (lf 53332690034775) (lf 3408193)) (node (lf 6375612447) (lf 46734143692805) (lf 136905372803273) (lf 3424615)) (node (lf 99517145063587) (lf 647239) (lf 13577312605488510795824) (lf 102264782405656))) (node (node (node (lf 92919001391241) (lf 12483739706) (lf 92919001391241) (lf 92919001391241)) (lf 1450033) (lf 136903762026649) (lf 3457297)) (node (node (lf 1252017190694215698) (lf 15034081376) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 35738356244511) (lf 140202699612319) (lf 3162443)) (node (lf 1318945) (lf 1035941177416278150) (lf 16040943787) (lf 3359091)) (node (lf 127005875298467) (lf 101553901283135817486237712) (lf 203417839091762) (lf 12080873524))) (node (node (node (lf 1433759) (lf 109963645616186) (lf 1433759) (lf 1433759)) (lf 106114751766697) (lf 14967070875) (lf 3178785)) (node (node (lf 1261025489527685128) (lf 138552693194836) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 140200686117023) (lf 123709890961569) (lf 3490133)) (node (lf 88521223381137) (lf 7969930299079227113608) (lf 139104127393965) (lf 3359103)) (node (lf 128104447402121) (lf 5839151123) (lf 208915598884972) (lf 11544100904))) (node (node (node (lf 14027071633) (lf 117660629778496) (lf 14027071633) (lf 14027071633)) (lf 29140480991253) (lf 121510733455517) (lf 3309873)) (node (node (lf 120409073885339) (lf 139653412798566) (lf 120409073885339) (lf 120409073885339)) (lf 1441187619047604256) (lf 195720318058532) (lf 3342687)) (node (lf 11208532131) (lf 6241787981) (lf 140203907735783) (lf 13422878792)) (node (lf 129205167055019) (lf 118761551593620) (lf 140203773386943) (lf 139649252048936)))) (node (node (node (node (lf 1368199) (lf 12080144436) (lf 1368199) (lf 1368199)) (lf 7449468967) (lf 119311441764505) (lf 3178761)) (node (node (lf 117108525703317) (lf 117661166649416) (lf 117108525703317) (lf 117108525703317)) (lf 11585104751532957909018) (lf 69825498701855) (lf 3522881)) (node (lf 6375596055) (lf 97926090784102505085681668) (lf 1117024664621465800) (lf 3359083)) (node (lf 98967590576290) (lf 1695943) (lf 132507192107241) (lf 10201194520))) (node (node (node (lf 756688309946753158) (lf 1491023) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416572945) (lf 136903761928345) (lf 3277079)) (node (node (lf 118209782210711) (lf 16107823216) (lf 118209782210711) (lf 118209782210711)) (lf 69823216705583) (lf 9371950412022486253726) (lf 3293515)) (node (lf 35736342700049) (lf 40136939708425) (lf 68727060930667) (lf 3539315)) (node (lf 8486322024707295297670) (lf 132506252353741) (lf 16712007896) (lf 1278019))) (node (node (node (lf 2214731785) (lf 117660227125306) (lf 2214731785) (lf 2214731785)) (lf 132504104607917) (lf 68725987057755) (lf 3260711)) (node (node (lf 88520954929289) (lf 131955757547606) (lf 88520954929289) (lf 88520954929289)) (lf 140200551866543) (lf 1013431976714698912) (lf 3424599)) (node (lf 123705863938193) (lf 876611) (lf 62129856929895) (lf 3473791)) (node (lf 8560081976655523119240) (lf 51132995624981) (lf 16980476124) (lf 105564391079976))) (node (node (node (lf 1812111379) (lf 16644571200) (lf 1812111379) (lf 1812111379)) (lf 1387137825643986964) (lf 123709890928797) (lf 3473717)) (node (node (lf 121506840682651) (lf 16913465468) (lf 121506840682651) (lf 121506840682651)) (lf 12953567408) (lf 196819494158374) (lf 3473761)) (node (lf 1368227) (lf 7315628109) (lf 140203773485231) (lf 14362402902)) (node (lf 97318390292621) (lf 47834326425623) (lf 140203706269886) (lf 12886310976))))) (node (node (node (node (node (lf 1161964990027153412) (lf 14228488276) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 8707655931444491223180) (lf 1540282755446259734) (lf 3227907)) (node (node (lf 5570256915) (lf 14227767363) (lf 5570256915) (lf 5570256915)) (lf 12148048020) (lf 121510330736797) (lf 3440955)) (node (lf 990879889489084564) (lf 565315) (lf 1071984270166769830) (lf 3391845)) (node (lf 3557072931) (lf 15906480325) (lf 9372022478413690945710) (lf 16912539772))) (node (node (node (lf 40134925950981) (lf 117659824472116) (lf 40134925950981) (lf 40134925950981)) (lf 11745452199) (lf 119311441666201) (lf 3326221)) (node (node (lf 116560313385109) (lf 138551887888456) (lf 116560313385109) (lf 116560313385109)) (lf 12752216234) (lf 105785658228184424664121374) (lf 3342663)) (node (lf 14966595743) (lf 1630279) (lf 7315742763) (lf 3342703)) (node (lf 1324114368627269666) (lf 62127843418185) (lf 8892402629997261095088) (lf 126454038577176))) (node (node (node (lf 95118293082253) (lf 15436529766) (lf 95118293082253) (lf 95118293082253)) (lf 11216124826914795094032) (lf 6376104027) (lf 3490073)) (node (node (lf 13745439023113) (lf 17046683727) (lf 13745439023113) (lf 13745439023113)) (lf 106115691405487) (lf 53332555735073) (lf 3342673)) (node (lf 10625756950164884619280) (lf 1477224663142154248) (lf 8389501005) (lf 3375485)) (node (lf 26940786647049) (lf 132505178546321) (lf 8389615707) (lf 14362574934))) (node (node (node (lf 5436219409) (lf 138550948364346) (lf 5436219409) (lf 5436219409)) (lf 132504104607889) (lf 68725718556749) (lf 3424553)) (node (node (lf 972865490711134356) (lf 131956428636256) (lf 972865490711134356) (lf 972865490711134356)) (lf 9371810785588751483038) (lf 1925283) (lf 3244381)) (node (lf 123708011454609) (lf 1925325) (lf 69826572574767) (lf 11275395112)) (node (lf 58827831861283) (lf 1531270608053633044) (lf 2089087) (lf 116559507521576)))) (node (node (node (node (lf 2483101701) (lf 16107536496) (lf 2483101701) (lf 2483101701)) (lf 1433647) (lf 999917878962077846) (lf 3326211)) (node (node (lf 46732801122323) (lf 16107044931) (lf 46732801122323) (lf 46732801122323)) (lf 12752183462) (lf 9298167940976811278492) (lf 3326271)) (node (lf 2214846491) (lf 46734412161093) (lf 136904835915977) (lf 3539301)) (node (lf 3557072901) (lf 8707854109071898083468) (lf 62129856716849) (lf 11543969816))) (node (node (node (lf 40134926082057) (lf 16644472884) (lf 40134926082057) (lf 40134926082057)) (lf 16040452263) (lf 123709622493337) (lf 3260687)) (node (node (lf 47830433718291) (lf 14362001487) (lf 47830433718291) (lf 47830433718291)) (lf 104466155389082) (lf 123710025162911) (lf 3457353)) (node (lf 12819095703) (lf 12027736550504854511682) (lf 1941739) (lf 3457393)) (node (lf 127005338443943) (lf 62127843385361) (lf 1007699) (lf 139648178307096))) (node (node (node (lf 1302673) (lf 17047142526) (lf 1302673) (lf 1302673)) (lf 106114751783081) (lf 6376087579) (lf 3244315)) (node (node (lf 10330320810210796666888) (lf 126458065109076) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 106115691372703) (lf 1585320401323032608) (lf 3391829)) (node (lf 106113677910169) (lf 128107668906181) (lf 139104396091597) (lf 3473789)) (node (lf 1333091880732508168) (lf 6107603027) (lf 8523833403) (lf 2031772))) (node (node (node (lf 10805715081) (lf 12885549120) (lf 10805715081) (lf 10805715081)) (lf 3959840803) (lf 139103322218715) (lf 3244331)) (node (node (lf 1269787) (lf 131956831289446) (lf 1269787) (lf 1269787)) (lf 1441187619047604256) (lf 23891640356) (lf 3244383)) (node (lf 2885984291) (lf 128657491869900) (lf 110620845065368920025317422) (lf 12483354682)) (node (lf 102815948431523) (lf 120960776315076) (lf 1720444884832075838) (lf 131952670539816)))) (node (node (node (node (lf 4630814725) (lf 12215287860) (lf 4630814725) (lf 4630814725)) (lf 7449485359) (lf 123709622509781) (lf 3482023)) (node (node (lf 46732801122309) (lf 13422420040) (lf 46732801122309) (lf 46732801122309)) (lf 104465886920854) (lf 69825498701915) (lf 3440961)) (node (lf 2080595991) (lf 4899512325) (lf 136905372803241) (lf 3457383)) (node (lf 99517413499043) (lf 778319) (lf 13577312605488510795824) (lf 105563317338136))) (node (node (node (lf 110511187435657) (lf 12886392896) (lf 110511187435657) (lf 110511187435657)) (lf 35737416622121) (lf 136904298930377) (lf 3178773)) (node (node (lf 1252047977422446610) (lf 15435874383) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 69823350956091) (lf 140202699579551) (lf 3195211)) (node (lf 35736342749209) (lf 1035945575865442438) (lf 1925291) (lf 3391859)) (node (lf 127005875364007) (lf 101553901350691461298487312) (lf 16712007896) (lf 1491100))) (node (node (node (lf 1695903) (lf 12482895930) (lf 1695903) (lf 1695903)) (lf 97318390276241) (lf 122060556427418) (lf 3309861)) (node (node (lf 1261025489527668744) (lf 139652204838996) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 105015911309487) (lf 1013431976714764496) (lf 3539285)) (node (lf 106113677893785) (lf 8560262138234951729288) (lf 1135039063399416012) (lf 3383707)) (node (lf 128104984289445) (lf 102157552558725185994768402) (lf 208915598884956) (lf 98967321215016))) (node (node (node (lf 14027202705) (lf 123158187999296) (lf 14027202705) (lf 14027202705)) (lf 169328347856932) (lf 139103053766813) (lf 3375413)) (node (node (lf 119857371906203) (lf 16644964464) (lf 119857371906203) (lf 119857371906203)) (lf 1441187619047604256) (lf 1892455) (lf 3375457)) (node (lf 11476967587) (lf 7315529805) (lf 132507192058031) (lf 1105999)) (node (lf 129205167022243) (lf 120960574849172) (lf 17114710238) (lf 12081004596)))) (node (node (node (node (lf 1630343) (lf 109963242962996) (lf 1630343) (lf 1630343)) (lf 7449600047) (lf 123709622509769) (lf 3211529)) (node (node (lf 117110136316053) (lf 123158724870216) (lf 117110136316053) (lf 117110136316053)) (lf 11585104751532957843482) (lf 69825364451415) (lf 3547567)) (node (lf 6375858207) (lf 117111747322053) (lf 1080992019110232232) (lf 3391851)) (node (lf 1368103) (lf 1827023) (lf 132507192074417) (lf 13892780056))) (node (node (node (lf 900803498022609030) (lf 1695926) (lf 900803498022609030) (lf 900803498022609030)) (lf 62126769446953) (lf 9150593986187843240136) (lf 3375385)) (node (node (lf 819742003801809030) (lf 2031695) (lf 819742003801809030) (lf 819742003801809030)) (lf 69823216705567) (lf 1843297) (lf 3342667)) (node (lf 53328528744465) (lf 44535120437257) (lf 8389501035) (lf 3252619)) (node (lf 1384489) (lf 123709085556881) (lf 16712007896) (lf 13423050824))) (node (node (node (lf 3288473609) (lf 123157785346106) (lf 3288473609) (lf 3288473609)) (lf 132503030833297) (lf 68725718605909) (lf 3309863)) (node (node (lf 119307817394327) (lf 16644751446) (lf 119307817394327) (lf 119307817394327)) (lf 140200551866527) (lf 1013431976446263456) (lf 3473751)) (node (lf 123708011454621) (lf 876635) (lf 69826572574827) (lf 3506559)) (node (lf 1044928033423917192) (lf 46734814781461) (lf 2072812) (lf 11274838056))) (node (node (node (lf 3422724115) (lf 138551351017536) (lf 3422724115) (lf 3422724115)) (lf 169328347742228) (lf 139103322218701) (lf 3506485)) (node (node (lf 121506572230805) (lf 17047683198) (lf 121506572230805) (lf 121506572230805)) (lf 12953567392) (lf 1612349146650951718) (lf 3490145)) (node (lf 1400995) (lf 14027432133) (lf 140203773452463) (lf 15033491552)) (node (lf 130303739125901) (lf 52232641372183) (lf 140203706269886) (lf 1409091))))) (node (node (node (node (node (lf 1335431) (lf 14362706006) (lf 1335431) (lf 1335431)) (lf 1062946280693907596) (lf 122610110881943) (lf 3252619)) (node (node (lf 1220629) (lf 14362001475) (lf 1220629) (lf 1220629)) (lf 12148048020) (lf 139103053717661) (lf 3506491)) (node (lf 990879889489084556) (lf 581699) (lf 136905372803303) (lf 3424613)) (node (lf 29139809902597) (lf 13758931085) (lf 1974385) (lf 17046757502))) (node (node (node (lf 22541666230281) (lf 123157382692916) (lf 22541666230281) (lf 22541666230281)) (lf 12819226795) (lf 136903762043033) (lf 3162383)) (node (node (lf 116560313417877) (lf 139651399532616) (lf 116560313417877) (lf 116560313417877)) (lf 12752216218) (lf 123710025195735) (lf 3375433)) (node (lf 10671579287) (lf 56630687899719) (lf 7449960491) (lf 3375473)) (node (lf 100616656707747) (lf 62128917192781) (lf 1085498367919390896) (lf 131951596797976))) (node (node (node (lf 112710479126669) (lf 16107618416) (lf 112710479126669) (lf 112710479126669)) (lf 97318524526761) (lf 6241869907) (lf 3522841)) (node (node (lf 18143619768329) (lf 17047347326) (lf 18143619768329) (lf 18143619768329)) (lf 106115691405471) (lf 1585320401457348688) (lf 3227987)) (node (lf 88521357631641) (lf 1477224663142137864) (lf 139104396091627) (lf 3391869)) (node (lf 1333091880732508196) (lf 132506252353681) (lf 8389615675) (lf 15033663584))) (node (node (node (lf 82209907429036952849055752) (lf 139650460008506) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3959857203) (lf 12839366271999406669900) (lf 3457321)) (node (node (lf 972861642219094152) (lf 16644833376) (lf 972861642219094152) (lf 972861642219094152)) (lf 9371806279240076607646) (lf 15705358498) (lf 3277149)) (node (lf 8265006124671624741008) (lf 1794255) (lf 69826438324327) (lf 1409159)) (node (lf 1342130966160039970) (lf 12544200348022960848916) (lf 69827243663455) (lf 117659019165736)))) (node (node (node (node (lf 4630585349) (lf 2031788) (lf 4630585349) (lf 4630585349)) (lf 3288719403) (lf 122060287959190) (lf 3350935)) (node (node (lf 29138736029701) (lf 2031683) (lf 29138736029701) (lf 29138736029701)) (lf 12752183446) (lf 9298154428528259072156) (lf 3350935)) (node (lf 2214846487) (lf 5167980613) (lf 136904835915945) (lf 3359079)) (node (lf 10773132748219717271556) (lf 1695823) (lf 1657386792662171728) (lf 98966247473176))) (node (node (node (lf 9740061028098951421956) (lf 138550545711156) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 16040583343) (lf 136903762026697) (lf 3293455)) (node (node (lf 47830836387863) (lf 14362992726) (lf 47830836387863) (lf 47830836387863)) (lf 1564735) (lf 140202833862815) (lf 3490121)) (node (lf 14966579351) (lf 127008023060679) (lf 15906726059) (lf 3482023)) (node (lf 127005875314855) (lf 62128917192721) (lf 1007667) (lf 11275567144))) (node (node (node (lf 1433745) (lf 105565599039546) (lf 1433745) (lf 1433745)) (lf 132503030849705) (lf 14967087323) (lf 3277083)) (node (node (lf 1261025489527685140) (lf 131955623329876) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 140200686117047) (lf 123710025179345) (lf 3424597)) (node (lf 123705863954585) (lf 128107132035209) (lf 139104396091565) (lf 3506557)) (node (lf 1333091880732491784) (lf 5704933395) (lf 2072701) (lf 16912711804))) (node (node (node (lf 11879456905) (lf 13893107776) (lf 11879456905) (lf 11879456905)) (lf 3959840787) (lf 123709890977949) (lf 3309867)) (node (node (lf 1270064574955216914) (lf 16644882534) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 175926223028272) (lf 23891312676) (lf 3277151)) (node (lf 2886000675) (lf 1679437) (lf 110621361578709332567638062) (lf 12886007872)) (node (lf 129205167038635) (lf 990910679573102740) (lf 1720444884831944766) (lf 16644374568)))) (node (node (node (node (lf 1122439) (lf 102266661453876) (lf 1122439) (lf 1122439)) (lf 7449468971) (lf 119311441764553) (lf 3514795)) (node (node (lf 10182981044251920580612) (lf 13893173320) (lf 10182981044251920580612) (lf 10182981044251920580612)) (lf 1531963) (lf 69825498701911) (lf 3473729)) (node (lf 6375596059) (lf 5704884293) (lf 132506789159081) (lf 3506535)) (node (lf 99517413531813) (lf 909391) (lf 1657386792661942320) (lf 10201096216))) (node (node (node (lf 110512261177481) (lf 1491011) (lf 110512261177481) (lf 110512261177481)) (lf 62125695688745) (lf 123709622395033) (lf 3211543)) (node (node (lf 100615985504407) (lf 15436734566) (lf 100615985504407) (lf 100615985504407)) (lf 69823350956079) (lf 8265145767599913156766) (lf 3244363)) (node (lf 53328528793625) (lf 1646665) (lf 1941613) (lf 3424627)) (node (lf 6715398561535624495238) (lf 123709085556937) (lf 2040040) (lf 12483526714))) (node (node (node (lf 927837191354318982) (lf 13893058618) (lf 927837191354318982) (lf 927837191354318982)) (lf 132503030833321) (lf 1810525) (lf 3211559)) (node (node (lf 84122774184073) (lf 123159664394326) (lf 84122774184073) (lf 84122774184073)) (lf 105015911309471) (lf 8302034753247350751392) (lf 3359063)) (node (lf 123705863938201) (lf 8560262142083443769480) (lf 1080994218401956012) (lf 3408255)) (node (lf 792726454291169416) (lf 1744981) (lf 1711436586065690716) (lf 12215189544))) (node (node (node (lf 7674638256168252833928) (lf 126456722931776) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 169328347856916) (lf 123709890928845) (lf 3391797)) (node (node (lf 119859250970779) (lf 138554572243056) (lf 119859250970779) (lf 119859250970779)) (lf 175926222913568) (lf 196819964190790) (lf 3408225)) (node (lf 1351843) (lf 6241755205) (lf 140203907735727) (lf 1695879)) (node (lf 1053937981860438178) (lf 1761367) (lf 17114710206) (lf 1491116)))) (node (node (node (node (lf 1122313) (lf 12080242740) (lf 1122313) (lf 1122313)) (lf 11879702699) (lf 136904298930391) (lf 3227913)) (node (node (lf 117110136348821) (lf 126457259802696) (lf 117110136348821) (lf 117110136348821)) (lf 11585104749883086422042) (lf 52232909938719) (lf 3178821)) (node (lf 10805829787) (lf 13691846853) (lf 1117020816129196200) (lf 3211631)) (node (lf 56627600613411) (lf 1958095) (lf 132506789224625) (lf 116558433779736))) (node (node (node (lf 900812294115631238) (lf 14228570196) (lf 900812294115631238) (lf 900812294115631238)) (lf 62125695639569) (lf 8265118743802991411352) (lf 3408153)) (node (node (lf 963857191877664902) (lf 2031823) (lf 963857191877664902) (lf 963857191877664902)) (lf 11732417495893935505438) (lf 53332690051153) (lf 3178833)) (node (lf 53330676293657) (lf 1477224663142154308) (lf 8389533805) (lf 3449251)) (node (lf 26940786663461) (lf 132505178579089) (lf 16712007896) (lf 1278031))) (node (node (node (lf 5435957257) (lf 126456320278586) (lf 5435957257) (lf 5435957257)) (lf 106114751733905) (lf 53332555767885) (lf 3326247)) (node (node (lf 119307280507017) (lf 138552827412566) (lf 119307280507017) (lf 119307280507017)) (lf 140200551833775) (lf 1013430876934635680) (lf 3490135)) (node (lf 106113677861009) (lf 12175328519692063703106) (lf 62129856929839) (lf 3539327)) (node (lf 1044931881915957384) (lf 51132995510293) (lf 2072796) (lf 109962437656616))) (node (node (node (lf 5570207763) (lf 139650862661696) (lf 5570207763) (lf 5570207763)) (lf 12148048020) (lf 123709890863261) (lf 3522869)) (node (node (lf 121506840682645) (lf 139654889193596) (lf 121506840682645) (lf 121506840682645)) (lf 106115624206496) (lf 15638257831) (lf 3514795)) (node (lf 1351717) (lf 14832771277) (lf 9372026984762366017742) (lf 15436144742)) (node (lf 130304007577765) (lf 1540282755446358086) (lf 3162371) (lf 13423181896))))) (node (node (node (node (node (lf 1327238) (lf 15033794656) (lf 1327238) (lf 1327238)) (lf 1062944631225090188) (lf 119311441649815) (lf 3285391)) (node (node (lf 29138736029715) (lf 15033172035) (lf 29138736029715) (lf 29138736029715)) (lf 105015642742935) (lf 139103053652125) (lf 3522875)) (node (lf 990878240020267148) (lf 680003) (lf 132506789404873) (lf 3457381)) (node (lf 3557105701) (lf 15906611405) (lf 62129856946257) (lf 10470227992))) (node (node (node (lf 40133852274697) (lf 126455917625396) (lf 40133852274697) (lf 40133852274697)) (lf 16040452267) (lf 123709622493385) (lf 3211535)) (node (node (lf 1237015) (lf 14227767375) (lf 1237015) (lf 1237015)) (lf 104466155389082) (lf 140202833862875) (lf 3408201)) (node (lf 12819095707) (lf 12027664488512367419458) (lf 13355992209000642732074) (lf 3408241)) (node (lf 127004935774371) (lf 62128917192777) (lf 1085498367650955440) (lf 16644243480))) (node (node (node (lf 112711552966797) (lf 2031798) (lf 112711552966797) (lf 112711552966797)) (lf 106114751783085) (lf 6241869851) (lf 3162395)) (node (node (lf 18143619751945) (lf 117661971955796) (lf 18143619751945) (lf 18143619751945)) (lf 140200686117051) (lf 1585320401457348640) (lf 3277139)) (node (lf 106113677910173) (lf 110514274869385) (lf 132507057873069) (lf 3416479)) (node (lf 10920688686960707141640) (lf 8265082710607389065360) (lf 8523833451) (lf 15436316774))) (node (node (node (lf 10805715085) (lf 12885450816) (lf 10805715085) (lf 10805715085)) (lf 3557187619) (lf 12839492372788973043788) (lf 3522857)) (node (node (lf 972865490711134344) (lf 138553498501216) (lf 972865490711134344) (lf 972865490711134344)) (lf 1581121) (lf 7315431461) (lf 3342685)) (node (lf 1335331) (lf 1925327) (lf 69826438324271) (lf 12080701492)) (node (lf 102816082665643) (lf 1531274456545656852) (lf 69826438225983) (lf 123156577386536)))) (node (node (node (node (lf 2483200005) (lf 16912842876) (lf 2483200005) (lf 2483200005)) (lf 3288719399) (lf 118761685827734) (lf 3416479)) (node (node (lf 46730922074117) (lf 16912449603) (lf 46730922074117) (lf 46730922074117)) (lf 12282282134) (lf 1826911) (lf 3375425)) (node (lf 4228128799) (lf 5704851525) (lf 128108608430249) (lf 3408231)) (node (lf 95119098552483) (lf 663631) (lf 1657386792662171696) (lf 12215058456))) (node (node (node (lf 9740205152083120300036) (lf 139650057355316) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 8781505959783715651750) (lf 119311307448473) (lf 3326223)) (node (node (lf 47830836371475) (lf 15033172047) (lf 47830836371475) (lf 47830836371475)) (lf 35738356244527) (lf 140202699612375) (lf 3539273)) (node (lf 14966841503) (lf 963883583378350214) (lf 1958123) (lf 3539313)) (node (lf 100617059360931) (lf 101553310987325458780586000) (lf 679987) (lf 1409180))) (node (node (node (lf 1695889) (lf 12482797626) (lf 1695889) (lf 1695889)) (lf 132504104607919) (lf 14832853147) (lf 3326235)) (node (node (lf 1261021641035644936) (lf 16644735060) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 140200686117039) (lf 123710025179297) (lf 3473749)) (node (lf 123708011454623) (lf 8560262142083443769540) (lf 132507057627309) (lf 3539325)) (node (lf 92919941079177) (lf 6107619411) (lf 1711436586065690716) (lf 17046929534))) (node (node (node (lf 11879587985) (lf 116561118134336) (lf 11879587985) (lf 11879587985)) (lf 1482805) (lf 139103053766869) (lf 3178801)) (node (node (lf 102815008792731) (lf 138553901154406) (lf 102815008792731) (lf 102815008792731)) (lf 175926223028256) (lf 195720318058532) (lf 3318163)) (node (lf 3422871587) (lf 5436448837) (lf 140203907735787) (lf 1105987)) (node (lf 102816082649251) (lf 120960776315028) (lf 1720444884026638398) (lf 138549740404776)))) (node (node (node (node (lf 1237127) (lf 105565196386356) (lf 1237127) (lf 1237127)) (lf 4228243495) (lf 136903762043093) (lf 3547567)) (node (node (lf 99516339658901) (lf 116561655005256) (lf 99516339658901) (lf 99516339658901)) (lf 11585104751532957909034) (lf 53332690001951) (lf 3506497)) (node (lf 4228112407) (lf 5704818693) (lf 136904835670185) (lf 3539303)) (node (lf 98967322140834) (lf 1712335) (lf 1657386792527724592) (lf 109961363914776))) (node (node (node (lf 110512261243017) (lf 13423263816) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446959) (lf 136904298930329) (lf 3227927)) (node (node (lf 118209782161559) (lf 16107044943) (lf 118209782161559) (lf 118209782161559)) (lf 69823350956063) (lf 9371954918371161129118) (lf 3260747)) (node (lf 53330676293663) (lf 44535120453701) (lf 7584194667) (lf 3506547)) (node (lf 8486285992611741450374) (lf 132505178579145) (lf 2040024) (lf 12886179904))) (node (node (node (lf 1187857) (lf 116560715481146) (lf 1187857) (lf 1187857)) (lf 106114751766673) (lf 53332555817045) (lf 3227943)) (node (node (lf 119307280507029) (lf 126458199326806) (lf 119307280507029) (lf 119307280507029)) (lf 140200551866551) (lf 1013431976714764448) (lf 3408215)) (node (lf 106113677893777) (lf 8560262142083443753096) (lf 1957999) (lf 3441023)) (node (lf 1044931881915957412) (lf 51132995625029) (lf 208915598770268) (lf 102265856147496))) (node (node (node (lf 1543675923) (lf 131954281152576) (lf 1543675923) (lf 1543675923)) (lf 1387137825643986964) (lf 139103322218709) (lf 3424565)) (node (node (lf 88521223397517) (lf 139654083887216) (lf 88521223397517) (lf 88521223397517)) (lf 106115624206496) (lf 196819964190758) (lf 3440993)) (node (lf 11476983971) (lf 7315497029) (lf 140203773485287) (lf 14228185172)) (node (lf 1053944579064422562) (lf 52232641470487) (lf 17114579134) (lf 12483657786)))) (node (node (node (node (lf 22541666164741) (lf 13893009460) (lf 22541666164741) (lf 22541666164741)) (lf 12819243183) (lf 123709622509721) (lf 3293449)) (node (node (lf 98966516727957) (lf 131954818023496) (lf 98966516727957) (lf 98966516727957)) (lf 94905178124557991190806554) (lf 69825364418591) (lf 3211591)) (node (lf 10805829783) (lf 14228717765) (lf 1925227) (lf 3285391)) (node (lf 56628003282983) (lf 1712209) (lf 1085498367919587536) (lf 117657945423896))) (node (node (node (lf 900812294652502150) (lf 14362787926) (lf 900812294652502150) (lf 900812294652502150)) (lf 62126769446929) (lf 9150562459341049888920) (lf 3424537)) (node (node (lf 1253401) (lf 16912449615) (lf 1253401) (lf 1253401)) (lf 11732696719070832476190) (lf 53332690051105) (lf 3211601)) (node (lf 53330676293649) (lf 12101424440460528091144) (lf 7584194637) (lf 3187075)) (node (lf 22542605918217) (lf 132506252353737) (lf 8523849851) (lf 1695900))) (node (node (node (lf 3288604689) (lf 131953878499386) (lf 3288604689) (lf 3288604689)) (lf 132504104607913) (lf 68725987057749) (lf 3375401)) (node (node (lf 720660063086346376) (lf 139652339056726) (lf 720660063086346376) (lf 720660063086346376)) (lf 140200551833759) (lf 1925351) (lf 3539287)) (node (lf 123705863905425) (lf 1695949) (lf 69826572574823) (lf 10201653272)) (node (lf 1044931881915941000) (lf 1531274456545771588) (lf 16980476124) (lf 11274936360))) (node (node (node (lf 1812127763) (lf 13422362691) (lf 1812127763) (lf 1812127763)) (lf 1482916) (lf 139103322218653) (lf 3359035)) (node (lf 121506840682637) (lf 106115624206496) (lf 131407277777095) (lf 3539297)) (node (lf 29139809902627) (lf 15906513101) (lf 8855513644349823500462) (lf 16107233392)) (node (lf 792728653582860428) (lf 1540282755446358038) (lf 3187075) (lf 1409103))))))
set_option maxRecDepth 524288 in
private def p2287717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2c1e0238206960b10cc2db460f8c1e1a42581c4390b6d184e30986649603012435e873f0c491c0e0d6828a8c1f183c3814aff925a0732331c73d0cc52bf60538a4a95f7265c2654af9839a0bcc496c92d0cc52bde1d3813d068a0bcc57ac92d0d512bce1d384ca8d6b1ad41ae49e193c22b7a578c6650e5a1902577c9f30cc12bb605b840e95d70c3c2784ae9803a0732573c13d01992b9621285b895c708ec17a4ae1861e27aa56fc30f07cd2b76156828a95b710942db4ad98056034a56bc4370b6d2b5605b828c95a702441f140d981b20752372c1a505151ade372860786ba181c35b4ad1814e287a567c19b09f12b36023820895971bf43214ac9851e0a2c05382ad158f03341758ac5925a18fa4b3c14d12cd2b0e1d38342958302dc1474abf809a095c17282fe8e071c0c27549898b5a262255ec13d1332174255dc09104f51b563a986d495730b041524ab782ba097417f42bf80920afc55ac62b0e3e1a22559c1230c6701bc02a4095800602542fe873f0c652ac62528408955f129c2f94aad82620bba3a8c7510ea619ca126c24d00a92aae27080069553098c1278054954f0b3c2fa4aa58a8a2a8e2a5836a8d630cb4204422180de088402a45ff8bfe1ac41ae4aa18abe12542f74a9f8e82180254ec23f075a165a54dc5bf0ba12a664a285d0952f1cf43a44a958a4213a2549c12908a212da548c3c907fd2a3e1a0805d06792a3604882750b5e0f8a545c5cb052d2a262d685ec950f16b42768a85924a09ca541c18710552a063a486cd8e7a1b3253fc25114c129f60f582a294f716b42e94a7994d6015453bc0ef05aa0a92535c1e714d529d611481dc94e7157c2c64a71865a1042537c5170b6929b6359835c9477027451d4a6b85a60a8a534c5350bb1299e30786cb07c509e6132827894cb0b6416d805494c712a42fb4a61831e075252fc0ef055129760f582a894b7026451d4a5983de0a8a162c2c30589295e24a85ec94ab091402a4a53812e0a02528c2d905451c160d482d305111846308870509d9293e28885b2949b11fc2ee4a4b855a0a321dac3b509b9267e3e6899f0f5d29264c38742948f0b3c1688054948b07740b881de9487117c26549b193621c32520c2c1051928fe4b483e2947b0b5c1464a3b890a0fba51cc4e306d528de4b48278946b13b4519c7070c2619e413d4a31832609fa517c535145b11542ec4a2b84aa15342d44a2984aa077a513c38307021762512c5710be9288e2a685d8944309ec4c7c98f0ce9287e196840e931f183c4c74a1d8b8a174a50dc5ab0ba52866166828c942f1bd42644a158e5a1d2a509c42d0b71284616685f4941f069400342c5858a0152506c7070e5a1b3a505c019000d27fe0d489fe94131bf43a64a07843e281609080549407001c500c1a5051d27fe164828893fb092c0d481dc93f7184c33c49f9872e0e641aa49f7849601524fac72713e71d1c381419983be07740b8819893e3064413f49ef858e0a921bdc43913a50d4e1aa835306f60c824f6c6110ded27ae1e483e293d315342ed49e78c6a27963a086488eff1dfc00349e38f02001a4f0c4cb1323264436549df88aa0fba4eec767000d276e33c89d98c261c1c27649d7921e1a423b2c765000d27563a0866893a7145c2de49d1887216f24e7c3bf06a910be21c842f119d27363bb88a900a9272e3b6800693931cf438249c78ed6001a4e2c6110d9a0f9a277c6110e0a13ba4e1c4390846236a32cc71f0cb126264c482ec938317a44dfc9870de526f60ba8284937704a407949b987020c724dbc4170b6d0fa61f485dc936b05d413f49b382e2001a4d8c7530e4926be2ac89ad80920d7431387410d6526ae1b4848a93530a2c147812b0179269e34c82f4934b0c241f849a38852268623c83ee933f176c2ee8549123d267624285dc9337123c2fb4999927a0bd24cbc6970df71bf437d4995886216e24c9c4c70e8b1d144c8c7470de9263e34882f4931b24ec393498b930e1c924c4c5eb12e725cc3a847118e7a1c424c3c7530ea126160bd800693070ab427e828a93031c3427b497f8abe163a4bec4850bc125ee1ff89798eae25de39e86d892eb14d42ed49738ea61a3a33ec6170cf925c633a896f8e8e18f24b6c2cd0bed25ae2d885d30e621d4c3a149698c2a19ea4b3c15f00a9259639885b092c7012401786250e7e18624b0c09d0509257e0cd84f692bb07ac003495b80860822317c6a30c1b0124306862e92b3010c03a495782ee06e24aac25905f9254e042828092a309944a7c18704e525361e485b09297109444c4949827a0bba4a3c2650baa09d44a2c9150e91185630a86d09287099413a41f7841208140b981f6928304f4177893f8ba624f6348893b8e8e1d1249cc4310b6d24de1e284d8926b1c04499c7530e1924c60ba84e4925f144c2da492d8e7a1a4a495c003009218043a086268c0b000c301c6050c0524a6139892789d6249633c89238e5a1c1a490c26504e51a6630b8698923f11bc240836a923b1d1c365491b810a0a1248cc00306ba180c39d86b4922f0da424649158c2219da489c5c50ba124461e282610b4d182e001860d0c15243e3a38674921b0124121866f8c4a1cfc337490b832a09fa18fc31f071524260ac814900a9241e0c88006920b214442b8903861e0f7a480c173000d23fe239848706d5) (ReplayFast.packedGroup 6 0x1c6248dc17d12352fee51889e295a32b440664bf996ca131a561c02b15852fde2258602967318fc59c4bf58b2e198c3944bf3872218bc1954bf1958a034a5f7c5050b652fb63ef87db12552fae1e284dc97d308dc29c89ac97cf18343784be5831e0694147828b016a0b4c02a803104a607525b5c2c105ee2dac3374be384a20bda5f0c2d705552f7e01983c300e92e3e13382690c0929b61c3838307e5267e07782d5054d255e16b82a28543091c12b82a08ef314f43f542a1858a0a8402a4777830e1eb23b8c1eb0e751dbe0f381eb0d1a01523b0c6050a861ad23afc2050a8e0daa3a9c7bf133d1d1e3bd80068e831e0c003473f8ebe001a39ec769000d1cee3bb80068e731de400347378ec2001a39ac785000d1cce3b180068e5b1dc4003472b8eea0daa38dc773000d1c6600d80068dfb1dbc00346ef8032255a199c39906650cbe1cc832e86630e64198468d8eea001a195c39106550ca61c88328864f0e44193432b860a0caa194c30506510c9e18283268d171a34345465d8d1a1972327c68d0c9d188e346862286bb1bbc1ae40498dde0122001c6ef0005187e377861e87a71cec1e946578e76195a31bc73b0c6d1a8639d86a08d371d0453646018e821802312c73f0c49191e39f86468ccf1a6c33346b98e7a1ae2354c73d0d5118c63a386308c5b1d1c31646818e8e1a0236ec6fd0db91ab637e86ac80cb1cb403247138e5a1caa363c72d0e251aae39686aa8a4f1d4c29345b18e6e16c2362c7390b611ae639a85b08c631ccc2d845278e32149a316c71b0a4d0f4e36283d28c531b1c1e9435d8d720d72032c63100c9012631680488c4b189402446098c520122001c609000528265048b8e957f012c55f46b3872a1aca1e9c30707a515b61ca856c87630e3c1d8456b872a15aa250c3930941128e1c984a286330c0c18c43af871e0eba1d9c38f07652f7616b85fa84430e741104ab387362aca01ec015007900e600a80388077005401d43c7872e0f1a05ec017017902ee00b80ba92af088c4ab41b7803206da2bfc39d0afd06d600c81b4837300640dc44b7873612da2bec39d0af916061ce858089730e6c25c44b5873612d22c1c39d0b0500fe00a803e96c7089c5b14a9387362a4a5edc4a909ad2a7e16682fe8c5718ac024463580062a7c31a4bd9821e131a5ebc45f0ba52f561348267030a181238fc5eb0b1e08d42f4858f023608f438f82bc97a702444a146018c02000a5e8c6810e8e1d52503c30f06811a1e34d86868cff1d4c33f406f80de281a5e7c4a70bed2f3625483bf0836134a5e5c37f00e92f2612d824900a92f1e076829c978b250c5e1c67312cb1d4c4b24959811624aa38ec175000d192e01989588c0703b400186030c951ace1ae856b0d661d0438e4669891e1022324c7410c9219a4076800103c92f0605c828c96fb11342fb4b21964209d258fcb1f0ba51db63b68b7c8e1b1d4c38684f4977f056c17d440b816e102a5dec055152f005c00c82888cef2a5c33b4bbb8ade17d25dcc1870f112ede29485f4976b07fc29a8bb382fa13aa5d8c2c705452ebe24f849b13592eb65d68048866f131419b83fc828301240a08bad8c4a1cfc32842e5809a012c1724bab8aee17d25d4c5570b292e9e1cd839709b52e962af84f6974716fc2e9448d86be0d942464ab58bfe1a7238fcab5009118ae38f862a952f2a5c50e4ba190b6219424a885892b30f0c4ac4b9f84b20c024a6c54f0b491cc63a9873112992e7616382fc93031d4c4c04b9b8ade151c2d241ed83da0a8a5ccc2770cca07125cbc3db09d92e561e483e097270e741cc850297231df40034b698b7e2da25c7c5a70b520e1c294836a971b11342044b8b814e0ffa1bec38106fa0d3a5c4c0a705212e1e16582c900a92e16184834e966f2cdc4944b838032006c2814b81895210225bfc25d13ed2df6507828a96f70b7416f805496f302dc073491786c6245a504c39d072e169a368c6d11412175a5bbc5d30b560f7a5bac3c908012dce1468b71802e001a5b7c3a70b2d2db614581a900aa2dae05a828c96d319dc54b85d296cf0b5c2fb4b65814e123c2064b638a6207d25b0c18f03d607fa01ac03503b92d7e1e7849107f92d763a485ce96b716fc2f64b598086054408445fd8e7e17f40014b57814e100230ec73b0c392d5621c8517006e0d5a5a9c32513db0cf41fe86d50d491b664f686d896a3094417c4b4f92661d0a5a6c9330cbd2d2e13a8b4992d20f822dec5130b791aee35d835c92df1d2450e46758122117c069896f0ce92d1e0cd8292968b034456282f496872bbc2754b41830e073259fc0d30c87190c37e867b04e92cf61d48342940b0a3c146822914092cee5968a810ba52ce637b84ca966f16b459ac5d516671c1c2754b3187920c3c1f18b2f941a13a2596c45f07c12cae2888b29886616ea593c5ab07c11b2e36583410e8e1a9a592c30f09d119d633a86cb164709dc590c5af07c127ee24784108ccb27ec3324b1f95020f8258ec41d0b6d2c6e0ce84f8963327242744b178ba226342cb49a9834a26a2150c0ef05412c5619284f88cdf095c12380548483090433780489627174450ac4e90e0f285438346458a7a174231fc73d0c7d185e30b86448c4f189c0244b11921e1a9a4b8c97101a52c3e19284f4961b02741404b0b825203d2584c50b0b65)) (q (ReplayFast.packedGroup 6 0x14fc29b84e70d76182c1e6808907c52c0658083ae9a37138c3a04d1991820daa68bc48f0bd934561598d1384760bb2688c8a906d5343e0c38aba9a1b322c2a588769a170ee426c4d098a9a154445c836a9a0f0efc26c4d05814e0a32681c5571a0328444094cff855a17d267ec48f0be533ee5c786b499f306042754cf784ce09a40c28cf6968f0ab45a34cf78c0a31da67ac0250272034a61ac597186a0eb43134cf382e20a2a136c26d079a18c22aec6010c0a189c2ae86b499e3115c2634cef82fa0a12676c38f072a1652675c37106de0f9a674c235042e086c0e284e70b1d339e35d860b04d62592672c38f07261322671c67f053933861d2845d09890dd61f0837507c5337e32a81a299bb05c41474cdb860e0c0c1f14cd982660ac41774cd784660abc1764cd5826604640664cd38796110c1f04cd18cfa2f4a667c6350165333608781110bd9332e1ca83930bd133261838964993f172c24c8c9e998f06045cb8964986b165c2c783a5186933162e582b90ac617aa661cca709da0c5434d40cb819617743f74cc18fc20daa65fc6c709e932f635c8756990302446404cbb8fa232e6518873298db14fc35a4ad1856631120e3c18b09d9032e2ee884911a21ea443188f9038e23d4568882d019621ec56488a3005616d42db850511de0c3c65c88e7083a237419283410d4a1abc353893318da27cc27c81bd09d932e645f888f12a604f4187802b01a618f43208acb123a27cc355869707c6309c1a282f505de0f340c08189075208cc158892a996f31ac261c97305dd032e3c188c112a616d42db85110a0a228c4778c0f061e00ac276870b0e12185c3568615068a0d041f3832511ba107447384c30196029c1468301196b0b2c5544ad195a223d257ec16d05392b465e986791246061c61388a3159314442da41c79092218c3d488d115a216dc0e3887b04762bf4451802b18da1b4c5644bff847604f45ff82f495932b2418788e7083a23741e4895307c52bf62198cb4838f23443d48afd038e23f4626c2cd05f52bf61188300838f254c2db85b50b96303c57e88e70866107445188dd00560c3c1e483e30d921b4c36789870cce1aac49181c7068a2bac0cd858705160ab42f54afd989a172c45f888f0a16108447788dd0abe0f2424a8afd0bd21b24380875507c6328c6538631062a0c5c135826d123132d64738ac990f6254c11d813d05ea1a4c3318ac90336303c0e249e1874e2782659c80f03261d02626c8a3005631325ccc1710e812bf624a86d5130e2a4457e8b98981f05f413f4b998b96311452b88ef181e2372568c84910c61ea4468882d01222b4443d823b1286263c3398679121e04f436a86130d220bb41598b989963072c5c480ce973323f447381871682306c06288a30866135c24784a915222372568c2650f52024456888fd059a0bfc1188187173231fe0cd828a95a32f4c33c89230ce6261c63f8231046a08f417f82ad188a23bc0c38ad1184e228c656c433161131fe5e986790c2631fc473818718362c144514c7f89760994048867b0cf219f45658613183a2d040c38ad1195a00ac5cc88dd1146067c60788ee95a3239c1328091117e223c0c382770cf619e433e8acb0c2a248c6568ca309da309c65388dd062a0c5c45186b50d76108463f860d11de04d45684cad8b9632b2657c657034532b61e486c49957157c2f44ca98992162c2f74ca78a6e13aa652c0a70199328e1e5845707c132862ad85370b1d327e15d85ec993b0c241c54c9b9316163a64cc4e113c5325e11d813d05ea3256348890f12a12ad655a8318992713b438587090cfa185413b85af15a503d607a8100992319e44918c26991f0c0417d82cb0cdd101e203828e991b243c13d4c8b90da0daa644c85f0a222142640c94305663202643c5d9190b14d4641c18709d5199633281cc931f263c4a14c8193ae0bba627cc4f081d31fe2af8c7a9713066c5c44bf997f2033263ec68f130e17ba63dc6a1171e0c9c13b8c7989ea1b1c33c4c77856a0adc3044c75876217fc35e4c7398921982625cc4b068131c64f986a693b327643674c6f8e2e13d2636c6670c2e319a635c5cb0566295a634c81f06d5319e0e681cb02fa066c141828f010a029c0674c658a5215fa631c19b18c30a2c147812b0179317e279851a98bb04f43e24c5b90760daa62cc23b027a2ffc1794c5787fe315636a863a98a705c40db4c5193ea163a627c0b9096e1022626c3a7061e0d14625c6a7189327cc2764c478b96295a622c5cb18652ffe34b86fb0d261aa431f8bfe98870c242764c418cf2248c534ca6909d530fe2f4897907f930f622b845d0d7530ee2e582b305da25cc6194959827e05fc0c2895898732ee44904c378742307a57dcafb05e130d62ad869a9867157c2f54c318c121a841944c2f8a223032616c6a90e5130ae0cd81c89853061c613c30f09d93096354875698471904389859698430124315866d0c9a0794076829e983f124c24c89ac983b009409d80d2983700ac0e64aa390022a8c4054c19879a0f82588c27716220d1260bc6670d5d305660480d2982710742d94c11812209d2607c50b181b10842d94c0b91de13843a04af7805608ec57b4c098d561902603ca310efd30161d289ac980703d40824c018a0a16d25ffc13d00560e9c56c834507ba132a5fec33109c2) (ReplayFast.packedGroup 6 0x37f63868700990f1154643491f923e217c4f487f6992714444e8491f9c1a216c6fe87d71c8221441d38e470b6e217448f87911272109442b8859061e0c941e4833d16a61a9c71a8e48923f37f43eb87f7123e242c40a491f8fee324c48f88569c97132437986ff0daa19f41fe85af04e939266fe87d71c8e1614706885b091e12547244c9399262134706885b027a390442883a7061e373437a8e390995190e32180cc9c9321942f985f70bb214a470d4e478a1a16d2722c5f30bea123c15684c91c87265c1794e419bfa29bc3eb4e3f874e165271ec9d704e938ee23785dc9c5f10b45844e29870e1772712c72713e62c926fec9750b6a324c426823b1c1a216c6fe87910b6e24e421c842510ae214442c83a70b2e177439384551c4937f6649884d0476383442d813d1bfa2144285885d1bf6163c2ab855f10ca17d41568df90d2227cc7174dfd827a08ec1d38dfc9bf304f41794c939926247c3fb4d83936213d2649cc931c1a37e42da8d830fae145c21e85b69b07324c6fc88570f22216471485dd08aa360c5ca4e0b859e15fa6fccdf90fae382c6c1c6cf1246360c4ba84ea9c1716dc21888570872324c42c8e0b1c7311542ee4e378dae1b6c4f986ab0d8e13b41a081bf09f138d622a891d120937e664988590b6e10c442b83c9087221442da8e0d10b6144c286885f10ba0c3c1d38325067a2d4c352848f1bf22e82719c4f50e2a1c4436e875707fa38c62d58d9e9c5f13ac6c1c17d030e09fc40a4c9399262b6c3c84c9399261f5c41888550ed61ed44fbce2d1b062e1c0a389f705f138b60ab8e2b84ba0c02649c5b70842105c4288857192638a604889531029324e1878c93102a376e13f85dd02fa11542ed85351bb5389e20b85b29c4b24747054e2387920f84710c3fd1c3f247436b4e1d861e383a70dc22d0afd38561e48e15061e115470cc4e91c2f28341ef4e15864a0f241878b3109d21c0438486d50d5a10041fe833d0682123c1cf80c309a610dc3c84e0d9c1a1772709c30907d538462a4836a9c1f02446494e0d88fe1ed2705c3c907aa2412704c4290b6d247e2ed85dd0a92247a62ac3ff18aa033248fc855123d381e36e87149c0b11dc2ee4e038a5e17d2700c6ab0df137fe11d8c1a9bfb165c6fdcde505e926e64dc83ee944f289c18e4df9926636966d285f29bef24cc27c4aff95fe0bd26f9c85b082e37ca6fac699129137ce5d084c69be320c42e288489bdf1ae43a44ded826e0bba6f5c96904e937a609880e89bcf0bc42cb8de58e261a526f1c2ef13ae2f4a6c2cd850ff1378620b84089bbf08a411585f49bbb1a7c1934ddb861e2b7c50684f097e3023451082f500162fc20fac22303e937660098ad29baf062c13b4dd594fa1d020fac17703e90936130824c9ba716cc28285110661374620e8b809b9f0c3c1928b3113d61b2436789330d5613d42c3833c9b9b243c48e8a8c9aab06146aa4dcb825a02f26e4c6a10d69324e0c38c928c5f13dc27a819f0c5d2fe656586fb17f118be31783269b8f08ac2bf4dc581320fba6e1c31d07d5370623a83b909b936fe1e783d1123136f6200840307a2181424ec6b5093a18226ddc0ad015624aa6dcc9ad0d6a125c30280af1521253612d83bd129926664cc85d69b6f01a46014db58da619f46084db3861e13a463883449b6317a44c5858c9b5f248c3a585d69b5b2a6c6d5c98d0b1d357629e8187157619e448789150e261a443a48d5c9b530ab463f4da78c7e1bda4e3c9c704fd36962ab84f49b4709fc0c9873a9b43248c3a585d09b3f12542f44d9d8ba226342c64d9b8a7a061c2e8894504e5331e1f38ca3061626b25cbc45f0ba61d244e486cd0e860c3c56f8b251b220f7c2a1853b0b5e0f345cb86bb198e06243054d998cee2f4a6cbc80704fe064c3a34d95877e10cc26e4d93853201fc327c2970532148c076864f0d7536461e5845b1aee174a6c7c41d17b536364c58594938327042624d8b91c22c7446b49c588be27142e746cb860a0c1c18188190d962b4a6c4c6ab0d9d35f622f8d7c9b0f1aa43a44d8584fe064c4e54d83970e0bea6c0c81b0a16209a6bfc53d16270c3c589494188be25026bec5c5027a08ec4cc85d29af7155c2cf49c5938a1d226bcc93b0ba535de3a486cd07bd35264578d489aeb0f341f14d639a8e358a6b9c48f16b535c617d830104ae291a086c10d0232131a085c2b102160bba6b7c219042607126b6c26b0c61042e08582989ad7068c0e44d698ade17ca677ccef09d9359e2d783cd178d35960c3827a9ac735844d68133056e0bba6b0c233056a0bb24e3c193138d357e4ea86269abb08ec2c78d470ba2175c17a82ed0b82170c2318133043626b26adc9f31ab30c5c0c484ec9aaf148454d4d558c4e05fc3004d538a7617426a8c93b1225353e27189ca9a9b159c2f54d4b911626b26a4c8871359351e11c8d4582720bd26a1c93b0c8935062ad85ea9a7f0bdc5e0866e8d6f1adc2324d3d82260a6269dc02b068534e623185410b9d34de1c78393098934d6183830307bd34ce08b8113053d2ece5d9828499b7336c4d64d318272263a697c02701a534b62ac84f4996b0c0465a82fa9a5704e43044d29895224dc5bd85f89a4f007c0c481cc9a4b07340b481ca9a4714940f24d21827a0bd268fc0250346072a1c5c04707152e265c481ca9a3b))) (q (q (ReplayFast.packedGroup 6 0x155c6cf433f8da2215c49c87911d8e2144015891f10c636e4426876b10ca213c429885d1b82216c09e833f082e26bc42c8ba108b211841928d631d4239940688e7707523abc7558b4f09f10cfe36888571d8e214449c87911b82216c6dc884d027a2174015891f10c61dac42788531d8608cc11c818712e2023419f8859064a39e473d8dbb04ce09ca6e0c6d110ae3b1c42889390f2210a46e0802b030e1ed42148971010a26826e0c1311b821ed423c8dc28ed71b4442b89390f2221543b585b7136e1be4214885910be216c49787d71d9a3a1c73a4e7b8ce619ec33c89331596184c27a84f901a207346b7819d047236ea4b8c97104f539d642f8e75030e141442e86d110ae24e43c88ec710a200ac2f18db9109a3b141198e7a9ceb1b4442b89390f22217c7638851005636e4426884f10a616cc20b842910b2216c766813d1d8a0ab4119823905de39d40c38691015a243c76586089d9b1b4442b885f1d8e21446dc884d027a178c3b5802b1d8a08cc11c8ecd0a0a217419881871cf6216420b840f0812029c24780d10c7a18fc48786f704f6131c4efc08513bd39ee09e88531cf20c9405682bf0c1a0bbc391868f0d2224cc4f984f51cf613aa766cdb9109a1b4442b8ec710a200ac7628239046604f42f1884f10a616cc20b8859030e289442e8e79015a0afc30482ef0d22243c765c27b04e63b260468b8e9d8f10b45274ec59b72213409e8db9109a3b0e0c38afe9d7b189c30486011d3f2e3c0438274968714f40c38b43168139b634889f31c9714f464146f99b72213448f88630da2215c42788530b6e26dc49c842d085221643c8885110b604f41d38e6d047608fc3eb8e4710ba14f419286f91c9539b609e891f10c60bd434a87130a7a165a6dcc8550ed636e464787f68b37166c5084db99b721fda70ac0bd051936e642a876b16721ed2644c11f05192ce60ab8147170e39b2597cb3901a5241622f8b488da3322442f85b7123e218c29e890510a2108421c843310b21e4442d8e9f08be1b42482c91f10c6322442f853d0b6e0c3c5978425083a1e4442d8091120a16ac4e24b2f9912217c48f88630a7a16dc42c83c9120a216c21b87911c3a1f5c7238e14920b0c3c19a853d07aa117c5978904991316dc1ea891f10c6213c4298c890f2210e4212843710a2216442d83c908be241436486cf0daa24cc35589231b72300442e4db9861e0c9459284ed16be2a3c27a84f90a8614ec0c58183043236e2644c5b7123e218c6448b4981222d243a787490cfa1b345904b49812229ec2e98c110b562d22644cc890122247c431884f10a6116c2318ebd10a20c3c76186d30d9a19f43a4827b04ea062c2d68b8f0ba214ec35a4ec3923e218c4f583e710b2117c20e885a9d832e3c4b24c898a26322275fc5f7080a0a3275ec91f10c6117c594885a99131f5c48f8863030e2aec33c892309d630a429e8c889d7724cc567cacf051d385670a885c9d73061c2788a871b413ade0c381c49d6b09a43004a3f947e09ea759c66716813abe34d8eaf0d260bbc758c2b5056e26b2757c9770e22100c05684fb0ad2189a756c30907e53aae48f853b10c5358e2df86f30dfe1bd44c386991276358c6cf4ea98a2e284a752c5391d493a9e11b8be9135a3a962e085d09d47158c2ad89ac97ab09ec5ea827496770f2422f8b3a9d4316fc31d863d0c7e261c49d86930bd2358e54d85211ac53a7e1e480911659264e4c985d29d3b19f41394e75827a37ce1778ac501a126be48f886310ca16fc6f987458e8a174a37cc49709221be426584611cea165c2c68237135d39d6392872f12661a6427a8e7505dd1be637986ff0df224cc34c871309ea0bbc54e8e758ac239d2725c3a71cd6392c37986f70daa1aa420180c306853a6e1d38a72986f143428149c7938e1fda19fc85b027a21942df8e9b10ae00ac42a884f10a602141f783f10f6a11541c084710612174c627836b0e9e1d243a683230a3e1a6435486fb067e35846a38c37098d3a6e22f80910ba62fe43a64d899b120d1274cc53d162d3a5e21089d29d2b30cc749c53d1d23292454d4b4f969e2a6a747c07701613a3619283429d171bec19b83de9d13173c3a284c48db31b641fe4e8780ae2dea742c55f161d3a0e1b0844d1b852b8e09e8ae29d0302141f74e7f98ee0bba73ec3ef08aa174a6d7cdaf09d539ee290856c9cf300ac192884f10a604f4068863b0c7a190436a893312761aac5af840108060d0c2d58497097a0e841d4886109ea26b448f85210b9e218a73bc0a71062066c1474e75892a125c15f4e738a7a2a6a738c1b1052539be7038402989b313416681471cdb19bc17c4e6b874e132205dc40f0176102271ece3d129102ee09680ba9cd3157c27a458b8b1630142e385ea9ccf265c264497b85160a3c15680a712f617ba732c85b0862105c3c88ba1027a1322731c23f05e939861798de50b25363615a8563046e36342f7499193220f7a727c5c71c9d397e1e483fc9cbb0cf427a8e5b92661a9272cc2b5046e0bca636c53718d9269e4d386fe9caf0c4c5c74e55814e039a729c13f05e939462af8c330bde171c60f4e4f8b9226b2726c495183e2fcc186833c9c931d543ad875913e61ab438984ed068a16540be801d04620752720c46f07dd38d62e485e89c1b24cc63f4c05875a301263fcc7f09ed) (ReplayFast.packedGroup 6 0x352a502c019140926a600289a899130b7c6444acd8a9e2b321aac51106a9374e00d8dd29b23170c6c84aa39a122a8a7d7c0970e7d34262a48d089f5b20041b54fab90aa0daa7d4c8bd06d50cce00d83328663006c1984861867e21827d3c2ed05ea0abc09f86089f470f2c1e6860b1f453e960bb81b69f471a8c35d83271a593e8622a83de9f3f113425c4f9d87920c9418784f90ed71dac1f14de985ea00746f44f9b864a0f2418784ed0e021c2436a86ad0c2a10041a083e3014e007404280e49f33259438049c7938e1a9a7cbc3a902760d0c60480d09f2b02144d24f938a92176a7c8c3a70679071e18981c69f1f23141b54f8d93e21cd27c5c53d1d71245e2bf83310782136c2698159122d3e262a485de9f0f1b944f14f85993223b27c1c1ed09c93a260d289e29c9b0e9c2df853d0b9e3a243a4874b0e9a126435487130df61634265855b0ac604ec7264f81802e006c2074f7f8e221d5c6224d1d830634724fac9f514e53d0e1608f42865f006c19749fd8efa26a45c8403b809a00ec4fe4f7d970e2f0402a4f7b85820a2a7bcc1a905a60a2a6c4cd8907bd3a0e24a8e6a9c93121c2ef4c4f9bc23a0c627495f988a1d6472486c712bd3dde17c82fb04963bc27bac55f0c653dce24789c09ee300640034407880e16e27b7c3a9027e132a7b6c3a909913dae6a98a869ed31b9439f4f67861a0c4c48c4f65892a295c2d583fc9ec70a3c095828a9ec316fc2f445d5861e17527afc2d70be93d764f88b909eb710042d8c6dd0b613d6618082f9059e3bc27abc5f70be608b42bf85290bb5283e507828e9eab0a346e585f69ea71b743844de7827a0e9c6f34a158daa24cc27a84030aae33f22eaca150ba9114e23684529b07360c2c64b77923a24ec5bb4f5182fa3d226dcc3f107de0c2422a8db8937326e41f84019802e00641474be1824a2f827a7c1a905ba0a2a7a6c5ab09f2381e70384009e9714f427c870f0e2a24ec36e85d10b5610027a4c53d1b423c8a7a3c6e513b93d16192833c9e7b157c79e4a0f8032283a7a1c28d024a2ae27a0c11f01793cfe2af853d1ca6163c1568e0d0e49263629e845f0b1e26342e74f3d8c621d546cf416d926616fc4d686090a761594293865709f605b40d04f3b856a15a42f54e538b7e394a79cc51716513cde4f887469e6b14f46d64f1f9e3e0a2a799c1910e713cc60c887649e5f09fc0c8873c9e5b13bc3a44b3b96760a0a793c3c9092a3c9c2af819b12f53cae29e8ed71e453ca652289ca9e4f157c27b8e310e22029c3ab828d055a2a82117c2f7045e3bc2792c2c105f12e2e2478b8a9e4714f42754f21893217b278ec53d0b7e3c7259dc08516753c7e0d287389e3b173c78dc55f1e3326043a14e31892a157c27b87150e221b743ab8e3107fd077e28b803703bd0f96183830307c93c5e09f82e9052e05ac106892a9e2b04f456c4125824a02f2789c08d0042034a788c1b1051d3c3e01e80e69e1b2724275406d83ae01b40ed4407835a101c61b4f0b8f7e0daa4c8c991098938ce2df853d1936156c2b185d11d321d0c1d183ab130e2ebc2f64633864a1254719411d823a18ca552c8bd1549345e2d58d1708a51cae39580069e13061c134808704ed354e2e08d529a3b139c68e83cb07c53c1e1d384c4852302d41484f05816e10642074f03892a0caa621c491066d1a7662183ea863317f434e8318954f15ec5534f01816a039a77fc0e9023e039251ac3ef07d602141848a349dfb084426584c700c6046c3044efb8cae182277cc213041e13da77bc1830c093bd60c384f09de7121c2a585e09de3055c7784acd84aa2b32778c14700a93bbe20a84089ddb15142ed4eeb80b601742cb4ee982a60c02110c2cd05f60be464482209c1711345be8e0b0be53b9e2b885f3025e17d2772c05d00b21322524ca490bd53b8e33e8ebc9dc305a41394edf882e0fba76ec41d1ba216cc286851706613b6e18a89c49db309741258a4705f62acc2fb4ed78e0e2a6a50dc93b123a117c50d8b2c9dab2d6c4b989489da719f40c1827297d308fc2a08be898af04d424b8c5701a13b4622c84610d35308e09d823d184603424efc27513be174a05dc0bf0175214e42986da836b14140da4ecf8a7a26626b1cd630d213b3629e84e89d8b04f4504c45f098d0d5621983bf06aa00e4035806d1b2a136c2268a08836b15c4512850309c208a40da4eaf8bda26fc2634eab882e02ea64dcc9b0bd53a863aa89f309d13a1e0678e7b8112023c3004e7988b626b2616c597185a0d1273bc53d164939d604e89a09ccb1a4c176433f867e20c2729cc330abe14f464d4dc392761982638c4e918e20cf2428c5c316be21442e94dc18a7a0c3c22f8db9942a175a506ca0d1649369628685b89ac724ec7394ba188b2170c2e94b4f8a82175a543c5d30ba20de422c86b493db1c3c4e3c91d07bd26be0c3830f150e2e5a48fc2391ca5216618789ec90a71b1c27c485192761b5a36cc6d90989213e24b849113591dae36386ce8df3123c6d2433f867e271c40a433f867e1f5c49786f8867f0cfc37cc6f910bd1b4615b8ebc867f247c4318db9109a1dac43285bf0da2215c49c8791109e214c19f85050b66105c214885910b604f44d7845908c2358c732839f10a214d42d4859f0462155c17a89731b3d21462df8abd153608c43a185a7130e)) (q (ReplayFast.packedGroup 6 0x3f6c0fe82a1176208140ff854f02fa15f410382ad1fd62112103c1eb1fb6001415081ff02e208ba0fecfcd000a07ac7ed8a7d1fca01bc0fe818f14aa081c0778ffa83fb07f43ea475f84622f2453641fd83fa1d7c42241fd946207f40c3881283fb07ac7ed8a7b040a14d40fe883294f700147ed817514fa204c156806f1066344c348890f127609cc13d8bb514f53f367e68a389fff05f40ff82a1030e205a7f5c8431fd6212a7f1c09704f939b67f08e6d1ca620ba7f0c187104d13c60c4831709e12bc601581cb15e2033a7eec6670395297e048845f0b9e1d3c3a4867d0d9a2c8a0fecffd1fe505d67ed81eb1f9a07f47f0817483fb07ac7ed81fd1fc525fe1e38c8283fb3f340f58fdb1fba384429a81fd12fe297a7fdc387020925fe11888f512fe09fc416497f83d6061c27589c90e5213844778ffb12fe23f27fec2ad14f93fee4ab88489ff334d404586008bfb17f430c4fef81221e9a7f0ce111f613f760f58fdb02e932be6578c768c6b18d47474a5f8fde297c52a4bb5810a1154084493f91ee16fc49f82ec81f7138407d8a7c96c3157c79a4a55800a2d841298a5494bb2ed410240fb94ba3f7407d8b070ebe3fe47f74a5d9fb600145b08253043e3f8452e4ff995061fb27fbc7eb030e20a27fac8f30a7a23e27f7c2ad1fde0b5c4234ff38c1e344a7f8cfeb10fa39b44174fef91f623b447988f91fd716fc619875513e63c8a1c1c7ef0fd63cac3f840fb81f610b41c14a6d8fd61fc472987e881f729b421480fa9cdb39b46894a6d94da10c407d4fe9905208ec3e9475f83d60a8c15481271fb600147e68bc90ebd29b65368a7c9fcf1f9c11d88e294db3f6c0f58a6d02eb05d41034de791ee3fb447a4a6d9fce001452e81271792087c02a825303d60a8411882ad1fde3f747e685351fd2255c2708de71fbe3fac271808514da0daa7f5cfeb05da1a44349893b0c7e3fc454d87ef11463c543d44ff1914a1fc478a87aa9fdb16fc52b4feb910e22bc44d88e911ce238c71988d49fd3001429a8fe714ba049c5e4821f00aa094c0f582a104620ab47f580851fd23fb44204fe99fd221ca7f7c41707053fb617686930d2a18fc3898fed16de20da7f6c7eb0f4a3c5444f4fe99fd221127f5c0051fce01bc7ed8fcd0212120c51c4fe9906e0e9c2cb872f0d320bb44194de791aa1e7c46c88991bce21c27f3cfdb1fcb07ac7f1c17503fd3f6e7e68fda9fc3049c02a4fdf90e621dc434887d1eea21d27eecfcd090a1784708c5511c213f6e0238a388ebf08142a7875e960f064c4b043839f9a03ec7eb8a38863b20a4619882681f707ac4dc831d07d603ec154431d83d60c741c18175160d13c629e84f09fb309ec5108915026e04fc09e86930e921e543cc87ab0f1235847da4fd78636120c1f54fd59c52176a7e9c02916793f46487893b14f609d24d5c36313553f360788a5c9a3b02446eb8d1d04ed3f1e04883e09f77022460c4fb7847a08d460f45878b92124c2f48587098931463008cde85870b0c15343c78abe314207ec76910763edc098815b02ae21047e682ad058a291c418884b0b963eec424884701fa20f422f8eaf092a0f1c41f40fd961a03f21e3c839106a26dc49785b5107a1f542888fc681fb211c409883b1f6e055c3b48fcd058a20c4523884b0b963bc41168225055a056c42081530f1e051c55480fd078e14d42ee88490ba21d0c3a789870cfa295c41f89b717a620f21e3c5a50b4214441e387f5008e08127e7c45f1b313f367db883b0ed2051c55482f886ff169c1bf85a080eb00fc03a4fcb88be0f9a7e4c44d0be53f1e5cb88369f8717b410d85e899fb012439041e999fa131207ec1e9102603f41404fb79f6e0c020f4c1e91f6f09643fa41e983d20c027d9c4171d563b1c7d941e99f6e1da441d8ef1028e2aa407c80ff02ae11547e18fc71062099450e874f0cfa09cc7e481e90fe93f260be81ff0fe93f1e16281f1054d3f0e7db8fc3107a054c3c7845516913f1648e8b2281fb03f43fa4fb79f6e21227e1c48308e2316a07ec0fd173d3f0607882a49f7f14b41514fbd88e617727ddc5dd1f6f176c77984730a8a316a549c62b0c7202ca4c2c40f1bc2005c549898505551dc67db85c510ae1dc44014fb98a8611842eb4771855a1dc27dbc187055a220c4538ec90d2234846a3823310063ee448a87491aa617442e9854308b226b41588fb69f73061c15689211f6f215c3b8c77105453ed62df8d531536174c2a1845913593b26487893b04f609cc7648f6a975b00645554aef830a05fc3024aeb975a050a574caef15d50d5e0c386131246320c2768535061216a41ab823115d1246e369870b07c6246c2764fb397de0cc27d8c54f0a8e34627cbc4370b79162e1c7858a922f013448b4c23804a308a6b3c3cb1acd3a9e0138f9697cb00145f244078a1a101a19bc45f0b7e174c3a189871b3e1b541e4849507fa1d2436683df0e9a1bec19b8a5704362a4408b8395098e131403086090d420ca41b786250d7a157c1d84ce78606339a38fcccb0e3d331e11f8ea687cb0f9466349178036245a611c3ad184515761ca855c98870f3c6214efd99ca3bf26b3c5ab1acd3d9e1818f669c170da47054ea3872a3a8a602c38f1809213e1c9884e893b0e4c24e4baf87262eba60fc393183d0c6618183189b7f0c1c6df4d4b916e) (q (ReplayFast.packedGroup 6 0x2ed232bc65718ed23160c18ebc87db04fc731438d8016258a1b3c3c906cd013e45e804f118a22d2027c39b073a29ec246853d07da013c1c685bf1536157c5b087431b3a24cc4c380631df232ac619811b048123163f08399073a194e7168c36831b000c329818c87db0fb441d47e1809e1f821f6c48d1ec614f42e887491392013c3f083ed118a3d24274817d117a24c4454830f112a145c74b8b29115a2cec4584931809e1f841cc839b1bc2026c4d4868c918b12347b1853d0ba21d244e48bb307db0fb47364881864a0ff240fc44717d10fb645e881f091a24c442a85c50a7a17443a78699118a0e6c1ce83ed116217e451c82ad15590fb640f848d126221542e2853d0ba21d0c33f82650e9e1a64085874b0e2619f47a48183031622041c68a9d07da1e6c69085d5846e3af21f6c48d103e24c442a85c50a7a17443a58713153a1d244e484e906121d3c33e8943010a1d0c33f82650d32042c3a686fb0daa013c3f0888107320e341cb839b16aa22542ea83a7061a22a42cb8d9d1bc210c411b8559115a0fb44d68455188523164988855118a0acc5a1493192622e9c156883b118a2e4c45a848d0abe14f454d8e0d0e852e4e5c988bc974f24c45a14b93809e1f840d6850d17252d0e41d88c5091a14f42df848d009e1f841cc839d15361d0c4c38c33116a06b461b88bc94730e5c1cd84db09b210dc214845514721e6a578c3711359068e77d81a2950b2bbc5c7808b04e9013e02788bc950316ac65549a7827a08ec4d38e6a94732d2445449f584ca366a4c4c425081524c61cd839d147122e62858c528eeb0e9c4d384ca81972474570404f809e207c065880086cf0c3c29e83df06bf2a042e740cb9f9a09fa027c04f10da0d941b3835f01960ab43ba879b1e16054c17d4775907616dc06582ad009e21b41cc839b0eea22b46f0842111522254048828d0516029c0cd8af104620be23bac0cb055a02fc1fa80531c29032e1cc839b019610241cc839b019637844548adb0f36108470e889481972ec424688ad019622c424a87750f3624e445483c9160622541d3830f1322115422f85dd11811dd641d8bb1091a22b406588b10eea225401580bf092a013c43688b90eba1d6c33386fb168239ac118813106011dd606588b1017e2ec4027886d107622e43ae87550cfa24744f9877510aa09942468881071a16dc21688a91a3a320a3bac0530ee922e64568c471e862182065c83b009e21b445c89310f3622b40dd8e09115202441e4898910aa27d42db8433112a2d2c0158455167e04c406549f586ca0d9c1cb839b06be27d46cc498986ca0d9c1af82c1177e3c2a498c05304ca218441d877585823852027cbb1091a013c2af823b0eea230449889750b1d24c63ba88c10e4e27cc64285da8eeb1234027876f8abe08ec79a45959bca1652027c48d047622041c6804f0b7e3e2c29e8b431b362c5c498800d171e017463b404f918224c415682b310c212342c2877500a6013c1b3835f0546176c3b785549263061c246823b11020bb43488693121e198c139827b16823adc133826913120024300856319bd22e621b8ba6891b22e41ce8397150a12347d8886c891b22f454288b9072e0e7424685130b3d12367f5883b0b9a1f8445e8a85117222041c68397073a3d8c498881f030e167c2d285110462225424688b1172e22a449c879b005604f457f448d917222f41ce8397150a167c2888895073638244548e1d0f3610dc26d84d302aa12327fdc0a708053fce22a8a34926322f454288b9072e0e7449885050b3d3fc62d782729fd7230454285da9fcb104c2044fdb832a09f27e6c1930d193ec62d2825910012e9e0b08ba6950b2a144004fab82f206da542ca8511720d946848fb11cda14d47d5881f09e624c61b3893104fd175622f85d49f5729b45d84f7785660bba542c8b90fc2200445e8a8504aa144c0eb818f0d193d8e1b2836707360d7c1ce85c50b7e3eac5ee88c49cdb22d4270868c93f300dc4fc4e2d835a20ea542c83b034a1a3252ac67d124128e65ee883a93eb1154785815b09b124960c38c83124a24824f0c187150a320a4cfc15b08fe136207cc585133e27844fa835f06ce21b42ed85dd0aaa07ac12882a901f20c024fac005127e0d8c3fc49e1933e138452a8a4d13e227d42f08455090a121c2398e2d06ce207c45a88b11152316c0d28f27115a2b0474b879b112a04f404889e093eb293429a8a39116a22c42ee8485115216d428b8895164a0e9c4fa4e2d89c638b2729c807100a3dd43fe4e2d86d603c45dac17b055129565d8836314a928e67ea85dd08e628e25d8c39d073629ee2f988c494ab267c2c28fd50bb6138c2aa499f91820d8c407493f9c5a0b147bb432f9c4e284c197475f9ec63de402a457d8866107419743c7874e16321b1c4e101f5081e08b80cc83fb0f1c27540fb800a07ac7ed8fcd03fa267c1038ffd01f508be46688290f4a241447142079792153c10240fb9fb607ac0fe899f14aa255c7e6836d06c605d407d80050afa081c518875f045e14d41028231127e21d443e8e5310ed24fe29e88b711162334414893f0a76116c35a82ed0d22243c139827b01262e3a3afc17d1fee07fc118875f1cda3ffa117c5cd070608bc7f988f7105229b676b8c82840f0b04103422f90ea3fc443b41fd9f9a0d8c0ba800503d6) (ReplayFast.packedGroup 6 0x54818509b852605dc15150998f621f0461487baa12f11cc081507185260a8c11181b6a0bb41c43f74069851e417400c875f01ae01a26afcd5f03c942560d68add14ad424e03b8aeea12308e463b508f847200a45a0508da112216a845c80721130d8c3a35087856e37b2842c4951cbd30c61c88c30a1071e144328a1f102142064c386d5060a3d9444240b184d202c283fc8570fc541f6401905586c61cea42bc8a71106215c13285cb05663ddc490894305320bb40c29054a0f7267421d495992b2250a78bcf1705d941e609b84c69b27364c14149038e921b344815077892a311c4bc8a90a0eb0cdc4515073980221da51fc187061e28fa838c7e5066e1f8a837cfc30d6617a2624cc490ea941b668a906b93ae2482745c3c90eaa1d6c48e86dd1d1541a613285cb092a31ac3ae875b0d3219f434386dd1ac23ddc68a810b027e22dc466862b152218e47478942a0cf0acc13285cb11ba223c45f88d120cb31ac3ae86990cfa1a1c7bb82ed12862484045906381263c5a82ec0db20b927e64fc880ea0c3137c0fa505f90c2172c1328cbd18d501ee2df845f0ba61d3c33e8743130e09cc13d807b04ce024c30086050c4e31dc24c8b5aa0bb05445024d938322278a69ecd3d1b25416e4f889e2a0b302dc5008b90a0af0d04547802c9e0b1c64782505580f23c5a614c9f31851414e52289e2a0a341444064b33966617422fdc4af0bf5414644a87caa09f05740a580548693136c1a483309d7f3afc2db504d816e29026d0c53d1b413b5e725853d1dad412e25785f2a0930c3c63850479dee1822822c9391199410e04c89b89c231eb470887d0a08340ec4034e899d120a3a81fc3a718e129861298a6113c5192e12d81510c9540f623a8fa8a07715241b5503980322ab45544b81883a374c5c05037884a2bb281acadb0f2540ce2ed8473176940be019902e9e2f04dc78b503180660152817c15101d136ae6d585d09c7f08ec71f502d886e40ae05b840f205316e4813c50d0a2e0cc2812c45507de408e04c87caa04321d427089ca9aef35dc5d1501f96b2289a0bac1750e7d39262a88e48a03b147c4d6501b8a923ea280cc6e51721405e40088e0918b2314139411388e6121c62d407f822601fa80ac17513c5404e23984871f51404622c876083ff07840ff500f81e20daa806c3d507320e6a805c34f06370c6c1b550099fea1742769ced30e9d401e23883ee9faf040c083811f00ce059220ac4151fad401653188daa0070ec4262500182ce001a7ffc99d0f953ff65cd8fa89fd70e7c1a14fe591b612a47f24fcd836231827e4c4e11f02001a686c8770a8a34327d8c4850f8d3df67e08fa886bf117c1af4f63955a17dc2fa84b31eb315d402a4917922e015277dcef1114536666cc88a49de338744684ebf859a3afa76ccb3916a939b645285170fe136666cc87f08443284400c82209c5b17742a484731a21389676486908b3316142ed85dd0b3215147e48aa29c2311cc2a48cc09c1b045c0684d999c3a234a6b8cd9b0fcd34fe09282a49a5314344214cdf8f8232d64018fd50bb617742a48c8f88e60daa4c2c46f1309321623b898498a704f473382ee989b26743d64c43830e1f425e4c915179119a6196866897cb0d8c39e4bc98e9219125dfc3630e652ef66a989ac91ff3a9466d404f809e23fa49fc04f127d1d7e027875e86c7013c1b140fb809e03ea5bfc04f16fd2ed60278e109767013c7ac4175809e05d208ec04f02392ec60278f7c93ef013c4fb4b39809e2ce25d3c04f1db12e4e0278c4c970f013c7784b7b809e35c2126c04f04992db60278d3e96d7013c6944b69809e32d25aac04f191d19be027866e9687013c5f242a1809e0a821b5c04f06d52cee0278b6a9653013c5c3406f809e01ba556c04f16f529960278a64948f013c5234aa9809e2db253dc04f177929e60278bc8940b013c5024a39809e2aa24b3c04f12cd289e0278a78858b013c1624055809e0152484c04f1211287e0278363000d28362ed853513c127e602783630e81279e6a981830ec1267e0488ae6930b289c1f5435f86be2cb24afca0d06c924c642188c189c21cf245ecea9113922d6286850b0fb922c63e588ad912a2182454cb6904e51efe3df889e80d301a40844895809e0d8c4f1407f80fe03b44f380b290db061c51a485589c21dfa41dc8c71c3a2262400c4e10e8d1f866d48d128f7f3874466479b8e322612329c8d71dbe232a246c849107a12143d94471919e1f2c24288f8873b131c1b884c8873723443e6848308e234621ccc48508de1204785439789c210545b88a1e86cb0c3c569405391da144c475404f917a014c458804f118229343df40538fc20e641ce80530ca622d2029c365091a2ec41cb8f75112a0e6c41d83f500a60ab470a4365891a2ec41b2886d072e3dd444a839b0f36130e09e84c315410e6e3f08517087227e21cbc399073622b46f088a917621f841ce83971076101c45a8e97112a200458e88b0900312342af8535074e1a36712858c8b2b16541794397809e176c46043658fc20e5c4568e97112a0d941568b5110010e5e02788c10fc2391c45a8bb1091a0e5c1cd85b50a2e22547ba88b1133e1efa1b2c36510aa12345d887e11c8e22d42af83990736378458e88a911620c3c1d3895e86cb1a3402787e1091a0d9402980f901e6))))) (q (q (q (ReplayFast.packedGroup 6 0x4de21287c280d30b5405381ef086210e4212855d175a01a4465889d11ae0f245ac849507fe1b5437985b500a6177422a8f0680d30b5406e80b5002e07bc21884390aba3c7c03488971eea2334289843a80d31254053843915221b6c36380690516066c2da85131e4e13e4192889e80d302d400b80a7092a2a444bb875718d621847bc805500ae1b5c4f986df0d320f2406e8439055a0a1c52b8aa10bde171c2e4856916420774118824d113e0c9403482f108aa04dc36c83a11a952c862898de71642227a78fc0dd016a10e42128a2d1eda3c7c819c017050e077410f824d00aa094c3824f6d9132144c46c83a70abe1a3429a853d0bb6237216ac55d14020b544e54f339eea233216ac55d14021cdc2ae8a01175a2e440f7855d05aa0cfc50084310872109439c873b0e5a338663583250eb61b748424b479eea1dfa382ce5311b10b561698705051a0b5400c805483df07bc4724acf96861d1a32ac6010caa068220cc9870831283e50087468323064439d46719e660a0a217c9f10e6d07be0f7887888331b5449983fd0b5617b45a384f883df2eb40f788bb111a23b4467842f083222845168325092a283c05384030dae1b544bb893b0de61d5c3e5907b11f216fc54d8ba316b63d8479d837908b20adc3384a0f919e10645168bad11da10bc4508a0f0eb21b1c1928ace9497083c27d4a0f94960c947b286db0d8e2b3a338c565135a04fc7b6443b849a291439d42438ce2090a169c03102a2037a0f7c55d175a10ec50780a7002e02d447689c3092a2a4436a89770de61d5c635886119c2015416982a303de278a670c495111a22ec02b905311e62a846558ce12065414e01b8515049a414a0edc17d03b540ce2e385c91d61283e507855c887715741ea843b1ff302dc5074bd78b7e2f5a386c30f1c2e13b22aec70d0ab93dc64678f6f81360a027a6c73b1462200a386c28104fe035c14781711ee115765d6855d102e21e443e87d910e621d42128439086221c443490af10dd15765d6855d104a239447487e7084a10c446a88c907921c3447385bf1ede3d344304f6fa1421f12386c8e50862232421288d507921f9c38688610b963d3613281871d172f0c490470d91c210e444d842511aa0c943864b2d8a8a323a386cfa5055a1f9c470880713d2238c2af8d130e1a1a3a2aecbad0aba20ac41788270fa6109421c84311046206c410849507920c941fe88579042192e1878e368abb2eb42ae864b11f623f4212843111be234c1e4845f0f9e215c43085c504ca25aa42bd0a51021192e3258b2d084a10c451687e30f82200c82a886118d61d7434c867d0d0e215a5afc5bf092a2e8c4c988510e9a04dc09f86fb135a0e842624b2d885e22ec44688ed0fda233c47c88a1083216fc46d8633092a0c942b287cb12f62184635875d0eaa1d6c33e893b0dba24844a18a872126100a4bdc80d01f6278a325c3d5165a109482e8b2d087210943258b5916be25ec83a4b5f87aa218419b906696b30cdc477497b884a10e43258633072a0cdc44787cd12f6203a325c8ab110a226446e88d70b7e117c3258ba2965b22ec44688ed0fda23e42df833708be270c5d188a10c971d0c3a787490e9a261c34c86cd0df63cec8438f6f00f6189c304817f030a2bbc7fc83cd165915765d680bf0c9623ec3f888f1084a10e421888df114a234c5ac886104ca0c941e488c3112220444f488f70476157466b82ed05ea0fb415886270c5618e45af84bf1696024c0458e8f0c0206747a68f5a96bf0e9c1e4830f16a51576132832507921a3c34886930d2a1b5448786a90e260ff45af827312863f4c7c88e3f092e05fc0c2808b061615725acc7cf10223e9416987f111e20c9407d81b7051e029c8568b748c972eb432587ed0fd2109421c84310fca1f743f1849507920c941fe86d713e62c864ba8b248c972eb43258b2116b125ce4b98f7696b31f2c21887c096431f2c21284390f761f0c1ea87c7064a421484c86d694d7243c48e8b2093f727a43e4464b975a27ec3258a2d14d621842e582b304ca31ac3ae86990cfa1a1c7bb8299026203ac5ac843120fd2d6621785cd087611c404c810294d710bc859907a945b236c21888c68c9727ec5d68a2d0872270c45d888d0c9621842e582b304ca4192325cbad087220344768781144e192c479823b16b128b61ea80bf087629ac19f903307aa235c44e8809092a31ac834854d145a3a2a819d03304ca172c63583c9197940ce44c8805216e2b444f488d894d729ac8584fa585460a2c111c2231f4929ae819887f112629aa819d033064a18cc842839514d60c0c71b49fb975a42d443082b30b96109421188a10832233c19880b7216e27ec2f650b798521d5285ac425101a109444a50b38862200c07d873aa163202407d8f7096b325d44bf4a6ba06642c44bdc3c9092a006407d8a6b144e06dc02b828b051e25ec15680a701ae15a45488b590dae1b544bb8455123a1bcc3ab84c5098e0f7c52b836f026e393a858c7fd215f0c9484290ad98521b5a819c019100a03ec5358a27036e0a3c06b903316b142ae1828307110a12541fe50a981f61d02853c5cb04ca2592852c0fb0e69016602c8aeaa143428440350a38b9609947bb8cd702162bac159805f05d9428607d8746a0e3426c838509f8f8e0c943dd509d85a60a2411182a2a063) (ReplayFast.packedGroup 6 0x14d422a8e171de90d1e0789096863301845754113866e21242ee85db022615243fa42d580be2c82169c19313c5098618787fc826f0acc41840d59da2189a008c27b04e613b4275826704d2004418c409b8b8a3a2a00acf6d0029025e39a88651686204200ac01511f501ae66b8d5480d312f419e401580d216dc43c813700d601a404b801501aa2aac04d40d5806e3fea04dc06900d6025c01b833115da04dc47280370062005404d88ed19c2278c0d2875e81371ce450080d50ce1025e09b806b00d2026c5d6809683a30214570409b813603941418017120d025e04b806900d604dc38c833304c223940e882d3119e3c9c47942618a2a0d4a04bc8e500d201ac1988aed003204dc04b81d104c20b4e52987c684c3098444b8f27113d09867ba88f28323093413080b5140a3c0204bc8ed03a2125404b87bb05a6021416a80a7016a39bc126819085ab0a3c500819b1f3a1cea169ceff01ca09340538e6f0323066c0ea817d1f36064204bc0971dfe03a40a880551ef233820e8c7c3012e19c209bc06b00d20b4c6d2813710ea219c40b82d510de074400e8037066221a4576843b10e10b566d289951d52144c7ef41d193a63694815887110de21d47ef88691f3605f417187f8826f01a403582d31b4a006416a8887104a238481588d5068e00740188037113610ec46489950a26074409b88e30e221d5c568875f10b510ee19280bf07920c3c7cd83410306062c35286a70daa24745ba83fd07c6046403b8634868f01a403582d31b4a0b5481588d511c20d1c4ca8ea90a26226c47181371ca61c443ab8ad1159e216a1a3c8c9068e274c44d43479b4a40ac46a88e10b7204dc5338717010a1a644bc87c485c7144c51442d580d60b4c03482e3006e0b544ca81d1051e03544dc42d580d20b4c03582e3006e0cc4576803105aa00641a380a7016a1cdc02a86e51ef20ab419f85b90f8610ec83b88ca868f280439b42e385aa01ac169801905c6265475483470a26280c05380b50e0a296c5c881a5141e202252dc7c91eea38c4729872d0336283a382c8d70e0a1ce40d28a0e9407280439c872d168e2e42171c06b05a601a4815833305c6145c1a942e380d60b4c03482d5205616e43e1843b0f8d0b56035806905c60074018803705aa00dc82142d580d201ac38c82d300320b5405380b500aa3de419f82b30b7a296c46b88c71132236418783a715a230941a242d594021ce416a8b9085c70b4c49c806900d60b4c4e9806900d60b4c00c8719140602d40539025150240cc5c888cb034a1b9419b8f0505c603e4475503385aa06945078f0520cd40960d48f79067e0acc782902514b7125463590770eb6232c36e8a5aa04b235c3828a0f0e713c16289905294b72a4452d4a81816a235c39c81a50dca283c81985130e0925e63bd8eff01d204c40a88f7700aa3de442d42d385a623922a6ca8107fd0d1e05b8a011e090b4e2a6806b00d223e42df82d30e32236c19b9095068e233a169c8ed0e32236c3e588f905a6029c19b88cf013212543c0902501d200c401b88a115520c94156840312f23fb2812c8f9066e233c24a85bf026240944c942d3866e233c04c80e305a628122a6c879175a1532829c24d03b9296e2018325112d15363e5806b0a9a0064034871914b620ac47688db119e0f2482f8f2714ee414c479454d8f9601ac034833115da006452d88ed1142236c4678ce11eea3e6c7bc88f302fa29dc126880d00aa15344ad4719816e2bb4500871899c322844678ce110c1419e78f8808a0cb248433989150cfe1a4c8514e8b84ca3a2a82ec5ad1251408e146828b014e066c7374ffb813626e220cc6d51ff610627efc3311fbe2bb44384e6f962a0c94737500785de1a3c3488987121e2a2413942f185e21f1a79fc23b1e7d3db603485b680d701a42db806a9e533dd44634f1f900a1ff47ba880a99e319f41f8808504f5256608b83fe80d701ac7c24569902a31ac41140fb9012038607d8b9080d7239443c806b12b2408c430806909e6038446d8c6b07aa33c41a388f880d72564035808510c215a446d8c6b0eba19f43e58097128620aa2b4c0b713c605e4147406b80d60a04415406b80d2414445d888d0fda233c430856900d6236a72dc895101901ae05b80e501c601ac5024de7864a0ec2678c8cf0b9a401a1a3c755127640945d1431986ee0c62070c0b7081e0cc420683ef07e211341a384b702460382590c063099125ee1cc87c092b313cc4bd87ca8ad331ac3ae86990cfa3ddc6b0908712b224822aec49319e107be35c868283b741ac7bb4069975a157403488e911e215a446f8b2108722294192843111a607bc05380dd16ea1b5c36d89f30d561b1c6f3830f162a13b40cd81da9bcf144c47b830f1f212d6672d8340964301a447d4a0f831e0754122825300a915a605b81ef94021cd2034c1ef00d215745d688e10ad2283a3b5c3c9061e1dac7424a67879204dc387830f14cd15a621288d50872226c192843111921dec05380b501ba2dd436d86c7026e15a41268e6911c515a65228746826f144c74288e280d307bc2ae8bad00d2035c5008b91087204dc16ac72d1eea24bc3bf4137884a1ce2034c1ef087210942ae8bad05aa005c05a80dd00d221c47ef8513049a3ca2034c1ef0aba2eb403487c7087204dc2da843b8a260bc63dd8f750f91)) (q (ReplayFast.packedGroup 6 0x2e3c0438e3c80f705d483b854100f604fc4738a2712b5333e40387c503da2b347e0836a944f1f14159908b067d256e2df88e30ef6221c45780910f8a256c3f38a2717a62aec19f817d1082201c12a8eff11c22a0417782ed027204cc4868f3b0eaa24ec54d85350c812a062df868f0d22261c7e885eb08c615940c58c96944f16fc3398915130e1a4c3a485eb05de0bb454d8ba3042604e409983790a42116c6a4495b910e22bc3168d0e8c83289c12d895a8c5b16fc3398915130e1a4c3a485eb05de35846a38a9b174604cc31383790a42116c34d413fa0ee05d42a0807b002a333c482880f120a0ab409e8c811baa0cfa00fc01f01a501ee00a87a10f5204fc15682b7056a1e3c7b4845f17461d3c34c87950f321e2448f807a827f117c5d1874d0df61d3c34c8743130e16fc3cc8b5b0bd6126431681bb05da04fc109890c8c5b117c5d18743130e2d6c24c874d0df61d3c34c87950f321e246b0813f00f515060ba90770c5a0ab415b82b50c822a0447388410a82391c14588e10a7a066c510c55f1e322a6a2a0c887115e16143f38fe7144205fc0c2854115361d3c34c867d1a8e3af22a0c0910a8214e464b86911a8e3af44d6891508b633ee3a48ba2992f243c7e8827508b633ea510c5bf01222aec510891502721d245d18d391d4a39e2320d07702ea18b415682b7056a2a040488905111e22fc4248c970fde391c146828b0c8223ba64bc13d047634845108bf10d221a4c0bf890f0c7e307475e4641814e066c2af899f09ee1b1c3204a81802a1e643ca87a10f521e3c22f8ba30e9e1a6464b878907da01ee540807a992f391c14587a303363c72540c185150118b60ba9077002a18b466780150c5a239c64b87e70b7e391c74a88e0992f221c4578d5c8c5b1e843d485bf066e117c3cf8ba30e861d3c4c386990bd630cc68985570f4618b43c4417582ea325c466907593d2200a64bc175192e1f0270bcc7d1849325e83b8e17192e0ab4159872b067d325e0ba88c9002a1e7409e907720ea0cfc2e58f770d1e261c6238ad10bd6231c4658557192e1f8c203883c992f325c46450759c2e05d482a4ab58b9213b4275853f1569385e401817582ea385c47189e9100d385e0ba90771c2e0ab4159833f100e1cac3e24e17802a05d43d08091110e22bc83b90752116216c5e98de30b960994339867b027204cc33f89870c2a0a6466285ed0896183470b86f109420c544f5507598ba0bbc3478691130e243c6088abb0b5a30cc4708e47030e1f9a535d0890f8905d683c82b702ea04f40488e3914d61a4431e86f520e927ee4fd87ae9f5b1cac152880b01e23bcc7768fac8e5739241b181ed054a03c4395507982ea0054667c13d01220bbc71e868f0d221a4c2d685af04ce09a44c3890f123a18fc52b85ed15a62aec82f8ae70932004c667500f88ba0e942654eff8a1a06b40eb4e619d46385c6aa8237097a3982654ce5905e6385c24c8ca8965b12647514175a0ee00540ba82b3067e0ab4152878b03da1e1c724900e82eb41e483b801502ea1e4459689e90f492cb683d8bb91dfe250c339898716593bfe3ca87990126022c77f875d165b2cb43c74eff84ca3bfa596c5cb188e2cb43cf507b8b9631ac490906d0f3e19cc3c48987165a1e3a0bac0150f0e00540ba9079802a1e2a596cc330bd61e8c2ab84068c5b101c3c743479de6177459685da83f7393c4d68ea30c59041e0788347020e010c0fd816502420a9a7e2c90f1f8941de4679077002a23943d3890511f141de71c907699c318ec31f89870d261bdc6705077802a1e9c47288cf012204f453586910c7a1bd4843894920eb0bd457384c71dfa125431b80b30d6309a43584243848617aa834ccd5094105d62e681749513126454450678b92124c2f6505f860e0c0c4418ad30f29005600a81131095414e21883eea087420c3e7407d80fa25926f5c08b1bd635d20eccbd11515069e0c781a703b140ce2e58ad118761d7411f82370d321a1c177810b15d5346e84587c48737346c1cd502b85e21f0a814c843108a20fc7ba8836930b40a474b8de1081e04b44c284b6a04b38e42634ffb95b620fa7efc9f10e713db63e5882b032a3f8a77fc6990cfa1a1c77f4f1790463a5c40d4f01893241e277fc5cb1eee3c5c490424385e6132c109824292d3024c18b8dd712d20f9a358c08b0d6104fe09f82f300c6132a6ebc0931bad3b464f8873a9aeb022c6ba4c6b92421d446354e53872a0e4c2f74e43892a3c1a154c7491f6903ce15180f305512c1e58389e29c63157c4c04d0d8bba176c2398d0c938f0c3c4e3833c9c2f3a8c72785ea9aab17bc2f685c91d45338665482f29833022c60c4c07980e202a079c12701e531f62af823b092a126417985950d1e0e9c1d689330c5d309611d855f18fa0bca5dfc7f313d220a25a5c80b16430d8c3bf4a8586c62772338cef30bba176c239854518d1044e33881130b6d2a062df845f0ba61d3c34c8d610cfa1824542807a94cf27a442246b1879a2d2a2c5c6b110e9090e03180490b16090a52dc2ad12f204da514ce5b10c1280e2e588609373017426549798fea29f439e49078476390c735475f9462001a089c113002a1eca089c113002a10c44234113802a21043388015084a20fc089883c8e332efc3e847058b7e34e47514671802a211a31ac5db0bba) (ReplayFast.packedGroup 6 0x2d2e5a587c8803f023c00f484d80ba01ec3a280150f0e09fc426828096bb0d8c39f474596ba204c15680150f1a3d1c416845f0b7e1d143e9882d08be2e8c3a787490c2e1b347dd8b850d32351a5c2cec5092a0ad415b881d10321d9c63b86270c6e02cc57390011cf52d7600a882d150b16fc4a0878c8d872a143d84243802a017412186c3055a3e1c42346c38f4e2cbc47c42438762090a2aec7190fad0ec640682b311610dbe30686c308be16fc2ae84cb06de26b41d8853b061e3cb42e7436f8a860dbc5ae498d88be16fc29e85cf131a1d342f386fb1d89090e00a805d04861e9a597c5bf1281090e3f68243027a252434786910d261a5c4c3891d1276198c37d8e530aba223447c88f30b7e117c2f585cf1f76132c2ab85210a6a0e7c1b985a506ba1aec11887211a4e35bc0e2856b033a182a121c7ed027a08ec44688f91bf216fc22f868f0d223abc56689871276124c69c854083c33c041214175867e05d4151405d80ba365c0f04b2d94d232ea4dcc9b906771a5c37d813d14f60cea02ec4ef03c20174480c2ad05660cfc151897902eb09fc00c890080bb05d40f08e3900b92c8e3fa8afb97ca1eca38cc7190f5926e634986970c7e1bec4dc80d2959b08fc1d68afa801b0c0c006823b1d460c2c017471d8e3a09fa533c5cb1d5e124c8078d350a81017609e805d12a629ec533806300b62cba53dc4991e023abc37a891d164d29a64f8890b0ec9299e53d8953027a252419dc4cb0aba1a3c3488693130e247431f833a80bb04f4179868f0d221a4c34b8987123a18fc37d8f010996299c02e895301a5299e265855d12a60cee72980d307ce2c9c67583030675292e53387f48c1f059c4f1433b8676150430744ef89de1f2a4e5c213149513be277880c90cf416c3f644ef8bba3e4c809436f86de0dcc277460f87621afc35e869b0c4a171c6a641e190ce01ec0f082ad05660cfc4e587b083c301ec412817503c21f4c433892f14d2115441285e10a6a183c4a44a69905229a453dcdf50dfd29a609e895b898e2bcc24a8f16801300244b1466985e608fc654456990360cfc2b485cb0566108418e86690bd9078603d81e10f6107ee03d895b104907864338175037601ec412881d103219c47f4882914d2115422e845714f60ab415982b7056a204c19f872b0bc214d47df82a303c207d414980a7184630d40fd872694f720a40dd8fe9027a20746fc8c590d1e1a4c40d86d5130e198c70b88271b0229ec0e2819b0a06155c2ca84bd0bdd29ee191832d210a208a534c07b104a05d4433867112b60ab4159833f13971cac3f9495b905206ec7f4813d103a20646fc8c590d1e1a4434b881b130e247437d855d0996131c1cf83a5075a125463e85411046209c6c085ab08420cb45c283de90cf01ec415484d9f5e064c3c54175802a01ec3c6878702ea26d47d74771805207320bac07b002a0a043c6407b80f621bc0ba801510e61e4c482887a8ceb024422f8fc50dea04ec4dc86748b17183460f86c320050f9610b84f682eb0f940ba807b030e1f6441982ad0ed9161e2a88c8a87cb01ec3db83e500f634321f2c01500f61e4c4378abb0cf2248c1f2845514d1101e2e58265178609da1f2c07b10e605d400a886f0f2602447e288790dea1d5455d86730cf619fc30a84070fb21edc2e68771172a21c47dd83e707c2219c4358cc505763a5c43483a70622132c09d862707ca279430081e31acd101e00a879310e602447e2863d183a1d5439386f50cc2219c4358e1d1c1e21a418b831519d2101c36986cf0cfa248c13b8ca7171e13ac2c386b4880f21e4048886710d6328c5918b950cf619e443889230842330c5fc81350c4d05d603d8175080e256c43b81871395101e00a807b10e605d43c9886f12b6061c3ec858b109a2f4c3398987080d162e3ec858b0f6d28362a0802f0b8e17fc30c458b8b9a162a4adc07b10f105d603d80150f2621bc43c8abb0cf605d443b895b139724bc3ec495b9c72024430a83e10b5e2832203c5cb080e20ca0bac873002a1e4c0488879157619ec37d8673130e18540ba845518811dc6426858b81f2272a0bacca310ce21ac1f085ab0bda17ac24c85630ab605d46028869099604ec1f2440794ae17ac61988710aae101c43a45418bd62cb42f6417587c22e542d588710bda30cc210848f0b1501ee00a907702ea01ec3ce88c911a2150415682b3067e256c4668a7b02fa1dc43f188030f8207b45668fc11a2129ee3ce88c904de23442a0883d05660cfc15a82b7055a1dc43f18f79051a029c5e089150d261d246908ba30f82115405188a7121a015c7eb80ef14f52f0641e82ad0f3a232409e88a711063b2c1398c770b5e015c53d8bc1118e12541ff86df0daa185c3798ee501a11dc63b888d0944309a44b246218b7e04f4765827b0c4231dc0468d470472009434786910d2a2af44c3893b17462a1c2308521008217a425e806492b701ec83b8175002a1e7446488d10a8220f415685bf114e220c4ad8a270fc60a2c723819b0a7a28844654a27847606146908abd0d2214e4487893b150e3a7c577495b856a0adc2df88a71106256c11f8c771d960aa648a82a892b7348455e86910a72243c49d8ecb150d15062df88a71106252476a868f0d22124c4c3890f127617ac54d8ba30a420de435a8ecb0d6a060c0c5813f8ec2))) (q (q (ReplayFast.packedGroup 6 0x39944e7c63f0cc6319a4dcc82d06df0ab41b78848931706643d4885595ae00320ccc619033221523f0c6990fc12606414888b116e1fac7fb8abb122a1a4c3a48d471779196659087c88333186432c81988cd3062c75e4199801a16fc65681988cb316fc11d86690cb11c166898691121e343a32cc6591301068e64d82f30ac604cc09c81a30e0a116c2e740a984761a5438985970d2227cc67c84f10d26198c2df8c9b0ac6068c2e7845b1a72156c00684bb01521aec34d865d0d7e347c1d741a38476003425d874f0e921d2c34c86670d9a272438982f319f2165c0998139018e068c0e543a3860613a2054c5bf0476326c2b1855b00560c3c4c58c2d03020e8c1d589b90b9e116c35a89ad0c0a04cc05449b98e861d3c3a489870d321aa45ad82f306822ebc0998bf293172ba46ff46598cb2186400684bb09e61dbe29e823b0b7e17443a7869905ea351c3a489c90d9a199c15b82b519f22c5c0638caf0395031e0638ceb0edd19662df86590fbe08ec33446598c32003425d8659131626343bc8a9a931b16fc3a1874f130e1a642f58b5b05da0bbc2b18111047e2baa4c5c2ad0faa0a2c0d887328d871b0c3f949818476358c176465993021e3c4c588130a7a061c7c58659166d262e52987b293032eb430c40c98272351c01286930c7e198c5c480c892c70bd43488bf10d09256e0098b8e902b02442df85d31fa21d3c34887e18cfa351c6088cf715751dbe012802b160119a6665898b19d9186630c88490c321f5430c88450ede210a30cc6190fde19a43f446d19692118c0488dcd06221a121c1c7d30fd21fac2af87ef0b7e1f7c3ed85e30ef20e0c6d68a9b0316060c11f82370e861d3c4c3867d0da230ca334c7eb0abe16fc3bc85d10e8624cc4c38c33055a31fa30cc6190cd222cc44488ef11d61a046ae88268d0b24ec7528c968d0309fc5c88193101119a630c866911ea301c41480910b7e222c45b8ff704f62454493862d0d261d2429d8543056a0adc6a385d308b6352a334c6191e7e213441680910cd119c613282b32065195e32b81a08cd3061c13d8673122a24cc34987e11749196649383dd04f5186600685b7086e1e243d487a51e7e1e8a2f2c9e3034a075a2b4c9a913c513f627e8c6083331f743bc8b12832300dc28a83bf145606440cc45418f020a3c07381a912cd02c619283c91266261c4b280b109f23cec13386390cb206821f3c93307ce1062058c3c90daa10644b28b75093e02c222eccad0e59115e2ee85db08d62a921f3c5e509e90f6628a89ce878f1f2c40682d31fc50e3618284f486770f24440429f835a369420e8c608487116c2e941fb8ebe1e2a0f0ca97155200c40af80e883870654798418d8272189a006c00d0e8e003440385e305ce0f5403d8a311049041e535885a80bb09fc14581710e8d00362f182e707aa01ec121882b0486178c17383d500f600543c681fb0fa601741c6892f105204f440e8819020e063419f85cb001a115c22e81c30d1e1a4c4c3863f0ad234bc2a041c38b961f4c09e881d10320bcc72c823f0a821d743ad87590c2e1bec38980cd01a6002c0e18499015a39ac78b41c3935a3a8c4b18537078d003609e8a7b0019063608382430bc60b9c1ea807b0fe6017400a878d038620b41c681fb0fa624bc41487b1027a207440c8e49031a115422b845d0bc214d42a48c6901e2252434786910d261a544c3891d0c7e1c4c68b80d307c6002c1878a9d1419063619d8948820f090c2f182e707aa01ec3f9805d002a1e341c681fb0fa624bc414813d103a20640428089011e041c19f85cb03c2115c22e83d9031a35b434886f50eaa19a20f0c13d159a078434786910d2e261c48e86fb14cd07862e5813d1d5e124c24c8acd0112396431389e51cf603b4135816b053e1a1434086fb0eaa0782083c2430bc60b9c1ea807b002a070c41687b11c920f9c22a85e10a92041c63443e78bc60b9c1ea807b048600543c6838d03f61f4c4978829027a0f9c34b86fb12b50f9e4a4878c83f7090c2f182e707aa01ec0e1882d002a1e3402e838d0f6206ec09e881d103219c44148fe91bf21a3c349869503f6261c31f871308aa115c22e801f0bc214d40c08ca1153a30f4730860b015302240548ac6871b0ab415988150fe629f44ee433b827a26e2006c13d159a0cec72c86250c320bcc7578493071a1bcc37f86f5130e185c48e85eb01a600341f3438d827a2b3419d8e5915e6403c334875d0c2e0e3406947458df633920e1c1c305ce178c00a83d500f6090c54241c38bc60b9c1ea807b0486204c156828b00ba00543c681c30fa606b4413819b027a117c2df8ba313261d0c2f3898083870adc15a881d027a117c19b8ba30e9e1d2434c86170d9a351c6908fbb03862a4c0684243981e01762f182e707aa017403d87450486213249ec9f90f992136659827e86df0a2c5cc827e8487178c17383d5109a178c17383d504862cbc22f85bf00f601743a2813d1782132c1b7806312790dbe156836f131a1f443fa86e50ec926364858cb886df3b1424a813d055a117c2df836f100a1fd414680a70dfa1ff401580d11af218f237ec4210b6d0dbe13f81930dfa04f467282b7056a263411d836e931b263409e8ce5056e0ad41b74bc18dea24ec5eb4b858566287c430493d8ba624f46904b2f8bc60b9c1ea8b2f1099) (ReplayFast.packedGroup 6 0x2ec06488f28287118c2a185ce8193157c79a823b02d102ee05d892f0332050c05d800d0192078418f864700190c7e79c8ad7053e22720f0c00d01760c7c0f084fd1a52304a27ec30f1b9a1d54348809104de211441c883f15c21b4c33e8c1113a616b417685eb0b122cc20f0c00d01760c7c3c781e110850c7e56b829f149a1f1a064c1430192003405d8f3914d60032064c00d028628340cc830f001a050c0648dcd0e1e024405f8b1d09fa23646318ba48193032400641998332003405d831f017e1944413829f1025194605d8e471eb90c7e7238ad70f4506660cc831f001a2c7405d800d0ed6194479c88368ce314ac27246518ed602ec3288f2f0ce11dae00680bb1e721dac40d890b0ff91dae05d86510cae19c619283c9061e20a45158e850ed6030c703465787920c3c27e843b010a1c0467746519fbe208a323c83708662c2442144fd87922b8421d86c882870c7c0a1443b864a1b545ab8eba863f24bc05d41d18d3219f442a414389fa050c47a882903a2222c45b80bb001a3ce444f830f1b220c7c5468d750cf224544918749164a071c4f384ec83a316fc44580bb001a1e9421b8da511d621148168f3903a2236444f833f07920c9421d82650f923d6c00e81551ca9074605d800d0f4a10dc6d288eb111606ec00c8f79205a3ce44b388d9113e10ec058801d0d9220520a1c4fd03a20cfc05d800d028602fc32b882d17a619cc4c38ad11509050e05d800d0976050c45f87a9105a10dc3388da511dd050e15985cb017606ec00684bb0a7a05a42e887430e9e19fc4c386990cfa2d6c17682ef022208fc4c1894304ca022c14c8143089603b4323865093071e3441381e1886e36920e8c4fd017600340e880bf13060784542c8ef053e21220f0c80f09e607820c6c1330319274e15a82b7102620d442a498383a2195e32b853d0b7e02fc05d800d15361d0c3a78749130e1a6433e86cd1996274c2f58b5b05de158c0888d7f130632b414f883693a702fc15a82b7130632b414f8813106e0c3c54649839112209c42acabb1822062c0c18b8f1d7a26e473146578cae02ea0e8c0bb001a07443d484371b4a203c0f0d0a90f99074605d8657017600340e88da5086e0a7c3c741d18b7e14f454d8743130e332c3a486cd0176003425d87a3086e26341568843205a274c0f088d703a2227232bc1bb02d3157c29e85bf15363cac5b08d9d0e8608fc11b838f1266261c5d285eb02d2195a27eca690177003405d84fd149a1eb227ec00d160a13f40068a6b017513f642a8e1d10aa003405d84fd14d6003405d89830b0a2efa53dc6bf0765260e0158585017e0c3c525827f163a31840be819b18e6072227ec98309f929ae52687ba947f2ed43fe44fd906e215405f800d0b6a146c58e84fc9307215405d8983001918662ee86190bb5260e51f89831419299e2a88c5a8a5b0ab409b82a5054617742ed8fd5089e14b462d4a3f949a1ec24c1c5b50a36260c0158c0713bb08ec4ee4a2b9052208c742832516b1283652687b290ab003405d80c995ae032230cc54908d63c2a064ca4d0f0d02ee00680c910aa0d5430c80bb10aa1ea43f783d51df5186605d816d909a20b205dc00d019202ec30c8a0d16561f745a4845b08c602443ef87db0b7e161400684bb061e373431e875502da13cc18f8ae1151a24543a48d530c0e41bc3769068863f1b4c366867d0e92304455d8a9b1aa6099c134818b0ec105b63ee830f1b9a1d5435386d70d222d2422d846308aa1eb404887df0fb616fc2c2800d07aa1fa41988f3b0fa205b43f2841d15620c7c17782ed026604e4486431f855a0acc19f81ed1982153c1dc831e82db0c3c4f5832506761b24547849f02d9283630c800d15ae1e2240ac1d101d1186606486191656003230cc0bb0c323874449887f0c5b061c55d89150c5a1a4c3a482b5056e20546a38d5308c639e24fcc7430e9e261c34c8b5b1a8e358424f86088c3302ec30c8b1d001918462df85d30c221d2230cc00d0c322b5c3cb466b87220e541c98c3e8c3316fc0068ad70f3e0f243cc879517720c3c51f8eb91b22024c2a1853b0d6a13b45c78f98817702ec59687d28177032460080ba8c071814301866b0536085469143fb8d5e1d741a083fb16b50c7e023831e8177066405f800d019202ec1aac4331ba60d520b7c6990c2e199c6a38d250c4e36ec74340bb833205bc30c800d083a0cc405d498b81f61f1a30cc837107e210c187802b079216fc1928839106a1fd4325834115f62dd435286af0d4e0cfc4c386991ab635b479d898a82df066430c881b104e00340b78b1d1045215e015868f0d4a1d0c6a38cd91ac20d145d18d5315e105be187802b103a20642df83d507920c9442b834116ea1a9435786a71266261c4b286991ab62c5479d816f1317351c6dd4619801a006458e86190032262c3af87fc93170064015830f0ebe2024192864b06822dd40538ebb0d4918663af8804833306640068ad70f1d07ee0888aea833300340cc800d15ae00640fd419995ae1e32064c1990fde23d44c5861901921c124dcc1331a551f8668989d71575032630c898b03321fbc47a8849117e223c0c382b7056a0ab4048823b15761f8406486730cf21c2c63b86270c26330c69385c907963b0230cc199001a18643f7898b105a26e442488f5047632b4451802b13bb)) (q (ReplayFast.packedGroup 6 0x1c445368325092a3b5454283c6951b13cc19885e31c122a3c5468ac790362ac658687ba951f105c6274a8d805616fc3718711064a29b409e84950c66214457f8ed51326159423082391d622a161818a7b9c6e42aa536c825161a1f124e6c3c71153125476a471190462c343e146e3872a22ac31988ae88831b54499844109ea159435b464f861a150c1b88c708883110c1e783fc871702c405f864f017623441c587e3088212ae465883d0bc60b9c14f807a888302ec3f18169125e23321ecc8a9174616bc21d874280430c942df801d0042009c0ee819b162a1c5c38787150e2219f44f9893b0dba1d5c13d827309d6354c79d80c304ce150c6de438b8176061c79588cd112e02c401588830956232c28280030162137c2f182e700f612ec4538883030e28345148f2b119a16fc401838b1d72312429a853b0d6e11042218d1107b217a21c5c7c108aa220c25d8309062609a41c584411a210e2e2328a6b0dc509a61dc854f0715000e0c388a90c222e8c133826906261d3c00186990cce196c6b08d6a895702ec4538883112e28ac22a8a6d0a7628342f182e700f6061c79588cd005616fc25d8a2912ee20ec20e86b7088612ac7658a6b0cf2248c0e344ab914e178c173807b14f604c44dc84dd09ae082c1e284ab139929ee57f9091200d29ae7658b8f178528ae0c385bf115218445d1826704d20c4c3a1874f0c0218144c386991e76351c0c68e7e92ef061c5068a2914da14ec1928a2b0d6e110c1fe86df12ee1a6433e87571a8e3b2c63b8b5a9457061c30888a91746099c13487431ece1b5424d83fc945316bc49488a90a76111435b4a0d861a150c75c477181762082328ce4711c1193e05d882101763d322fecf4d1041150629e86511bfd0f9e234903c8163193c05885e305ce1e9c3e5801508f210ac6e243d9877235ea0c8c2390ee102c632780b11f09044e15a8cae8163193c423864f119e017c47981130bc60b9c3d3801507b223e4506878107ce06441f3864f0f4e28340dd84f30226233c415888d11420cc41878aed11b63e6c19280b10316060c35286c920ae35d42fe43e78c9e1e9c50681bb0226233c41585e305ce00544468435083e228446d830f064a02c435286c90e020d045478d75038e13b401681830bf902c619283e701610f6632788470c9e283427988cf00be23cc2f182e70f4e00545148a2b006e0f6419980b70a8128ae32787a70b7e044c41584f3117622344508331061e2c4c576853b11b63e6c0c581830ede36443b04a298c9e1e9c50685bf022620ac0dd88cf00be178c1738015097622ec4468435083e228446d830f162602c41928d910a8614ec352833d151e1a6c53d4a0d8c9e28343f64a0f8b963a2a506c1130c9e20ac0c385e305ce1e9c00a84bb11761f2c8328a28941708e46af498d88f21f22327c98d0c9d279e40190550f8126362f182e70e7f2b5c00a464f822616dc05d879d082e193c3c4878f13521cfa4c2c9850f15193e32785b68ca3370c54d464f8f1a02ec3ce8429082e193c3cf43c7856a0c9431983c70aca11845af464f8f421e1c0dd8bb918d61e2c5ae8790878f0c9431988510aca3ac47e98af5123d0d6e58387ca822709bc1e382e706b63dc42f18ad7022514961bc864e86b709bc1e3879d161a1e1a0f7c5eb0bda15ac1ad852509422a2c1e481ee878f02ec41580bb078e1e9a324c54309d1044646e80b70f51017e4c680bb0222194402f886111762f4c64085cb04ca19cc099867f130e2a2c14c8cc50bd617b4225818d0ab619224c6c98d017620aa4e9c2a30a6605ec272498d931a2cb20bac2ad056605d24c6c98d017632624c6c0bb047623b43288c3b10c1194605d9050863f04947388a0b052507ee53e8f8282ff368427440a9a0620d4202fc1110152017c34786910cfe261c487817f03a202ec430888d0b9609944a189210bda0a5c14c809302d607ea0bfc0bb03c1017e05d8111001a12ec054817f05da08fc11b82ef10c222ec02f417f82fe194405d831e80bf2bac02f85cb04ca17b45e8810a82ff02a4328800d0976044405d88610fda223445d87cb0b96294c4158d1520ca0994347869102fe061433f8987121e0a642f681d103f704545fb40a98b0a02a202fc2ef05da017c0fd498596ba1e1a4c1c3c91f45162e69b858a8f37105c3cd485188b221424b3c0ad18ad215654b8b6c902b105c4c2476f84d237aa002c005141d1dae1c38e108afb15f46e940a9815202ec2e687cb202a2032328c0bb0f4d075601881d483c320345fd882a83a3022c05cc26904e9005e00b80b900a9044615980bb20a22182054c0bb11f202ec47980bb01520784328876b017616fc3a1874f130e1a645ad85eb05de04442b181d08ca302ec054800d097619443b54245848a0152328c8bb131902a615b82b503c202a405d86510f4e07443b5cff51535074645d888d03a21d3a328c2b310c202ec423880d1686278a323c139047e0bca27ecea118650c7e7b6880c83c307840544319952e2aa20f0c0bb0347416c41540a9817623e405d88f3015202ec3f640c9811e00bc06840a983c2032411d85bf0176003425d888d11763fd418c80a903450c6645d876e83c302ec3f680bb001a12ec7fa88bb047616fc79a8a9b162e158c3a7869905da0bd415b83188333351c73c8ba28193032405d88f88193) (q (ReplayFast.packedGroup 6 0x11e470940098162061c0108a0d09760f540048a2906b104fe0c384171f0216fc05885e305660adc15a8861027e2a3c191816d112621fc44d8ec90d2218846a382a882db179c15a82b7055a105c0c380210056065c09e816d15fe1d2411c8fb4827f0acc43080b1150a061c01080090ffe287c3de402186063fcc3084009830e3cac5a589a312c21f1c7f98a2a8007000c089838b0162002401088370bce0a7c3998885027e2b7214fc5e70b7e0adc15a8835107e210409e84951326118422c829f0316060c220429f9e56285c5468736804320dc14f818b0306296c41f89fd00410b8e2a785a8853f3cac010c429053d002600181130b7e02c41c58a0f0042224c43f8899113604f424a88a913260ab415b82b508c20a34053800912763b247b58d530316060c5c78dbf0c61002609e86910c7a1bd469080d1019a0b540044021816200840be818b0306179c171813f115227f43f3892f11c504fe0c1818b0b7e221446a89491daa1a44249893b15363dac6a9813e85c702c42f382ad056621841718ab107b1179e2df8ccb115e1d6c09e874487b30ad415b82ad0b7e0f64566813d092a264c2308459088311046a9853b0e9e1d3455e867d0df60b5475e43d98b7e05a419283d9027a125442886331326159423084418d6a3ac45c78605004e021c59f43d9855a1f9c66788e285c70ad415b82ad0fca22ac46a88050e0604f4145828d11ae066c053816911b20b8c00e80d1168a18ec31f890d12661bdc2f382d4804302c453d8021110a22a444340218b7e19ac79583d515ba22a43f388e30a26194479588a911c60c941ec864f100e110412a86730d1e1a940108ecb05de0d0c360813907652b762df88d515af3b24568c691129129ee05885bf0cd60ab453d888515631f6c44390ab0db60a2c38186c703362c54444466b999622ac335875d0b5e3a7253dc2b5056e0ab47958a7b15622b3450b8736959b1f9c38188e0942f04e42df8ec9092a0ea450b4ab1855a0adc15a8a7b151a1f9c3728746951b0c942df813d1d92125431988510dea0e74264856507523ac253dcf2b0b7e235409e8ec9051a1a4431e80a71a420344013890c941f38241c549fd8b7e14f41d58a9b0e861d3c3a489870cfa272472985eb0bda0e8c2b1849f1d7925de5a5892f0ec61f4450f8776875708fc1d58e98925b10a449389a3125e1fa2493c7eb1b4a23aa39bc2b5056e16fc63b80491d961c843398915130e1d2454d8d530a8615ac5d785e88dc71f44183ca1f0f59000e089838b01620c1c1ea8837125a1cdc0158187106a283479588390dc620fc42084f30c42000c22c8926925b20fc41a84bb030e3cac41c83d5108a25dc4d18842924f12542df8673122a261c3a48d9f1aae41ba183c1130b7e02c41c5818713fa0c1c449887f1132226c76484950d223b546a38d61210e2ac2183c1870b7e02c4183892712923b54347869107264204764492781620f544008a8c86b3283c4304307816200ac0c38a0d1e5616fc1ea82ad05660adc15a88610dc613cc0cb813d15fe08e4563849513261164493826f00920c1418383590e4215ac61f4927871e0e4420c426f830e249c7584197830e3cac0dd826f0ef6201c3e288e303da0d8c7e0836b032e24b2371c02b030e16fc546813d15fe08e456384951326116453d8acd0dc622ca53dc305060629ec4444acd830e00ac09e8aff04720ad415b8a0d135a249e310853b124d2b1e15a82b7030e22ac4428ab185521882546c887115e23544bb88e093fb044c0c3838b085227f45364a85830e29b64b087ba93fb0e2c2148113030e3cac4fe89a3131b263451a49fd8162061c21484bb07aa29b40c3842913f929b64b087b90f7a25dc3e349fd8f86258623c8a3482db00ac31f86a91e2a3e541a04113822605b220cc4c91c020d0a089c11308320e2a3cdc7430c89106620c88128e6f20fc399c8a91081106658687b2853f1f542de884482270e2c4db8ac702260e2c0588419053e1ccc5968823104a1f4c24a81ad15ba3b52399c827161a1f1a14fc0bf0e6e0a7c7e687328e6f02fc4fe87e8883316fc0588e090dc61cdc40c8823104a0c9424a8633027a21444c984191daa1594230868f0de63ac416a8d208e6f29b4388849520460ab476a47119fbe1f922f3c5e709ed06c649787d28227044c40d8ab10715044e058838b022626dc0d84541827a3b545b28df2836306c441a854102fa204c4b087b28a8300ac41f85bf10721cdc42041b18852204c73a87b2822706c408943c786c61e6a0d8c9b70715044e1e3838b0226206458687b8822702c4388802b03621d9c3d888270a8205f40c087f30226137c4d18825092a3b5415682b310c23f04634892d8a9e1902089c81d037616fc4148fe90a7a38cc58b8a9b07561d3c0898fdc8a83207401585bf0a8220a44d188250e6f04f424a8aff1daa264c1198239056e118422c8fb51d621d2429d8f0c836302c405f892d02fa0a0c04e8c610e6e06c43e3492d8162382458687bd005631743e28aff125a12541198239014e3b5406882b70c7a24ec7da49cd90123f343b249a388522fba496c28d051e0ab40cd82ef125a07221e3c0b1071602fc2798331078e3aac41b80b1107220d438888130f66273404e89a310810f1e058838b151a05f41e3881b12c21eea1e3c38b136e02c41c58e090dc6) (ReplayFast.packedGroup 6 0xc05880bf02d20d5421981f506b20e0c76b8ff7131905a60fa877109de02c400180bf06aa05a417941f5800612ac0fa80b1017e09fc630817101761cea114cc6100a208a470a44438112218203dc5e305ce01ec3b8416d8b7e1d0c4c38ccb0e9e19f43f388d5110e05b422145258d22247a277c0bb11a112ae21685b687ff09942df853d0c8a1d0c33f898707fe24a2221c00913f10ffe54585eb0306348a0b4c5bf0176220c45380bf0c8a1d3c1ff87e302d212aa1ffc69902da344a1c5cb0500050d6600180b1017e0d644148f3906a90d6641680031e7216fc322874f0d3216143b38fe905da1ec45c287f2834708ec1768d430d210226159838a8007000c27780030112068c1ac8b1d0bc620521acc08901620d644978e4707fe02fc154435983460d6400142f1874e314a0d1c1a3011202ec768408985e2178c1738089163a110c3e989b700f5110e044800305e202ec3f1841714761eb20d1c1a3000511064648e1d1049022617889b70112000c05d9074811302c417880890a4a15044db84410a5a110a2a0c541082e159e7c0871c8a831104179852d8056017c11d8883119237e409e83a715ee1a5457c89070b2a0c3427387130932124c54e8ea28a4b2c7417844438f7e20a2220c89700be227a1ffd02910810bc6044800305e202c21fdc1870cca25421ecc82911c63fdc09e81da871704f465b42f381762332178c2f105e6176c2ee854507310bce17883d906b226743dd87c907161f7c3ed87d30fca1f9c24a813d074e33847358d8d1e261bcc37f86f50daa261c34c89f314ae17bc17986470b56162427583ff030636ea1c5c23b00560e2c24285e10a6a0fec2208133027204f446a8887030e2d0432f86610cc6261c4f987291dea329c2c7830d0ac62ebc6aa4441805608ec0c38af887f7208c4128495027a241a1c5c23b18ba0bcc34b86fb0716208c741882487b30bc470280bf01f21f5441b883f108204f424a890714950bc60d182b5817e03e40fac0bb107903e613f801913663182044c00301620acc43085e30112240407c81f5082e321440a41f58bc60b9c0fa8b1d00f507d6410805f125e20a207cc2ad017e03e441b81759a7e0a3207cc2ad011205d42e680bf056a07d452580f90e790ad6044817506b20bc4497884511b20ad447142f18b0a0bc215ace47056a23aa178c7c30f8a391c17841759202068a044c08902ea26dc0d1438b847600ac62e8ec281130ab405f81750176022444b883703ea1eea044c0bf03460e2c7d68a4d03ea21043ea8089107d0e2e1c587c3092a1eb44d389fa83eb1cac0fa438b86b21f120fac485054a178415181251f7e07d41494359885232120d1c0bb0bc60b9c410807b149a1f020bac1750a59022609e8495047634844cb8e6a810330cc79d890c80ff2b6400f80890c1501de30b86671961000e03b81bb000601fc47288f911762234058838b10c20acc04088cf06b220ac3e5809d1b2502062df8941016101de00188a101621fb4015807f11ca04f447c85bf117622341c58861056602044a48df307ea1a3c34886930cfe261c49d863f1ed62a6c5d18f150c6e150c22c80771a7a2a24059407f800602c444688bb11f20e2c430807f0376068c1acc2b30b7e065c1328f7719b20bb409c81d90a7a3cac11b8a9b0316060c771874e83b32434109820d03b217aa08cc3c90b7e1a3c348867f130e24746b68b5b0bd627ac24f8089011e180a03fc38b10c212ec00188f911421fb403f80b10b7e22ec446882b150638745068a291d1501fe001880d00fe0d6c4674081917602c446d802b056616fc1778df30d1e1a444c3893b16b6354c5d1844307ee35b41ac407f80060e2c43082b311f202c4450802b097616fc45d888d061e364442b867f130e04641ec83f500fe04cc09c85bf16b617ac25086eb0dda1a84315832b0ace0ecc303407f85de37cc348807f1276356c14c81431aa60204135891887b302c400188a111f222ec187888d1b22215c4c383d500560acc2df80bf11b610fc1e48b5b0bd635dc247849f08aa118c1ec813109aa0e7c1a286af0d4e1a644f9893b1ac22a540cc43d985660bbc6f9869907f504661878d91005616fc5898f3b16b6150c29d869b0dd206341778df30d320fec08c84a0878f07b47be43b3861a150c1a08d870ba10e2e001905086b300ac1778df30d3202ac7b383fa856f189435e83b2856b0c9424a82ad05160a340cd80a710a6100a154c0191352001a0cbc2650b7e1a3c6648196853f148427a419784ca0acc2df868f0d2219fc4c3890f12760a645ad89431536287408a844b010e14920b6c6990cfa351c63b80099d962bbc0438bd4800702c41c5800300121fbc42480bf136e26a43a0411383362e92004c113000602c41c581870012239c09e81db027f24f443040098f9a11e4214886c80070e2c00184171f0202c405f800917fa3aaa004c38b0226000c20b813f0716044c001816d0012105c2df81970bda123c6f08fc90661065e2df875d0eaa19f449d89df1536099429e897710c105b600484170bc60ab415988611c122a3c1988da50f5a178c1e387d0827f28d422a861117460c24678874e801316fc0588187027e00240b6889310fe2b5c44d416d8bc604fc0048a8f066202c420b802b0a822002004c187082e29b40c384170b7e002466587bd1892)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc0a181d994fa2dcc39e41998bea0a8c0bd8b62832f298c41f405d855a065c105821105ea1a4434989f30c7e29a438c8281010a414450d8ad9033209fc145805d02e211740db41998fea1ecc420883703b60d8c595877e832f0ab44a98a690e32065c08b811b0332076482841db84fe05f479141d98006033431d863f0daa1a4c17a823b1522050c32c827f03261d1c2da8b1d0a0a3e9441f419994361bd4504416d8162354c0b689ac832f000c534871912a60a5415f8cf5158a351a0b6c4630a86175a0b4c93b016224742e985d716ee34d42e083770c0d050e4088137900e298c402411988c62d3a058c5c3048502264ad8aba804309945e2400d82e23182001c003001a0f542e6802108e21772040c4e313c5017e11d8866801b0084467800d0042000c467805f08ae23ca001c0b10042000c472813d11f222ec040882b101a0224177819711610206010880d06b60202001c021016222ec47c8119105620342df808900061f2c44a8861032e099417782ed19b204e40ec80b1004222ec0cb82ed05de08dc0c689d507fd000e044802111f20464415880d000602042138a831dae23cc3e583bf08f22254430895103b619cc09889871ae6135208cc0210102000c2138e750f95027e55d801313d5020601088cf001a008446788f9013e20ac010888d117602c4316809100be23cc00183bf0b7e326447681190f96050c17782ed026e04cc09c886101021d444a141438162024401088bb111a1a445408c8c826f008472d41198042223445d80b10c5a1fb402f88f3101a095400185150bc60ab415988610f9604640f680470a9e08142d181e70b05046601082ad05660f1c430409f8042233c47c8119108e022400183f50042233c02f88f3193223b404f87ed0a2a20340ca82550bc9027e25d80210b7e22ec4468003066a4144430809f0d1e1a4449989f3127609b46ac81431746354c22d86b50d4218141938b1a813f02c46a38d6105da336409b87431aa6027a09bc003066a008445d860d0d460c9c37885bf0cfe24cc4c3862f09f22d6c2b2819d0942282c225829a8233008447c802110ce022401084bb20a2218401080b111b6017c2df888d026e05a434786910d26261c49d866316b617ac0a18a9b1aa6126c08c86b309ce35ba0b4c02111b6017c2df88bb111a000c19a80b11a8e35841778cd90c1a182461886f10e4605a40a18d53033105a63a187490daa261c3668b7503de02ac060826b0c0a0c5c4f54137804202c446d83c90b7e22ec44681371a8e358466c860d0c4e05a422d84630d76354c2b28a4882d32c7c4b5826b1cf504de1e485bf0d1e1a4434c89871276356c136891b16b6050c6a9849b19cd027e2df80211176223405881430331022601083b080f70e642ee40218006008475480bb1e723b4403d4021826e02240018021185e10b41c580b1072e05b43f387e90fd604f465d8003016202fc0b4809f10c225cc622416d81620e2c0018021011230bc09b842d017e05a40b681f5013e21842e583d9047637e43478691130e243c4a8831c813f3e0404f8485082a1784003852b06c6155204fc1fb09ca05ec04f8e4101e507ee1b4853301e505b609b8089000610b42b34169855a0acc4e988608113000c09b842d1612008409b808902d21f541ea85cd1026210c0c3848d1496178411d853503f905a60b4838b0fce1f9438c8443016105a60fd8003026e3b1c058808904de04f411181fb000609bc058823b1bf21a3c4c38e530d2e1bec34a87130daa04f40b684f3066a328415a84951eca295c840839d02d20ca215ac26f0006008409b81fb016208ec6fc869113e6022421688230f86061c242869c84df05b41c5880083f702c40b680bf055a0acc430831f054905b61c58003004204dc76380b1011205b40fd87e70fca1fa426187ea83f702c41ea81f5027a07ec111c8d910523fdc24a900683f7000c19a80b1047637e434786910d261a5436a898713e6198c3898e5303f62a8452b90ab1fc2171c6938ab483f7394c44288d7104630cc0c38d2719422ad20fac8e31fce2384412897f0a6a25f43e2416d816202fc15682b310c20a9409290708113000c09b842d016202fc09f87d5118202220b4c5c91b91022609b80031d8e000c09b842d004228ec05880bf000604dc216813f071631744208089107e21144218495184904fe13f85b918c208a445c413780061bf4058838b056a01ea044c2ad026e07ec3fa402180061bf4010404984460a8a010c049004207d4416800300f610b405d87ef030e0e6c51a4021809202c401087630fce1f9404486e310c100860fa8003009201ec216813f0162061c0108169115222ac4428adc82d3061c0b680b08043061c2df80b1017e178c0b482f3027a12542f3899308aa118422c83ef010a3f6411c802104dd0bce0c3816d82da3fcc5d14169830e16fc455888511aa3b242928ac6827f02c44118767104a02243f98861143e1ec2024c0490fde000c05880bf06aa23d40fa882d030e41b409f404982d213cc2df8003016202fc1aa843303ea0d6402487df0fb61f943bc892715361d0c3a787ad130e1a6433e82f316b617ac1778647093e158c4dc8ecb030619a2179c763170a1f42024c5bf01623b5c45b8b4b10c20acc0cb89511a8e358466c8673122a01244c387490e4217ac6a9856a82d3) (ReplayFast.packedGroup 6 0x3f542ed829588e63e3c2a4881082eb24bc6178d988237000c010801f0bb623f203bc8fd149a1f3a02fc5f71b9628f2010c2ad049a007c02f8091004221240ba8295027a239c00182ad02620ba43e68bcf0bea17dc247807711ea10543f783c9023622fc09c83bd057e085c22186790c263ada221c01f00be0244010884902ea0a5409e88e7055a04c417487cd179e17d42fb848f00ee23d420a8d650fdd10567238f3911de373c45143bd855a007c2fb848f02ea212402f8bd30ce61b546828a9080ef15bc2b88d1911de11f46ca892f11461fbc19d802b00ee1b7a14ac05f055a007c424809102ea0f242fb848f1a0a315202fc29500bd0e6e656881a81930324149436f9c8e3d3c2bf4295855a09362fa85dd16fa3f542ed852906d507d629882270afd033629a8cf88193377c7d5405f80be0fd4126801f11f20ab405f80c907aa12ec0fa40c9851a0a54473405f855a017c41f80bf1ea9017e0ba80c900be20ac156817514c6032402f8825019a17d42fb8557091e161409e836f1fd2348434b86fb20490dbe78b8359874e07be4ba868c819b0ab441485f70bea12bc2b78c690a96176424387b080bf0ab415882af06b20dbc0f787cb03de298c472805f1a421a4c31f905b0fda2ffc450813d0d2e1bec3318691123a0e6c053895301990e6e53181ef11ca1614149819b07360da425785fb14e2371a1cdc7ed201e22ec0e281cb101a05f40128e49050a3ea4042851f1946336a1b7c5f50bee12bc7ea85db0a52316a1acc35903de23cc2fb84af154a176a1acc8450bea17dc2b784af1faa316a1abc7cd08fa239a0bac01f1092237415681ef11f103260648823055a007c41685f7095e3f542ed8bb718d1032643082ad017e0d5c0ba82ad0192007c1b74357907e093415680c8849b007c42441979baa203a064c2a30bee17d47ea84af0a620daa010c8f9003f000c00f80c9118620bc4488905012223a412685c5055e0ac45e98915048623ec47b819711be0f2401042e383363e72126c0030192410a0cbc41d0122000c1ea85bd0fe236646b283bf0a220d5c33c416f83c62f1a064c0c9079205bc04883ff06b210540b7c359003e0ab4412813d08be09342e2816e81930d640cb801f055a032448288af110e110c15782b117a624543a4839b06b6241446a877b07aa02fc11785f50ade17dc7b1892f095e1f9c1b5844104b604da0c2c691030a24ec08c868484b70ef412d82e288831444220889a88870d640648415920a0f8e68d886083832d2422a8091121e247449d8c110b5a16bc2e883e30a6a3272064c01f06b2209422f813d104620741ea80bf082a0704117824d0b8a0abc1588d7d0ba61d3c3a4874d0d32185c36686fb1a420fb47dd8efd15e62a4c30e80c915cd0936430801f0d85070600f8359104a117c09e8767032e0ab42fb85f51ec6123c25784b30ade31a40e085c5132507061de801f055a17d42b8882700ae155c2fb848f06b2209476286f512761bfc30b86990de624cc22f813d003e20743b380031a42175c1088535057e093408b87d301a2070427b4415803e20aa1ffc5c5004107ee3a480b1117607ea1ecc39304dd0c7e1828e2120bd046e08d831e878f1b4436b833a87633ce444c839d8a7a257c2d58d7e873702c40fdc6930e9207ea1cbc749198d081e087820687172d24231845b012216bc2088c11014e19ec48a80cd0c2a1d2409988fe87072b8470f833a86b30ab40cb805d8bee12b4531805d05190c5e0538a3c832f007c1568359055e0ac44098bd3122a1d24132809106da20d441c8a1d0162118c0cb8ea5198e34c44d64197908a065c1e4831686db204c482884086b720ac48288e486b32184156897886ab02443a787490cfa1b34608808913d50ca62938742863f043c08b8c54863b2d242318091027208fc4b142438d261d24121431794c617d42b883330ade17dc2478bcf1026211c0cb8c5b108630441dc86730cf61b5430a833b15a620dc18484330a220d3a179c88d11763ea41b689ac849b093428985a8856b208c41d87e48567015c13642239656300445288f1163a088a14dc2310b4a153c40642958bee02f625680bc84df0e4472f88aa84db17dc2fa84ad1eb1090e05881fb9d4a04644d68cc71a89007e00f81fa8447195c46f41fb8006076e3c2875f1021031e355834280bb02fc05e401f80ba218415882af055a007c0ed801f10c2031c0f780bf07aa07d6145828d0bee17d42da85b71bbe04b4280843d096a14441b4857e83df0a342fb84050b6d076e156805d018e1714420813d08be05be4cd8992818f02fc53185f70bea2f3c24784ad1c2a155c2e2883f0f66031c3ea87f502de211411d853d1b5505be3b485750ade29e402a8c5b0086153c0fb40c7925e16d472388450a2e210c32288370e861b5419d401f8f96211c45d888d10c2171406388e5027a117c2e9874f0e921a6430b86cd1f763e1c3f6891f003e18243078604818f211c45d888d10c2171405f84bb14c6236c0f781db03ea08ec2e8874f0d320bd43a486cd162e031c03b808f02dd07d62c285cd1fe907be47980458bee17d45e784ad0089076e2b487ec808b1e042ba856f121201547d4847d008a300a02ec2ad00ba000c461819914fa1c6a0ecc5f7028711444dd405d855a017415280bf02860fd409281d90fea426c3b24143827a)) (q (ReplayFast.packedGroup 6 0x206c4e48e76802f004c2be8c011ba224bc5958017008a0f24063868f0d221b544878bd3067e0b5c2fb8b8b0191031e5a4846308b6161400f82ef05da04cc09c805d10fe224c3ee8233137226b41aa8d5280bb030402e838f07220f643ef86db0056031a02ec3c900ba24741b240c18fb600ac365405d8c7a007c177813902660bb45a4846308b602441e4805d005608cc06789b9135a02ac5ea85c115de19ec30a8ad3013f0c44535405d8e1e1fa4486832513950116009892f0afa374459583d50569005e3e98823104e0f24595881b0056207425d8003002e0c9434786910d261b5448e893b0c7e1aa419d8401016203041a080ad15b2128c1ee81690dd9005e595881b005620742c284bb003e000c17782ed1a8e04cc119860d0de22e044118325002e1a9435386d512760cec05884a2802f0d041a1830b056d004e0228013105615c400b83d5017e1e043e58b4908aa01740ac80b280bb1e045b5843f01f1004e00980459056024445d888d0f9623cc0228b4908c60174348890f123a027c342405d911a007c177812705d9011625d80450d22243c5e9886105ae225409b4045911a007c17782ed026608dc40681fb122a2f4c4564013802620ac00bc0170d22243c5e9886105ae017200bcb4908aa007c17781311a0e129c1df84dd05da08c43e5880d17363ea4134854f069616a2009c0171056223402280910d223f44231890f1576373400988bb0d0a23ca022c88d0662007c17782ed11420114093c133117623cc11b811b021b0d544dc4045803e0bbc09c813305da22ec46d88f3023612a436882370e9e1d2431e838b137219f43668ad30112304200bc10d1056005c34786d5008a23b4450848f0675043641583d5017e005c1fa843f003e2d241778455026203e65f5878101672ab4136401791b6007c25488a1111a01141778133002d0116348890f0f021f2c5e9845d10c1005e254801f05de2d240988455126e005c3b98f62802f007c177813902620bb4254858506622d2422a893709b20e7c022820b002e1042022cb4908c6116c0488609121a26b431b802b00121704339867b15961ab4067834501660f5c51040218036211c010836d160a007c1738045163a204c41a8839106e211441f86d1063a1a4417782ed026608dc08d83550c1101162be81b50a2615c45c18a25186e24440d58a651dce0b82010c021160a0db2010c02106da0cc400f8003097637444098835107220dc4218845107e024436883c716921a4431e8cd508b6118c17684a3198e0d54375402186da0cc400184bb1ba200840998813106a20e43d98837108620fc04883c9064a0114339867b0daa185419d89eb06ea334c25183110dd61ba45c7869b0b822592022c0910ed22f4c19f845d091e397c06586d680430cc46e884bb003e000c40988350f6620dc421883f01220084175868f0d221a4c36a890f123a373431f833b1822334c0448cd50dd6128a010c091107212ec0018231004219cc33d80450daa2b2c66a833a80431da45e98021067e144c22e810d0fa9011604886730cf61b544998acb0c2a0cec0698cd3004e128c77c8be6804316cc1928bd3067e117424784cd1cbe169c36d8557197d006e426802101f2006c00f804502e621842e289411b2d011600c801f163a011443085c5024e068c6034127803e064c2db8433037602fc60081270509030609883c9064a0cec2008343091e03041cf8b9508aa13620c9c5b708662264015819313ba23620c9c1bb017e3004402812784fe31840c9808f845206da00dc7b3003603e40938199003e161441a88390ed2210409e845f12820bbc2e085c31be21a3c34886971266247449d8a1b16ee1bec7dd85d7011e0ddc76284cb123217fc24786bd0be617dc2ab857114ca210c02b819d1bce13ea093c01b01f2008400f8127108a344c348893b164637c4322412785ce2cac3b48837021a11743b485f30bee15bc2ba8126821b06ec2be81b510860c94247864b1cbd006e07c8021003620fc0868199908a210411d813d08be3b3a086cc2f003e20e44208837027a117c01582ef1be61a4434b891d02d21bec7dd8639021a02ca00dc021033220fc01080f907aa006c43085c5003e068c42241998afa374441f412585ae0a2a07cc021017e066409283f501f10a1640486570ff9049600f871105022c74042812514362b420cccf2f0fa9006e5318c13083a12a46e882db05b217cc00d84ff122d02f62fb80bd0519049e1708909024e0a542298c5a8043008447c417385ae2a5c022c2d70089049679b87e6808b255c4ae81988043211c3e58867003e02fc010847107ea049443085c502e621842e28781008a0b7c16e8aad12120ef41e284a70be20a14348893b0ba2174c29a84551b6e1692142c2ed04620a6c7fe880c82e7007c225412590ce06ec4ab82d7112a0a94092829320c241c2010c01f11ca04f44a082ef0b8a1a4434b886100421bec4ab80851d8a0a1424782d302e62d8c5ee4471908e007c46d84a90f96219c3c08b67200a218416e8aad0b8a0ef4225c8f30476112c17643bd8f020ef222ec5f705b229941dec909126e11b41de445785de0bb4099811a88971a4449d900888870e1c26c43bd8be615bc1b5829588fa342a08dc1190162331a010c8f91436239200fc02100061f3c08d801f11fa17747ea8294857f) (ReplayFast.packedGroup 6 0x15c486862b135a348455e864d0a461a3c0768ce2825312c409481231f52011c08041858bea15d42fb80b308f224245e784ad008603d20bac2b1055e09942c288bb00b7263c486805b167d027e06387ed121620ac44a886104ca171444688bb0026027c472813d02ea0bbc34786910cfe243c49d82970532250c4908a1d0ba205ac2918079011a40420bac0c70fda211c44a886105620abc485882b04ca004c04f88e5027a161444688bb0f023d8c02b890d1a42263c348808d121e2312036c06d048a075a093c17918c1031e06387ae823728744a28942813f0fd4467811b024e027c1984173947a0b5c3728b7082d30e9c5d48e44827f105c2d990271d5504de464841711a9027e2b887810952412c6b4809f1f51049e2548bcd1ad20f9a08dcfe5119d031e00987f5101a046c03f80c710c2049c3f187d3090a09942ec8535188624a2093c013125e391c2da85171006202c40487fd090a38244db85d9100e201429a83a7064a360c2ab801b8bea17cc156801a8237203440787d1125e202c29e880f00261fd440687d110063824403813d1d521ff4497880b161a1fcc08d8e27100a049c15682d705de21846a88690824f0a34381828b014e20240cd83251e95046e3e8892f10163aa43fe8e09100e0e9c3ff87fb0a1a20244db8805064a21446c18c710ac21564189830d0d761ad432e8b8f1252060c48c81a101563d2a086c6b50b862a1a07cc99905ea1a4434a893b0e26174475285930b860dc435b40c78bba121476887e2818b004c41e407783163bda017c47318d1007e0fb804300a9005e6848aa30a8a202a009c0130006007c03b88e9027a0bbc348890f002e1fc40868d0f105d005e001801300ee23a409e80c511ee007c17786970df6403c349863f0d222474487868f126622443c288c303761f3c7c6882f0122005c6088abb03a2267c0698ca30b5e099c005884b014e2b4c48c8601051e29dc84e861b033606b402a88f100ae1564017833909f501de0098003018a046c46f83c9018e20bc04880770fe2049c47e8d650cf619e430a8923190e3f1a063c0130006031447b80770fe208ec08d88fb003e02fc6898693109603e44528433027d01de009800300ee004c00188fb018a23dc44888c3018e3ce473b88a4824f0244009800311ee2244461801f1a2606143f0411b8026000c58e88fa81f300ac4e740c58026000c47d811b01f20f5405f80c48237000c00988fb07aa04340ba882e821b000c00981da81f3004c00180f9044620bc1ea892f1656366207cc0030026212a065cbeb0165032669281cb033e36ea063c01f0e16272434c874908ad03162db8ac90879030659288a0813f0ee42b8850906fe17e42cf806f088502264038e490bb61774239904080ff0b5c126405f85ae017a02ec2651061005e00f8de310c1004e00b805d003e31743e5801307aa01fc2da82ef0d2e1bec3e487c50bba3f5422a848915e611343dd850b1ead01fe2cc85b480bb004c2ee85db008b3f54239852b06d5008609082e08037123c1784017802629343d78fd50c31004e00f801b002620b400b88e7027a212447c82ef1bc61a4c19f863f062e267a00bc82d002e23d404888f900421fbc00f870480431e0c76e841511b9005e47c8b2b11460f544978ef10fdd004e00d83d5017e00840098017120a024444388af008a08bc02e8691121e247449d8abb182204642d78dd90d09017648288af110e007c17782ed026608dc12189b9122a1b3460885af01122b4a022c017120a02441ad892f0fce0114348890f1ac901161ad83d5002e241449787e708821614482877b115e221c048801f1692351c17782ed08b6118c0998231046626e44d682b717aa147c2e086730cf6245449986ad0e92174429a85210b5216842b8857511c2011444d83c3076e2ab402a836b096217da022c02b09ee0d140de83d7013d005e1ad801f104a04f44a082ef0b8a1a5c19f86fb05ae266c76240138042006c0098017008a0174723807f0d22243c5e9833f05ae17dc5e78a97175617d4256836b0af601541dd890f1576310c3bb8047038101fe0098017008a007c177813302620bb47238b4908aa116c2318d8f018e01fc68982370fbe1f6c065407f9c8e03e202ec01b0042004c00b8045017e0174348890f17a60cfc16b8a630bea14bc1b7857f0192089c5f0405d803600840098017008a01fc00f83d5017e0bbc1768131026604e402e80c1018e0f245a4845508b6118c0628433076a135c24784a7063e03e468982370fbe407466040f98fd608cc4c040c5913e344c3ee40c1883a304c25483491ba1017600f82ed05de011403f833501820cc45a48dd108aa116c231810d018e017468987df0da20312063c8d91a261f9203fcf39163a007c17782ed169204cc22d8463021a01fc063887f112603e444f410d8266222445988eb11ae03e611b80cb821a331a063cb4908aa024403f80cb018b0c941e481310dae1a9c19d8401091e03147f584d880ff0ec446c4045803e20a402288271c8e1f4c689869113e639dc1cd40459052206440e84bb008a1a44349869513e624ec31f86630e2602c408c8ea50d361aec35f80c70fa63fa403f853d0bae13a42cb83dd19ea0eba03fc02b1a4a072c03f819f0319031e79c8e77103501164148819103a007c17782ed02663fa408d8f390e92))) (q (q (ReplayFast.packedGroup 6 0x1aec4d682f50c46009c34a804100c903ae094809f018a016c3f780c310c21f9409f87d301661f9c3ef87db027a03e4042808d010e01e415682af0562032c21687dd04ca17143f58c010fd20c940b983a9004e3a9c20c834307ee259435240cb827a09942e287db0fbe032c3f580bd1cf9032e3ed87df17de3b1c3f481990fb902ce062847901d6016c04f80c50852030c430813f0fa609943f780b302521f942e287db0fbe01e40988133027213741cf80cb0fd61de40c9816512522c5c0468087052e060c1068bec81971d8c06540eb8186218402d809f018a10a423c87ef01d6030c43082b1055e0ab404f80c5085212ec02d87ef027e1f4c09487e50fb61f7c00987eb125a3b1c3ee8a35064a062c0c1818d023603e41ff864f02720f440c2418d8ec6021c1598bec827f016c0628101961a1eb2075c5c50c8a1d3c34c8cd90cfa1f6c3ef8b0d0fa609944a18273010a02340438183134218143f38fa707da1752061c05b0ec60c1c06340b38faa016e06280bf01d602cc080812913521d04430809f1d5202fc4d4813f00b6021c046813d0b8a099406181ab036a01e42e2813d036a09940d582af056206340d141b599ca350c37a41ab99921e6a0c6c13d0b8a06aa061c09f125e218475480bf135204fc02d8087011a04f42e28265111622dc46c889f00f20ab415782b102e61c0c475832501863a9a0b9c13d02e5030e192808d014e030c14483b30336063427c41a39156221444c8f490756411a0b9c609121a181417a81831c49016e09e85c504ca263c4a1811b0ce619ec48a846108b2332437d86930e92339466c82ef198e016a09fc09f1c121d1a094c0c5136e027a080c173016703ac080812910c2017409f81a3106a20e44248845108237c441f813d016601e40468087055e0ac40d5c0bd0c89068e09f80eb025201744308101013e03147638835107221244208df1107e20dc09e80f900f202341568a2510860666192813d0bee17d42478557132613d4230818d8e1e24ec76486311aa6060c6df413f81d604a44308101013e03142148b051b4a16f402e8835107221244228df1107e20dc421853d12520eac32283250316060c3a1874f1266259434c84f507a233642b0892a82531ecc5f280c68203027c06280bf027d02ce09e8275122a1a4c66c883510722124059884481d7027c06280bf01d626dc15440ed9c4e123c8138de081d7031c4858812818b004c46880eb010a031400987e3018e3f6c41087c120aa218405f80130fc603b44d4873a81db027c00987e31106229c09488c9027a01e4156819881d7004c4688883114e031c05f8101018a063446380eb027a03e402f886081d7004c0c688c7013e1f8c06381011106229c05f88c91c8e3ce44658897064a03ac099813900be21842e2826512860ffc339867907a20f3c33f893312462c5427a81c70432189c4f2860101da2bf2075c013031a231c06381011106229c075886101f301e407c805a81d70b5c51e85f7014e123c075864283331b9439d418d8026027c3f18129119204f406381011106229c0c6886100f20ac449780b31199063616b8f790e0624bc2fa81ed0afd04a67238dd11e720cc2080c0131b46208207ac551203503ae2d78c54817b09943a1874f0cfe1a6433e82f504e608fc3138ebd13ca05ac4b2829d079e03b204fc013119e3ffc4238013119e1fb444688bb0f02031c47c890b1056027c47980bd031a04c4099813d0f96239423c88950252218446d85c504ca064c0428165053203ac0808043155a03d20b2c2650b8a1a0c33f868f0e860bb42e88be9079e1ae207ac8610b8a23cc3c08bcf0bea17dc256816501e9064e13285c51286046c33989150cfe1a4c3a4829905da207c2e8418d818e1fb404f80bd11f2242c415888d117601e445840bd817a1f2c44a886111f2171415682e911e617d42ab8ff51b5503d67d4804701e905d62e28bc9128504a62098bda817b02f43e540f9856205d205ec2ad0bee123c2fa8557017a236c47c88f3121620ac009888d1176225443085c504ca0abc1588175011a021c07c88e51326118422c812907da0eb473341298c4e26b4094860081f323e443085c50bee17d44798781095a05945e784bb10c217d447c85c50aae23cc44688bb1fea03e42e8823f0e86189c300812912ca0f3c179418584ca171430686270dce180423283cf088e026c362816b0d0e0a720bac5c51286263c48a87490ba22fa41e783fe817b1f2c47c8013119e0ab4479890b1056223445d878105ce02fc2fa85f714c612bc25988e5112a21842e282af056202cc042808d010e02f40b2c5310a5215e402a804304a63d4410140bd90c209942e288f3111a22ec7d48483008e02f402b86270c023b4c32241298b8a3a9429c81e3065102f60b280f48167250c08d898f122a118422c8396813f23e406387ed108e242c4158013119e223445d80bf0f962254430809f0166239409e812900f102ce23c82550f0202f40598159078a24dc5cd85f1094e25347d4407984ca1714177868f0d2219fc487893b052e0a644a18921143a17440b5852300f2111c046876080b70ac4157826500b504a606387ed108e1f2c44a886105620abc156890b105609942e285850026233c44688bb0f0217d42fb856f0aea123c0ba8085010e0614472899308aa1164230812900aa) (ReplayFast.packedGroup 6 0xe1c07089ab0aa506be1d6823d0b2d05d638484ea82df185459340eb8f8e03ac477806b08e6121c1b585db0a922022075c16f10ea04f43408827120a232c035845500a623ac476822301d608ec3ba889c82df1f1c404877d1db2210a075c42d0b76145c072406b8d02209c476806b0f46177447789051196089c3f488bd0bba23bc02988eb01d621742e2864502de21d44768681104e05d403587a3120a194c444877d074e3a643e38231035e2ecc47842278bba23bc075885d0b8a1a04413826500a6366c475416f8bba23bc075885d0b8a1a04413806b0f46014c47588b31112088c0b78a2720d503ae03587a300a6177447780eb10ea088c0dd80e481d71f1c12f82431722089c7e0838501d60daa121c1750efa04240ab8b87058a29645c8422780d61e8c2ee88ef0d02209c482826c835f16fc3a189871b3e1d3437d84951c8639ac2308459027604d475140e591d614f4142406b91da05d40359053119501ae13e88ed00d605d442180e508721f1c3be8153205e038c59480b5172206bc02a40e581ca210c03588ed08be014c475877d066222741d388090092217414a874d0df61f1c2628b93091e23c419b898911ad01267bd82c100910396421806b0efa416446b833711e20b3455b8aa880d7210c13e822711da0f540ba806b0fd2094c44e84390a2e039405b824284a71f1c02988eb052620241d38681104e21d422f86b102ea22cc444877d04a6407c3a1874f0e9a217433f867d0df609942e2811b1242418c521429380a623ac43a845f044e23b40ba8775026203a43e3842511ae0f24481825382ea1df414a825310b901ae340882710ea014c4758175116622243be88090f8e407c42e806b0e9e0a52113c8ed044e2c0c44e42278976005411387e911da0a4c42e8a3d01ba16da149c05311d60e9c43a823b0d02209c459888900d61cbc3a785970a6a0a4c14ac45f143901ae13286990cfa344c0e88273056201aa0d7c1af05150a4e2ec88ee850b1a0441387e91fc2063210ac6811fc2085213ec5dd11dd09a630482691359035615882af01aa2872136c8cb02ea0fca06dd04f01b627fa113c77d0062089a134c077194d098e2118b7884af0c0417d82570589090e199835282eb262c42e808500a623ac34088270bba05d4477416f80a623ac571822280a71f1c4768053068e23ba029c05311961a04413824310ba09940b787e9030e117c33b827280a7267447780531d8e2272029c24310ba014c43a880904b23ba434088270b8a05bc3f4818704ca09cc33d8679122a1d2440486130df61ab43398987116622243d1802b16820724107826311e2327c7b58fb50d420b547818fd284c7014c43a877d1726210a12fc2c11085090e3be805310ea1f1c12f8157170e0b14121425f85f60c0413182c482df210c029887504be0c043e3805310ea1df459c880881f7099414e405380a61f1a035c91f00d5014e02985b511d9014e340816f119603ec42e88ed0b0a209c02985110fd22274106c187192224820b7c681104e23b400188f1041a1fa4763889d01f6217413288b31112267447782550f4600ac0b78fe104e505be132813d167e021c04685c50ce619ec48a867f15961a4c3a480d1123e042c66b8a1d0c4e2a4c6dd846108b227940b7869a84ab24e4476420d837624e41064253a03e2022127c18f1721093656d88d6848b10e428d4243849e0be211fc30105f60b2c5bf422f9c12232a114c36711ad089e5569018812b025408242238006006c478421591e21fa428b89d1041b006c3d1420380ee3b2a05cc087017107ee034887883ef114458541f386020be40ae82c483c7411449c880304b23ba43e041d787a20f3c6df8f670c91072e58a893509d507063ea8849036b14f40d5c1870319068e3bc8db882cb05943fc41998026006c46988df136e23ea0cac02b07f5064e36a89870a99063682e8b32830b199c6154173816e28f20b4c5711ebd01a643b892f02e616dc4348d8520e621d43ec881702d2061c43880690f2600ac4198c6302f72c545a681c880d30c940c38431086e21bc43983c9061e192c614870d07fa1a9c0344173959221da0b4c9b710de1f6440b8e1d206905962a48586828737f4641413f93b22b8209cc3250056061c4b8827b0ce619ec33c893315961ab430984f5019e0d041a180ad061a01846b782b6826704f40b44059821e016208ac2bb053204542f64129955e386c5e74095970e079c161407d80fa025207cc01b0f4d023e0478c6081d707cc15140cb8006234c00987aa818f0ae414b82150bd503161b083690aa9030e4998987174a36a461940bd8bd217bc1088e4e800b069400240b38032001c04e89bc813f0b5c16088fd000621ea03fc15f209e0052032c10f1c19016e1ca8cfd0ad901060bd81430555006e0098041003631343f1401b813e0104063805b133a019405980bd1c8e382475489b700fe21843e187c50f8e427c3dd801b074e155c6c18e5d09ea139c52a8716817b0104063805b133a1eca059c05b00f226743d84079832a16dc1f4827c80cb0104063809f00b6267449787c880b7004c3e08e491c5a176a020c05b0f5a016c3f7813f0fa604a43f280c310c217143ed87df018a027c05987e7027a03e403c8085011a021c15682af0562032c21687dd01d602f41d385d30ba23a9422c846117d2)) (q (ReplayFast.packedGroup 6 0xe541c88511116e14f40a143ab87260e4422f80911c46303445543a1917616d41ca8391071e144c1cbc8b706ab14f46c1426f8f3209bc45d8393083a10a421988ab114e224c00980910676083443586df0fbe19f43de894306aa2182137c5b71175075e45d81d7114e09bc3ef8a6f03ae229c44982a1872a0e441c7830f1cb909be1c982a104de1b6c3638138854322ec37e88bb07220e3c4498adb02d61e62106c391071e05ae015834302d61a920ebc8bf133a1ef20b5c93302730e441ca84f4826f218c4a887ee82330e8423084ca81b326740da88fc8117081c7904089a02e239406c811902d6226c04587e712721e8401583e301161f9c6cb8825030e036404483d5115e1714132892113c219cc33c85430a76259430989230392071c276819d061236fc09b83f0823304640eb8824823302140b5889b01161f9c08c80d9115e239449c87a1027226dc46a41d781b202743e2416b91ca04644718ec701b1046668d811910b5041e2e289f481b3201c06c8106823302242e2808b0fce365c4fa882481b302246cb882504ca171406c88e3011635c206cc8e50f8a036440388c9211a365c412808b0fce324c106889a81b3201c46487a1002621cc3e2836f108102c67138c6081270d6c0d480d913fd022e3e2808b10e60d04420408b872e1e840458807159e2102045c8410116239449780891b2e209442d85c5128624543a482a0811723941cb87a104da24bc471885b1b2e209413280890b8a22bc0458517204e226c81b82a11e9223543a18749001e060c192893312ca272469681d68117365c4128265011217143d088af110e26542dc88c9084a10e446a889b064a0f246f783c90126022c13285c51d4a02c408c860712321b147ad8e8b0c7205ac3438d331d1d0e6e01890388543022432288e2812b0a8418f81f901de02521cbc00311d20e2e0dd801a870b0e140a582f0871307a42f941138556044c14542a3858a0a9210ec2c1023b0a8c55c80191e4a087408e4385865a0be4164835a86ff02d402a408991ce02243e242d388720b4a03dcf9300f50dd65798e0115850dc60138b3c847f095c0f9814b063d03ce0f5836301e5006600c823e81cb0064072402d803200b206dc01901b5095e00c825686df006476c40958032025203fc01900fd0db600c875e83e700640f9401f8032007a036c01900d90d9e00c864086cb006450f436180323c1215bc019056d0d6e00c904e86ab006449f434b80322dfa1a4c0191765047600c811c868f00645d84341803227da19cc019174d0cce00c8b86866300645bd432d80322da2194c01916a90c7e00c866e85430064150431d80322cea18bc019165101be00c806e86230064556430b80322992183c019148d0bce00c8a7885e3006451c42ed80322aca162c0190589015600c805485d714f446642e990660b863d980fd108907d624c8ccd098d001e00c8006809313cc024416989e607d2005c1690015023e279808e85b313cc63242d39612002a161c4f30ce10aee77f800a834f069c00542b989e640aa15bcaab00150ad6600800a85673c4400542af9f9a002a155c70300150a6e45a800a853336940054293954e002a142c4f31c1509f6717800a84db391c00541b38366002a12fc32d001509762b9800a84ab15ec00542538aee002a127c4e1001506b60d6800a849b143400542458a1e002a121c4f30a3908be285800a8453141c005422789e61bba0dbc4f3036d088e279857e837313cc0dc42158a06002a0f4c5710015076627984e483ab137c005419189e60cca0b6c4f30a3104a627983308237141400540eb858e17d2070c2c703b227ba035c67d12a1014e11d81331bca348200cc0190ed1002e00588e101c221d402981610efa01ac42140e583e60bec12e82c481c3038412a805281c323b4340882701c2232c02988ef131621742e282650016238407280eb1f2e23ac58e864511ae1cc43a140eb913a0384477898b10ba1714340882704ca22cc44487e912a23f843398679122a19fc30986930e92042c66b819102d9039600588e100a603844778681104e262c42e87c702aa000c1bd821501ca24846ca891508aa25ba070c00b11c2202400188f11faa27a4070903b0bb503861b4812880a723b43d1800b11c2014c43a8013045d014e00588e1045e014c0058b0511c1014e029889c80d72d5440440539086002c6c588e1163a1e8c340882701223d0c42e8ae104ca36d2016c037016e098c4ff904e802b14f459a400b8016014c47680eb0f4616d412285b6801723b400a88cb0d02209c0dd80eb0f4601ac22a805311d622243be824d06f60f2444e86b1074e0c3c1ef8d890da61b3c366869912461bdc2768e430016060c40488f10c02186c016805707da21d45238b50802b00544778fb100d50056035845500a623ac00a885d0b8a03ac3d188ed01c210c421c8425119608a444e40e18d02209c0358455002a217450e874904ca272408d85c5010a014c475806b08aa25ac76683db06120fc446540159012038407587a3097600542f1887500a623ac03584550a7a175c3a5874d0e261bec47681d5042a22741d3858d0aae07a20eac681104e014c475853d031903862e680eb0f46088c127825100d612ec3be820901c208041c4848b03ce113c8278ab917c61bbc0ea82c48447173403580530976) (q (ReplayFast.packedGroup 6 0x139401680a500321cb40c787fc805b0adc01b802d0a2e3aa421c819106a5029605280b713fe073c500835b09ba039a052c01909c2074c05a80a501b603740b682b706962a7c1d88431014e00640be815d09c60c945ba8f53184d05b61a58361050e0bfa0aec3410f85029626b80a502ba0c62052c1d3016a0d2c19a82b709ce02944f1816d1489029607483410032070c49c80a489cf16f4272c01909c3278c0c7880c83a727fc1ad81cf01ce3a240e983b0839f00640e78031062e0a220e9c92f003227fc1ad81d309c1138e79988d283a72a7c0e985b489c3280415b8735168e1ce226fc2b90f9d137621289e289b7270c4a588a089b30c946fb4093806e0f8c07340198032092c04944d780620c6618b831889ab113421444a180ee3bf21bbc3f109410dce1bb8373067905360af814d00a9097e7de80170bb500861f4825f0be601c4010841e861717cc2fb802186220c2c116802089a7057c1e0808889a30e841df841a899f1f24405809510bd05060308141098d092e125835a80c3018426344c5828239aa030c061098913360b082fe89870a4c1ad4079831a14ec48789f3127609cc2768e5700f112ee428819d090d12de6d38e6a896b0f2419289c6896708ec6fd44b1835a3dea151c043054505be22f809114be16b451b8b26824f117c04881870a7a049c0b78a5e84c73704736404d84c602dc0268a04895b17d41e28310895315bc6b483d108cd0e261e3838882f305e40db44a7838a12965a68b148947145c1cb85ba886715541b4843285630ac46f642259aa6114a104c2090402019c090c1210449119e17985a48897119c22586e089430f0c204449f8f8220f41b7880281430b24140833301410df62cd8a9e864317144a34225844a015212fc3c30bed095e12b82f902c60b12019c033062e2b52127c15b065902ce1df822907ce097c12780b308360df4190424f82c6053c127440184be3bbc1148400893727a4408448d9836305c561410d8a92299a03cc079021909a603c826881ab01e406a448b80f231b205ec0790179016603c8058891301e463a40c980f20322243c0791231121603c89b888ff01e4727414180f2050223ec079130511ee03c8d1c848301e4120447980f23e9a23bc0791d9111d603c8f6a88e301e47b3446d80f23932235c079198d11a603c8e5088cb01e46df446380f236f222ec0791b75116e03c862e88af01e45cb445380f226b2227c07919850d7603c835c889701e42ff444780f2181a221c0790d35110603c86ba887f01e4306443d80f2189a21bc0790d6910d603c860887b301e461043919fde233a0b8c171036d0e3e1dc841a870b058c18b43558d921b3c4c386ab188e0d3e6628c9f074e0cf41a2802917e50bb61c2832c8543004c3c7426f8f16004c3fc407980f222ea0ebc2ed083902ce12f83e7069d01e615088930166229c03c88bf07220e3c0eb87df04de117c69b86f30dee1b5435483d906862b6c015879884df0a8444985b7075e09bc45542a18b6a14441178355116d09be059826f114d075e05988a7054209b2059c8bb03ae20743de80b3107110061df83a1082a097c0ea900a872b0ee41de841c86ab01e445f839507220e3c1aa439384be3bba038c41f00e2107209cc3c31ad101e609c8079117608361d785b682d73bb41b5413982720adc0b5881d13e21c6a09cc7df00f20e4445d8139116e2b6c37e879911262b0c3548729072a0e3c4ba858c827322ec03c8c2f11260e441c789b7114e0c3c4ba8c7080f3083445582b702721c5436e8393114e22ec0b5881d00f21ffa106c2b70802083462f88ab056e04e438a86dd0726229c25588ba841b22ec15b88ab02721c5436e8393114e1004288851311261f7c10689390f3110062da88ba87270e4c1c88e5e87670ec42db426f87260e441c7826e86d717747ea840106d509761d985dc849f0154178825d0b4d05d612789ae824f14f40ba40c78b96031a08ac5cb022901fe2188126809b013403f443389761222215c4bb096d10a625d84b48113136c044442789aa0222211c4d90111107e26b8088883b134c044441b89ba02220afc15f0111058e0b1808882930524044414d829a02220a7c14f011110562528088882711b4044440188d602221fdc46901110fde268808882c3058404443f3899e02221f8c41301110fa620f808887cf106c04443e3886a02221eec4cd01110f161e2808887830f0404443bf877e02221e8c4ad01110f1e2538088878712a404443b9877202221dec47501110eee23d808882ab0554044415982b202221dbc47f01110ed62158088876711dc04443b1886e02221d7c41d01110eae214808882b7056c04443a1884e0222127c16b049e1c6a0ebc1d70b690e5e219808883af075c3ef816b030e0e5c3cc83930722046c11788b7112638744538e09136e02244558ac30d4a1abc36a867d1fe20ff21cbc16b07260e441c785b5045e224c49c8adb114e22ac137c3c910b1075e136816b83ae0e541c8838f072e22ec0b5826f0fbe075c28983a10b7509be45d826f112605ac09c81870e1e24e44f98c27114d0e861c98391071e10c42128437114e22ac044845f07921b62137c1d702d622ec21c83af0b7505ae3cc81d707220e3c1d087df04de05ac449426f83ae1e6413783a10fbe022445d83af14260eac45343af9176) (ReplayFast.packedGroup 6 0x2082064c02b00ae20a405683a7026620b44ba80c91b662082064c417019104ce29e8b6e819325d42c885571c76074a04ac02b00ae20a405683a70e521aa41a2830f1042105c04a882d0bba11bc24081d304a631a204ac0ad0e4e24ec02b8829052614f43d883330c8a175c2e28455000e218404a8b9c815b015c40b8013071620842db83ab085a04cc40d405780ae16da055c13d0b8a264c2e9848f0e9e17dc34c82ad1291015e02b8817015616d4409859b05fe28442ba83330f6102ae02b8817059a204a02bc2b50156206c02b81b0815710b4649831880af0ce4411832505c61e34009882110260eac02b813d00560c9440c80aa80af00ac09e8056815702b4055817b189606740cf831308b902ae015818103121174055819f094902b60688a150c7502ae05586050159015e02b83a90622266c20c40ad815a10d411980c88673105c21283199042004c3c6425984b2001a172c3110bed0a162b784ad05090b8e2db83b3087210c4212881b1042208c15a81cf87920c3c19281ce859727a400341338fa604f44148fe9096604ca159cf93000d052e025814b025a3c3a14bc08307a50a162a384a884b71524003421f84b6001a104c5750b4e087c2fa41ff8d4210d20d2cf931faa17741428c68818b0bec18082e50256087c02a4063885e1f2c2c287b100c61f3413681ff04121f3c2db8297018a26dc2ed85dd1faa06942a482851e1503163e5826d0b6e0a5c1d385850f8605c43e085db0bba01ec062897b0a52074a0b8c325061e05c425a4297837e0ec41d787c10f0e1f0c0488dce84131ec403187cd03fe09b413285cb04120a5c10687c2852f3a1438786310792001c03d87c0841309b42af85e3066a1ec42c284df074e2b6c4db87870f82001c048868d04a22d4429a8301055a177c10485eb08aa05f47e2875483ff29bc3dd406380c61ec208ac30f062a11f2033c9150e92244a031c53d12261d2c389874f0cfa1d0c4c3867f0b8a099417381bb1242001c0be80670f9e045466280630abe09b2033c25105660be41568307052e019c0ff42b385f60c04168834a851f1b541e789650892220204ec6ab0d8e0272143c3251102100c1e780ad08a509be2498e348437086c1f2409d813a415c30f865a838715bc0e18d6884cf27843ee426195b63ca2127cbf51835092e06b884683a717cc2fa82d10851039612580e4838717d40978428834317042e1843680c7163c031858c82ff056c180414f85f6053c17c411f823e01520a7c14f05e105b61e28422802327cc00840a18b1e1634108806380c6090204ec4f509f208640d0407f817219541338ee080a70efc20e4007901a014c4058007125e1f42003c07f0fe605fc0038053101620342da851103a501fe0038053101605fc05f826f0fea0f543b2827f065a0284679405380fe014c3fe86fd101901fe02987fd101a01fc255880280ff01fc407809d0fa2070c0bf812705661fd204ec0530ffa203428b828680a7014c3fc858500fe203c0e1880d066a02743e88dc1100626dc1368f1f10220ce41a487ae813b027419a826102d9027604e817f0056070c1d3807f101e0d14353891d02da254c7e5416d813a200c58687ae813b1fcc03f81b5101d014e0e1817f000605b440887d100a605fc4068013100612ac3fe407f82fe027405f826f000f200c40687f50b6e26dc03f8006813b1ebc12787f305961ff41478085013a376c401428f849e0a3a165c80d0dfa1fd412782b38fe605fc05f827f001a1d92127c80d02fe02fc3fa85b70566310c1108811049e1ff437e842d100a3d0c40187f701220f24203424f8f5e0acc3e8817f1c3a093a159c7f506821eba127c99d1005074e70e87fc8387074c40785db0a6a20340e183af100a0eac40183c9072e1ff40bf82b31661074e0e181d30a7a093c3e8880d075e20141d5880307920e5c3fe817f04da373c159c95f010a0a3e14087f2849f074c4068397075e16140bf80bf03761fd42da8c5f1399074e40581d30fea093c3d742878b6a2032141ca9f0b3616d20e9c17f017e20341378803037f0eac2db41a58bba3f5421985da82ff0694401878b101a05fc2db843904c22b6c40283c9037e0f7c367892303a61fcc62184ec83a7294c3d741bf9c7206fa0e7c64b0676123c2f985571cba13d425e89ec837f1e2c40681bf0762070a0dfc80d0f1606fc40781a5100637043fe8439038506fe0d28803101e1e2c0bf87d1101a202c0e183b1084a10e422f88050ffa0f2413083df0d921b3c49986ab0b6a046c1928b150e1a06fc50341c38b6e20320d2c78b127220320bfc80d04da0dec3fe8939100609844978adb0b6e202c40283b11b820c941e483a7101e271c0b8ca2f18e105b6001838b1021057e5f08a3c82bb3c6c73940db86d2088a06bc0d7101a0dbc3e540d790f2035c06d87a6806b06b412282ab05960c5c1a5803481bb13ac383891281b7000c00d88fa81af20343f689e3003221e400188fb073606945309038816b377c0b840a59272234c58188a50b6e2b6c46f80a50502035c66e8734814b0a0c39a808501ae0a3c17182b2800b3fe40024093814a001405b83e9158206a40d680b5140a0154049812f0252102a05ac03102be039a052cad5000900b629e85c502fd00160169039009600c40028804805b0064438800311bd001600287388033))))) (q (q (q (ReplayFast.packedGroup 6 0x5ee3c78fb3056a0d842c2828300d2023c10c8ac907160694424813d003e20dc0158a0d0356061c29d8971011a021c41f802b064a05ec41a84ba843316141418069043200341b3801319bd0d9e4db8367011d086604782191f660d9e0e1839906610a7e3d4801311a108661418218847314d40ecc92510c1023e1b3808e83971e5c0098896808301040ec408f811e16da011c325030e2c5425381cb02f61c5c38a82390466150c29d80230cfa1b7413985af171e12741fe4195830e0772047c361037e007c2c2828300d20ec41d782b506d20e2c009801b118e225c441818700560c9410c8c4b02f6023c1868313033a067c4308951124a065433982390daa24cc22e829f08c50da615a81bf05060ec41b0801f075e1e5c3cf879d06d224bc3c443698792061c613821908761c021b3c397149d0b0e1b0801e83bb309c38486ad0e021b5418783251f360f2419d83b1067a12f438641b983720772141c5850bc60b9c0fd41c386d2070a0fdc1fb05d20b0c75f8a11050615d42da835b06f90a0e50c8f4105050b0e04a87ce85030aac3f5427f99921b2469a421990660a8441e40a580060294425401588be005209fc3c9061e0b0a097c13f0b6d039e01f812f01cd04fe1d589b5041a0a0410c813f0e7108661cb8218827f021413f817d1e9a0c3c09f4365837e16dc1d880ca800f255400342a38546001a086c10d000d0d8e233800684af095c00340f381e6001a0d3c1a7000d0d861b6800681eb03d4003406d80da001a1abc367000d0d4e1b18006869b3e24003434994ba001a199cb51000d0c7642a8006860f2f8c00342f3863a001a16fc2f3000d07b60f6800685bb2afc00342d994fe001a021c043000d07e60fc8006849309240034247848e001a0f5c1eb000d09461288006840b08140034047808e001a100c201000d063e0c78006845b0fa420f4223845a088a155c8f3047f08fc43b830707161e9482282ab047e21dc183838b0f4a09b41bd8adb0b6e227c46c83b107920c3c22f82c387be02b436442ab847e21dc183838b0f4a23d449c826d06f62b6c466889f11b20f24199830f0a6a02b42ec86c91f4108fe3e48095108908ae11f800684433dfc5d241f391be000c072887083cf079c00340e581ca07ca0f7c833000a1f620dbc5c71a8101ee0b08b9f000d013e03d8006808b001c1b78786801b00343c3804f008a1772027c5d903aa013a006c2cb001905de2d883fc811f04947af815f045605dc0db402f805e2842006c7a70b6e16d43d281ef0f12317c210842d0f3a08843c980cb00be176c3c88535124a1e3413f800d011d08863cf833904423c9c3d541ef8f4e24bc0f787ab04da0aac16e82c30be60b642ed42c383de1eac15582df06721e9c13683491352135416185d886931eac2578007176a176a155c1ef05561eaa0f7c7a7125e1e9419c85b70b6a09b428b855f0f2e0e9c7ba879f082e07bc3ce42ab8bea3d3c15583490ade1b940ec43498bea380c111430b862e0be2038c41f00e20c2a19cc5dd076e1e1a199cb25015a1c02142c285000d0cc6511800686530f0c2fc42138b2e084c2c64181877e060218fc0c9105500861e180208313157c1d383ad074a1b54499898704de0c7c71885ef0bd2067c2d585c708fe13d422181891bb90c7e2af83a7075a125424c845a8327104c0c9431986ca001a183c8f7000601a2171c73111b50a8e0ad841301e20a8c08242938cee2482143c5c51992035212ac79f0026231a129ccbd195508660038a310e5906e652281b883a7074c49787a483a70cdc3cf8e971b821e5a0d8d0271c4d069600d878881cf0ec40738f0f01120d342dd419383260eec1ab41939a320edc785410f892e043c2644189892e25620c0c14d0111045e24a89871266157c5508193195609bc10d81170b96110434582bc82670f0421340619f86018421e40db8652001a064c01f105e1ec40018817000e0dbc409409586de001a02bc45f0b9d007e00f878d01b6025440b8057105203242db833908620ec4411882107923704187882d04da1f4c1d38e3907be2644367848f0e2617cc2ab8e3e819316dc02b8829003e1e3406d8095102e0ce421883b110460e9c06481711041036e581881a8193007c3c680c912722082064c0571052370441640ad864a1b5449986f90675025600f878d1272208402b88290b6e0ecc21c84251036208c6e083a7105a05c42618331000d007e2db80ad10260b342fb80ad1026007c1f983d1153e00fe18f8006803f007c01f8d810b6900fe00f881b084202b402b8133102600be166896d005e10a41b482231bbe0a2a017c12d1431007e04a8231015a015c4148335017e0324136800702660954129802f10421ec44ce833305fa2e7418382d1007e007c0218bcb0aa500be0038dc1105a1ec4724802f0bb9032604a82310192208420b8823064a036c38a84f50aae04ce68080ac81b7208c19280ad00ae20a43568ac30fa6204c7a7896d153e322450880db0851032605680571052370441681a5000d0256056805710520e9c04a87d3019204cc41689751a061642064c26d00ae20a41d388190e4a1c9c39486d5126627cc35480c9104226dc4118e8d064a2c540138f911a5a13d410c830d109e0a1a064cdc1164a25d4416409580ae20a41d3802b01921ca404a86a91d1a0d14411830f082e) (ReplayFast.packedGroup 6 0xa043f881db105e06fc25188d3073a2292055c5b701b60fdc2ee40a5814a02ac3d5804111ee004c05788d28157029417380aa815f00bc0ed80d9105d02ae39f88fa814b00bc425809510f902760ad802e80f30c640174065961a00ba031c1e501f500be01787ca80b7036c1ad82c9048e0be2017c00b0f92016c031802f0f9e01e403287c10b6a317c37e87c31e4e1eca03cc06300b6002c2da80790b6d00be031805b001616d42db802f00f30e5c62f402f8b6e018c00580790f7610e421686fd0f0e1f0400987b7005e1eca03cc00b0b6a016c031833518bd018e04780630f9a16d411787bb00ca1f04187805b0f5a38743c38adb0f8601ae1e4863480cb1d4c031c08f0b9a018a008c187027a004c11d8ae315fe1a44015890f0021018e02d87ad00161f240da87cc80b709b402d87b70006018c3e7838b12721e1a031c05b0f6e018c00187cf07161e1c3e0806506f61eea032c00b0f920e9c6e087cd15b605c43e1406380b61edc00187cf07160ecc3c3405b80161f2403187b500b6094412b405b80161f2403187b514de016c3e680e5043a09b44ba806501c21f3a032c12900161f243dd83a70572157c755868d0f81016e53787bb00161f2403187b50a7a37043e087b3003209b4160805b0f9e044c4d88e9a80b7002c4db80eb02d2057a022c1b306b5010600588fa801f243c05c890f1276080c02d400b801e01042c2800b00d201143c7404180ca16140058069014a0104055806b06c2032412c809d093e26dc2df830105f204c415680af030e1f0c3dc84951fda3abc3aa846100f102be032892f0f59027602080ab00d60294047845f01222b7c3668cfa80d716140058069013a16d428980a5011e387403587ac8157161400581fa814b2b242c2800b00d21eec04a8836813b06fc24f406b8b0a002c034825902fd010602080658b0a002c034809501f9010616587cc8017003c005800301961eac76388a5013a0104052802b00d6000c448805b0e9e1a6430b8d211292351c03282330869029600580aa80b711d47dc81a08083002c001805b0082002c001800f01963b1c45287ab013a2244015806b06c203240c38009141a063433d89151a4225246a3853b15961d2411980651742114a04ec00b06c901ae005800311fa002c001849a8083002c001800f0f562244348890f125e1fc41b080090191003e2c2800f0762324c02085bd0b76046c03584cd03c60274052812f0191027600783b1192601040b085bd0b7601ac266809d00160f14044841b089a2b6c25c40a5862e20dc3ea81951ff50276025812b1e1d01ae0b082f10b3a052c04440419926002c2c280690006029403588a5019201042da8513023606543f8401f852a25144a8400f856a02fc005801f016a21840578c9305da212c41b87d50b9616f42188425093e20fc18783c9092a0c940ee833b070605dc00786db04d60272057c01f0016161405740b5803e002c2c2822b015f01a4055c00300b724bc3f8401f8b0a016c0018069003e08ac19f405b80b6023e1b080c880b7002c649806b00820654452401f86c2032400f8041801616140208069000624e446940419272127a00fc01f032a0104165805a80d7002c56d88de8083007c132845f0b8a09fc22b401f9926002c2c288a5106e02ec176806880170b0c0058041125e2b2400f87dd056a01ac3f2813f08aa0cc200fc0410016061c00f830f184e1c2c33e82730b5e18d200fc5b7008224bc56487dd003e0ad40478425038602bc19f80ab106d02be49287bb0a6a3bcc64785d881573d7c092857502f1010600f8ac900820cfc05580af113205cc41b40af8016023c00f80ab00b602bc56d87e5110a05d2057c01f0156144c0028ae5107d02ae4978ac9056a002c0478041067e02ac22f813f0fba06ac41b8535024a1eec05a83568157228c0e787ee80832b24047800b01560f2402088a3003e0ad40ca892f0fdd010613280408157002c00f808f00b60a543a7867d12a201ac3f28005107d01ae56d801e80b72b6c46e40418b8a117c4b5400b801624e400f400b925e17f44418ac9112e007c2c2828300d2178c3f1800b10c209940c389510ce619ec33c86d512661ab43098923211e2b6c15a88c7124a2c54192828f161e13b40e383730a4206740cf847108c602bc02d400b907a2b2444b801f15b6002c16b8a3d024a231c2fb80a70336123c737401f8b0a0a0c034808f0432010414f801f0bfa24bc3f18ac903960ad403587c1110602ac83e833e815702ac490406b8082007c2fe892f030e1f8a00fc585050601a410c8041053e24bc00987890f2a2b2404781cb06c205d400f404186c224bc15a804110c21614141806904320f54564808f003e069403587970f2a1ea461c80ab8b8a099433989150cfe24cc34987490562335c48f8a1d122610d421f846108b211042908523161e259414b829c80d7086400f808f0b0a0a0c034892f034a010415a8ac9136e01ac2ab808f0b0a0a0c034804110c224bc0d28cff192a2522035c01f10c20f540bd806b015503560c389db12a102ae2e2813d04ca21fc133818712a214ec23b89150d221d246a380d505dd01ae09e801f04ca00ac0558b3f08c21164043806b110a061c0c6809b0a760f4c21b406b864a01ac637417b9146237409b832518f101060bd82d700162eec2fb83190081)) (q (ReplayFast.packedGroup 6 0x1e9c43c808f001e03e40108039114200ac0c383c311b600bc1e88013119e22340298055041601c40988485071e106c7658fa9073e19ec356834300f70c940ea40718056061c740897080a70f140ac841a8073002c43c87a70026233c047800f077e0e84268841d0786048c01c8159005d00e600581bb10f2023c00780550072014c114820880a71e9c00988cf03220d44184831b01aa218442381f102bd0086005808f001e21e41e3802100e21e9c00988cf07f60e8402940718016023c00783c707c6134c17288468043002c047800f078e008446783fb00f60ed4038407b8016023c007838911420084467812906ee01ec1fd83c710f21e9c07c802b030e25c4423813102da0b9203dc8db064a023c00783fb10f2021403d83b50f4e03e401581871d5a312a03dc3fb07dd008600588a1061e0f5401086a5015a02141c8802f02aa104c07288db01ce108c1cf807b011e003c7a2838881cf104c228810281cb105411640ad8d9219cc00588a112862b8443088db015a1e9c0098879054600ba056c41500160fa420680b7108d008600588a10042104c0174021801603943d386d501ce21840108161001602b4247841511b60cec7c240ad88460f1416280068043002c047800f0712008405688da81cf002c07287a702d623e42e2826501ce023c007802105c5039e00580e50f4e0964774802e81cb002c70e824a81bf002c7c240c585160a340d9811e81730ee40eb838e814b0edc01740998fb2004c3f1409585021fbc3f18dc10fb9023e001887880e71fb4025c00b050100f622f85d6803b2b6c00780030016007443b80a5005e097c47a8153055602e401e804b04560254072404b8006002c43b82ff062e211201ec00f014a0074001800b10ee00bc12f88f5017200f40a9804b013201cc180403d884a02e41d8401d811e0b4c39f801d00b620da00ec02f0e7e003c052801d011e039c1d9822b10c2016c18782d315b609b40a982dd05f603141568355007a037c0428ae1107d039e1d98adb0b6a09b414d87e5074e0c3c1e4849513221154017834d1f7a177c7148cc0814305942ed408f8766003c00e80a50066171c2e48361019225d42ee8455011e062c0c180a10e1e24744f983a309d20c5460c84868143003c00180a5003a00cc2e5886106c203242e385c912ea177422a808f030e16ac56d80a103e61f92050c55f071a023c0c1818b1c320c542438c19022e1b22047c55f09d607f43808709139224cc4c386fb0e520e3477c8a73180a0eb41d2849917b211a2019c08f000600cc3aa8757123a27cc05083c90d7217744ba845509d609c41f040a195b621c402d883e8067000c4ba855f0bd212642f58d9f0142320c01940a18e02272449987291cd2086c74d8a73064e0eb40ff40338abe2c9427583a309d2062c0c180330e4a0282026c2110b1d00ce4998e69022a0c9c4b28eb50d3d0076052800f00060d8406483b3003a16fc29e80570e861d243a58933130e272438980330abe392c6558c3314e6163c24c804584360eb41204033801e0ecc00e853d014a16fc02b874d0df61d244e486cd0e86261c6e0845f06c2032401980450b7208bc14d83a3113213c467c8495183207d43008060808b000c05f84db03ea12547e181408067003c1d9801d014a0d840648ae50a7a16fc02b874913923704641829a803b003c001887b111e0ecc0528361019200cc605855f008a16e428b88a3074e0c3c34685350a6e14fc026801d068a1d0435286a702ce261c48e89f304de35d40e38486809b094400c8741031e0b641138200808b10e421280ae806700cc4e888490766003c052836101921fbc4518c290d4e0c3c1d3833d06461d5437a800310f6011481b80ae808b0e9c1a28029000602fc0228861069e331464f80e68067003c001887b006621840268849008b0bcc0228f7a809b000c43d8049109100ce00780a507661fbc001887b06c2032400580bf0b9609940748c5f109200cc1e48f3c80672374019804c81d3000c11788a318520e9c18786a70dea1d541a2834f198a327c01480e7892a1312072c2fb018a039a070c155005d0366647802e81770acc1b540b980160cdc46c40af91463dd446e40ab84a20c02052c00f001616dc21c8431084a0ec444b88cd145a3dd415b409988363e7c0444097836a1f62049c019107901b60d88de080a30264017404182763bac069403186a600ba007c8fb014a003c469805111fa00c4005828104c616d2007c05111fa00c4036887d03b620bc05287f11096224402080d700163aa414088a5127209b44db87ab11be04f405c800f064a080c38786f510a234b408c8436808302943f88041114a3aa447d404180821eac052884b1272035a020c03100a223f4036887d122a1d245d086930cf61bec0528891008204f414089491a4204641d38199021e11aa036c0a510961fc41a0802e80a300bc15f85dc806323ec018884b06ca02ac43e403191f623f405287f11096002c14080af0f560ec404980bb012e021401880511ef206a443285c51e92002c14081db105e1fc40be818b030609c403680cb1cd900c60a680e901c600c41bf40cb864a14f448985c5005a1d0c186893312ca34b423240bb87620a6204bc1db105e029400582810fe2212c29e80b507fe025a057c0af11f902d62d785ab153209d2057c0a50016) (q (ReplayFast.packedGroup 6 0x2c42240a1814223e40da87ec8143032400581c11089004e05d801280f7028c03d401381be02840098109016900be0fb802e81bf004c050812901d102d604e82fc815b24e43c740a1802602941b080a0814b036c42440a180260274052884701be0bf4050803e814b0c7c04e800b01b621143ea80e50a7a0762010c53d036a244c3f18cd10e9d004e0098021037602660df824a805b06ec125401380d2008401680990072004c10687a681330084034802d07ea001404c402d807202b412a80b5002602940dd80d7019614f425181cb04da0c3c592802d0e02043c43040b5854200e2056c09903760ecc06b40998766211a02cc053063d008602c87d900421e2400887d302020262052c3390f51016601080bb00d20d8418f80110f52014e00881b50195008605a802101761fba010c0b506c20c7c0108069022a0d8418f818701c2014c05f805880a7061c13d8921010a218405680f300aa010c03d80a500a603ec4244059847619e448a86130d2607340e28d1305ea085c02c4115817623d207cc0ad01e6015205ac0b501a30d8418f40b580420ecc06887ec811f1714132853d005a023c1ed80b4814303e4050410f81aa0a2c0cd84d8821304241a540ef822a046c07740fb81aa07b2077c0ad00a9025e077809681cb039407d82fd01f200fa023c10f008e01ea06dc0db0232045c01f830a8253058c7154125874e093a091c0d5051903ce079811e81b3176c2ee8fd504b6036208fc0ef0549042607c80fa820b010c162819681d303ac07480548143037c07d402f808600ba04bc02f03f20a9a034c879001f01a4050887b1b0a205c0078096819f0994015818704ee19cc33d8acb0d5a033c56183f9214d039e20b8edf07d602141848b10801f003c01c8939136e0aa441940a1801e013c01c406b881e04b4084400f801e1f641b0881701421e4c073810510f60b4c434830f0b6e10940358870820b003c3ec8361102e06d403440e781421e4c007800b0b6e16d421c8c5e81430284034853d12ea21ea050c361001e205c3ec818709d60d8400787d9102e061c0488a32801f29bc43481bb00d220cc007879303de028443d83b304da0e9c0b840a19b820eca007ca6f10d20d8440b80690122003c4388dcf04d9003e537886900d2003c3b682ad014209b42db855f06b20eba050c30f10f614f42df84fd2041003e537886900d208346e0887b001616d42db826d204e003c20880e70141003e2028d4f001e088c07d402f820a00ba081c103005d046e0a2802e8233051c0174043808600ba07fc0ff005d045e0ab802e822b0544017411382a600ba023c047005d043e241802e81e303c401740ef81de00ba07bc0f7005d04262f1842a81fb178c2c0400f8be6003a07dc5f7001d03e61e8800e81e70b6c00740eb85a2003a074c2cf001d039e257800e81cb0b1c00740df859a003a06ac2d7001d01860fa8060819b0ac423c40b3880202ca054c259099d00ee00c803a803b05cc00e4089893e00e2037c00b047d00e6054886e80230334008401b80362282008c02f002201ba00dc00b113d004601c813d0022000c0078089003500e60088013015206fc01c8003001e006c068c1b511e500e605f82e70071004647c8003001623d4007801b0022004c0df80a8819b004c02780a881971e9c00587a481732234005888a815b003c0f38a508153233c056879d01522c0c44b40a98152032c2ab88cf015a1e742e680b90765032e05488cf001623341b080c90006003c056879d036a1f8c41e8f5f04da0014430802d0b8a09941898f490306032a05cc8cf0016233446882eb074e36742e289e710c102b6001800f017e233c005838b06c2032446681a5036a02a60178cb511a1026e2e282651991023e6f785d08113254448a87490d2619cc1328d53123e0a1c177408181e6278a03dc109005d019e033894280eb0cb41c2814e80e300bc037c31910c1017e239802e80a7064c0174023853e21ea010c00b011e003c0108039004604e41f483c31f520ee4044841d029a0e1c2ba85a500de0ca2011c0df0016023c007884701ae06ec01080531f520ee446d803902d623e443c888d00be22841218023033601c42ab8f5f0472167a038c325028614d42d4821f05be0c44148405f8322008400580531f520ee401c808f001e0f8c02f8575029a06041c783d1070202a202fc00b011e003c42380d7030e00840298fa90772236c0b588f91ebe2184492809b0a6a0f242d288cf04920ef405c40538016020201cc021001621e4047800f0f4e004c4678039077a3ea414288468073002c43c808f001e03e43d38013119e008402980710072017a038c00b02720fc41ca8fa88073002c3d38879011e003c07c802100722284015867b0d5a014c46d802f00ea108c0a4807080eb002c1cf83b9068601ec7d44071801621e4047800f01f2008401c88a10cf2184c84780530f4e223421181310159014e0058879011e003c07c8021007222843d3802b0376061c0b588f907860f44017805307ba0fcc038805500be19e430981cd0462010c03a40ad8056061c33c8613039a08cc0e4867b159625c404680d108ba02b40ce81e880bf002c4a8886100be211a038c00b10f2023c00780f90aea01c2056c02b0cf619e4565861312460344847845d019a0d8a038c18706c614d40c640538016) (ReplayFast.packedGroup 6 0x1e9c01b8861005a0d8418f809112860c8470e86730cf619e429a853d0a76150c30a8923172a00d2016c847049600dc22a88610b9a00140018069013a01d44798ff5005e1c043928041005a0302020c0050abe3c8c2c78231037a0bdc1568220805f0014001806900ea23cc22a8861005e00b4020402f930e24cc0028c451b522e92016c051013a00b41f38317005e04ca020c005000601a403a88f30b9a3fd4450830f16321d247394039820603c40404037800a000c03480bb014900d600d8005000601a405c818711e6236c12c80b3077e16946ac90a70aae0f2c01c4033808601ea016c31d02c6031200bc0050032034406d80170141009e2af87011392261c394871e802f02640da81bf002d00660018068802f097447c4011971a01ac204400d800a003400885bf002e01cc1b087db0fc61e2429e831f00ae02443a1874f0e9605bc4e2835f130e185c389818b03060c541e583cd011601042438bed036e0844650401780220034002800300d20944125836100960c7c29e8017107a009c00c84b1057621840be80dc804f005c44b8035002e225c29e80050b7e157c74b8064803b009c09d8c1506e100661d3853d000a16fc03e40178a7a00142df81d300ae02443a1874f0e921d2c4e2835f130e185c4e4871306060c541e583cd011601047518269009a17aa009c45f0b7e19d47e2863d0dea1d54045858a8023004400b87ee8023092c136824b000a012c001800d003a23441b0831f0f520244002888f0abe01a40168335061e0e9c34680af0a7e14dc42480190022218404f8f79060e045c1a34011800a09940098c9f198a004200cc02702760062016c361063e21240168861013e0472016c8a301220014447855f0b96099401687550eb2004c31886c7062a0f5c4b48fc5030611f2016c0050b96367c74b88dc803b0014001806901560ccc156800504a2011c08b8861024231143aa89f3069203fc2ee401981a630241a240138eba1d5433e891d13e611ec274401184de114a006c00506c20c7c00685cd0b7e004403987ed0fb61f8c2c2853d08be015c04a87430e921d2c3a682d3130e1b344e487130df629cc2af8c3319563c8c2c784c118321282008c00d0496012c002800300d200b429e80690032094400285bf1b82015c3a489c9003a3c8a006c005000601a4006805b0fa9003615b800d000a00444678261009500460068335000a000c03480190496012c1d3855f0d1a14d42ed8012801b00140018069002200343f687ef0fc61f7401982d2801b024c047800d04da2282006c093011e0014001806904a200dc12282d30019024e467837b112d023e002800300d2004404788a1114600ce019822b1405023e1bd824a8023012c14080730036035c12c8515056e00dc00882f880fb157c6ce406f94ae26fc7214065918e3a446cf405f855e1d02028c2af13c5011e18082f9022e0b1200fc0f7054d0016002801f05f6046401f82f8803f03ac01f801e807b14f46d7403998f610da018c8f9001623d2016c0930fc5007e17c8301022e03a2009c24b106e212449c8dc11079004653a81b8800b0364002400d834e278a002c0690022007c3d48005127223e2002c01f1092003400f87a9000a00e41b088f9019201bc447801304da00b41bd88a2805b0f2418783a7064a07743b78b53209201dc072401f801a007c037802c803b05f400e401f86c20c7c29e801f07aa00c43ca8047130a2182018c01f06c20c7c29e818d0306062c1ea803110c2244c3a1809b007900c6028853d0062278c2188db8803f00e41b0831f00f2023c430401d8376092c0ef8836801b003400e80178bb61dac2ee400d803e0d84034801d00b2005c006823b00260c7c0c385db0bba14d402f8f0d01ea1ca42db8b6f087228fa00bc5db0bba017c00b40598bb6177402f810c80a710b44d2401d803a007e03480118022034200ec01d003e1fb43c4843100a21fbc00581a2808f06340c58183007b09942e289130e861d3c33e807d04e9007e034801d003e1ea47b7882d0f5223e400588f5047610c40c38051127a04dc33c89150c261a4c6f481cc803f0074032801e8047236c00588d8803f01a400e801f00b2004c18f8187036a02e4011886104ca17144a882930ce6245423084590cfe1a4c3a4810b123e335c11240238046014406a80ef01f60a9402380f11f51008e0da80e0803f033418f401d8072014c00e87d90f121f5459687ef00260c7c06b800b0ef2012c01e874f0cfa1a6405380ef0fad007606f806900a604c401c8013003e008c1b08013063e23e400588f50476007417a89d7026d007e01c8361063e016400f80ef10c1037e42480d1019b06d4050c0df108d014e05080690072014c06b80130fde117c00583610192012c3bc85d70e9e1a6433e855d014f07441f687db04ca24841588dd7030601dc5f682370199014e06880a100d200e4009818700a6008c44788f9001623d411d801d067e04dc3398679122a1b5430989230d26071468983ed19ae0ac40cd82ad087a0a2422780a702221244548401d91f2002c47a888f030e027c00e812305162374053819b1d6e197c33086d5121e27cc6ad8a9104e613ac5c780e58922122a029c1b5017205d400d818708be0a4c43080d500a60384479811f01f20b7c0218bde81c3002c5a540a186c20c7c42380a101bf)))) (q (q (ReplayFast.packedGroup 5 0xe4c011400d800e00142df801f05ce035c006804b0a7a00742e787430e961d3449989870e261bec010855f186629cc2c781f500890086025853d000e00142df85cf0e9a1bec3a587130e9227243a1898700260b9c13e81f5004200bc1d283a7005a1f74653825102fa0aea017c0070996084c2cb813b0481008600380050926008478387dc805b001c009827d009614f400285bf0b9e1d3437d8743130e110c236806105361254019401d803e007400280d70096157c2df802d1d2632aa00ec01f01ae012c29e8007001a00142df827d003a156c0168f611b621d541d3893b0fba244c10e8860805b001400380d7009614f42df84bd1b390076009801f01ae00140258e93000e1164230843701ae0d84064801d010e01dc016401d800e118422c84470d12003406b827d000a0d84025853d019216fc00e8b5b1f86019c06b804b05ce218415e84b1026a081c25b87dc803b10dc35080d7000e003413e80050096125424c84bd097e0cac0178453003a0a6c019ce27113100be1098cc50e5e218430b8ca5148100b606b8361009614f40c680c88053041400b802f0e8207ac1024021800e00142499067098e0ab40988306803f2124009801f06c20c7c00282e705d214f449880791062244c795815d16c21d3c0c5820f0cfa01fa00fc84901a20b9c0da82e8802f046408b803f058a01540f3801f04090006000808300c5004e06d8012802b06b4126803b065e08540ea80fc8027000c41e80ad108d003e003823d035e00a4759872e80070014001806901b6036442480050006001c2df845f0042005c005800f06c203240c380151f9e049c0488e1d0cea05bc4308fc5017200b429d86f50eaa004c7e184950926236424484cb02620284160831c802b008400b83610192061c00380050b7e00cc00a80ca806700140018017001e044c01083610192061c003845f05262184179803d05c1005e00b81e0805b001c00285bf0a863b6a00bc007002e24143d3401780420014001801710f100861ea800d000d005e1b0831f15062234003845f000a16fc19b84570ba6236c26d874f0cfa211c82680b710c209e4042811301c5001e00b8089000e0ecc002800300d2036c4234007800a005c0018069013a00dc00383610192036c0558021005a11543ea8187007a0ba2016c09d005a00cc162402d813a00bc05a4021800a005c0018069013a001c05580db06c2032401b886100ba00844a789150e9239cc050402186c2032402580210f11001e01b8005000601a404e824b108e00b4160803506c22a0c01e800711e500d60028017000601a4016809d08aa00e41b080a2805f025c01f402d8496) (ReplayFast.packedGroup 4 0x4468836111f203240188009002a1fbc0c384550026001c05f827d114600ac1d381250462005c19f826501ce017a00bc09f0039005600280070006234403c8ea9067e228c2e583a70016157c05780ed1b61002e754800b0029002622a801f000600041b088f90192004c0028007006202fc29a83790a6e112c2e48493088a00243f7800d067e09941298265030e0014003800311a209f4451802b074e039c46e80cf12ce021c04680171836072411a823d0b12314405e8d6d0ea9005e00290a70cbd003604f80288013001400188d100f20cfc1328253049a06b40584001803e003400d836100020c7c0c3829310c206ec0244001801a006c00285bf05ce0d8418f80010a7a392c0838026800300341b0831f030e063400f8361063e001c230845908aa003400285bf002614d429d800110c202a4160801705ed000621b80090cf2184c33d86fb0ce6261c33f835d0cda111c0c38003000e001464f8265018e429c22980010c52009424a82d50399006e00d800d06c20c7c0c3829300e1006e1b0831f001a06d400d401d85ee045c062401b801a0d8418f818700260634003846108b2001429d8021086e002424a84bd003a1a8433d801b06561ab469d4021800e118422c80050b7e14ec21b906f0ea2002200ec0030112001c002848f092a)) (q (ReplayFast.packedGroup 3 0x5c19f85cb04ca006c20b80e7201a004428f832306ea2b0c09881350d4a1abc35382f70cfe261c33e89f3055a3c2467c906707b1006e003800511ba01bc72182ad0dfe06141454015800e000401883a70026007c47c800311a20d84064800900161fbc0158187000a14d429f8537001a0cfc2e58265002a237420b80e700220c8c24685891f6e270200ac007074e001424a8e4313821bfc2c48eb2801b027c00681ed2019002e00280070006234403c8ea900160cfc45180af0abe172c1d38f7300d9002600f800106c223e40648031000e001400480150fde061c00d801d89d61c044e48729031229ca00dc01f0006) (q (ReplayFast.packedGroup 2 0x447c803106c20324004800b0fde061c007801d001e007c001800111a20d8447c80c90062002400587ef030e001429a8015001a228c19f85cb04ca030c339870104ee13b40428052801f007c001800111a20d8447c80c9002600c4004800b0fde061c002800704fa228c01583a7002a003c0928231046a) (ReplayFast.packedGroup 1 0x280190006001400083051106223405c804f111e14f40038e69126a0e8a003c00311060c0c182800704fa40fc43f400181b601640038005003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287717 : (runProg 6 (evenMask 217) (s2287717,get4 s2287717 0) p2287717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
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
  intro h3 h14 h22 h27 h28 h30 h44 h50 h52 h58 h59 h64 h66 h73 h92 h94 h113 h128 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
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
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2287717 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4007 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1124 u94 94),(R (R Z2194 u44 44) u59 59),Z3319⟩,⟨⟨(R u1 Z401 1),Z4082,(R u1 Z401 1),(R u1 Z401 1)⟩,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2372,Z3591⟩,⟨Z700,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2627,Z3775⟩,⟨(R u50 Z868 50),(R u101 Z1936 101),Z2856,(R Z3934 u60 60)⟩⟩,⟨⟨⟨Z156,Z4025,Z156,Z156⟩,(R u71 Z1165 71),Z2257,Z3375⟩,⟨⟨(R (R Z488 u66 66) u73 73),(R Z4111 u60 60),(R (R Z488 u66 66) u73 73),(R (R Z488 u66 66) u73 73)⟩,(R (R Z1494 u89 89) u94 94),Z2404,Z3645⟩,⟨(R u71 Z739 71),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u37 Z2703 37),Z3824⟩,⟨(R (R Z938 u3 3) u27 27),Z2022,(R Z2907 u128 128),Z3953⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),(R Z4043 u27 27),(R (R (R Z272 u5 5) u14 14) u22 22),(R (R (R Z272 u5 5) u14 14) u22 22)⟩,(R Z1203 u22 22),Z2276,Z3436⟩,⟨⟨Z547,Z4129,Z547,Z547⟩,Z1580,Z2444,Z3691⟩,⟨(R Z779 u14 14),(R (R Z1842 u44 44) u52 52),Z2767,Z3868⟩,⟨Z976,Z2055,(R u57 Z3110 57),(R Z3971 u14 14)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4062 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,Z1227,Z2343,Z3509⟩,⟨⟨Z594,Z4148,Z594,Z594⟩,Z1600,(R u121 (R u113 Z2529 113) 121),Z3742⟩,⟨Z803,(R u101 Z1891 101),Z2813,(R Z3898 u14 14)⟩,⟨Z1023,(R (R Z2140 u44 44) u58 58),(R (R (R Z3209 u94 94) u122 122) u125 125),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4012 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1128 u94 94),(R (R Z2217 u105 105) u123 123),Z3325⟩,⟨⟨Z444,Z4093,Z444,Z444⟩,(R (R Z1388 u89 89) u92 92),Z2377,Z3610⟩,⟨(R Z704 u94 94),Z1712,Z2680,Z3782⟩,⟨(R u50 Z880 50),(R u101 Z1940 101),Z2863,Z3940⟩⟩,⟨⟨⟨Z160,Z4030,Z160,Z160⟩,(R u71 Z1172 71),Z2261,Z3385⟩,⟨⟨Z494,Z4115,Z494,Z494⟩,(R (R (R Z1498 u89 89) u94 94) u125 125),Z2414,Z3654⟩,⟨(R u71 Z746 71),(R Z1788 u3 3),(R u101 Z2729 101),Z3828⟩,⟨Z948,Z2029,(R Z2911 u128 128),Z3958⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z4048 u27 27),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1212,(R u37 Z2290 37),Z3443⟩,⟨⟨(R Z567 u28 28),Z4133,(R Z567 u28 28),(R Z567 u28 28)⟩,Z1584,(R (R Z2460 u44 44) u64 64),Z3707⟩,⟨Z788,Z1850,Z2788,Z3876⟩,⟨(R (R Z994 u28 28) u52 52),(R u57 Z2067 57),(R u57 Z3117 57),(R Z3976 u14 14)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z4067,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u57 Z1245 57),Z2356,Z3519⟩,⟨⟨(R Z598 u92 92),Z4152,(R Z598 u92 92),(R Z598 u92 92)⟩,Z1614,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3752⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),Z2824,(R Z3906 u27 27)⟩,⟨Z1053,Z2156,(R (R Z3232 u59 59) u64 64),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4016 u22 22),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u7 Z1137 7),(R (R Z2222 u105 105) u123 123),Z3333⟩,⟨⟨Z456,Z4101,Z456,Z456⟩,(R (R Z1392 u92 92) u123 123),Z2383,Z3615⟩,⟨(R u7 Z714 7),Z1727,Z2690,Z3787⟩,⟨Z892,(R u37 (R u7 Z1971 7) 37),(R Z2882 u52 52),Z3944⟩⟩,⟨⟨⟨Z184,(R Z4034 u27 27),Z184,Z184⟩,Z1182,Z2265,Z3395⟩,⟨⟨(R (R Z514 u3 3) u27 27),Z4119,(R (R Z514 u3 3) u27 27),(R (R Z514 u3 3) u27 27)⟩,Z1556,Z2424,Z3661⟩,⟨Z758,(R Z1814 u97 97),(R u101 Z2742 101),Z3833⟩,⟨Z958,Z2034,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),(R Z3962 u14 14)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4053,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1219,(R u101 Z2317 101),Z3469⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4138,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1589,Z2474,Z3713⟩,⟨Z795,Z1866,Z2799,Z3880⟩,⟨Z1006,(R u57 Z2080 57),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z3980 u22 22)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z4071,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1296,Z2362,Z3550⟩,⟨⟨Z635,Z4161,Z635,Z635⟩,(R (R Z1630 u30 30) u64 64),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3757⟩,⟨(R u65 Z840 65),(R u37 Z1907 37),Z2837,Z3916⟩,⟨Z1064,(R (R Z2167 u105 105) u122 122),Z3257,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4020,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u7 Z1148 7),Z2253,Z3351⟩,⟨⟨Z479,Z4106,Z479,Z479⟩,(R Z1470 u30 30),Z2392,Z3619⟩,⟨(R u7 Z723 7),Z1734,(R Z2694 u114 114),Z3801⟩,⟨(R (R Z915 u66 66) u114 114),(R u101 (R u71 Z1997 71) 101),Z2886,Z3949⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4039 u27 27),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1199,Z2269,Z3427⟩,⟨⟨Z538,Z4125,Z538,Z538⟩,Z1568,Z2434,Z3668⟩,⟨Z775,Z1822,Z2755,Z3841⟩,⟨Z969,Z2051,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3966 u14 14)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4057,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1223,Z2332,Z3503⟩,⟨⟨Z577,Z4143,Z577,Z577⟩,Z1594,(R Z2485 u128 128),Z3719⟩,⟨Z799,(R u37 Z1883 37),Z2807,Z3884⟩,⟨Z1019,Z2124,(R (R (R Z3205 u122 122) u125 125) u128 128),Z3984⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z4076 u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,(R (R Z1313 u30 30) u58 58),Z2368,Z3568⟩,⟨⟨Z682,(R Z4165 u60 60),Z682,Z682⟩,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3761⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1913 37),Z2847,Z3924⟩,⟨Z1105,Z2185,(R (R Z3262 u123 123) u128 128),(R Z4002 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4008 u22 22),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1125,(R (R Z2195 u44 44) u59 59),Z3321⟩,⟨⟨(R u1 Z405 1),Z4085,(R u1 Z405 1),(R u1 Z405 1)⟩,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2373,Z3593⟩,⟨(R Z701 u94 94),(R u37 (R u1 Z1666 1) 37),(R Z2645 u123 123),Z3776⟩,⟨(R u50 Z873 50),(R u101 Z1937 101),Z2858,Z3936⟩⟩,⟨⟨⟨Z157,Z4026,Z157,Z157⟩,(R u71 Z1167 71),Z2258,Z3380⟩,⟨⟨(R (R Z490 u66 66) u73 73),Z4112,(R (R Z490 u66 66) u73 73),(R (R Z490 u66 66) u73 73)⟩,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2406,Z3651⟩,⟨(R u71 Z740 71),Z1765,(R u37 Z2710 37),Z3825⟩,⟨(R (R Z943 u3 3) u27 27),Z2023,Z2908,Z3955⟩⟩,⟨⟨⟨Z287,(R Z4045 u27 27),Z287,Z287⟩,(R Z1205 u22 22),(R u37 Z2278 37),Z3437⟩,⟨⟨Z548,Z4130,Z548,Z548⟩,Z1581,Z2450,Z3696⟩,⟨(R Z780 u14 14),(R (R Z1843 u44 44) u52 52),(R u50 Z2770 50),Z3873⟩,⟨Z982,Z2056,(R u57 Z3111 57),(R Z3972 u14 14)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4063,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1228,Z2346,Z3510⟩,⟨⟨(R Z595 u92 92),Z4149,(R Z595 u92 92),(R Z595 u92 92)⟩,Z1603,(R u121 (R u113 Z2532 113) 121),Z3745⟩,⟨Z804,(R u101 Z1892 101),Z2815,Z3900⟩,⟨Z1041,(R (R Z2141 u44 44) u58 58),Z3211,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4013 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1129,(R Z2218 u105 105),Z3327⟩,⟨⟨Z450,Z4095,Z450,Z450⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2379,Z3612⟩,⟨(R u7 Z707 7),Z1723,Z2681,Z3783⟩,⟨(R u50 Z884 50),Z1957,Z2869,(R Z3941 u22 22)⟩⟩,⟨⟨⟨Z161,(R Z4031 u60 60),Z161,Z161⟩,(R u71 Z1174 71),Z2262,Z3386⟩,⟨⟨Z497,Z4116,Z497,Z497⟩,(R (R Z1499 u89 89) u125 125),Z2415,Z3656⟩,⟨(R u71 Z748 71),(R Z1791 u3 3),(R u113 (R u101 Z2732 101) 113),Z3829⟩,⟨Z950,Z2030,(R u57 Z2924 57),Z3959⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4049 u27 27),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1213,(R u37 Z2291 37),Z3445⟩,⟨⟨(R Z568 u44 44),Z4135,(R Z568 u44 44),(R Z568 u44 44)⟩,Z1585,(R (R Z2461 u44 44) u64 64),Z3708⟩,⟨Z790,Z1858,Z2793,Z3877⟩,⟨(R (R Z995 u28 28) u52 52),(R u57 Z2070 57),(R u57 Z3118 57),(R (R Z3977 u14 14) u60 60)⟩⟩,⟨⟨⟨(R u71 Z365 71),Z4068,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u57 Z1253 57),Z2358,Z3521⟩,⟨⟨Z599,Z4158,Z599,Z599⟩,(R (R Z1627 u28 28) u30 30),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3753⟩,⟨(R u1 Z817 1),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2829,Z3908⟩,⟨Z1054,(R (R Z2164 u105 105) u122 122),(R (R Z3233 u59 59) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z4017 u27 27),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u7 Z1139 7),Z2250,Z3335⟩,⟨⟨Z460,Z4103,Z460,Z460⟩,(R (R Z1393 u89 89) u123 123),Z2385,Z3616⟩,⟨(R u7 Z716 7),(R u50 Z1728 50),Z2691,Z3789⟩,⟨Z895,(R u37 (R u7 Z1973 7) 37),(R Z2883 u64 64),Z3945⟩⟩,⟨⟨⟨Z185,(R Z4035 u27 27),Z185,Z185⟩,Z1187,Z2266,Z3412⟩,⟨⟨(R (R Z519 u3 3) u27 27),Z4122,(R (R Z519 u3 3) u27 27),(R (R Z519 u3 3) u27 27)⟩,Z1557,Z2427,Z3663⟩,⟨Z764,(R Z1817 u97 97),(R u113 (R u101 Z2745 101) 113),Z3835⟩,⟨Z961,Z2035,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R Z3963 u14 14) u27 27)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4054,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1220,(R (R Z2325 u105 105) u125 125),Z3495⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4139,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,Z1590,(R Z2482 u128 128),Z3715⟩,⟨Z796,Z1868,(R Z2800 u114 114),Z3881⟩,⟨Z1009,Z2086,(R (R (R Z3181 u30 30) u58 58) u64 64),Z3981⟩⟩,⟨⟨⟨(R u71 Z370 71),Z4072,(R u71 Z370 71),(R u71 Z370 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),Z2365,Z3563⟩,⟨⟨(R (R Z647 u69 69) u73 73),(R Z4162 u60 60),(R (R Z647 u69 69) u73 73),(R (R Z647 u69 69) u73 73)⟩,(R (R Z1631 u28 28) u64 64),Z2594,Z3758⟩,⟨(R u65 Z843 65),(R u37 Z1908 37),Z2839,Z3919⟩,⟨Z1067,(R (R Z2168 u105 105) u122 122),(R (R (R Z3258 u123 123) u125 125) u128 128),(R Z3999 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4022,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u7 Z1149 7),Z2254,Z3352⟩,⟨⟨Z482,Z4107,Z482,Z482⟩,(R Z1471 u30 30),Z2394,Z3620⟩,⟨(R u7 Z725 7),Z1749,(R Z2696 u114 114),Z3803⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),Z2892,Z3950⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4040 u27 27),(R Z189 u66 66),(R Z189 u66 66)⟩,Z1200,Z2270,Z3432⟩,⟨⟨(R Z540 u73 73),(R Z4126 u60 60),(R Z540 u73 73),(R Z540 u73 73)⟩,Z1569,Z2435,Z3670⟩,⟨Z776,Z1831,(R u50 Z2758 50),Z3854⟩,⟨Z970,Z2052,(R (R (R Z3103 u92 92) u123 123) u128 128),(R Z3968 u14 14)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4058,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1224,Z2335,Z3505⟩,⟨⟨Z579,(R Z4144 u60 60),Z579,Z579⟩,Z1595,(R Z2486 u128 128),Z3721⟩,⟨Z800,(R u37 Z1885 37),Z2808,Z3885⟩,⟨(R Z1020 u92 92),Z2126,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z3985⟩⟩,⟨⟨⟨(R u1 Z395 1),Z4077,(R u1 Z395 1),(R u1 Z395 1)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2369,Z3569⟩,⟨⟨Z685,(R Z4166 u60 60),Z685,Z685⟩,(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R Z2620 u49 49) u59 59),Z3762⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1932 101),Z2850,Z3926⟩,⟨Z1112,Z2188,(R (R Z3263 u123 123) u125 125),(R Z4003 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),(R Z4009 u22 22),(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1126 u94 94),Z2203,Z3322⟩,⟨⟨Z440,Z4087,Z440,Z440⟩,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2374,Z3595⟩,⟨(R Z702 u94 94),(R u37 (R u1 Z1672 1) 37),Z2678,Z3778⟩,⟨Z878,(R u101 Z1938 101),Z2859,Z3938⟩⟩,⟨⟨⟨Z158,Z4027,Z158,Z158⟩,(R u71 Z1169 71),Z2259,Z3382⟩,⟨⟨(R (R Z491 u66 66) u73 73),Z4113,(R (R Z491 u66 66) u73 73),(R (R Z491 u66 66) u73 73)⟩,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2409,Z3652⟩,⟨(R u71 Z742 71),Z1773,(R u37 Z2716 37),Z3826⟩,⟨Z945,Z2025,(R Z2909 u128 128),Z3956⟩⟩,⟨⟨⟨Z288,(R Z4046 u27 27),Z288,Z288⟩,Z1209,(R u37 Z2281 37),Z3439⟩,⟨⟨Z551,Z4131,Z551,Z551⟩,Z1582,(R (R Z2456 u44 44) u64 64),Z3701⟩,⟨Z785,(R (R Z1844 u44 44) u52 52),Z2781,Z3874⟩,⟨(R (R Z992 u28 28) u52 52),Z2057,(R u57 Z3112 57),(R Z3973 u14 14)⟩⟩,⟨⟨⟨Z360,Z4064,Z360,Z360⟩,(R u57 Z1242 57),(R Z2351 u14 14),Z3512⟩,⟨⟨(R Z596 u92 92),(R Z4150 u60 60),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1605,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3746⟩,⟨Z809,(R u101 Z1895 101),Z2817,(R Z3902 u22 22)⟩,⟨(R (R Z1046 u5 5) u22 22),(R Z2142 u58 58),Z3225,Z3991⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4014 u22 22) u60 60),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1132 7),(R (R Z2219 u105 105) u123 123),Z3328⟩,⟨⟨Z454,(R Z4097 u60 60),Z454,Z454⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2380,Z3613⟩,⟨(R u7 Z710 7),(R u50 Z1724 50),Z2682,Z3784⟩,⟨(R Z885 u22 22),Z1958,(R (R Z2880 u52 52) u64 64),Z3942⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4032,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u71 Z1175 71),Z2263,Z3388⟩,⟨⟨Z500,Z4117,Z500,Z500⟩,Z1553,Z2418,Z3658⟩,⟨(R u71 Z749 71),Z1799,(R u101 Z2736 101),Z3830⟩,⟨Z952,Z2031,(R u57 Z2925 57),(R Z3960 u14 14)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4050,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1215,(R u101 Z2304 101),Z3446⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4136,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,Z1586,Z2466,Z3710⟩,⟨Z791,Z1863,Z2794,Z3878⟩,⟨(R (R Z996 u28 28) u52 52),(R u57 Z2074 57),Z3158,(R Z3978 u14 14)⟩⟩,⟨⟨⟨(R u71 Z366 71),Z4069,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u57 Z1254 57),Z2359,Z3524⟩,⟨⟨(R (R Z621 u5 5) u14 14),(R Z4159 u60 60),(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3754⟩,⟨(R u1 Z823 1),Z1905,Z2830,Z3910⟩,⟨Z1058,(R Z2165 u105 105),(R (R Z3234 u59 59) u64 64),(R Z3996 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4018,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u7 Z1145 7),Z2251,Z3337⟩,⟨⟨(R Z462 u14 14),Z4104,(R Z462 u14 14),(R Z462 u14 14)⟩,Z1447,Z2388,Z3617⟩,⟨(R u7 Z720 7),(R u50 Z1729 50),Z2692,Z3791⟩,⟨Z901,(R u37 (R u7 Z1974 7) 37),(R (R Z2884 u52 52) u64 64),Z3946⟩⟩,⟨⟨⟨Z186,(R Z4036 u27 27),Z186,Z186⟩,Z1189,Z2267,Z3424⟩,⟨⟨Z525,Z4123,Z525,Z525⟩,Z1562,Z2430,Z3665⟩,⟨Z765,Z1818,Z2753,Z3837⟩,⟨Z964,Z2048,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),(R Z3964 u14 14)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4055,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1221,Z2329,Z3500⟩,⟨⟨Z574,Z4140,Z574,Z574⟩,Z1591,Z2483,Z3716⟩,⟨Z797,Z1869,(R Z2802 u114 114),Z3882⟩,⟨(R Z1017 u92 92),Z2117,(R (R Z3183 u30 30) u58 58),(R Z3982 u27 27)⟩⟩,⟨⟨⟨Z386,Z4074,Z386,Z386⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),Z2366,Z3564⟩,⟨⟨(R (R Z651 u69 69) u73 73),Z4163,(R (R Z651 u69 69) u73 73),(R (R Z651 u69 69) u73 73)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3759⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1910 37),Z2841,Z3920⟩,⟨(R Z1072 u69 69),Z2170,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R Z4000 u22 22) u27 27)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4023,Z141,Z141⟩,(R u71 Z1158 71),Z2255,Z3353⟩,⟨⟨Z485,Z4109,Z485,Z485⟩,(R Z1472 u30 30),Z2395,Z3632⟩,⟨(R u71 Z733 71),(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z2697 u114 114),Z3820⟩,⟨Z921,(R u101 (R u71 Z2000 71) 101),Z2904,Z3951⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4041 u27 27),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1201,Z2271,Z3433⟩,⟨⟨(R Z541 u73 73),(R Z4127 u60 60),(R Z541 u73 73),(R Z541 u73 73)⟩,(R Z1574 u27 27),Z2437,Z3689⟩,⟨Z777,(R (R Z1839 u44 44) u52 52),(R u50 Z2764 50),Z3861⟩,⟨Z971,Z2053,(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z3969 u14 14)⟩⟩,⟨⟨⟨(R u7 Z341 7),Z4060,(R u7 Z341 7),(R u7 Z341 7)⟩,Z1225,Z2340,Z3506⟩,⟨⟨Z581,Z4145,Z581,Z581⟩,Z1597,(R Z2487 u128 128),Z3722⟩,⟨Z801,(R u37 (R Z1888 u5 5) 37),Z2810,Z3886⟩,⟨(R Z1021 u92 92),Z2135,(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z3987⟩⟩,⟨⟨⟨(R u1 Z396 1),Z4078,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R (R Z1335 u89 89) u92 92) u94 94),Z2370,Z3570⟩,⟨⟨Z691,Z4167,Z691,Z691⟩,(R (R Z1656 u94 94) u128 128),(R u113 Z2624 113),Z3763⟩,⟨Z864,(R u101 Z1933 101),Z2853,Z3930⟩,⟨Z1115,(R (R Z2191 u44 44) u59 59),Z3317,(R Z4005 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R Z4010 u22 22),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R Z1127 u94 94),Z2205,Z3324⟩,⟨⟨Z443,Z4089,Z443,Z443⟩,Z1384,Z2375,Z3596⟩,⟨(R Z703 u94 94),(R u37 (R u1 Z1677 1) 37),Z2679,Z3780⟩,⟨(R u50 Z879 50),(R u101 Z1939 101),Z2862,(R Z3939 u14 14)⟩⟩,⟨⟨⟨Z159,Z4029,Z159,Z159⟩,(R u71 Z1171 71),Z2260,Z3384⟩,⟨⟨Z493,Z4114,Z493,Z493⟩,(R (R Z1497 u94 94) u125 125),Z2411,Z3653⟩,⟨(R u71 Z745 71),(R Z1787 u3 3),(R Z2722 u49 49),Z3827⟩,⟨Z947,Z2028,(R Z2910 u128 128),(R Z3957 u60 60)⟩⟩,⟨⟨⟨Z293,(R (R Z4047 u27 27) u60 60),Z293,Z293⟩,Z1210,(R u37 Z2285 37),Z3441⟩,⟨⟨Z557,Z4132,Z557,Z557⟩,Z1583,(R (R Z2458 u44 44) u64 64),Z3703⟩,⟨Z787,Z1848,Z2783,Z3875⟩,⟨(R Z993 u52 52),Z2059,(R u57 Z3116 57),(R Z3975 u14 14)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z4065,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u57 Z1244 57),(R Z2354 u14 14),Z3515⟩,⟨⟨(R Z597 u92 92),Z4151,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1606,(R u50 Z2560 50),Z3749⟩,⟨Z811,(R u101 Z1896 101),Z2821,Z3904⟩,⟨Z1051,(R (R Z2143 u44 44) u58 58),Z3231,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z4015 u22 22),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u7 Z1135 7),(R (R Z2220 u105 105) u123 123),Z3331⟩,⟨⟨Z455,Z4099,Z455,Z455⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2382,Z3614⟩,⟨(R u7 Z713 7),(R u50 Z1726 50),Z2683,Z3786⟩,⟨Z891,(R u37 (R u7 Z1962 7) 37),(R (R Z2881 u52 52) u64 64),(R Z3943 u27 27)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4033,(R Z164 u3 3),(R Z164 u3 3)⟩,Z1177,Z2264,Z3390⟩,⟨⟨Z506,Z4118,Z506,Z506⟩,Z1555,Z2420,Z3660⟩,⟨(R u71 Z751 71),(R Z1813 u97 97),(R u113 (R u101 Z2738 101) 113),Z3832⟩,⟨Z954,Z2033,(R u57 Z2928 57),(R (R Z3961 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z4051,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1217,(R u101 Z2311 101),Z3449⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4137 u60 60),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1588,Z2468,Z3712⟩,⟨Z794,Z1865,Z2795,Z3879⟩,⟨Z999,(R u57 Z2076 57),(R (R Z3179 u58 58) u64 64),(R Z3979 u14 14)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z4070,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1288,Z2361,Z3545⟩,⟨⟨Z628,Z4160,Z628,Z628⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3756⟩,⟨(R u1 Z825 1),(R u37 Z1906 37),Z2834,Z3913⟩,⟨Z1060,(R (R Z2166 u105 105) u122 122),(R (R Z3236 u59 59) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4019,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u7 Z1146 7),Z2252,Z3339⟩,⟨⟨Z478,Z4105,Z478,Z478⟩,(R Z1469 u30 30),Z2389,Z3618⟩,⟨(R u7 Z722 7),(R u50 Z1732 50),Z2693,Z3792⟩,⟨(R (R Z914 u66 66) u114 114),(R u101 (R u71 Z1988 71) 101),(R (R Z2885 u52 52) u64 64),Z3948⟩⟩,⟨⟨⟨Z187,(R Z4038 u27 27),Z187,Z187⟩,Z1191,Z2268,Z3425⟩,⟨⟨Z529,Z4124,Z529,Z529⟩,Z1563,Z2432,Z3666⟩,⟨Z768,Z1819,(R u50 Z2754 50),Z3840⟩,⟨Z966,Z2049,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),(R Z3965 u14 14)⟩⟩,⟨⟨⟨Z334,Z4056,Z334,Z334⟩,Z1222,Z2330,Z3501⟩,⟨⟨Z576,Z4142,Z576,Z576⟩,Z1592,(R Z2484 u128 128),Z3718⟩,⟨Z798,Z1870,Z2806,Z3883⟩,⟨(R Z1018 u92 92),Z2122,(R (R (R Z3184 u30 30) u58 58) u64 64),Z3983⟩⟩,⟨⟨⟨(R u1 Z389 1),Z4075,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1312 u28 28) u58 58),Z2367,Z3566⟩,⟨⟨Z680,Z4164,Z680,Z680⟩,(R (R Z1653 u92 92) u94 94),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3760⟩,⟨(R u65 Z849 65),(R u37 Z1911 37),Z2843,Z3922⟩,⟨(R Z1075 u69 69),Z2183,(R (R (R Z3260 u123 123) u125 125) u128 128),(R Z4001 u22 22)⟩⟩⟩,⟨⟨⟨⟨Z155,Z4024,Z155,Z155⟩,(R u71 Z1163 71),Z2256,Z3357⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4110,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,Z1473,Z2401,Z3644⟩,⟨(R u71 Z736 71),(R (R (R Z1762 u66 66) u97 97) u114 114),Z2700,Z3823⟩,⟨Z924,Z2011,(R Z2906 u128 128),Z3952⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4042 u27 27),(R Z191 u66 66),(R Z191 u66 66)⟩,Z1202,Z2273,Z3434⟩,⟨⟨Z546,Z4128,Z546,Z546⟩,(R Z1579 u27 27),Z2439,Z3690⟩,⟨Z778,(R Z1840 u44 44),(R u50 Z2765 50),Z3866⟩,⟨Z973,Z2054,(R u57 Z3106 57),(R Z3970 u14 14)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4061,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1226,Z2341,Z3508⟩,⟨⟨(R Z593 u92 92),Z4146,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1598,(R u121 (R u113 Z2525 113) 121),Z3724⟩,⟨Z802,(R u101 Z1889 101),Z2811,Z3896⟩,⟨(R Z1022 u92 92),(R (R Z2138 u44 44) u58 58),(R (R (R Z3208 u94 94) u125 125) u128 128),Z3988⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4079,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),Z2371,Z3589⟩,⟨Z693,(R (R Z1657 u92 92) u128 128),Z2626,Z3764⟩,⟨Z866,(R u101 Z1934 101),Z2855,Z3932⟩,⟨(R Z1123 u94 94),(R (R Z2193 u44 44) u59 59),Z3318,(R Z4006 u22 22)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287717 ok2287717)
