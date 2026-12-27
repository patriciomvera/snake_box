import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s2478461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12483354682) (lf 155653) (lf 155653)) (lf 1384489) (lf 778319) (lf 3080313)) (node (node (lf 385055) (lf 102265856147496) (lf 385055) (lf 385055)) (lf 106114751783085) (lf 136903762026697) (lf 3449251)) (node (node (lf 6715326495144419672198) (lf 125357211287616) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 1423205656265465900) (lf 140202699612375) (lf 3359035)) (node (node (lf 8265006124671490523280) (lf 17047486560) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 7822338331541218279556) (lf 136904835899561) (lf 3342687))) (node (node (node (lf 2483101701) (lf 15301927012) (lf 2483101701) (lf 2483101701)) (lf 32438613270563) (lf 1728595) (lf 16846250171)) (node (node (lf 2214731789) (lf 13087637548) (lf 2214731789) (lf 2214731789)) (lf 1532083) (lf 104576584825608357357961242) (lf 3244303)) (node (node (lf 102814874558611) (lf 15302418532) (lf 102814874558611) (lf 102814874558611)) (lf 106115691372719) (lf 1859683) (lf 3522881)) (node (lf 55528088969251) (lf 1477224663142154308) (lf 15772442795) (lf 3457383))) (node (node (node (lf 581639) (lf 13087473688) (lf 581639) (lf 581639)) (lf 1053944579064422562) (lf 1531274456545771588) (lf 17114816703)) (node (node (lf 10403111059) (lf 12214460470) (lf 10403111059) (lf 10403111059)) (lf 1396149973036613654) (lf 12839366271999406669900) (lf 3277083)) (node (node (lf 2080595991) (lf 14227767375) (lf 2080595991) (lf 2080595991)) (lf 1441187619047702560) (lf 195719848542276) (lf 3195211)) (node (lf 11611218085) (lf 876623) (lf 7449960495) (lf 3539313))) (node (node (node (lf 110512261111941) (lf 12886179904) (lf 110512261111941) (lf 110512261111941)) (lf 7449468971) (lf 122609976631447) (lf 139654890193120)) (node (node (lf 17044108140563) (lf 116560715481146) (lf 17044108140563) (lf 17044108140563)) (lf 94905178124558541550600218) (lf 8265136760400524181660) (lf 3408169)) (node (node (lf 35736342700049) (lf 117661971955796) (lf 35736342700049) (lf 35736342700049)) (lf 1859779) (lf 1612349146651181094) (lf 3359063)) (node (lf 56628540153895) (lf 5436448781) (lf 811091) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 1105987) (lf 1106053) (lf 1106053)) (lf 162730472685576) (lf 1958095) (lf 8389615723)) (node (node (lf 1187975) (lf 11274936360) (lf 1187975) (lf 1187975)) (lf 106114751766673) (lf 136904298930329) (lf 3547567)) (node (node (lf 18143619768329) (lf 17047224384) (lf 18143619768329) (lf 18143619768329)) (lf 35738356244511) (lf 53332690051153) (lf 3309885)) (node (node (lf 6644080675) (lf 17047519332) (lf 6644080675) (lf 6644080675)) (lf 56630687899719) (lf 1117020815994978472) (lf 3490145))) (node (node (node (lf 4630814725) (lf 16644104312) (lf 4630814725) (lf 4630814725)) (lf 10994736874783114616866) (lf 6107619411) (lf 68727731888189)) (node (node (lf 5436088337) (lf 116559775957036) (lf 5436088337) (lf 5436088337)) (lf 12282388643) (lf 14967070875) (lf 3358995)) (node (node (lf 981871590655615122) (lf 16644595832) (lf 981871590655615122) (lf 981871590655615122)) (lf 140200686117023) (lf 7181492323) (lf 3227973)) (node (lf 55528088969221) (lf 119310502125765) (lf 139104127639725) (lf 3441003))) (node (node (node (lf 1630343) (lf 116558433779736) (lf 1630343) (lf 1630343)) (lf 1351104630041640972) (lf 14295916741) (lf 140204578824383)) (node (node (lf 1286291) (lf 123157516910646) (lf 1286291) (lf 1286291)) (lf 100617260679318) (lf 123709890977949) (lf 3277089)) (node (node (lf 12819112095) (lf 15033172047) (lf 12819112095) (lf 12819112095)) (lf 175926223028256) (lf 130307766132963) (lf 3342667)) (node (lf 125905424130181) (lf 1679555) (lf 140203773452463) (lf 3375481))) (node (node (node (lf 7379382255801213173892) (lf 1278031) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879702699) (lf 999917878962077846) (lf 138555109933248)) (node (node (lf 47830836387863) (lf 126456320278586) (lf 47830836387863) (lf 47830836387863)) (lf 855786745484361882) (lf 9298167940976408625308) (lf 3522857)) (node (node (lf 10625756950164884619280) (lf 136353669906516) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 46734143692805) (lf 1071984270166999238) (lf 3490135)) (node (lf 88859811084653856798556166) (lf 14832771277) (lf 2056419) (lf 3383707)))) (node (node (node (node (lf 1204359) (lf 1105999) (lf 1204359) (lf 1204359)) (lf 1044931881915957412) (lf 6510223433) (lf 8255135803)) (node (node (lf 1302663) (lf 126455112319016) (lf 1302663) (lf 1302663)) (lf 864788446778294416) (lf 9150562459341049888920) (lf 3227913)) (node (node (lf 1261025489527685128) (lf 1695939) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 34638576148511) (lf 1585320401457348688) (lf 3309887)) (node (node (lf 12013838499) (lf 138555109113976) (lf 12013838499) (lf 12013838499)) (lf 127008023060679) (lf 7449960491) (lf 3375461))) (node (node (node (lf 13221568645) (lf 2080903) (lf 13221568645) (lf 13221568645)) (lf 102815948431523) (lf 14698586323) (lf 1711436586065559612)) (node (node (lf 7674638256168252833928) (lf 126455380754476) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1458340) (lf 1810525) (lf 3277079)) (node (node (lf 14832345243) (lf 2080963) (lf 14832345243) (lf 14832345243)) (lf 140200551866543) (lf 15504023779) (lf 3342663)) (node (lf 10773348921001831055364) (lf 8560226109437932765320) (lf 139104127393965) (lf 3285391))) (node (node (node (lf 40134925950981) (lf 126454038577176) (lf 40134925950981) (lf 40134925950981)) (lf 130304007577765) (lf 1761367) (lf 17114833089)) (node (node (lf 1253509) (lf 138550679928886) (lf 1253509) (lf 1253509)) (lf 34638710399027) (lf 123709890928797) (lf 3195173)) (node (node (lf 14966579355) (lf 15435874383) (lf 14966579355) (lf 14966579355)) (lf 1597507) (lf 1062977070778040484) (lf 3342673)) (node (lf 15369281669) (lf 1925327) (lf 24696963152) (lf 3473785))) (node (node (node (lf 1207006484530069517) (lf 15033663584) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 11745452199) (lf 136903762043093) (lf 3219847)) (node (node (lf 84023517438318590189256710) (lf 12885450816) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1126002723126591642) (lf 53332690001951) (lf 3391789)) (node (node (lf 123705863954585) (lf 126458199326806) (lf 123705863954585) (lf 123705863954585)) (lf 97926681079912863791333380) (lf 1071983720075411622) (lf 3195229)) (node (lf 100617059377319) (lf 13758931085) (lf 1859763) (lf 1278087)))) (node (node (node (node (lf 1597603) (lf 14362001415) (lf 1597603) (lf 1597603)) (lf 1044931881915941000) (lf 101553310987325458780586000) (lf 16980598971)) (node (node (lf 1695919) (lf 100067101294636) (lf 1695919) (lf 1695919)) (lf 3691405331) (lf 6241869907) (lf 3244301)) (node (node (lf 50031738707987) (lf 14362894422) (lf 50031738707987) (lf 50031738707987)) (lf 106115691405495) (lf 1585320401323032608) (lf 3408193)) (node (lf 15235113123) (lf 1646665) (lf 15906726115) (lf 3506533))) (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 129205167022243) (lf 14698569875) (lf 16980484317)) (node (node (lf 10109185075051814371347) (lf 102266795671606) (lf 10109185075051814371347) (lf 10109185075051814371347)) (lf 34638307581975) (lf 53332555767885) (lf 3473689)) (node (node (lf 2214846491) (lf 126457259802696) (lf 2214846491) (lf 2214846491)) (lf 9371810785588751483038) (lf 15504007331) (lf 3457353)) (node (lf 125905424130211) (lf 647245) (lf 1135037413930401964) (lf 3408241))) (node (node (node (lf 40134926082057) (lf 11275567144) (lf 40134926082057) (lf 40134926082057)) (lf 1062946280693858444) (lf 1540278906820018198) (lf 16980582625)) (node (node (lf 1745053) (lf 13087752250) (lf 1745053) (lf 1745053)) (lf 33539064487979) (lf 121510330736797) (lf 3227943)) (node (node (lf 1318945) (lf 16912449615) (lf 1318945) (lf 1318945)) (lf 811075) (lf 1892455) (lf 3424597)) (node (lf 30239321546787) (lf 1053962173398220994) (lf 3014736) (lf 3219847))) (node (node (node (lf 918828891648401540) (lf 16912711804) (lf 918828891648401540) (lf 918828891648401540)) (lf 16040452263) (lf 136903762043081) (lf 3293443)) (node (node (lf 100615985504407) (lf 13893107776) (lf 100615985504407) (lf 100615985504407)) (lf 68723570860077) (lf 12913148743045081579550) (lf 3359031)) (node (node (lf 123708011454621) (lf 125359358771296) (lf 123708011454621) (lf 123708011454621)) (lf 125908377215173) (lf 136904835915977) (lf 3211615)) (node (lf 127005875364007) (lf 8707854109071898083468) (lf 3080313) (lf 11543830572))))) (node (node (node (node (node (lf 286725) (lf 12885426183) (lf 286725) (lf 286725)) (lf 22542605918217) (lf 909391) (lf 16712016089)) (node (node (lf 647199) (lf 105564391079976) (lf 647199) (lf 647199)) (lf 106114751783081) (lf 136903762026649) (lf 3482023)) (node (node (lf 7895918115861830975622) (lf 126456722931776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 1564735) (lf 8265145767599913156766) (lf 3178813)) (node (node (lf 1335331) (lf 126459138850916) (lf 1335331) (lf 1335331)) (lf 8412670170696942895236) (lf 128108474212521) (lf 3408225))) (node (node (node (lf 4630585349) (lf 15435874311) (lf 4630585349) (lf 4630585349)) (lf 58827831877675) (lf 5839167571) (lf 16846119099)) (node (node (lf 5435957261) (lf 109962706092076) (lf 5435957261) (lf 5435957261)) (lf 1466531) (lf 14967087323) (lf 3260687)) (node (node (lf 120407060603027) (lf 15435874371) (lf 120407060603027) (lf 120407060603027)) (lf 106115691372703) (lf 6913040483) (lf 3547567)) (node (lf 55528357404707) (lf 1477220814650114056) (lf 9224444023324234498218) (lf 3539303))) (node (node (node (lf 1122439) (lf 109961363914776) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 186923151433810) (lf 17114718431)) (node (node (lf 14161207443) (lf 13893025846) (lf 14161207443) (lf 14161207443)) (lf 105015642742935) (lf 12839492374438441861196) (lf 3326235)) (node (node (lf 4228112407) (lf 14228774996) (lf 4228112407) (lf 4228112407)) (lf 175926223028284) (lf 195719848542244) (lf 3244363)) (node (lf 125905692598437) (lf 876635) (lf 7449927727) (lf 3359091))) (node (node (node (lf 110511187435657) (lf 1278019) (lf 110511187435657) (lf 110511187435657)) (lf 4228243495) (lf 999917878962176198) (lf 139654890193088)) (node (node (lf 30238247673875) (lf 117660227125306) (lf 30238247673875) (lf 30238247673875)) (lf 94905178115550791936065562) (lf 9298167940976811344028) (lf 3424553)) (node (node (lf 53328528744465) (lf 123159530176596) (lf 53328528744465) (lf 53328528744465)) (lf 1613893) (lf 1612345298024710182) (lf 3408215)) (node (lf 56628540137507) (lf 6241755205) (lf 811059) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 1597575) (lf 1204357) (lf 1204357)) (lf 162730472669192) (lf 1712209) (lf 8389615707)) (node (node (lf 1302673) (lf 13892911144) (lf 1302673) (lf 1302673)) (lf 106114751733905) (lf 136903761928345) (lf 3383707)) (node (node (lf 1261025489527685128) (lf 13423370312) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 35738356211759) (lf 53332690051105) (lf 3326269)) (node (node (lf 87650737709102135901454371) (lf 136354877866086) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 98530627489893313900199942) (lf 1925227) (lf 3514795))) (node (node (node (lf 9592613182895642705925) (lf 16912449543) (lf 9592613182895642705925) (lf 9592613182895642705925)) (lf 10994736881380318601250) (lf 5839151123) (lf 208915598884956)) (node (node (lf 11879456905) (lf 117659287601196) (lf 11879456905) (lf 11879456905)) (lf 12282388627) (lf 14698569883) (lf 3391763)) (node (node (lf 981886983952621714) (lf 16912449603) (lf 981886983952621714) (lf 981886983952621714)) (lf 105015911309487) (lf 6913024035) (lf 3293509)) (node (lf 55528357404677) (lf 128107668906183) (lf 139104127590605) (lf 3457387))) (node (node (node (lf 1122313) (lf 117657945423896) (lf 1122313) (lf 1122313)) (lf 1351112876580225036) (lf 14832836821) (lf 1148555359906676926)) (node (node (lf 1745043) (lf 125356540198966) (lf 1745043) (lf 1745043)) (lf 104465886920854) (lf 139103053766869) (lf 3359011)) (node (node (lf 14966595743) (lf 15034081376) (lf 14966595743) (lf 14966595743)) (lf 175926223011872) (lf 130307497681093) (lf 3178833)) (node (lf 11611185285) (lf 1794253) (lf 1144045712696983758) (lf 3408249))) (node (node (node (lf 7379454317793297612932) (lf 1695900) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 11879702695) (lf 999917328870719638) (lf 3162371)) (node (node (lf 47832447000599) (lf 136351925076026) (lf 47832447000599) (lf 47832447000599)) (lf 1126004372998078634) (lf 1826911) (lf 3195179)) (node (node (lf 10625756967207516225552) (lf 138552693194836) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 55531042086981) (lf 1071984270166999206) (lf 3539287)) (node (lf 88859811120685952352403462) (lf 15906513101) (lf 2056403) (lf 10200743943)))) (node (node (node (node (lf 1335431) (lf 1695879) (lf 1335431) (lf 1335431)) (lf 8560081976655523119240) (lf 53331750363153) (lf 17114833147)) (node (node (lf 1433735) (lf 136350717116456) (lf 1433735) (lf 1433735)) (lf 1466419) (lf 9150593986187708924056) (lf 3326217)) (node (node (lf 153933775577096) (lf 14227767363) (lf 153933775577096) (lf 153933775577096)) (lf 11732417495893935505438) (lf 1585320401457348640) (lf 3326271)) (node (node (lf 15235063971) (lf 17047683192) (lf 15235063971) (lf 15235063971)) (lf 7896134315035445444742) (lf 7181459499) (lf 3391845))) (node (node (node (lf 1351813) (lf 10470227992) (lf 1351813) (lf 1351813)) (lf 129204227498147) (lf 14295916691) (lf 208915598639164)) (node (node (lf 1204243) (lf 136350985551916) (lf 1204243) (lf 1204243)) (lf 1499191) (lf 53332555817045) (lf 3375385)) (node (node (lf 14832345229) (lf 13422420040) (lf 14832345229) (lf 14832345229)) (lf 140200551866527) (lf 15772459235) (lf 3375433)) (node (lf 10773348923200854310916) (lf 8560262138234951729288) (lf 1135037413930598604) (lf 3309935))) (node (node (node (lf 22541666230281) (lf 136349643374616) (lf 22541666230281) (lf 22541666230281)) (lf 130303739076749) (lf 52232641470487) (lf 17114800353)) (node (node (lf 14295441541) (lf 17047142454) (lf 14295441541) (lf 14295441541)) (lf 34638710399019) (lf 123709890863261) (lf 3227941)) (node (node (lf 12819095703) (lf 15436734566) (lf 12819095703) (lf 12819095703)) (lf 565315) (lf 1044961022799544484) (lf 3342675)) (node (lf 8412490009117514285188) (lf 1794243) (lf 3014766) (lf 3506553))) (node (node (node (lf 95118293082253) (lf 15302099044) (lf 95118293082253) (lf 95118293082253)) (lf 12819226795) (lf 123709622509769) (lf 3227907)) (node (node (lf 84023517546408279781031942) (lf 13087801408) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 9224227823600260169882) (lf 105784551419033653416149022) (lf 3440941)) (node (node (lf 106113677893785) (lf 136353804124246) (lf 106113677893785) (lf 106113677893785)) (lf 97926681115943859833552900) (lf 136904835916005) (lf 3244381)) (node (lf 127005875314855) (lf 15906611405) (lf 1728691) (lf 11274616839)))) (node (node (node (node (lf 873787397950718084) (lf 14362402902) (lf 873787397950718084) (lf 873787397950718084)) (lf 1400875) (lf 123709085556937) (lf 17114816747)) (node (node (lf 927837191354318982) (lf 102266124582956) (lf 927837191354318982) (lf 927837191354318982)) (lf 3959840803) (lf 8255152219) (lf 3326221)) (node (node (lf 1270046982769172498) (lf 15033172035) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 106115691405487) (lf 15101321437) (lf 3440961)) (node (lf 8338730055520019054755) (lf 44535120453701) (lf 15906726059) (lf 3539301))) (node (node (node (lf 73735) (lf 102264782405656) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 8043744303020015894674) (lf 139105000063196)) (node (node (lf 1237139) (lf 105565330604086) (lf 1237139) (lf 1237139)) (lf 1396149973036711974) (lf 68725987057749) (lf 3490073)) (node (node (lf 2214846487) (lf 136352864600136) (lf 2214846487) (lf 2214846487)) (lf 9371810785588483047582) (lf 15772442787) (lf 3490121)) (node (lf 11611185315) (lf 745549) (lf 1135037413527748780) (lf 3441009))) (node (node (node (lf 79791760533807327459983364) (lf 11544002604) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1433647) (lf 119311441748167) (lf 16980582593)) (node (node (lf 1745029) (lf 109963645616186) (lf 1745029) (lf 1745029)) (lf 94902964506261946789871642) (lf 139103053717661) (lf 3309863)) (node (node (lf 35736342749209) (lf 16913129596) (lf 35736342749209) (lf 35736342749209)) (lf 1614019) (lf 61029808365607) (lf 3473749)) (node (lf 56627600613411) (lf 1679437) (lf 1007715) (lf 3375485))) (node (node (node (lf 253969) (lf 2080924) (lf 253969) (lf 253969)) (lf 16040583343) (lf 119311441666201) (lf 3326211)) (node (node (lf 118209782161559) (lf 116561118134336) (lf 118209782161559) (lf 118209782161559)) (lf 68723839311917) (lf 140202833862875) (lf 3408183)) (node (node (lf 123705863905425) (lf 126458870415456) (lf 123705863905425) (lf 123705863905425)) (lf 125907571875973) (lf 136904835915945) (lf 3244383)) (node (lf 6715398561535624495238) (lf 1695823) (lf 3080313) (lf 12214255623))))) (node (node (node (node (node (lf 286739) (lf 12886007872) (lf 286739) (lf 286739)) (lf 162730472685604) (lf 1695943) (lf 16712007896)) (node (node (lf 647215) (lf 11274838056) (lf 647215) (lf 647215)) (lf 106114751766697) (lf 136904298930377) (lf 3490053)) (node (node (lf 7896026205551422750854) (lf 136352327729216) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 35738356244535) (lf 9371954918371161129118) (lf 3195197)) (node (node (lf 2617548835) (lf 136354743648356) (lf 2617548835) (lf 2617548835)) (lf 8412670172895966150788) (lf 136904835670185) (lf 3440993))) (node (node (node (lf 2483134469) (lf 15436144742) (lf 2483134469) (lf 2483134469)) (lf 58827831894059) (lf 6107603027) (lf 9372081034554964132026)) (node (node (lf 2214731785) (lf 11543371820) (lf 2214731785) (lf 2214731785)) (lf 1466515) (lf 14832853203) (lf 3293455)) (node (node (lf 120409073885339) (lf 15436636262) (lf 120409073885339) (lf 120409073885339)) (lf 140200686117047) (lf 7181475939) (lf 3178821)) (node (lf 24741763391493) (lf 1477224663142154248) (lf 139104127639781) (lf 3359083))) (node (node (node (lf 1237127) (lf 10201194520) (lf 1237127) (lf 1237127)) (lf 11068316684945203691532) (lf 186922681647172) (lf 17114718399)) (node (node (lf 14161240211) (lf 116560447045686) (lf 14161240211) (lf 14161240211)) (lf 104465887019174) (lf 12839492372788973043788) (lf 3178785)) (node (node (lf 6375596055) (lf 14362001487) (lf 6375596055) (lf 6375596055)) (lf 1441187619047702560) (lf 1603336999258325028) (lf 3260747)) (node (lf 11342749829) (lf 12175328519692063703106) (lf 13503516619794991923246) (lf 3391859))) (node (node (node (lf 110512261177481) (lf 1597596) (lf 110512261177481) (lf 110512261177481)) (lf 7449468967) (lf 999917878962176150) (lf 139654889996480)) (node (node (lf 47830433718291) (lf 123157785346106) (lf 47830433718291) (lf 47830433718291)) (lf 94905178124557991190806554) (lf 9298167940976811278492) (lf 3457321)) (node (node (lf 53330676293657) (lf 125358553464916) (lf 53330676293657) (lf 53330676293657)) (lf 46734412161093) (lf 1612349146650951718) (lf 3424599)) (node (lf 56628540203047) (lf 5167947789) (lf 679987) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 13422878792) (lf 1335429) (lf 1335429)) (lf 128104447402149) (lf 53331750395977) (lf 8389615675)) (node (node (lf 1433745) (lf 116559507521576) (lf 1433745) (lf 1433745)) (lf 864788446912544936) (lf 8265118743802991411352) (lf 3178761)) (node (node (lf 153933775577110) (lf 1695811) (lf 153933775577110) (lf 153933775577110)) (lf 35738356211743) (lf 53332689952801) (lf 3211583)) (node (node (lf 11208532131) (lf 138553901154406) (lf 11208532131) (lf 11208532131)) (lf 98531217785703672605851654) (lf 7449960547) (lf 3539297))) (node (node (node (lf 1122437) (lf 16912539772) (lf 1122437) (lf 1122437)) (lf 96218878664867) (lf 102157552558725185994768402) (lf 208915598884924)) (node (node (lf 11879587985) (lf 123156845821996) (lf 11879587985) (lf 11879587985)) (lf 12550824099) (lf 16846119067) (lf 3211543)) (node (node (lf 10805813403) (lf 16913031292) (lf 10805813403) (lf 10805813403)) (lf 105015911309471) (lf 7181459491) (lf 3211591)) (node (lf 10773096719422698307588) (lf 128106595147913) (lf 139104127590573) (lf 3211631))) (node (node (node (lf 22541666164741) (lf 123155503644696) (lf 22541666164741) (lf 22541666164741)) (lf 1351112876580175884) (lf 14832804037) (lf 17114833145)) (node (node (lf 1286297) (lf 126456051843126) (lf 1286297) (lf 1286297)) (lf 855784546461073558) (lf 121510733455517) (lf 3391779)) (node (node (lf 10671579287) (lf 15301640271) (lf 10671579287) (lf 10671579287)) (lf 12953575585) (lf 130307766132933) (lf 3211601)) (node (lf 15369347237) (lf 1925325) (lf 1076488969238724782) (lf 3424633))) (node (node (node (lf 1155085) (lf 14228357204) (lf 1155085) (lf 1155085)) (lf 12819243183) (lf 123709622509781) (lf 3187075)) (node (node (lf 47832446984211) (lf 138550948364346) (lf 47832446984211) (lf 47832446984211)) (lf 1126004372998078618) (lf 53332690034775) (lf 3309867)) (node (node (lf 106113677910173) (lf 17047388244) (lf 106113677910173) (lf 106113677910173)) (lf 55531042021381) (lf 1044962122311188646) (lf 3490139)) (node (lf 100616656707747) (lf 14832738501) (lf 2056371) (lf 10201653272)))) (node (node (node (node (lf 1335443) (lf 14227767303) (lf 1335443) (lf 1335443)) (lf 1044928033423917192) (lf 5436416017) (lf 16980599019)) (node (node (lf 1433759) (lf 138549740404776) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 1794139) (lf 3178765)) (node (node (lf 972865490711134344) (lf 14228676692) (lf 972865490711134344) (lf 972865490711134344)) (lf 11732417495893667069982) (lf 12986944728738600452128) (lf 3350935)) (node (node (lf 11476983971) (lf 17047715964) (lf 11476983971) (lf 11476983971)) (lf 8486430125394151096454) (lf 13355992209000575549482) (lf 3424613))) (node (node (node (lf 1613957) (lf 92369177608216) (lf 1613957) (lf 1613957)) (lf 129205167038635) (lf 14698602707) (lf 16980599021)) (node (node (lf 1812127763) (lf 138550008840236) (lf 1812127763) (lf 1812127763)) (lf 34638307680295) (lf 68725987057755) (lf 3408153)) (node (node (lf 990879889489084556) (lf 116561655005256) (lf 990879889489084556) (lf 990879889489084556)) (lf 140200551833775) (lf 15369789603) (lf 3408201)) (node (lf 95119098552483) (lf 8560262142083443769480) (lf 1135037413930598572) (lf 3342703))) (node (node (node (lf 40133852274697) (lf 138548666662936) (lf 40133852274697) (lf 40133852274697)) (lf 792728653582860428) (lf 1540282755446358086) (lf 17114800321)) (node (node (lf 1745049) (lf 105565599039546) (lf 1745049) (lf 1745049)) (lf 34638710399003) (lf 139103322218653) (lf 3162407)) (node (node (lf 14966579351) (lf 16643981391) (lf 14966579351) (lf 14966579351)) (lf 581699) (lf 1062975421309026468) (lf 3375445)) (node (lf 1368103) (lf 1925315) (lf 24696963152) (lf 3539321))) (node (node (node (lf 112710479126669) (lf 15436316774) (lf 112710479126669) (lf 112710479126669)) (lf 16040452267) (lf 136904298930391) (lf 3252619)) (node (node (lf 100615582834835) (lf 109964048269376) (lf 100615582834835) (lf 100615582834835)) (lf 35738222026797) (lf 12913153249393756454942) (lf 3457325)) (node (node (lf 106113677893777) (lf 138552827412566) (lf 106113677893777) (lf 106113677893777)) (lf 117111747322053) (lf 128108608659657) (lf 3277149)) (node (lf 100617059360931) (lf 14832738445) (lf 137454121795762) (lf 11275395112)))) (node (node (node (node (lf 1089541) (lf 15033171975) (lf 1089541) (lf 1089541)) (lf 25841543503907) (lf 123709085556881) (lf 17114816731)) (node (node (lf 1187857) (lf 105564659515436) (lf 1187857) (lf 1187857)) (lf 3959840787) (lf 6241869851) (lf 3162383)) (node (node (lf 1270064574955216914) (lf 15033983072) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 106115691405471) (lf 15101321377) (lf 3473729)) (node (lf 1351717) (lf 40136939708425) (lf 16846282987) (lf 3359079))) (node (node (node (lf 188423) (lf 105563317338136) (lf 188423) (lf 188423)) (lf 1053944579064430763) (lf 1744981) (lf 17114816751)) (node (node (lf 1269907) (lf 12214362166) (lf 1269907) (lf 1269907)) (lf 1396149973036711958) (lf 68725987057741) (lf 3522841)) (node (node (lf 4228128799) (lf 138551887888456) (lf 4228128799) (lf 4228128799)) (lf 1581121) (lf 1876069) (lf 3539273)) (node (lf 125905692565667) (lf 876621) (lf 1957999) (lf 3457393))) (node (node (node (lf 79791760605864921497911300) (lf 12215091254) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3154468903) (lf 119311441649815) (lf 16980385985)) (node (node (lf 954848893111255172) (lf 12482895930) (lf 954848893111255172) (lf 954848893111255172)) (lf 94905178124558541550665770) (lf 139103053652125) (lf 3326247)) (node (node (lf 53328528793625) (lf 2080847) (lf 53328528793625) (lf 53328528793625)) (lf 1630403) (lf 61029808136231) (lf 3490133)) (node (lf 30239724216359) (lf 5436448837) (lf 1007699) (lf 3391869))) (node (node (node (lf 385041) (lf 94569274638376) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 136903762043033) (lf 3350935)) (node (node (lf 118209782145171) (lf 117660629778496) (lf 118209782145171) (lf 118209782145171)) (lf 1423172670715281452) (lf 140202833862871) (lf 3473719)) (node (node (lf 8264866511433774596240) (lf 136354475212896) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 125908377247941) (lf 128108608430249) (lf 3277151)) (node (lf 8486285992611741450374) (lf 663631) (lf 3080313) (lf 12214919222))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 1597447) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1333088032240467976) (lf 1827023) (lf 2056315)) (node (node (lf 9961593105864873607174) (lf 13087604776) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 97318390276241) (lf 123709622395033) (lf 3514795)) (node (node (lf 1253401) (lf 138551351017536) (lf 1253401) (lf 1253401)) (lf 35738356244527) (lf 1843297) (lf 3244349)) (node (node (lf 2885984291) (lf 138553766936676) (lf 2885984291) (lf 2885984291)) (lf 1630279) (lf 1117020816129425608) (lf 3473761))) (node (node (node (lf 4630618117) (lf 16643981319) (lf 4630618117) (lf 4630618117)) (lf 58827831861283) (lf 5704933395) (lf 2072701)) (node (node (lf 5435957257) (lf 13892943916) (lf 5435957257) (lf 5435957257)) (lf 12550856883) (lf 14967070931) (lf 3326223)) (node (node (lf 120409073868947) (lf 16643981379) (lf 120409073868947) (lf 120409073868947)) (lf 140200686117039) (lf 6778806307) (lf 3195205)) (node (lf 55528357437477) (lf 1477224663142137864) (lf 130307900350637) (lf 3391851))) (node (node (node (lf 1368199) (lf 13892780056) (lf 1368199) (lf 1368199)) (lf 1351112876580225060) (lf 186923151433796) (lf 17114587327)) (node (node (lf 1253523) (lf 117659958689846) (lf 1253523) (lf 1253523)) (lf 104465887019158) (lf 139103322218715) (lf 3211553)) (node (node (lf 6375858207) (lf 14362992726) (lf 6375858207) (lf 6375858207)) (lf 1441187619047702560) (lf 195719848296484) (lf 3293515)) (node (lf 15369314469) (lf 1695949) (lf 140203773485287) (lf 3252619))) (node (node (node (lf 110512261243017) (lf 13423050824) (lf 110512261243017) (lf 110512261243017)) (lf 7449600047) (lf 972895731106496662) (lf 139654621561024)) (node (node (lf 30238650343447) (lf 125356808634426) (lf 30238650343447) (lf 30238650343447)) (lf 105015911211163) (lf 9298154428528259072156) (lf 3506473)) (node (node (lf 53330676293649) (lf 126458065109076) (lf 53330676293649) (lf 53330676293649)) (lf 55531042054213) (lf 128108608413863) (lf 3473751)) (node (lf 88858040197222780681601030) (lf 6241755149) (lf 1666398938913718322) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 1695751) (lf 1597573) (lf 1597573)) (lf 792726454291169416) (lf 6510223437) (lf 8255266875)) (node (node (lf 1695889) (lf 123156577386536) (lf 1695889) (lf 1695889)) (lf 864788446912512144) (lf 9150593986187843240088) (lf 3211529)) (node (node (lf 153933305790472) (lf 1597519) (lf 153933305790472) (lf 153933305790472)) (lf 34638576148527) (lf 53332555735073) (lf 3277119)) (node (node (lf 11476967587) (lf 17047535718) (lf 11476967587) (lf 11476967587)) (lf 98531217821735768159698950) (lf 8255299691) (lf 3228003))) (node (node (node (lf 11074084997) (lf 2080775) (lf 11074084997) (lf 11074084997)) (lf 102816082665643) (lf 14430150867) (lf 1711436586065559612)) (node (node (lf 14027202705) (lf 125355869110316) (lf 14027202705) (lf 14027202705)) (lf 12550824083) (lf 9224371956933029675162) (lf 3227927)) (node (node (lf 10537361549) (lf 2080835) (lf 10537361549) (lf 10537361549)) (lf 140200551866551) (lf 106993846205060452603936802) (lf 3227975)) (node (lf 10773348923201055662114) (lf 7969930299079227113608) (lf 130307497500845) (lf 3244399))) (node (node (node (lf 40133852209157) (lf 125354526933016) (lf 40133852209157) (lf 40133852209157)) (lf 97318390292645) (lf 990910679573217476) (lf 17114833121)) (node (node (lf 14295474329) (lf 136351656640566) (lf 14295474329) (lf 14295474329)) (lf 1531963) (lf 139103053766813) (lf 3178789)) (node (node (lf 12819095707) (lf 15302516836) (lf 12819095707) (lf 12819095707)) (lf 106115624206496) (lf 1062977070778040516) (lf 3244369)) (node (lf 125905692565637) (lf 1794255) (lf 1144045712696787118) (lf 3449251))) (node (node (node (lf 1207006482650996740) (lf 14362574934) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 16040468655) (lf 119311441764553) (lf 3195139)) (node (node (lf 47832447049751) (lf 17047175226) (lf 47832447049751) (lf 47832447049751)) (lf 1126004372998013082) (lf 53332690034719) (lf 3375405)) (node (node (lf 123705863954589) (lf 123159664394326) (lf 123705863954589) (lf 123705863954589)) (lf 97926090784102505085681668) (lf 1071984270166769830) (lf 3178845)) (node (lf 127004935774371) (lf 15906480325) (lf 1859795) (lf 1277959)))) (node (node (node (node (lf 1597587) (lf 14228185172) (lf 1597587) (lf 1597587)) (lf 1044931881915957384) (lf 6510223377) (lf 16980599003)) (node (node (lf 1695903) (lf 17047027752) (lf 1695903) (lf 1695903)) (lf 3691405347) (lf 6376104027) (lf 3195149)) (node (node (lf 1269787) (lf 14362001475) (lf 1269787) (lf 1269787)) (lf 11732412989545260630046) (lf 1585320401457250336) (lf 3375425)) (node (lf 15235080355) (lf 8486466157489704943750) (lf 16040960235) (lf 3457381))) (node (node (node (lf 13221798021) (lf 94568200896536) (lf 13221798021) (lf 13221798021)) (lf 102816082649251) (lf 14430134419) (lf 16980599005)) (node (node (lf 3422740499) (lf 17047060524) (lf 3422740499) (lf 3422740499)) (lf 30239992635415) (lf 68725718605909) (lf 3424537)) (node (node (lf 1302559) (lf 123158724870216) (lf 1302559) (lf 1302559)) (lf 140200551833759) (lf 15772475619) (lf 3424585)) (node (lf 11342749859) (lf 8560262142083443753096) (lf 1067481769849749676) (lf 3375473))) (node (node (node (lf 40134926016521) (lf 17046896664) (lf 40134926016521) (lf 40134926016521)) (lf 1062944631225090188) (lf 1540282755446358038) (lf 17114603713)) (node (node (lf 1286277) (lf 12482797626) (lf 1286277) (lf 1286277)) (lf 67624193466427) (lf 139103053717709) (lf 3211559)) (node (node (lf 14966841503) (lf 16644694136) (lf 14966841503) (lf 14966841503)) (lf 680003) (lf 1062977070777794724) (lf 3391829)) (node (lf 25841275035683) (lf 1925339) (lf 24696963152) (lf 3187075))) (node (node (node (lf 112711552966797) (lf 16644276344) (lf 112711552966797) (lf 112711552966797)) (lf 12819226791) (lf 123709622509721) (lf 3285391)) (node (node (lf 118207768879251) (lf 12885549120) (lf 118207768879251) (lf 118207768879251)) (lf 68723839311931) (lf 12913153249393488019486) (lf 3522861)) (node (node (lf 123705863938193) (lf 17047404630) (lf 123705863938193) (lf 123705863938193)) (lf 125907840344261) (lf 128108608659625) (lf 3162463)) (node (lf 127005875298467) (lf 15906480269) (lf 2039929) (lf 11543085063)))) (node (node (node (node (lf 872488965) (lf 15033491552) (lf 872488965) (lf 872488965)) (lf 32438747504683) (lf 123709085524113) (lf 17114816699)) (node (node (lf 1140957193) (lf 11543273516) (lf 1140957193) (lf 1140957193)) (lf 1499315) (lf 6376087579) (lf 3211535)) (node (node (lf 102815008792731) (lf 15301640259) (lf 102815008792731) (lf 102815008792731)) (lf 140200686117051) (lf 8302034753247350751392) (lf 3506497)) (node (lf 24741763391523) (lf 44535120437257) (lf 16040943787) (lf 3408231))) (node (node (node (lf 319495) (lf 10201096216) (lf 319495) (lf 319495)) (lf 1053944578930204834) (lf 51132995625029) (lf 17114816735)) (node (node (lf 1728659) (lf 13087719478) (lf 1728659) (lf 1728659)) (lf 1396146124410372118) (lf 68725718556749) (lf 3195163)) (node (node (lf 6375612447) (lf 17047289928) (lf 6375612447) (lf 6375612447)) (lf 35738356260897) (lf 55531981545509) (lf 3162443)) (node (lf 15369281699) (lf 745551) (lf 7449960551) (lf 3482023))) (node (node (node (lf 84122371432581) (lf 12483526714) (lf 84122371432581) (lf 84122371432581)) (lf 4228243499) (lf 122609976631495) (lf 16711950529)) (node (node (lf 1237015) (lf 13893058618) (lf 1237015) (lf 1237015)) (lf 94905178124558541550665754) (lf 9298167940976811344076) (lf 3375401)) (node (node (lf 53330676293663) (lf 2080975) (lf 53330676293663) (lf 53330676293663)) (lf 1728707) (lf 1612349146651181126) (lf 3539285)) (node (lf 56628003282983) (lf 6241787981) (lf 1007667) (lf 3416479))) (node (node (node (lf 647185) (lf 100066832859176) (lf 647185) (lf 647185)) (lf 97318524526761) (lf 136904298930389) (lf 3416479)) (node (node (lf 118209782210711) (lf 123158187999296) (lf 118209782210711) (lf 118209782210711)) (lf 1423205656064114732) (lf 140202833862815) (lf 3506487)) (node (node (lf 8265006124671624773784) (lf 138553498501216) (lf 8265006124671624773784) (lf 8265006124671624773784)) (lf 125908377182341) (lf 136904835899593) (lf 3318163)) (node (lf 8486322024707295297670) (lf 647239) (lf 3080313) (lf 12482723847))))))
set_option maxRecDepth 524288 in
private def p2478461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x27cc4c9898f0e66294610289cd94a21b92399c5ed03aa07844e688d2841b184c106898915fe264c32d86591212260457b81c7112e06743994a2b8f9e1b8a399c831126228ac399885695ff184c10689890bda2bfc529889695ff184c10689890c021f4434186e5106224c42f682b11456067442b8af580b2082a515c5ed14552b3e5058518938f19644c04757938e1b8a106c20d033a2bda106c3670eae19fc3dc87350dc2184c57c88970c262bd44c9820d06ce18d432c8981082208142eb8acf074215744c74afd8822146257ac36715e92bee07e82c895f3184c533c931106217b4533887a841b0d9c1068af88e871d0c1e24af98c26264c57acaf515ef17b41584af5833a26ee4dd87578eae1e4c56f420d8c32184c47785ed0cb6242432c8603056226040ce820d112e1ccc579c8571353033443d473382ca2bca106c39912be20c449886070bda17ac4d4857b041a02ec4c783950592119c4698977052a1cca579c0590416044c578c6e50f7e1ae24f6c9ed0ead2bbe51d86e09443148c2a047c38d061e5c2a347338712108c1b3852314421f0c3e2868b0cfe1ccc3aa876307421104284845495db03ec2334aeb8b0a2ba6245860495cf142c0864ae586ce151a571c04b04152b860b2810c958703045614adf8a8a2b762f0844495b70d9c2234ad981f60b1a56bc30305892b561b1844695a701640894acf8c26257c30a85e9159e0e841c3856d0ad209e42e74acf8bd20d8c1b38ace95a315dc2a84075813601d409a4acf8a9e2622566c1ed05890df61be8554959706941054ac985ea0d0a3a2c7750cef0f1433b8744958f01dc12c4ac5852a038c07380070cde19c434f808703ba0c3c15d4ac3829a04aa55fc0590c022afc0874ac18c02043455fc7d30d771e2c35d437b86f6154a55ec2c9058a037c181810d06822aee4e386b69523176c2a140319522072410a85510aa60fbc0188380957310441d24ab781f60b2255ac531072215d42b641818af20602559c1e105752ac630683050c5a2abe4ee8342955b00f401f82be955711241c047dd8f261f74554c543154f176c3164aa583c20812551c165141a18b2550c40f082e0f14037873f0fae1a523b0c7e90ec12a7e153831905d92a7615082b0953702a4102820b04c6021c34e866d0d8a1d2c0b4805908312a6604383170e1f1a8c3d8870e952f072410a4a9581aa20ca549c53106f215d42a94a9183920dfc2a94a8f81aa21b22cec59d0be92a36336873f07892a2e291854295131f643374a87882e17620c0c391149a17bc2b6417f82fe022c0c04a85814a0d22541c15109521412540c42308ad29fe3f087598f9e1d6253ec5df0c5d29d653a809b065b047c19682ec94eb08bc53a4a7b872211aa53cc84914ef036441947418e820f1253ac32b05d529ce17a88ec94e325fc17d88ac8b27164c1724a6f86620ccc04d4a5f84620bc218ec6190c3e265218dc31b0639052617682f10292297a536c27f013529ae19782c694d32164066883494cf0ac406489a88de71bcc3ac4a658c2a185c1ec449f893e127428a4a63864e0ca404d4a15897614623ceca150f39298618c82c694bf09cc04d4a5d839a296e2d6855094b306ec1584a578bae1eec52ac6810f9a17e219bc337058d294e0e382b094a317ec527c6830fa10bce30f82f2949b0e442334a4b8e420d2a524c60d0c5d291e2ee862e948b1efc3f14a4386f2154a520c1ed05520b2218ec31d013509b6136814901351bd63df86f4935f26bc3c942838506026a51fc5d90a8e28f63dc8a3b8fbe1e4a51cca230bf928de0db82b0946b0c7c1764a3385460ac2518c519145f1a043c24a2d88461112515c2b1018e27ca4f2c5fb13920d22390c72113ca17ea35fc7d90d7d28a638c8a278fbe1bc2379c7cf0de50a1614281c1041d27864f087928dd71f643754a25888a288e4e087ca922b245400d4a218846179a50fc8171286026a3cac7cf0f29236646c88010035287632788fe9437258c4b6865312d128662c181c70429285e0a88128942b1fa43db4a138b8616fc508c087078a1a7c3ec8740941f0b141648153020528364ee834a94171c7c3c4c78b0f1128262418604940f144c502c7dd0fbe1e0a501c42f08cd28064ed87b893ff0a7c16349fd8c3217d24fdc7cf0f9927e629885770ad527de2b089d30f9127d60a680c1020127ce0df81d1003527c60b2834893df10bc23149ed8fbe1ad24f5c68b084227a63e185e68d1b021c02e869d0fae1a324f3c0eb02191a9e398867d810e19f435349e58d121f523aec36308891a1e343875c93c7012c05849df82ca277a4f0c7df0e31277e1a2862f13bb1c644edc7df0fb92766066886693af273c3e449d581d6043a4e9c7e90f39274638b89cf8fd21be24e6c0bb0591002e005801503a5272e2ff834513931f344e3c7cf0e3519d600380870cde1f6434f4673800e19d433949c58f7e1e5a4e1c6890e4127063ef8756937f001c1e286730f8e1d0a4dec4230bfe1f2c33f8757088526ee33f89b98f9617f24dbc60d0c5919ee003867d0cf526d631689b38bf626c63ee89af8fbe1f2a4d6c1c1056126ae0bb816f013526a60db81c500350f561ea801a934f07842b089a58bc60aea4d1c0eb08b126860f285c30ac1267e07784f1061a267622b85e50579266e1bc844e93330bd44cbc3050685) (q (ReplayFast.packedGroup 6 0x1dda3b8c80d0ee11f1e01a8aaa87b3204c1ec476990221da238ac0390e290d76024835c86a320241a84397880a0e5a1c9c40507250e5620283948edb204c3b6438f87fe0e3a1c6c3ff07190e2e1ff838a871f0d541c7438d86aa0e321c5c35507150f6640583d8803300641ec400f801e0f6200bc01707b1006e48e801a8f8b24b400d47bf9082006a3dec92900351eae45f801a8f5323cc00d47a79232006a3d2c92500351e86432801a8f1f248400d478b9262006a3bfc88700351dde450801a8ee3242c00d476d9222006a3b4c90f00351c56403801a87a70f4c00d435d86ba006a1a8c35100350d7e1af801a87930f2400d435b86b6006a1b0c36100351c4e38a87128e171c5438546dd8e2a1b72361c7150d851a6e38a869a8d271c5434943c58efe0f12043c77f010d001e3bf80068e571dfc395452f8f8e14ba36cc7c70db11b4e3e386d28d5f1f1c357472f8f8e1cba3a0c7d90e8119be3ec866e8ea71f643b847278fb21c9a382c7d90e091a5e3ec86968d0b1f5c34247238fae1dda374c7230dd11bde39186f68e6f1f3c39b45e78fbe179a352c7df0d491a863ef86a08d3b1f7c34e44a18f161282015c78b00551d1e3c587688e771e2c39d46a98f7e1aa239cc7bf0f791b363df87a08d971efc39c46ab8fd21aaa0c5c7e9031502e63f480b88bcf1f142f345958f521652355c7a50b291aa63d585948d4b1e9c2ca452f8f1e14ba250c76d094110b63a9842c878b1d1c1e2418b8d96062a350c6cd031502e635480b88d3b1aac05c40878d4a021a342c69d010d19e6350808680571a1401540078cf2001a54dc3fd15352bde01e8af695430ff45504031801e00c253ac2a714e92ac617d8ab08d1b00ec3464b3f854e0b1a555c35b1555060623c81809433019c50c41eb807e07aa0f3c03f03cd07a601f81e8885b0d5c216452f86b214ba1b8c35306e1171620185c489f3100427c44f3880213ca27ac40109e90dce1a9837286df0d4c1b7405d8076017202dc03b00b50e3e020838e871b01041c6438b80820e2a20cc3fd083113de20084f681e700f407940f1807a03c259ec32f16192cee1518a5887030d6c1c04069808601a2081c0450205041602281048203011408041fd808e07f22e6c4090b9907ee02381fa83ff011c0ff4505880e141221dc35f08750e0e1ad83828b9710242e545cf8812173a281c4070a050e5e1ae839687270d741c9439586ba0e52035c04300d52c4e13a8b129507101c54149f5808a27d259ccaf90c5d2cde1c88568966b108c075845685df0bbc0434a89800e2a243564b338052081a337c66f000d2cc6275864a965f12ec4d847c38f861f42380c7e90e0109b6056826c93d31fa44f44b2d823a0b8a595c23105d52ca631082ea964f107c28f40ff81fe0b1a592c045008e0b32591c4fd0c952c8607d8468963f0a9c310823505d526c62fd89b10c551ec63d88086961b187c32547b18d3a1f5c36246d18fb21b42387c39108d11a8e189870f010d0bbe3d886a285d30bbc2f682e8870b0d6c1c244a588462c342fe44a381ee1192191c42308850c8625284a308c50a2e191832101350a0e1458282963b1d843e449b3936618ca58dc5dd08812c662118458952f10442ec44e98a6215a2271c4e90796138a030c061152d2c5e4d9862e962b037c27584649627167c11d4b11836a08c412a4b0f8462066a214c42909da1152335c7d70cd6001a394c7c70e511f363e687cf0f751a463e38690961b288c2204a2f8a7217d23b2ca2f0ec92c2e2338469086a14123a4c74907892c260888b0795760d2a582c523154a2bbc2a147dd8fbe1f72209c41307492c0e5278a7f0c5d2c0617b89b695ff17bc2b84a318822180451887cc949f12ec22143b5876a15bc0258a4e95f317742214af781ce038c33a4ac585ee2ac2510c36714412b0e275846a94cb18c453f8442949f07541044a458c5a27ce50085d88f2f07b4507479381d60af239fc2890502026a378c5410dcb29143cb46b78f9e1ada371c7d50d7b044c344c6890d791a7e34f80868dab02f4095468b8c26009c340c96d0cff036443d4027804e2bda336c07704ad01d652786e4804f2b140ce861315f2225c03a89091262257c53283db0c3223bc418892f105e257406480cd01ae27cc00d88571312060c0dd818d116e0bd433680270c2601d41a189088cdb17b418183051585009e38b87190e361a2c33f86810d521bc43c986e3048e09342a185470416081410f8223013e009c2f085e30a4601bc34a866d0cd61b5439f800703d60f14071811901712b16309887a8d071a0c3724ac3858a234a533c0870e961f5c34e49d793860d1a4e6c9d70bfd26ee3e485fe8df307cc16240758c2601d453388968ce317e44d78a8a80eb17b403a82b0841b044c0868053158901d630989a90c2608344c4819d0cb6264c2f6861911de24c44af8a6507b62734105820513760db430087cb0cfe1bc43e4868b0df21aa431b803303aa10f4418861710ae014c33888d305920b1456180bb02a60c841a6807501b919c6019819d106224bc417893112ba0a540ee81d9158a0af4188808710f61a7434f80c90cda19c400d86950cde06ec0378007116e109c05c82d50499273630989cd0cb6264a399c60113250836309820d127e24c44af8a65106217a42d583770a9e15542bf8575033a) (ReplayFast.packedGroup 6 0xd2c38d8a2b053e2af40ea8b9d04092de62428b7892330bd45cd88b510f2072c0dd891896ff0c0c4ff46e78176283a036c3b50dce01b236bc3910ae118d6292854286ef037c0864259884a12cc221421f81c20432036c06d16fd028e1bb85750a9d01b642988cf11d625a4036898516de22cc17a8259034e1c6438d871d144e28ec5158739049a091c2a18547040a17641f080a30442087c291836d0a9307ac36b869700dd0e5e2a182050a4207542b5424181160a3a036c853067a23ac12088b304b201b414f896907e20e5c013863a872f1c7439c871b0d6e214c41489570c6a16ac2a4854d0bb217d45a0840b086a129c5e38575072e264c327897d091e05941d78bc98096044a5e3c853127612445d0851f12f90fc630a85a50c7501b64b4885307e206940cf819d05ea096438e87390e361adc38c8a2712ae2554413892700da262c4c980270c9e18ec4be85ab0b4a2a1c57085d90ba62d0420785c30b7e12543a4867d01c219ea036c29f1052255c29885530aa20fbc01a86350b4a17d45a080bf09560d6c06e813503ee01b40cd821b04950fc614f80270c76096438c8a2705ea255c31a85ab0b4a09345a083f10bea14d45e2cb4910ed0fc603684ab026a21da12cc2f5069605944c9864f12f909064ab81cd0b5a18ec2f486150c2e15545a0803507e2095c12c826904820a3c00a808b025604d406e47df801e1f7a5e1c1d501be0b325b9c8f916e52f0647a857912052efe2b889529697003c5a54bbd807a00ec0874adb8d6a270456d4bbb834e150a5dcc29f0412075416480df021d2ede16282c902a62ed605d8102976705944384bb182ca2e841a446e78c9a1b9c4774baf9476150a5d6c18d03f91b9e1da86e7155528f651e85d297570a7c0df81d10f5203f45d44b9781921ea2373cb57172e2e743734ba9858e0b245a9c27703f91b9e14f864d0cb21b9c5a94ba78a6215cc2a846e7860627fc162898101be075410286e70d762b825d2c1d106f52d4e14f864d0cb22d4c38d86b7145608140ea82c901be2b844c04ba38afe11e43024ba18e361adc5ae4b9f81be2b825a9c65916a60d240b28b6990e2035c5b44b9d833a2e6e14f82b0973307341584b978c9a234a5cac5690ada09e42e74b938a420d8c2a24b91872214c455a856904f2173c0fd8597031a15425c7c739171528fe2088a3e971b12cc25c8748971716f42e94b89870e0e825c0c47916f315e430243b5876a2de45c04b878cf21cbc1c64b8583c22e0e291856297032644483865513292d360078b4c96f30ed45bc8b7e9683003c5a046c1810e0bbc37686c1045204741724b7f920a19444c94b7d80a6058c0894aff95fe11aa5bdc113021a014c57b4b79876a2aaa5bbc04d040d02e621380e301712d660078b5896eb109c2214b738032005c00787a89557196c3268908876b0ed4475885313222dcc459830515921c6c35b871712aa249c4c9864f12fa05941828ae11556044a5b9c3b516df21dc59d8b4981ae03243de43b5876a23b45b788b510aa0c1414a8ac90e2e273c3c989750e361adc5a4847908ea24f45ae897e969321545a48b7192fe194c4ca4b49860a2b2438b89cf0e361adc38c89c102ca2dc414a8793156626344ba8b4912d52dae23484670c862daa5b8cad312792dbe43c80d701922cec3e24b6d85461f125aac9f112fd246606487c4876b2d5448c83b516b52dae2f78568876b2d5c06b8659060a0ed45b4816506921c5c4e78b6902ca0c141a482950f261c6c35b8ad316d611e459d80c90f4d2dae59d80c90ee12da659d80c900352d9e59d8b6581921f3a1dac64d0cb20ed418289cf0e2e27c44c043b58c9a196418282950f262acc4bb8981131e05941a4871b0e3a1adc51587390ba62b4c2ec85bd127e102c1c8857907692d8e2078a1096c30e1c2344b5f826a03240954b5596aa2d6e32688ee96ab2d5c5aa8305052a19643268b530e2e1c6c4e786b70f262d6a5aec16515a52d6e4bb898108f20594569893e96b3005c00c877696ab2d545abc64d10ad2d5632c864d11de0a541828b530e2e1c6438d89cf13821adc3c98ab316aa25b44bb8981131e05945a4c57916912d561828b530e3a1ce44c08a97127d2d4e56489f111592bbe02c8ae515de082a5a8ca9b05752d3e1c883ae969b006400b88d89697006400b87a096930e44089810d0096037c1d98a4d168f0d8c5a2c42108892d0e02c8ab88fbf00643ef4a9b83ba2a6a487c30f121d2d0600c80170f792aae029804d052a273c15d890f1537076457b4a35834e2c12498ca2b0f7524b61ff86a7071d24a60d38a8a924b216c490c2f510bd247643c89198c9a21ea48ac5530aa20fbc1c04911834e082a487c29503ba0aea485c5c70ad123ce44488850ce922fe48d8949103a19d2450c67d0f01221e2e385370b4521961188b290031210631184ae902f14cc2fa42f3854e0cbc179480b855e0ab41e94807854e0cbc3f6c61f05d50a2630f8a3485030a0414487ec8ff314944f447f18a4e27a23f6c31b0136047c17447e9855a0bc2093c12707a51f7e00b87ce8fb308bc118876d01351f5e09e8a9a8037207c00d47c5905a1f123dfc7ed0f7d1ef641487bc8f571ff43d547a9900a1ea23e7c81712291e9e40d87a68f4b20943d247a18fe21e823c7c8210f1d1e2e418878a8eff1fd43bf47778ff2))) (q (ReplayFast.packedGroup 6 0x1f4c3e888a906060c1c3c487390c7616c42d48a870bb2174c34f840f0b7a1d4c32584eb0a26131424a87de823b0594525400780da001c08e88d50ca223ba5fac0c917e7035c46c4bf182ba2fbe0a18ac097d7014c0b08112979b06140f5411d91de193c472883b0c021f4439c81651496279446e88d70ffe2a1c2e982670c021f5434486e91582044c0a1804d15321a7c5bd8a9b0e0a08140cf82fe800f01b4003811c8edf2f9c3b7411d90ae1944327884d107a20cc5e786010fa21ce43e589c10faa1ba43e48701108a1fac41f8259179a2fac54385d90ba6103c5f18bed04ca1a7c33c86bf0e821b6408e860f0b7e16440f58295060a0b925f6c205004208225f5c18317cb032406b87be97c719bc339869f0b821d0a5e6c8450fd62f325e7c30902be27925e6c6010fa21ce42ec8411150e1f2c4e082590f92000414e84270886143c4f28a4b060e0b5c1848be2978f2f3414a88bc96a312cc28947098a56158a371c03d00760442003c06d000e014c384865d143a18040b086e28e132df40d9c6bb0e11001e00386010f9619744e081b314391976328865d1301287650e8908836718043e887390d8606cc3f8c3fd0806175a361c30902b627920d9c6010fa21ce40d9849d8bb20ed61ef83dd088d06ce30087d50d122ef43e887390dd2270c3e4870117c206cc2f285dd084a109c5a88447076a0c1c2e985c104c21d2417286c302390ed630087d50dd20c543448bbd0fa21ce43e489cf0d0a0bbc3f886b1076a2afa0d9c70117c2110c222831516a20f0c308849d178e2b242e981b304c20994172820905360a7402c866b0fe106ce18a8685010e1b3c3f887b300b20d9c57a85c50412076c0d94bc7862a0c141838685010e1a7c36d87f100b22bd410481850cde07ac14e89e90ab6174a5a8c7750ba52cce3d985c48eeb130c3ba82ef0b8219da51cc6850fe31d2c388c4190bb1001e51c80068e131f4c2fd459394aa1e12180c35f06c217d20c4c2670ba5001e12c85fd0faa1f4c4e186890f122ef40c4808302ba2b4c0868113028605140708141009a144c25c83490bfa1f4439c87cb14761f245f080070bb6177430784450e922a3433d872506e20b860d08542800f1c045f082e10bca0b9416f85930e92088c1138301000e1c222c9c70b0cf6088418042e18e022f8422282e30b260a6c339866b0e0e1c941b88635034e0c0417085910ba5164e380859313d10b8e3a48a8d0cf61c9414d87f106e106262fe87d5138606240b282e30d430c1c1a4453f87fa100428b43b58bca108c21380f3060a2d42171c5fd0faa1a240b28113009a2b4c5de87d10e721f2c51d89c30f922f845258349060a0b5c2e985d90806103c342869f076a1c945e38371145906262fe87d10e7209645f086a10572001629780050e82103c2ec40058bfa0b8c3e887390e5a00142ef85dd03110b8e3e887390faa1ba402c8411041209942eb41898ba609645f08be7151a1c9422285fd0faa1ba418a83710e921c2c22187d10e721a243e487610e02273c13385c304c2099415d838d040a069c2ec83010a12143c16d845517ca0432002c7790d5a17f43ea8689177a1f4c3c486e90f921c0412c80050846109c27c82e317da013412c8be103121d22171c6890dd2043c10481dd01e5062638586c304b22f8433d81d7040a047417140058faa1a245de87d10e721ba43e4825917c211145f38005062a06244f4829b0ce61d0c297c5c10ba506263e887390faa1ba429781d703120812002c7d10e721f24002829d13d214be5f487d10e721f5437487430ba6170c132852f0a7e0812350c95d0ca223da15cc5fd0faa1a245de825917c21a7c15c85dd0c1e2f9c3a042b98bfa1f543448bbd05de1ac43be869f010e1c4434287030f9628ec37487c917c22f1c5e782b90bca0a6c222866f062b00a4026820a857317f43e487d50d122f8435f87d10e721f4c3c486e90e0209645f585e1084613e45f68741062a0134087811301e6047435082230b220c042e882df0a1e0ae459984468d431f5437487c90e020b9415c8208862b1afc3ea8689177a09645f0866f044e1f2438087cb023a0b8c17286a103b20c525f6c40f097214425f5c25917c227a45f3874117d316342e94bcf800a000414e8bce97cf110c1f184448edf19dc3ba84c289e72f5434282ef0ede1df42798423145a110c1f184c297cb096405a80f30d5a1afc08e4be38d3e2f84002842717a611144f4836b0a4a1d025f0c35706a611125c8c57517212f7e183834297bb16b431d4bcf8bfa1f2c4e082590f922f343ea8689177a1f4c39d869f0cf22f4c337872f00b22afc20883a7074a109c0728365071e2f3c4f44bdb917619744644bd982c20d225ebc15b028a04325eac425092e110a5e3c259178d0b8e14d819f030e0c041714a898846109c54480f297a71a1434f87250cde109c221844507c60dc25e8c7b102d52f3e2948740979b0d5c1ac89e8876b0434089825916fa013434f82ef0e4e2f1c35883b501e52f1e5e385e505360a74222836d0cdd2f1e5e68635178e2b7a5e6c1a1035219bc21389e90a7e11125e5c6350a8e2f1e1b58740876b109c221844509720dc2036c06d112a0ed44494abd81ae1dfa1dac64d112d01b61da806d1322234455e88ec974305945d0834a957b21544ca86550ca625fc483891902ca) (q (ReplayFast.packedGroup 6 0x8b42ba84fb0726147c22e845b059a190451740e18c021f2c51d82e10faa1ba435087d10e72174c2ec89c10d122fac47980e108322b043a6875102b61d042e0867c91e70d9c55f8ad3088a04ec5444139800204e442488f3183e1802611ca3b13820db40d48ade983f18343e589db0c5612ec426865710ad23ce300883d05ee18344794c1b852a2aca518c82f125e2842330c81d12362842120c161069504e60008c0102720904518442d82ba039c0884241984609044b243c383ba0822120c8fb05f2306c46285fb0fa21ce43e589db0faa1a243e489411226205430686270c56090461285fb0f96276c306862b0fa21ce43ea86890f92273c14a84bd096a307c6108112848330942fb850716fa198461083c3139e0a544a08913102a2b04089824101c603ac073804d0a5a2f0c4f4830f0cfa10b2611c8fb184630964b1865712d91d163a284c0984723ec30685f70c4e141c33086010f961f4451d89db0e720b843158c21048318043ea8689022601341204c218a1e1762120c6010faa1a243e489cf1282244c40a8ac1041a037c12088c4983f014c0268bc306220c3c5084c1d8192302e06b878a980f21c42c8c0c901ae006a14dcc0b12010506029810e8273183430087cb13b605ac0a08c13027105ae25f862a827318043e589c117c21f543448bbd0fa21ce44ed86e90c1a18ac3f884b702d604e42ec8c070e820ae43a68059083105ae05485d8827318043e887390fe21f543448bbd0f921c042e98c0702d6164414d813d02720b9260dc29f18330ac460bc1d1039a06fc60ac7770192216a609c6010f96276c608c60d147312ec315471187fa100428846a9854a1eaa113c35706a611020a0c6010f96276c4e0860d0c5612ec25b84bf17c218043e887390fe218043ea86890226014c56987d10e7205043a0874d0e21050630087d50d12044c0298ac115a61b8c3e887390f921c04608829b0a5a089c35485c11472050c0a082e4982318043ea86890226014c0268ac115a61b8c3e8873901c10dc618a8370981f2ab43fd4c0d884a110a605c9790cae2622604c74b08310b8629382e0980f18043e887390faa1a243e585d90ba602a40b5813b02722afc0878419009a1d3c339829d084e1a720b5c16b17a21b1c2e0874081c317642e984190e9e1d343a586730e8203842e08684980b14c42ba855098030bdc518c60d136923ce3e5888993b618b224ecbbd17c22842036c8a50fee227c508400180da0014000888083d317f44e48342825710d42fa40018002223208cc18d0589000644a80011106194444b4001906a225430087d51386225c327888f180204ac30087d513860464344816502262b843e589c104b21f4c3c487c913a6273c44287f311121a7c177867d0efa1274000804f082228c428b84b909f21d0421180e511e60a6c29689e8800319e436c872f0d3e096434680010006008c14a830501d6111422382bb0716178425c81e90e82300e2df855e980318043e88739150d000633c868d0d5e00040118a2d01e52ff65fd8673159701345654bfb833e07641024bc385762a6c15e4b5f82c219e25a3c66d02212b1e29a83608d8714d42aa44fb89fe13ec04d807316bd1a8602681a9041512762ee860f0c222f9c3a443bd81ae1f1215cc20b030a0822095c30902b60d2208cc1650d41001e0f58208800b01b4003885512d623b409588b502320014483411990aa18043ea89c312b224ac4158ac9060a234414f86010faa1bdc17a8a4b02c2270c5ef86c30d0a1a541de87cb14761f4439c80870f660ae4392867d15920c0c08e89c10dd21f2424e8749084a046422281a506e2016455f866d978608221dec3bd0446091c12581a500dd0ae60d385d3151618d42e2412b80da001c42a896b0256241c47680058cda265448386010f96270432b897f04b218043e887390f9627044ac892b000a1f543448b7d057119b64ca865712fe05743368ac08eeb0c4415e466d81be039c12088d085731f2c4e082b88b670a7c19282c484830a7c19282c6825701b4003885512d618043e887390f9627043ea86890dd223b44ac892b105617dc19e86c30cd2198c28388790482261c0e680d701922fac3e28183054614d42d9812b17f2186c2d385f5168e1552095c5af025516ce24a861d0bea108422283150ee9090629e800700da2154476896b10f217dc19e86630cd2141c36186010fa21ce43e58a3b13821f5434486e913861f244ad8959125620ac2d98bfb092a109408c819d01ae03243e2812b0032186c5fe412b80ee2b1c336813504d2090409541198c220f0c1dd8af5040a082c02680531802175c20c874f0e961a1418381d7069219cc084829d02321a72600c265010e19e43d985c50ab6076c4f4829d0ce52ffe2e985d904ca299e533841897fb035c06487c50a7608cc2e985bd0b452fee5fd82050416014c2e98bcb04ca1a7a5fdc1a903422fac3bac5d30bb20ed43ba8b7517c52fe64ad8019001e005c3e245b380da17dc33186690ba616f42d985ed0ea7035c0648a590f8916ce3a985b307960fdc09a80c9025613fc0a7864a8ea720b43a981bb039603241ea475381ae032451987c4800f01b400388490ea623825fbc1cb16cd1d4e3a9896c979f2e6c46247df92861f7a3a9c9411286205430986510c9e23ec4b1811d02ca2f3c30082f513ca) (ReplayFast.packedGroup 6 0x20042298a4f194120063ff88d711ba144c25d8a13040a0b8447088e9033a2a4a3cec4810c091d96503862e8e6b00b401982148dcf0a7c164805f01fe114414f88010dcd159e2bd856e8abb11ac28ac421088503fe47180ff18f1120e23c8c8e81ff03fc5ad88ed08ba017c41d848311ca0594302847908e2236c4708411097628545028632890703fc1d6c4750c0903fe5ad88ed08ba017c41d88ef0ca623940b280ff11d20d2c38c855d1476239c2918b9c80bf31c463c8b5b11da239402f848311c212ec23e88e308ba31743f0863286cb108c25d8b0281a71f843ac8a4e819f0e241d2405f91ca1814067851500be235407f80fb16b6200433280d302e60e541d68b5b11da2dfc4eb417381f62bb423485f30c8e0b1a07fcb5b11da15e42b9857b11b6239c440841106ca291202fc0fb11be200432a80ff02e6159c16482cb05560aa41a6828b11b2017c08a451596b60d1c47640cf8c0a23945ad88ed019e23a42bc85730af6236c473888108220d941a388e508222d6c52288ec86cb176c1b285d8819f238c5ad88ed019e0d1e22e8c78819f18144728b5b11da28042ed85dd0c12182c477865511aa033c46d857f0b0a239c440834706cb1ee451d8bbb18ca226a067c8ef0caa23543028b5b11da1ffc46b88dd08220e2406788e10e6a12ec1d083a506ce0d9447385811102015c3ce85c31422057c27885150eca1152500c60511ca2d6c4768a0111b610441c48c9f0976108c31787db0fc21f943b087370f1211641d2851901be012c6594a0196b623b463c857f11ce18b4500834681a703ec217846501a6191c16382ab05522362549ca9311cd26c62ed89b09967056408a455d8e3a1ce438d8737145616042ae8880868f148c5ce87910f2a1d842ec87ff11ae237438d87e108ba18cc31685090936143c2ee84571426050c1a3473596b623b447084230e6a2704527417388fa237c400865f0caa03fc1ca83ad022a05cc42f4cb185f60d0a5d3c2a903ee0b32505c46708c6055405d81008a9f282c28b40ff88d2119c58585f302ae03fa01bcba7006e153a657c6850d2a01ba656c4110a2d32ae211845498cb319442f4ca9885e113a382c69f0e0a0bfa5b1c41716c5329e07587930bca115a652c9d30abd328e2f28bc2806f00dc1c0479d8f3a175a55cc4110bad033e067885e8abb15fc2b988db11d2104402c85d70412157455c4b9d973a150a3cec79d0abd27b622189ed0219328647080cb01b6236264fc0d511c132764d08af68f2f0a8c3cb4c9b91c2326606c885e8aaf0fb42ab49d1956627441a44b5396a627fa578c20b15e204423abc7570411325e298856c992b22e430688d099270c34648c15f0689117617b845c93af238447284bb18d620ec31981150fce05644eb4c8f8b0a1812646c3470bb21ce438e49dd93ba18b25cbc861172e22724f7c47113dd322e396838a990f09c46434c89855e1f14595c2ad16550abe157812105d9321e0ca823a990b070454e4c8380660372530c2a714c12b5e0ea8ad68d4f15842af81df0d4d2c5635d8789021a2c5428946a78d4e0e2a640c2790b9931fe07480e50ce931f614b82990cdd31ee1b787270d1d31b641d8c6d18f3235463bc65511dd31b66368c7598e22392639ca010ba531c632988ee98df078410447858d6e1e12636c8e108ba31ae0b28c698976319e1a58c638e32276c319445d85f6226c42f8c6308b931965cd8c6383762fd25fbcbf7173531865dd8c5f938a1f8c3164c5d8eb2312262dc56d0ad2316613c81fa98af0d9c62ac5410bc211025b4cb691159314e2bf84850c09314643a8c3181ae30c2627c85d01ae1eaa61cc4bb187218aa626c2a505461ef2625c41702c62852509c5d90ba6105c2078a12988312ec6204c498846293a623c4bb0c561f843ac8795188d2e5e5cd803303762e5a623cb9b033a150c2f08a4e988b0d9c31687e118871d643ca8add95ba15024efc4bb13bd310630682f702ca30fe506862e987b0c441878678987710e415285f498731f843ac8446986f032443a4c35938228b2330c9490cc130ce49b839112dd30c643a80c90f4930be12f824a845b08b42e94c2d8a4a2eea615c29913d130a609d81450a25309e026810e96cb035c5b24c25853a109c2f34c1f84ca08125f9c5250a811dd614a80e70ee92cb62f0856291e71d0c29386728c531fbc4318a10827317942138b2c81c304e447080010c5203823a8c0e7021918a630087cb13b62704314866395f218aa314c4bb11ca195c47745c182ca0d2a070c13911c2038400044fb8a7207dc2b540e191aa20ec30087d10e721f2c4ed87d51386237446b87ff0ba60384116c2410c5a18cc1a583430c12182c25f815b04ce2842070c6010f96270407085dd0c52110a070c8d505f6226c42f86270bee19a42838663107618043e589db11ba235c3ff862b02d612dc07088b9045a239c0e6845d8562116e15282a317e508b630087d10e72174c2ec87cb14760b8430087d50dd21a843e58a3b0d121f244e78beb045a1d243a0867b0e9a038c55f8418845b2fac31a85c115ee2dec087833f04060b02070c83b0c021f4439c88d50ba616f42ec840b0a0e1f5434488dd11ae1ffc46f88010566038447380c901ae2fac46c822d11d216fc2e1874114221d340ad8ad3083108b629a81cd053e07dc2b8819b0ad6)))) (q (q (ReplayFast.packedGroup 6 0x27044ed86628fd318843f44d1d819206ec3d54d1b8c4604941764b298b362ca236bc5bd0dad128e21b84a28d63036446240a7814e044a079c2ef0d6203ca661c4bd0c65328e18083d507a618923d8c7b102d12ffe0c687c4922324f45b8891110f12eae2758b3c922303245878895077a01641518a330562261c0dd8b5d116a1ae43418910961f032451b83bc947f0ab429c81b5161d28c63af84449083049442045bb807e2ffa2dac1c7175504e62128138879b069c51f435786ae28c2148c61f0c3618745a6428d8b6a0f342dd408d851a023414842e386a60b8a5e9cbe117a52ffe3f88bfe89e710042794a138fe2284a5f1c40317c504e62ee8138940f00ec5034b6387fa2d8a373c4010dcd19d601f867498ff0d5c6514a89807a31fa335c3530cd528c601e8a8890cb2574518462990d218a2002c2010009018615688648063018401841b98aee06e23cbc0130f2d32ce2ba8cb281730a6405c40a38a62028a48cc2f7123124b6020892c96cb03645b24be5819a2f9250ec65d1439221e30d8886921714dc4854b59914e2d625a6c8df16992d064ab8b4091d7188466148d9854223621cac0490729017e02f88ea802f0d0c1a5830702ce19e2007c95f001e005a601c425084e19ec6014d19832a07f2601c7310e920e2c6014a0780a601345034d178176045268aca7f0c65344e55d810c802f257c00c80170f1527b621180eb13d914160648a371815055e0ab84a70a09333e05485d4992f07cc39a4a0f86ce11123aec319054e0b121d5c46b07561192030c58300c11cd62bb8c96872714842f0875d0aa50cae6808a0e806f14c42b48b95079a165c01b421980920e4a034cccf00d208520ffc2a703e20cac162402d801a00b439a80350432154c135853103fd344629c81ef0ad5343e1b38adc8f2f00543cb4c79999e31e410a41538592054c1624d0d806a0e02685c87301ae1e3a684c0db0f4130c643a8a37186116562df82230b29341e51b80c901ae1db2682c43b0be932360b284111919340e06580db0f7d3406022804705912ebe2ed8bae99ff317c545402f842200bc10b4cfd85522b32596cb2d08b105360f982c8818303040a64cfb946e339a67cca9d08b933de0db81c50f1533d606c87a099e72d944364a37854628da678cb130c952fde5fb886c99df21b45fb88a899cb008c672478f8f1e03244394ced8c323332675c2a3189d33a642e80c9056206dc6274ce797ca20ca069c0d30c653396053868c870b0fbc1c24ce395161e643ca86870fc2198a670c44f01960d6a66fc7a90192218266ec3650f4d336e211886e99b303244364cd78c1a0d9266ac8fb01b221820a6c14d0205334e2b583ab0ae13346154835c999f084405582148b3b0aac162827b0c8a0b240618ccf0b3a173a57dc2ab15f5333e2f88537058a19142e741b98a6207240dc835d0ad9333615082ec969721ac5a54ccb92ae16942d58b40999317f43e58cc793b62704662c4bb0cc5330e30c862317f133061398277033504ae30e812a946706fc519410187b2005c00c835f06ba1e9c27e846b08c611dc0804cbf98e20afa65dc5e3197617fa479c52511e532f62ef862c8cd719ac392836e997726bc2a1421383aa084a65cc05f0c0223aa65ac175196932de1c8848e996b05b404d4cb38a622ad462c8b369943029c2ec445388a618b264fc0a7014a145a64dcb2d08a93266238860498f300b40344a4793b6270425d8a47149d31de3bc84f498eb1ce435c467583ba076433a4c718406043a0aac1550201236615182a511b131b612c84f898cb0e445b54c5d8846268a5cec16516052d6e2178a0a960712ec2894a0798fa1a7a3d1c5e508b1017e64d8b5b11da017c083843d18d9042e029810a80bf017c47745618af22ba21b9c57f15d1017e1b988db10762ba463b88d516b623b402f88b906e6236c3ff88d711ba15fc2bc88e711d2194c22e88e5140e15843d1879f1386276c1a5850f0c65158646e88d70ffe2d6c476805f11722c0c4408c7711aa20ec22e8a07081e102c29181e106e6236c24585610ac616fc1c38b9d0a820d8c64c83af11c2012c25d82090c66276c3704b9d8f361e544e187e1142a275a581c83b06e62bac46d437391de194c4728b0306e52dfe25d8632960710445ad88ed08ba017c45c87ff11ae23745034aed8b021812549c57b0c09285625a860b0c5d281e2ec8347148a1f0425a84bd0c12270c4ebc3430696324c1858167142120062b986048ecb059c1a5473d88220d1a373c4f109da2842229c5db0a810d1e4f9863281ff1504067c5db0c55017e63a80ff019e017c41d8b5b11da12f420783470fca1e2428c88ef02ca0dca1a3cb5b11da0d1c31943738caa235207fc0ff00be20ec5ad88ed096a182c2768c7711aa11740b28764819f1b9c229888103e623a407f880111c2281446d838903aa017c41d8b5b11da235c46e8c7711aa11740b289d70e7a1e8c3f38a010e861ca420883a1019e158c011852306e528162c2879c9403182431649d793860d2a400c0ff16b623b42118a4f0ebe270c63c805f10762d6c476845d0b81114e37381d501fe017c41d8b5b11da23bc32a88d508ba05941a5871b0e3a1adc39c8beb0226043402c804d01d2039446d85d306961c7c3c4871d0e721c6c5158719147627045ad88ed0ffe235c46e8be30306) (q (ReplayFast.packedGroup 6 0x13a44ab8407081217ec3ea89c306860c0c325895e8dbf1b7c15a8707922213a44da89568dbf0b9c11682b5153e237c17c88a714ea2e6a36ac08f05e110160bc80cd01c10b9e1e783d1078e322a116c3d1079e0f1c5a580cd079e025c11686d484ab19d415f422d859e211c1e38255045a0a3e148895e845b0f3c1e883c7169608b42748957056a03644a186010f96198c25d894b0cae257a116c2a105d60f3c1e883c716960abc47c84050fa21ce43e589db0faa1bdc4e1821b056a243440783fb079e025c094808f114e0bec500824b0bb218cc31685c1045a0f843058744811f204c04b808f0fb10956274895704020264047830305ce1b7c47c828f0e420ad41e783d1078e32c44538b4b024229d409782548dbf0c7c4af42b592b60ad447c865112bd0ad64ad8707056a230c203840911d61b7a3b5c4b113791b7e4ad86df09d2255c1e783d1078e27940ac8b4b09aa033406c80048dbf13a44ab86010faa270c38383490dbe252a383c30312be101c20486130c950ad615a895e880b13a440542b589d2255c4e6876b12b613a44ab864f12960ad4486840507f6102455982bd05762b8c4a981d5128e03bc07689e50c0215c40b387cb0a4214c433a8a3b129e06a42a142b589d2255c486840507f610242f182990bf61f543e589c30dd228ec383819d040a082c0ea81e1056a254c1a48a8502be15c433a8531004615144a7470785260ac237ec69100b513a663488f904021c1c45389e312b60bec27486fd118513a604c829f1736244427447078e0e256c4f1c64d12bd1c1e63488f90e0e230c5a786fd879e0f441e3895f0ed6194c1a1894b0e32276c37e86328e0f0f3c1e883c713c62e6a274c033177e13a451981fd0e0d2efe0ce84050812253c0e98cff031a064c5df4c8b81922d2a634c65512bd31861b3844114ff29fc3154b718a4e062a0fdc19503f513a62b984e8969f0f3c1e883c719f2278e4f18b4a96230bec630476b880e0f1c204876a939317f44e489f08dbf059436f47d981ae1f62582c1670cf9278e0dd81cb13c52bfe0f082c095c71014203840915660aec15e895303aa037c57f4a758376072c3b646df908e0f3c1e883c70dbd29b60d386708f870d9c3e185fe94b31d2438582fc9463183469549e381921db2488c3cf07a2101c1e384090c1a2d34475cb3d12bd202e2fe895689d3101420484e88fd30c0c1a1476b86060c14148864a8e8f05944e54707859202ec3b646fd89761bf237fc29901c60afa37ec94301b22d2a36fc0cd16951b3626e84cf00311aee242847504310e1617d8c688503050c086426d855a2962135c2c104a3042410440af83520db42a340ab83ee0b12030c23100c229d40068013101608c403087e901b22b8c1c289e319d62644156828104a202ac44a8a6d023e0ba4178826d11d60fcc09a40ab930e25ac1188243019a21540578b9b120e244415688d1040202ac4c6852303c21aea057c303063a2caa055c9070a7215e40cd826b051e02ac0578a3116220edc3b58975090a1a240758ae112fd1aee1568b9b11a2241c48886df0412014c0258b05035208044958959059e060c38386fb0dfa1bfc51d86cd0d761d1c2a083631462263464e8ae116e128c629c8579033609ac14780af16220ec44ba838718b91c1e029804b0402241c4958959105631fc15d82c105322bdc07581090ce6096c4ba8707051e0bfc05783410e2e270c4e98a31193a0d8c588898c8dbf2c140d48399125620ac36f89cf13a62d3c4c6852303c22acc2b182c118fa03ac6454b4f8dc228ec36f8761139e2c140d4820112b214e42bc819b03aa09ac147809d015602bc63f89a50a820d8c58883b112ea0e1c4d14b05960a263429c819b03aa081436f86e1139e28ec4d285428b9f09bc2e74b1188f22d3a571c23100c22b8a4f1c013001a202c11880610fd2278c588898693c7004c67482ad0462187c1758a6f00c20ccc5368303100e1fb4006880b162208c4483889511a217fc4f287c90faa1f2c3e88159139e270c3748a3b0e720d0c4f18ae3125620ac1188243055a0b3c0c182511a3a06a417f87070ce60a6455982bb131a075429c819a9a3b08142a181d50a42066a4f1c255033a1764105840b13c533a60dd8ce898132a346044ce980260034405823100c2095c6758994962333ac571c1bb04ad29d60dd825484a72b8c058406180260034405807704a6018251fc1ef147d29b60098b11050e29b23f4c1bd04f6095a1bec1bd0b5e0df213dc5a719d1094e1188013001a202c156807700e6006418d8a6f0a761fa4310814f14ea0cec660827b04a6168a675c5b10b520062674c5af0031122e23e848b043132564598653116d2f6e41786531039297e484865311fd232e201869f17da19ba209c0570825185e2d686170c75202e09286231016297a072c0e901ca2f8a03ac60100ea2bd2358c6b1019234946758c4f031e232c46987ed863e1fb258ecb1d0bf1232e0648d2519d633a443f80d71a3a22646278a33119622e45ed8d29119e196c4688c9505f212ec63085e114c92f6e45c833d11922f6c32f88d1192a233c695c2f9136933ae0648cea9a5322e469482f911a219444694d2991a6194446884bb136232546304d2786ce0f32692cceb0561348e11c87e89a43049409a4d1f8976111a354c2a30d51042e0b1810a8cc7) (ReplayFast.packedGroup 6 0x12fc3a0432b8846025a017c1f30af62a4c23a86bb0ace173c2ce802f065518be25b862e9b3727f454e80bf00660d7a0e2c859038a1e82365c1c70d951dfe3bf81c1036e07143bb477f90fa072c0dd877e9b330d9c4bc4d9782c21a7a6cac1311a4501860308c069b2735cc4724257973627fc16280330176063400d41338266133c04786d50466095a6c8c6b715c1363e2fe87d50d122b826c6c8991b172174064826d189d35fe17d82f71afd36260ce8a9c99472c3c43c4bff8562032401981bb194503ce0198bfe807b00f40794d8585f611741588abd006636126c3c0bd199936166428a3718291e3e457826d0f1d360e1368d0a9af720cc17d8d7b08b936066c088b2877b03241de4d819afa21da6bfc8771166017c6bec26d169135ee41b826d17c9164651b85909ac713746b14d139a260d226bcc20504162f0c0ee8a069aef28dc603476f8ede2be26bac16109e535ce1368c069ae30324195422d817a2e6c1168033031e0c026b7c47902ad2af642c887d04da032455e4acf882e2b3c1a44d6d81ae1c522d0c5a1190d35ae63e8bc2803f007c6574d6985420baa4d6c29f1359359e29989108367209c0d986e2879f133c1e74b5381762d4c57d4d658c6e00126b1c5ab0c75358657a88f49abf01340894d21899e34826aec4b9081e14626adc4dd099e256a6acc5330aa1355e26e85b10c75355633d8780855714cc1554d538aee154a6a8c0cd10b5353e0688d4d819a1e826a5c1670691349651b8d2495c728dc5714d49818e1e823d5ca370f55326e1c48c9a829f0bac0a782f0913722d417b889a9a8f0a6433a4d458846109c078414f829e04a26a1c1bb0f411eae06380d10f55350604580788a8b06a42a24d3f837e07443de4d3d97da016a541c1bf03a21e92526c2650575055e3878a4d150617cc0ab4a5d8aea14c452e4b0582be2c1269dc03d007e0b0269cc0c701a22cec3d0409981320e3269bc36b0a8d31662b68569031a31623d8c0a90f6127f615089fc83731d6c2ed81b88a8b0db42a24d35915e0d9c45146cb83a206fc3bf43398d961f42116c045008e02440498813045a0ce2699c4ab087534c60b38a4a82af055c1764b0b854e2c2a0dac1b5041e09fc143809a9a5f06dc0e2801a9a5b06dc0e287a89a5706dc0e287ce9a53033443a4d25818e03443e74a7f946e29fa68ecb1d1501346606688609a0f07440df801a99ff03344384ceb819a21b2674c0cd151d33460668878996b03344374c69858a2efe1388d18970f02943d84b0b969a2c2a5a7c38910cd252e021894a969b0b340ca82ea96170b34175827103f92b8e06380d10f5129fe06380d10f4129d628982b509661d02537c3ff170d29ae01e804116322062531c0cd10ed173e2b6856f0a6e173a01bc573006d297e0ce820a939b28dc4e682b092a714e44a9486b802a21aa52dc0cb01b60c024f1c0350aa5256e203801912b5172630d861d00310cd62e483350c950cde07c8336939b00cc3de49c78c3a140432549ab8c3e0aba1bfc37f039e15524cdc1c314b5257e2d785a71681256e64587be92af0c2c1a14887846a221a080c4070201190e2f7864308c5254e0fb856c929f162c373494b80c6026a4a3c5030c95250e639862c8b0b15ec2c283949223133c26e8b40855716942aa402f8be207cc2b6802f0555205e30d881685230cbc15382cc851f10f41478290921b10dc2fa42ab8556334247ccc8b080e006400d48eb87b2322c00c835a91bf322c00c84070f49230e29a85f4914f0a9c535488b80960eba435c1f70655211e30f82a70be9101625d84049083011402484669027011402382ca901f24fc2c28896901725e4510897a8fb3297c3b6c65f0caa260239fc73f138e265239fc64d0ca625fa398c0c105d91c1e4b6864d12d51b7e12e8a108a9f05942a7834482ab055423146cd8a32125c27c43fb885e0fea047c08f0d990a0e04782828dab023c675427b811e09ea030c08f00c1040604781008c4b023c65a44e9811e1cfa00cc08f00310a2e047828a89b7023c53744d9811e298a26bc08f1615052604781488637023c18d409b811e026a266c08f1355132e30f82ad145d01a62bb8068881300d422741b9938a1502034c531037200c4034440594fe293a1a6c34d058d0fee237899a87a313241e7c43510810f1e30c863a85cf22a45ee8964859326340c0893c856b144c1ef8516852325ac43c84d9099a2fe2147c4db0996135c5a5422d854e0b2204cc67b0e61023e4358d07011e222a04bc38908a9023e1fd88a70132101447c828f05ce08b415a83cf012e0f441e3829105ee2d2c5a6808f05420ba4178861f06750a4620288f909d2255c14788c30bf61f544e1822d079e0f441e3834306060c144af8b4d052233321fdc40511f20ad42748957051e230c2fd87d10e721f2c4ed87d51386243440783fb05f632c431985d906962804316830b061a0f7c054860b14211016116840505420a244af440781ae2d2a202c2b509d2255c2fd87cb13b608041e783d1078e237c3068b4b0c5612c406c8943165e10144a5428f8812101c475828f11f21b542f682e7056a189c1e783d1078e18941928b4b17360b1406b818d0ed90a3e15a87070daa0ad41e382f7051d1b56173822d056a0f3c1e883c70dbe23e43ec82f705f62d2c5a688a705421b523ecc6df11f2))) (q (q (ReplayFast.packedGroup 6 0xc0c0d8422d85420bac17682b31bd208b42cec6531b01159e06089fe80ef187c3108623130222dc43d800f04da134c03b8135017a302a0d8c1b10a5b22dc43d8b2b055e302a0d8cc951b022cac3298c06831701ec0b2816102b6062c0d843e5897e0f9422041b1859e2f6c0d88a98862f2e6c019818d0f1506c612f82670e2631cc3178a011bce1c8a0c5c1b100f605940b0815b06060c2c5ed86850cf21a7c34a818b0c0e187c3108623125e003c1ed862d0fb61f9c37b86e9004a086c174811701722ff20c5cbdb05421c4c17682eb022e086c2ce8297033e076412386ef0dea062c3f18aa6836301ec0b2816102b60b3c18181071bee159c0d884510a5a2a64369862f1402379c18b8863117a37cc1578dd6862f097c18b47238e921a6c0128a270f72174a369c7e30d331ce40c4452d9bee0a8401c87ef0ff61fcc1578cfd07c3035c18041b1860637dc15082cf17b61c4c54c82ed04be045c0d8862f1402379c18bca8d0d2a009451387b9031100961258247004a01ba0d8c25f04ce1f6c3f387e10fc61f9437b87590f2a1ce412582470baa00941f0806f0d321a5434b86d30e461d3427b83170942343c54681b10c1214b4355456780f60c0c1858df702ca05840ad8bdb16be159c6cb4df78c3e225c5ccc50510f5159e5ed82a10e260bb41758117043616742b380030fce1f8437b8759049632bc25f83e5088d16762ce85678c5e28042b386328b3b1f6c3f380b90dee19cc1258025048d0e162cf8c86862f01f41338b9880f71674525834b0e32276c3178a01062e0e14316860700f537d61868b3501d613d458c877906aa1d02389c9271236194c497407b86961c6451382a106060bac10d824b048e009417682cf067a37d46f4822d1bee1d2434d871300f601ba6fbc653124d37d61a58719144e0c0c38d86b706160c346fa4b2392fa2c8c4b94df585420bac10d824b003e044a18bc4bf18cd01ee03e807b062d37ce4ff88bc845b08b44694de984ae23222c8c591111d325664a88ac960f2aec55e459d85420c0c583825b06160d2c38c871b1476276c35b8a4b15762af46c08a4715a637a44ff8b9b058a095c05d8033031a16740fe4de99be22262583cde902862c1a6f8cd8b033a073455488ae960f2c1c0864d8b9736362a6f7ca470f062c0a6f6c62f1402379c50844a18c1612dc2504de9957637a455e4deb94ca2f9c5084de984820d2c38c871b1382276c35b862f182b28046f3849c9577321451b8c1501ae216a120cbeb157609025edcbdb104d379e25f86328c5f182c3174cc199820cea539c0bd01b9226e44d82fb14e535ee6bd88549bcb03d43e74de3818e28dc06681c590be071454e4de1802200243df4ddf99d6212256cc29f15b1329665287c89bbb0aec15e81e503c62bda6edc18d176d35c6449879717892d4e69c887694530a7c6b848eb8b8228a41234409802a2d4a1bac409089e0dd44754dd98722282a6ebc32d02052ed61208a10975b2e6c14f8b79176e2eb404ac29f176e025413b8bb513fd02d605a810c8a9f10442a74dd590da374e06b80c9146e1f3a400c801072937466e3888c8cdb1a24374866d021d373e4b480d910ed37362b1852b0ce537266e4896a8f4703ac3d14d9f8a6215cc02c820903aa367a6e5c0d910b51e8e4e787610f452ee602c8bb89b93036443c47a38f461e4a670c40919c1350e06c80cb01b6350a684c0cb1a11371e06c88589b8b036443a4dc381b221c26e0c1c11b7f0ac41518b649b7b23844368ad784da2d924adc2a7163e346c4ad404195ae081201fc041007e158a36ec6dd0f691c3e239870e90270b1c1588a37102603f46a9c03306010b2e30c82a105d633b416582b1146e204c01980bd07a90b2e4d68c87059534e64498d33946e2d224e6c87701922732601c1a715dd03160628d32969b101c00c8300959f278c48a44a1884a128253ac36b18a921fe2bb887e9337266c49248f38846300a01dc167159d007e01d801e845b0a7c11647b18a7e29d20a7c2a1029d027e1fe87b0803f027c00f42a985522d322cac35911e507263078594805b072401640e18402038212bc29f04ad06d600981b490d70aa44354a6f8a62354a30bc04114dd0cb6153832c81570aa4055437d899e185a138c53506f907ee13881fa8d530a7c354499b819a34e243fc53113351eae3d5887e9b7721cc5ee885a81f3033407c4b3f807600fc10487f281f30a9c30c8ced05d6031c4098a9d01a2063c1e9812901f22cfa6dccc7d057936de025810e9b6b2f5c5ea849c9b6705845254db1819a321442d476f8bba1dba5c3c03b170d334666888549b5f0a7c17d8d7b019a031c15880d11a87350c42d4c798b02071c63c4d299a5221426d6c485191d365e0ad8d969b571e4c4374da9819209b46d3c0d70f4d36964d2856296bf056c5af40078572001a1dec3bd10f1368e2f18bc29b431c7439c871b14561c6451d81a70ba616f41cb4bb98d6e28ac5dc4d9f971615aa6cec7e70fc21f8c37487590e7208246c1ca670bb122be6c188ae9a0b0d4c1ac854094cf00ec1da8a66988b01641044b9988321752532c4b7084a2992533c05300b2299a588c98314663142531c2a117311aee2918b108c6f361462245cf94c6214a263c51f098e18dc682414f8c3227f40a784ab05e116765bc87708af7072c0dd87bc8acf) (ReplayFast.packedGroup 6 0x564525425780da1174042860704ae099c4a1425780da235c46e87ff19721f5412b89c3027a0d2a053c06d00be0c1418180a708010ee64af88b280ef01dc4c540a780da017c0428653124e209c4aa83b91126187430d8b4107b6181c283830705ee18b43f389c306962d7c36c83050612029a1dcc0850bda0c0c1dc806d00be0bdc67e82c701be0efc6038a470d6a2b821dfc303077233f43298bc4877301b402f8305077e233a053c3b90fce1ba44a18a451b3a16fc5e687d6810b01b404280a711de0c1c18484a58bfa23bc17b892f12ba20bc12b40a7810a300405341f185ee26d2053c0850bee189c19e866900da07c405382670fc632e212fc0df058d07c6042813d17dd029e03688dd0ffe129414f8303164a0acc0428107153202740b08cb90faa1f44344873904be238c0f8864b0b7a029c2eb41f1887a13ac28e851b09fe3474070809b01be22040f882cc894b18dc04285f70c4e0cf4334439b881617dc21e8107091e238c21180eb094a268c088836307360e1c02583af11b518de04286370bfa1f243b08a6b0cca0bdc306830706120c145e388c104ad199604286370bfa1f243b08a6b0faa1a2403688dd11ae22e4471830b061a03ac12b833f021918de0428303078313f40d8c1b10c95095e3ea87cb1386276c3178a011bce2ed2042c06d0606017c1838309060a021412b83ad8c4e0cf4332425791a60a7c4c982c503aa24bc418895d105e017c30682f70107189c12b8977084621ec5ff8083116d095e283895d075a095c6ce862c84af225c40785810c6e2622042c06d00be0c1418483070606021432983c11882095a200cc411bd10d961b2886e87cb2e3c32543c1860a0efe329860d05ee23240b284bb187d0216313833d0cd2233c14f895500be183417b81070a0e02146b8862d0fce1f843ac8a4514ce19b21dcc24114ca2842041c62d01062832042c50708a22c8c2de89428107183417b862d0fc21d643f386f702c2365c34b808304960f9401240838c1a088c6f5407f88a22e2c591407783ee2f12036c30300ee1bbc43489550e2625244ae861f10220f041df83b9010a020c03f82a1055e10040368b2b07c110060b2840105f637ba389c65312b91bbe1fe80768a5b25240b285930a7d0ff620183fd14ad12a658e8caa80f712a450b407780f60bec03b861f046b22dc43d822d84da307203bc07b05f60c0c03b852c8203362c0e58a7280ef0a84181807b00ee0bb405e82fb10b60c0c59587a1039633e203bc30302021c8c03b8507067a08b42fb82348b3b035c19187a6846b189c334422d85420c0c03d82ed05660bac080822f046a2cac157807705f60cfc55d81fb160e041c15989f50976035c6be822d0b3a27b43d3459d81ae298c3c7859d0ee22b6c5ae459d83021732116c4bb0c9613ac5ce86630f050406150830300f60bac17d8101113208b40c78b9a845b0abc40c410185420c0c03d82ed023e0abc08b82eb00ee0bec19f830b061a040440c87f70026060c0cc809b013a1a7c44f87f705422c1c2fa8421149e1d543af80b90d12357c337410185420abc17582fb046e206203bc07b05f60c0c080861f00ee20c44c088b710f61334117812d05d1040603d82fb060614b4150830300f60bb417d833d020e04042ce885d10e208b437780c1114d1bbe2fe87d10e7213f4314cb8b1679167615782a105f6041c38982a105da167422880c11179167615086ef05d5040603d810106060bec438862910de03ac19f859c8c53194c27e864b10ee06c62de87f282030a8418182ed025a0c0c03d830d06160cfc08081b11656301c181807b067e0c2c186810101d60bec2cecac10b3906c607582fb15823252080c2a105da047c1578d1b022e0bac17d8627036217f43e487d50fa202e4344873902022cac6038da704bf13f40c5cb8b0c9504063718a71113e22ac27e864b04ea167c5898b590026060c269809b013a107433c851f0ce611cc089804f114501ee181807b02b205940808077031605840ad82cf04be18a4553ca9904ce1fca48bc1090cd922f615788990552206606b87768fe717f43f1c7d10e72174a391c2a1055e1c4e59586f5989e2c941f046ef854222b4455889909fa192c1c282c480d7147c058847300d518a63fb87ef16560abc6b6425f831601ec18585fd0f96276c31789c10faa1a240b0815b182904060c581010c0e26d2080c18b00f605940b0815b059e0c0c08084510bfa1f243e5876113b629ac3178a011bce37d454c825b04be17f43e589db1bce280431787d50dee058437788630c511bbe15082ed055e041c22880c105d6090c3778b25055208ec06b83d48ddf17f43e589db1bce280431787d50dee22f43144101831601ec0b082a106060bac10d8101125e1bba080c2a106060bac10d8101031601ec0b281610dea218c37746f585420c0c1768107055e1bd446380c10552369a37ac2a106060bac10d866112361bbe2fe87d50f961bdc4ed862f1402379c31446618542346c175821b048613f4325859f162600641ed86010faa1f2c37b89c113b62f843178a010c531d2434d80248203062c03d816502c2056c150830305660c2c2fe87d50f961a244e089db0c5e28046f386610c5221943698d1b05da0bac08f81008da7245c40c8a10820313f4325859f02020f6c24e418b80f605640b2818b00ee)) (q (ReplayFast.packedGroup 6 0xcfc036830b061a0a041d685fd0f921f543e580b90d122704120864b0272140a15acd5f153a06745f08beb0cea294209cc2a105d6346c67685fd0faa1a244d5840105420bac68d8ced023e045c2fe87c901721f5434487cb138204e4120c59f04ea17342968d571626004c0c18a2f0136108404e869f17c2090209cc5fd0fa61e243ea868905420bac10d8d1b1356192c2758513096218ec594852d1ac6355c64382b50272327c08941398d0a04e438182fe856b066411d809307c104e634f85fd0fa61e24275851309660ad43e887390f9628ec3ea868913fa108422f857108c234143d885250a86068c09c4461923e284c4c144018436047c150891b103e01841f088ad030608dc0cc8239013627f4296809d08420f6c6b1813912f10606181802705420bac54e818f169104e6089810d003e2bdc0d5836d04921bcc222411981e601b4200811901e6060409c414b894e052a09cc06d10f201b4228833f060610f40838461053e04e43a9889a82730a7c17582ed0272030406282cd0b42211a230c06d132217f43ea868913ce23420c0c11908a201b40798303087a194c0c088ed10f20a8417589ab05da346c09c843b023e17d4281819919e1046603680f3023210062f6861f11360f063a988788593228427c4119823201b44ba85f706060cf41e0866884bf0bac154819908c217d2120c66f0226008c222411981e601b408c82570303246418288d0823301b44c88975020e100443c830303020a7c5cd81190779060618188d1060a23b415082eb13562c3c176889503f627d409c88b50302261c51a8d270591060606b8a330f8903ce07981810482097c3278bb31495097e33283030482009c228843d0c9e17f405387c90faa1f2c3b0868914d636cc12f8d1d09d6192c3c78ae10d42239212fc29f0606097a3d3c6e70f611996120864f0bfa1f544e187a71b6611442fe87c90ec229ac3ea86890f96029c036830b01d62cd457086648fc7279c42e47a78b8223223c7c2a119da0bac68d80c50b3e09d44fe81990476355c296477181d63472398c85d060a217a120c64d0c9e25f40b285c10e361adc120810c89ff209c49384b11222253c2894241860613fc120414b89d6140c289814b065a12c40024241804e0c0c120864d0c9e233c4be830506160c3402f82a105d6086c43b8d1b0e6208e45e2473190ee05944aa8b4107b6355c45985c10e322c24513801f04951c8e15082eb13fa06645a4452d87b214b2120c0eb0a3506c600a81970bea129c21d418181e60c0c0c082410bfa1f2c05384ff1a3a04746d984eb00da20ac18186a104ae06c2350c06d060e19964e084f289ff0a7c12f424180da2344075830d061620ac12085070bfa1f543e58d1d0d1227046ba810c848301b446880eb1b1e25fa0c0c06d01e626440c0806d13220c0c4ff80df09fe1cfa0c0c06d11a20c1407582570e7e21e40b2806d060a23b4150830d061624ac4ac8303161e225417681170b822c241208717009a281c4e780b904a904e606b8c8881e703cc09c864d12e6193c08e896e827303cc09c818086ef31b428941398606009c327830506120c1c167806d087a041c1bb8665053e2c94525815902ca2ecc48d881d0bfa25246cb87c90faa1f2c40987010dd2270451d888f000212c45ba8139115a1c4c4bc86a10cde06846068bca8e270734064813307c104e65ba86bf159619bc110813908851bbe280812d886a04b2332c64f023a2322096c12d095d18de2e38b368a5b322c5a643778a36193443b80270c9a193c4be85c10e361adc2968893174224ec0b2871f0f1228ac38c89c106ee193c326897d053e0b340ea863707ae14044e3843514f6320231bc8931aba255431b89850ace082445980531aae2d042c58259093918de6b18ccb168218ec29984b10bea10dc69f861b95aa0aaa2b3c1a7040914b614f89cc8a37193446740f383020c14036897511a20a7c036830313fe0b1407e80f289ff17046c8871a81e703cc5cd440192fe194c4c843cf8a020f3a0c0c06d030223b402f864f0801129602f8401823a23920c0c06d0606041c0c0840112ea159c6764401856610040368257094a193427f815b02c205944a4881d154e25f227fc06d04ae129432684ff149601b412b88770b821c6c35b8303054226ac592810d01be0aa41f044ff949625f2252c06d06060a8417589ff173603f4019818f0f890606200806d030225d44b7811d0c9a25ca0c0c401054201b412b830303020bac32684a502c205945d98949103a23244be89ab1a360c2c6cb85fd0d2e1f5437b881f04360a841f080610472006445683db004912960c0830300da095c150864d05d633b454e80bd031e00cc52587bc83031004036825700da25fc0b288d1061a0c2c495895910560a84181810705d60bb408b89f5094a328c0fd88951742090449e85c10cf2060438b871b0e5e26344e980b90d6e0e2c0f08d5f1b9912965258990880301b4200864f12e91006181806d04ae193c27e864b0b7a194c3f98990875b14b44aa4281903a05940d942578c26187c47641f18e620b1a0a1c13d0501029e0a181471a39021631789be8107182c3048bb480db0c0c03680850bda181c05388ef060e0c2418288d3010612944c94083875a0b140ea88ef05ee24bc418895d105e020a053c0a7010a181c0f88256877f) (ReplayFast.packedGroup 6 0xc0c19e8d1b05d62ca40078d630b620fac1f78989116e321c33381a7180629b4166893f131e037c239839111162bc20bfc021132601b44ca802712ba0c0c469830506160c342fe88ef0f921f543e587d119da0a8468d8b290d12270451d8739022e003c05c8d63056a26242ec80f30226339456e4119823201b4010899501fa009c181887b02fe062e159829f17360b14064818d0de905fe036873f0042265432c80270606234c18284a50542346c1758b29001e086c2d888b71b1223aa08cc021132601b44ca80fd0c7225dc013895d105e0c0c21e810702320acc14f8813149605640ad816100020b3c553411990f6264c4ae882f0606234c182830b061a17f447787d50542346c37b82eb1652086c00783db1ac616c44c488b71b66091c12581ab195d03f601089770606046414f89ff058a03f418b41398a0e199a08cc02100da265418188d3060a23bc67683c7026221ea079c5ff135e343a053ccad00aa0b22010c02105420a7c3988021053e0a8408c864f014e04e402f83050a35029e47283051191008608c802101e601b421e833d020e19340c581f50a0e05fc43b80a7059e06c449289ad0ed60002053c33f03ea21dc2fe87d30f1214fc3e887390faa1a240d980a70fc60acc169418b81e604640108303004e065c15485fd0fa21ce43e4864f0846114421e81a102720b5416b82d113d214842fa8377094e062a1bbc451087a032421d42d5856611442fe87d30f120cfc29f87c90ec229ac3e88739014e0b4e54383ac827303cc19f80210bfa1f4c3c48d5d0a7e11443e4876114d61f4439c80a7084604e416b82d1060e2f1c4f48a870d3e2fa43d341399172008407985fd0fa21ce43e987890faa1a243e487610232193c2288027067e0c0c09c8b35031214241cd42a988a217f43e4876114d61f4439c87cb13821f543748689014e193c211833f0606252415488e505ae0bd41688307060a27a445688c9135a223c6af8b4700a6016433e87b50ba616342e285230a562f4a154c64f08a2009c21e81a199da346c08f82a8832f0464079864f0606009c3268021067e25f44aa8927104e065c02f82d505ae0b4c17a82d1060e0c2418288b3119e26b46ab889303421e343c186890dd227045a380530cfa0f94296837d06ee26121f2c92712aa162c5c68322834326b444980271aae209c49389551aba0a0431d8bdd0b52261429684951692060c0d08a8718ea2df20d0c423142214941bb86b30d6a1aac6118be303421a721bbcd5f15c2068606f8a89059a0b840d081d516e21e42140c4b109fe08de20b8518832f0c0c08c80270c9a0084228843d19da031439141898bae145c01ec5bd16610086010803d05420a7c398403d804221bc18180f3023200840cb818100da193c2c9802705660cf4083817f067e10f44098189059e0c1c184800110d221c42fe84b10f9614644e0841716ea00f45604189832e046401081810b2607d4079833f0a7e0acc3f785fd0fa21ce45438189050107d63278870832f00840cb81b1860a21720cbc02110be008442e80f302320c0c036864f00420604676833f0c021f5434481970fa21ce43f886e306160c344388a870e09065e30087d10e721fc419f87d50d121b8c3e987890f96270437487c9022e2174431887106160c3405c8a870cf22ff4371867d0f0210f408380bd046e007406e41818c9a21da010c0f30232193c19f8021059e0b4c17a82d1060e0c24182818105460a9414f8c4e8303009c036830303022c941f2819712de035c30087d10e722a1c30087d30f1235743e589c1128a10f40648ac104b20c0406f86d3059a2e9c2c581b103ea1734325419783022c9401388130c021f243ea87cb0fa61f4434486e913821e2439c86e30fe210046ae8a870d3e0ddc22d8d5701ae18043e589c101922f8456082590602037c3a082cd0b16065c095852c88b718043ea86e90d122d1c02c87d10e721fc444f86010faa1a246af86e30d3e1f4c3c48d5d0f9627043e489d301ae032456082590602037c3a08183174e2f4c45885230b7e1a9a1bbc6010fa21ce43f887d50d121b8c33e87810fa61e243e589c1004e221443e83771aae2e342c5852d0ba616f44e344018fe21b8c0138813164a223c4568d5f168e355c029867d0f6a174c2de89c70a5a162c2d485c50c7612c43898b7512f222fc0d081db16e10f96326843d020e25cc459881305ff2d240dd81330c76000437786d4830322640648b3b189d008608c864f00420acc0c0805f11ca23743ff86010fa21ce454382ff075b062454c42ff97e2017a0c0c021053e0c0c08c864f004e10f468d832d03020aa63c78946830303cc0108119004e0cfc0c0428197e22a620c0c303030109063dd85d2830326ac14f82b30dea060414f89ab05661bd4086825f07ca1ae20c0c0df0551008607981190c9e0cfc0c088e311722394185830d08b6008211bc11304b21a3427c8cac804322e402f85fd0fa61e246ae87d10e721f2c51d89c10faa1a2446e88d7004e2fd4560811304b2060c5438af7093a08dc0108635025614d4473423791ba235c57b849d0042162c31a852d1ac6239a0c0c3030232193c01389ab0c9a060409c88c90ff623043fe830319da047c15082eb189e08dc04d809d0c022fc454c86990fa104e608c8303004e0a843268ced023e045c0798d1b05d6))))) (q (q (q (ReplayFast.packedGroup 6 0x3966ab8201104e249c31381070c7616a42e982e10a5a12546be810d05fe03944b9419b834e24a42b385d3049a0b8460f854881fb193407e88b3039a2f740a5c133169103f6326897d1aba34e46af8827124e255414f843d01fa12c448885190a26162c29985f50c36067469f80b3086e25cc14084ed154226fc10e824481fb090c14f80d70c9a34e4413892712aa20a44be8627020e18ec1f88ccb092a03f44c585310aea04ac2fa814b08720d7c19a8d3f03ee13ec0cd86450f1e08f207eca130bb2174c2df8aa1049a067c10f89be803b01b407480210c9a25f44aa8927104e233c0b283450e2e1c6438d871d139e1d844e98a3b0d6e28ac39c801d11262e846af82d11276042c4c5897301fa26145438b6f1166048e6d18bba81fb28cc659401d804203a4036864d12fa05941a2871f0f121c7439c871b0d6e1c6451d89c10e2e1d844e78027119e209c4938107003a2614687893b01fa18ec5e481231b0222cc02f8d570b520a545a08793092a080c4b98435095e27d453d898b0eea284a091c985087a274c413892712aa25f401081070486048c4c5857d03fa16dc2cc890b070e1e8c2cb8b3712e507f61f583ef076e32dc1d8412382ca35740fe8a870ba62dd428985bf024507f62598751142503f60b28d5d13a6273c4aa80210962244401d8b750a26162c07e8d8100be0a543c9897303fa262c29b857d0c6d07f629189a11b6903f62c589d3104e249c4aa802101fa048c4c5890b070e0e443d189728247148c54589a10356068c33989bf09de19e207ec9550afa174c4c585c31b690076010806d004e19340b283450e3e1e246ae871b0d6e1c5c3b089cf119e209c49389551052071c07e893b0b0607f431c8ccb0b5a22cc1018123003a25ca091c9e7119d007624a8701020e10d41e784af00be045c4fa8123052a02e416d846b08ca088c11083a9137e154c00e8ac6840713ac2808ca712e507f631d8d670aa103f60108c8c81d3193c036c021020e01b407e887904060a7c3a988b503fa194c4bf816506821c6c35b811300b224f40748b8110d60ef2074c02102ca0d0438d86b70226016449e871d0e721c6451d89c1125620ac4c68929130e2e8c4ba80e902ca008468940e981d20b5e12c8a1285ab27841a1420381fa24ac4ac882b00da0084468865312fe05940fe8bb1068a24f438b87190e36273c3b089d314761adc5158d5f05a226342bc810b12ea11e41c88b6b01be0b0458481d50406012c55a856d07662e4c4c3410b81d61e4c4cf82c10216351a169c57908f20e445b580df13ea0b0417681d50c8a15ba168c02103c22acc57f89a705a20a6414b80e70b86014c46542d18eae0d020fec0fd025b328c44a40fd80da008407e81fd0ca621c45d9812c83fb17dc010865303ea017c30689df16d2277456441f5853e340430f832f05d60abc5cd818f07c106c60108342812b02540fe40fd83ea008407e81b3036107d60fa806d01fa0b4401082d3036323240d8834285a70084635891b12920b4c1a185590e2e1c6438d871d139e276c51587370e7228046f3862f0e861cbc1c782d5126e30cc23c857916d6037c16081d50ada190c2b742d580b2367c6cc83a285a7246c4a4881d12f60d0c0f087170e321c6c4e789db14562acc5008de70c5e2fb414c8297137d0b46635896e85930cbc16241f583ea03f46358870856b0d0c38b8719139e276c65e879283eb008407e817f0b2106c6523871881fb194c036c1b1031601b203fc15913c901b607e8877087a041c036807f08a20ad40fa805e856b34e4100829f0c3e201c1978d7d05da030406282cd1616211c29b8c8680db00844be8165068a01b438c407f92e603f4010850706861c6438e89db0e7201fc4db805e80ff187c197807e81fb03f40d842a98c1e18443b740fd804207a407e88cf036700840d985df0f26273c38b834283eb18340d9c62d00422aba07ec0fd0363062c4c840fd81fa008456281b0832f03242bd40fd804203f430f819681fb03f4010819783d2017a07ec0fd0042065c0f48990832f00840cb81b183d2233a0cbc02103d200844148955124e209c26d809d1b020d0c38b8719139e289c4ed862f1bce280431687490bbe1a6c15e82bb004a039c36f418b804207a20bfc165025b12ec631834481fb03f401081e910ed03f601080fd11a2231c46787470ffa230415082ed023e0abc17588c909fa192c13a809b013a313c1188661113103f615082ed023e0abc175802101fa2cac06b81e90f7903f6010834300421c5c38c871b0e3e273c51389db13f61e242fe899112aa249c4598de70c5e28043a087490ef21a6c07e84bb173a29f427c8c29057903f6414821b164609d404d809d004901b64c88a4712f9008607e845100da008443d8995004e0c0c0c58995004e20c4181843d11a60c1447782af19da0a8406282eb13fa066406b836082330a7c0648cf7056103f60368021132a03f44bb81190cb201b40108995004e0c0c43d818b00da00844ca80270606041c469830511de33b415082af1a362ca44fa800f1ac616c44c488b7025a225c6018a35127e35bc4c7412d99ee2a7208cc02110f6046419f806d0042265407e863912ee009c181843d067a041c0bf829f1026225c0cb88ef00020bd445b86670b5216c428e812d001d065e010897713260cfc0368995004e) (q (ReplayFast.packedGroup 6 0x42415481d711da0a542fe87c9139e0af406f80c901ae17f43e9873b0f9627043e280fd054604aa0ebc4fd127a174c3878473131a11942ad89ea825720ac49580b3130e14d4095827a81fb1f14151839903ae1b0c4c38367074611141c380fc8297117400e40b38bfa1f4439c85d90f9628ec4e087c9139e03cc56e83b50165040613d855481cb00842fe87c90faa273c4e18bd9178502ce2dd836d08320aec63e874c80d701ac01d80b30542035c13680c90bfa0c0400d835d0f8a1f2c3e9804502ca12ec4e08789088616745818421158502ce00e8a7102ca01b601d802113c901ae150814b00d609b406b80c906a21da4180803b003a090c55e82a10042011402382910202298c15885fd104206743e487d50f96273c3448c2317d632ec5e1406b803a02cc150821f003a02cc150843d01ae0324180806b0562063c0c980e505e101ae00e80b301ae0a84064830100760cf408384fd0406133403584db00da0ac4519819d032617d4210801d0bfa1f543e586e91382111469a82fb127a2bd444a406b89fa080c26683d105d60bb411c811f025e0234296809b083a01aa0a5c14b03f9087e26984c90a5a087615080d7019204c469183008297141c150803b0042090c13689ad0382035c0648d8d0e2a0d443e283e10bfa1f243ea87cb139e1a244e0821d1b52167407587710f2628b425b810f17ae052a10ec04501ae0324136835d048613f41e8846b08d217bc2108473088a20341b18367115e15542d785a707b107f600e80b303f9080e19882eb04ea192a0fec2a101ae032451b830083af10f41b18383088a14d40d0c4210be9052e14c82970046355427a41019b1a0bec46840e5818a17d2059c0110012004c41682fb0eed00ee080864d10ee07f4449892712aa209c0808027003a008421e864f12fa05941a487170e321c6c38e871f139e1d8451d86b714561ce43c48d5f1aba00ec4b9810b119e0a7c091805f05ea22cc54380e50962052c48882810a2606742bd858b09da081405981d681cb2f74072898482470a7c19781a08077040400e8627004e07f421e81070076017c17a82ff116500ee6c08101079e0a84327897d02ca07f4449802700420d2438d86b71abe1c7c3c4871d0e7228ac38c8a3b13821c5c4e78bb11276080c2968123096200ec28984eb043a201c2cf8b3c843b224c4aa88cf18fe110a091c2a1124e255441483c707e2166c5948985100e136c467809d0245080e6b189851252159c5dd898b03aa174c29086d683fb040432681b39a6621da080c01d087a041c08089191736017c4538033017607d406e41018202264401088d10366017c14a8ca303fa25d43c989cf0e2e194c5aa41fd912a2344010865312fe05945d8834913a224f438d898d08f21adc2bc8b9f18c906ce468892b12b20084083861f0542194c4bf8165194622545d889f1127a1c5c38d89cf0ec2274c35b8a2b1abe05fc085898d05a625d20bfc1e113a22bfc4d28209052e014c64e4101803a10f408382fb05ee017c30f82a102fe0acc0fa832f10b604041764197952218aa0bfc197003a0bdc02f82a102fe0bec55e8d8d03fa00846b98165097600ec4f887170e321c6c38f89cf13821adc3c48d5f0a7e06ca0fec01d05f6008453888a502ca12ec01d89f10e2e1c6438d89cf13821adc6af81b398fe293a0cbc01d0ca635fa0c5c4b10cc505fe1008d84810b17fc3e589c11476343a00ec18b003900be11688b6803b00740178981010a225c5d0893f02ca00841a287191476264c418810702fe26540138197033621ec0d8c29f01922e6c514818d1aa5066e14f889717462e044c4898f125222dc59d82b1039610243c54197803a05fc4ca8027005e26040428897174224fc0b28021068a1c6c35b8d5f14561c5c4e98761139e264c497895d105e041c46982d10216263c4bb8b910af20e4423c89891b4222dc43d8dd90bde2e5462c8c5b0b520606099863a82ff0074010802f02fe2602042c01d173100be00e850713261cfc00e802f112e02144bb8993125e2574010810706861c5c38c871b13b61adc515862f1bce28043a0818111a62ee45d6893e83031cb44e7802101d61e8c0cd8aff071900be00e850713261cfc00e8993010a25dc08381970366234c0178dad131e24fc1c48181144226220c0c01d1326041c63c81c70b0207540d887170e32274c4e083930ac5021600e899308ea141c0108107010a0acc302873f032e060444b83430e321c6c4ed8bb9127e314c5bc8989131e24a431688b70c1a37c44774181840200bc5768181101d02162288507003a264c497895d0042234c39f819703fa225c1a187170e321c6c4e789d313b61adc5158de7140218bc3a0872d033624fc1c582031722262431685db0109080e469898f03c236920cdc95d105e01640cd820883fb11d46478aed152624fc0c0c9891442263a042c01d125e257441780210686065c38c818105c215042a289db01c60dac5008084833707746cb8ad2832f008416a41818e2e1c644e789db197a0af207ec42108d503a623583ab072901b62398b26803b01b401080e9003a2ecc4e58180803b062c03680e9004e008421e801d05660a7c326897d1a7205945d0834512761c6438d871d0e3e289c4e08a3b0d6e28ac39c87891abe357407e8985150e066c45980e5032e052a0ebc1d7137d) (ReplayFast.packedGroup 6 0xec0358005000601b402f80710ca637045d9845d10ba0c1414a83450e2e273c6d54071820e11c464c858516b501b6642800480d7000c4b5888d0076001400181c1190a33e402f806b17ee2312035c60d00060c1414a806b12c21e4c44486fa80d70a54182860d0006244c40a894108a2120c49a8a1b02ca10442a783450e2e1c6c38f87010d6e1e2416f82dd02262f5c28c849f09f212f40538779044a1d0201dc0031b9d00be31f864719fa0a7c52d4005800a216401d864d005d00ee002802f0076000c436887910b60bec2e0871d0e72281454b88668077194c438402f800a21da010c613054e0cbc6b183f11a360abc5a6400f87be1d12002c003001e001200eca010c6618b404183e7049609340c3822a801f000c0648dbf01b234aa002c0d91119000e00785f700060cf4333800f0006007400288ef05ee265443d8021087a041c26a802f023201fc000402f8042000c469800511de003c00e82f7132a009c28382f5116e21ec26a8bdd131218043e489cf0eea1f544e18bd9125e20bc059400f8006007400288ef05ee2654013887b1062008408389930a0a1cfc44b8165176224fc1a48719147601b4001801d000a23bc17b899510f6141444b80270e7e059401083490e361adc6af8a2b0e2e274c3b089cf176224fc17a88b7125e257408388d3021605fc4bb898f08f215e41c88dd90bde10d462d8c590daa0602002c00310f6000c0178003007600840388003000a01ac08c88970076141c30087d10e72176420585d30faa1ba456587cb138200844f2816102b605642fb80c9183a0ed40078c030b76159a007c183132a141c26a8119112e0c74150892f105e10f408389891ac60fc429a800f092a2f8c2138b7513fa11142618435094e1dcc26384910e520e641b8406b800608b4001803b004201ac038c9c9130101ae0018005132a0c7401d82a112ba008419e850709aa17f43ea87cb0fa2270c37489c10e720d245ec815902b601ac44b82b10bb2174c0ce8a5f183e299a035c8d3054224bc41780d7019230740598cf71312358c1f885350032346c6908d41198100160018005003900ee00188310042041c4c9803b004e141432c8897130205945d88349127e1c6451d806b00db066c0d8406b800626040b2889700420d2438d86b71abe28ac38b89d30ec2273c5d8893f125e257408388d302fe042c4c789770af20e4423c8dd902ae17bc4fa8c5b1a462e5201dc003003a2654002c2fb005d000e0028003003a193c036816511ca0bd45b440058006009c00282a7065e00ec21e864f00da05945d981230c021f4439c8c0704be18a2030c2a705da204c06082ca800b000c002806d0c9e2eca002c00300760084036815b02c2059401386270c9e018446485fd0faa1ba43e489cf115a001446489491236223c54e819d159635e2002c5fd0f9627043e48761139e20741508627000a0f2c1eb83cf099e049468d896f078e0bc43228c0701d62cd42db819513f20b0403884f2800b0014035407183ca25ea035c81d123602cc4bc8d6307e223e2002c81f09ba087447c4003803a000c2f6861f11360f04001861f0295000e00e8005000621e4015c2f710bd000e002887900760084001802b17662792015c507007600742fe87d505420cbc17d885b190a216401089e5122e270c5ec87d10e721f2c4e0886910c619b455f802b0cc614bc2ec84bf096e3022015c15b1b05000e01d801d0bfa1f544e182fb10b60084015800317660d22015c85d0bfa1f5437489c30f92273c3e5886910c6008442c8a6317b221cc61180e505320d240ad867504d5000e42e806d02c2056c01d85fd0f96276c4e087d50d121f244e788690fde218c167802100060b0415e810f0bbe178c2f28299052e05ac2218445096e008c4df8db917c6365c12e86aa800700740b0815b05f6216c0e082010a0e00ec2fe87d10e721f2c3e489cf0fa61fbc4318021087a037c075810910de13f407e80030ba602cc2e1887310ea1c3c0354003803a05840ad85fd0fa21ce43e589c10fa621a43f7886305f600846cb86850d2e1b443a580030bb202cc1da8419035e01c41b4802a81fb038c0b0815b14761fbc431802101fa27042e985d90cc609941da84b705760a5c5f140fd803a03ac43780e301be05840ad82fb10b6070428388690fde218c010843d1b2e0bbc57b86bf18fa1df408d82bb1bba13dc250818510ea2f2c387887300d714c42bb8ace800b054c01d8021025601ac0a988ed003a03f4159889b0076008421e8107031622544f281590c0200143e584b109a613244e08bf90b160c8c01d802113ca05840ad824312ea13f430087cb13822dd43ea86e90f92274c380882b12b2110c2238af9084217942f08425062a06d455f893d08e6118c1c38391131a158c0ef81db0d8106d608482b906ad062e00e806b01fa26b444d4153803a0bdc035803b113603f430087d50d12054c44087cb087a041c0368159031603820a9c29f17ea07b4520815301be36dc0da40fd80d600ec010814b01fa04ae4e4897e81fb01ac0a580fd112a23b44688295007624ac4ac843d020e17f407287d50f96013434486e91382044c0ac800509620c5422340fd803a01ac44d81c10a0e052c47688d1052a00ec4958959004217f43e487cb0fa2273c4e087390eea1e4c15d82bd12ea037c27e806d02c2))) (q (q (ReplayFast.packedGroup 6 0x124a12fc0130012004400d8de102ca201412d881b049e11bc3e7825f04d720b4134c01300220024328878a84bf058c408815d02ca201412285fd0f96276c4e087d50d12011c02188090026002400884bb16ea097c0f682f90eee0a143fa8c270ce9097e0ae881102c600e413181650d45096e009824f001200442fb845119ea123a12ac67100521502127c255049e17f43e589c104b6206c12282b30092004c00480450022280c50585150f9d096e009800900220c8c12e42558026093c6f085fd0012004400d825b04aa206a12dc0130012004400d825f0f9e000c25d880504b620b212fc049008a280a12ac7d50d121f243b0824500260024008825504bb2d943d0425b81220124022865109ad095659a80eb15cd093e009801100123532122c7fd00121aa4680423d99ea287a111ca1f043f0364009800900221e8210ec6dd0b8901ee03d82f2842f183412a41978fca1e640cb41fd8eea2df4487892d168507b625d8a4883bf0ab418c8acc83b71a4c3da40ad90ea02b40fe41b78c1612d431541b182ba039c560417d81ce1f5434487c90ec2273c0868143027e2672056c0ad162104be15885f1159d02b60d880ad025e2632056c23d1a52087c46680ad0bfe1f2c4e08a3b03b605f421f8adc82fb12dc25f85ff0f9627043e489cf036e0c0c4a88923104605f42f382bd0a4e149407189bf06da11120bec29502f9076e10f88cd015a17fc3e589c116ea1f244e78303104a26f4221844712e210842f2842506d60d9c1b682bd057624e406f81d503b622444c7832909b20a0c032864701d2085a0edc7c9139e0c0c2f282bb0f96276c4a889231046076412241b78c1a05f6474831f131d02b6588821d04be02b40ef88b0815b02b40db817d12f506de44881a71b8a259c097898d0976263c32a898b02b717e44d781ae815b3714588834f025e2634056815b0363088c4c5415b92ce056c4bd8657131d056e43a833d12a2248c41284bb165e183447482a105da047c14181b1112104be328898e815b04bc05688e90bda0ac4303821f119a2544491882310ea314406c80cd030606fc0db896710a2260c448815b131a09743ed87e70fc2273c344875904d2243c135897b02c6057461c84bb0cf22dd41b6867282b7189c6b240ad825e23a40ed80ad0d162632056cd29015a2094618889103da13a4458815b02fb05e443a415b85f2209404d825b020e05644bd817d01b231444b381830976093c0ad86b483db05b443a41db8bda056409788e9056200cc3038c3703da1e944588183036e063c0c6889103b6263417c862d0fb61f9c4e7868904d7087c466890f049e34a2134c65f14aa262a127c21f119a25444918d5f16f5076e41286510c2a172c13e862510e904be61b812e8263093c134823a825f18644c6861f03b617b41588033033a181c54181ed0f4a260c0c782e910ea0364097813112ce0a34135836306ce0fe449c840b083617644bd8cc70f7109ae2a38c39147625ec3e5865f0e65018614f80f90c320bac0308c6884bf06dc628425d8c1a06ec458825585f218b2122c17f137d087e628821f043a029c192898e847f0bec229410188621124080423d9b8a259a116c1b51371089614f801501ea2ea2111c655131d087e10f890284430cbc07c421f90ea036406689670006214210ec2b1054631420fec1fd019a21420fec903000603644b341ed839606ec3d241df967631420edc6230c42237a007c5fb0fa21ce43e589db140226d431985d90c16143c00741d784f61b0a080c5ef086604041af41c18dd2270c1a18205041604f41318b86836b276c51d81a7155106c64d885dd0c12182c2fc87cb138228ec4ed8441177618cc1b58a5881db241c06c8cc911f5020e37e87ae80a307841c48c9b010610a42b284f10bc614ac29489a5057e099c0768050835f26c42a1419b8a622b420caca011bce18bc3a140f7886e03dc23340518826284434f840d0cde01441d241918c021f342ec418b8bde14ec1ba418787b200642038c8b06b60d7c227414181d6108c3e4876108b22cd43ea8689139e0afc3c981e103ba051c0a08616830b0a543ba825482a3054417641818de218aa0bfc6090c550586394874e82b727044ed8b38812b0a7c04a8bb682af346441e415384720baa0a5c96d0006215a095c5af0b4e322a091c5e90a6608fc11d827305d902662118a8108aa03b404c411b88ae115407786168233241c4db88d48217240444e81a7110503f61828c1a81cb07440df835e8183226c483889d05f22352059c2f703d1029e0c681910589020e1c4856280db0a7c162403b861632c200ec0050bee000c19e896b0cd2000c00e800511520bec48988151282141c2fe8a4b1b6607a43ea87cb02b61bdc4ed8a010c5a18cc305860d0e8a2a641f38c2e803b001400188a9122620544a0803b12c600740368960803b2ac417d82b5149617f4185830d003901b60018ab111c2187c17d84fd00da01ac325406d8006244c40a89410b7a17f43ea87cb0fa2270c4ed873912ae0d2c31686330baa056c1ef8082803b1f543e58d9713861bdc4ed86eb003901ae18181e880770bec08e4005807619340028dc700d500be2d38d58800b00ec03580050006041c036802f0f2e3704684402f88e210bc64c88410b0a00bc4f740718c1a017a036c00500da000c6e0887880db) (ReplayFast.packedGroup 6 0xffe06683fd019a000c06b80c916761efa1f9c721069605641f980e087fb20dc001889c822f104408b83a687f31ac442e43f389622c5a022c04507e5038e11e81c704fa1542022c3fd12820fe44ac84030bee011449983ff09761c443c38739157101161fe8941008a038c5748844808b15fc022826a880309ac30243ff92aa08344ae43fd81b221a21fcc3fd12aa19344ae4045929a148c02289d30f6e1fc21f9c3fd12a904661d68b208093195402440c1818204621f5c2fb0b810f9e1008de281ef11ec07b43e58a0e13921f0c50709c10f7e28384de87b7141c24643d98a0e19a21eac50709c5005628f801482f705ec00a416f82de00520b8c17100290f4e264801487a311b400a43cb88ee00521e4c47300290ed624380148763107c00a43ad89fa00521d5c4d300290e96268801482ef05dc00a43398912005219ac64f00290b8e32b801485b311d400a427f88fe00520bcc17900290836329801483bf0fcc2ab41618b56028a08bc3390bfd03d6242801481c7000c47b865512b901161ff84030abd00566e180151b2626041d5897d008a0ec41d2860d12c635dc44785fb0f96276c0b58a3b0f92274c4a4891b103a14f429180af0c5a0cd4170862b184a150447984b713d20b8c16c85bf0d49011643880cd074a0eac4be89631aee223c02288c90bf61f2c4ed8a3b0faa1a243e489cf1292246c40e884d0762183416780af05c218ac25880e102b20832022c3ad11fe011460340b9850e09fc04d40a981ea229a03acbfd0412014c33c404583ee16ca00ec3dd06de058420c4015980e0eac4be82a3002a24dc00e888f10e218043e589c1147603644b18a531a1e25e200ec183115a0eac4be8cff109a18043e887390bb210542e980590faa1ba4104826500ea06940ce894912362e6c4648af7157d00561518015074a0eac4be88ad0c4e00746838d2f031e25e4447822d05f229c447288ff0fda260200ec399003a223c67f884d075621c448d8949074a22b44be80d912c617ec3e887390ba617643ea86e915961f2c4e086890f92273c0c1881d173623241da8043008a2dec086807d0102038c5f14045959602a420c874f0e9a2ff46b58c7d01c632fc3eb401d90e20a8c022801d14a625e2022c8ad074a0be454e88e4803b0e941d5897d0bf61f2c4ed8a3b0f9208040c18cff109a189c4a4891b103a26d44c085db0c1a182430588e50a82150c31980d900520f8c4b1801d137e23fc02281df022e02e446443c188fa20040aa43b784720d7a1d5c3b707550ec61d88978876f370c4b180030eda23fa002c20100090ece0d38ae4876328cc60343a5874a23fc4bf8651130103de14680f6875b258c00183ab99fe21321d4ca250bfd01062fd87d513861ba40208ac8874b21c4066884d000603644b1439b86160d221cbc46f1951087e10f82ec82031d844e98b2c8013002408040e580120392010c00900410e560048ce0872700246cd428380120a0a180c0090601049e004812686b700241ad436180120d821c8c00907a50d7e00483d4863700241af42db80120f22145c0090515097600484da829300240a4421f80120c6a04dc0090135060625d89b282e7069c3e1415588fa05ca049c23d0502154a048c38b0e1102260f7825c8093180c16d403980121aa4180401b8f421efc00180d90f9d004e0aa8466802312ec1b380490bba17840c04009843e024c0488089143e006c0098011001200e2030c55900c108962ac8224815b1584056419b833602b204ac559012903a62ac80e887073444056414d829a02b21bbc6f901590dd664b80ac86e321fc056436994de02b21abcc5901590d4652e80ac806f00dc056434590d602b21a0c9f901590cd62ac880a863b221c056431792a602b218ac559177d02ae05580ac85ff132c056406980d202b2179ca3f01590ba666980ac85bf1cd405642dd966e02b216dcb9501590b565c080ac85a732cc05642d198b602b2165c5590b69028e05180ac8573301405642b5872e02b2157c90b01590aa655a80ac83f307e405641ef83de02b20fbc1f701590a361c880ac8513171c05642858a7202b20f9c1f301590a062b980ac84fb15dc056427b8afa02b2135c579015909a62ba80ac84bf15c4056425d8ade02b212dc56b0159093e2b680ac848b15a4056423d8a6202b2111c5590b0d08562ac83948037006c4148013001200440dcc6550f1501261b384bb18c206e4220404780060972022c2a10511010e25b8c0c8037022404980910446004c0088009003600e63d4800317ca1e8200dc01b0026002400886570f15006e004801100261e8406680910112024c01c80130012004400d8de10bfa1f2c4e085e5047a000c527826b100900e600980090022006c2fe87cb043e1f3c01c825b10361f4c3c489c100920114021882d09762c0c275855c8087004c00480111bc2087c3e7800304d2201201cc013049e002400885f70f4200e406c84928073004c6f0825f0212091407180090022006c0ae816304b6206c2fe87d10e721f2c51d89c10faa1ba412780471012204423787cf00721fd40218825156a208461186750411010e63782448073010c0238259102200e413d8215033a071c4108adf0a8617641ee836d0b2909ee40480390afa284c0564275836e284a12fc2450bfa1f244e7824f0bee0af415f825f043e)) (q (ReplayFast.packedGroup 6 0x212419e83ff0a7e20cc42b80d9109217f417f830706120b3c18187d10e721f4c3c487cb13821f5437489c319f620d414f86130c4e1fac17a834b1a62005c0ac84710d2200043da84b11ab600f42c584f703aa0b342a2884f0a66205c0d080c3098e0aaa2a2ca6d0b8a1fca29fc33510ad14e63908ac88a6f18043e68ab88a5b0744134837a85ff20cc3ea87cb0fa2270c39c852d05fe20ea298c9db13820dac58d816a85ff270406c884904b22f9442b87eb107e0d240af8a1305fe108461084428a5b1f544e18833067a29dc4248ac907fd14ae59d83fc86fb0df41fe444b8006173a0e6c1cd07f906f60de83fc87cb198c3dc43d58006213a1b0c28506c10e46425800312c10b6e0f0849d084e0b8420a85c30ba5070e0e183fc830f2cec3b683d50196061c0e582db072203641f24187819610f46df818687ab2cec1ea418781b6112c0c343d587aa032406b852985b60e441ef41c98a52072209fc13f02762672293c5fd0faa270c01d87d10e720bec5258343001e17641868003013d147e17d834a8a3b0bec3ea87cb0fa2270c4ed8739007632c41a58a011bce18bc181830d0c96113c2de8cce8a37050c03a4515897a18aa206c61f04ba192a034c40d03e601a2288c4e90ba514364ab81e50e2d142611580248a0f2abc31944a18976270451d89db16ea06dc2504505946e3422281c52306ce0dac23644df8ca221ea0b3c15f02ce10a2156c0d911f619444b641538c420ab40a943fd89be0ff444e8651116d13fe4e080f289c3191c00a44df916a137c27044fd8616293227dc15f061a279214bcadd08462a1c1b5836d02360e6c18585d30bb2099428682bb052e026208dc6e70235062604e8167082e09740c441e593a6273c4d081e50616269227cc30d057908de0b3823689ef34f410444f586de008c08943fd87fa216a279c0031a9630a420d86af1a8a110a1fec0d9067a22a406683fc89e305945438415158113be29a82ad0be911662a6854b08b21742274c54117e6148c2e2441d8c12182c20e44df9aa20ff426f85fb0f96198c25d82e3116d139e1e88ca883cf157c2b1826503cd124e29a849282f70ed40bd448189021002272cb7d0f0a312a26fc8b309be041c6e588a907fa195445b44e38afe1e72270cdcb1151034e25d8daf01a500f62088ab9007a144226fcd51106d0b0e10b805e84ef18043ea89c3132e217a0bdc2c304ee026c4a5817a89b70c844d444d9947a2a2a26bcbe717aa135621c8c7681f7031c65a80fb1482353a0a6c29f029905ee0bd811489a7148c3068c5f0a8104661e5811889a312ec671418786be0e4416d83e5030d13362fc85db13ed132e03383b5022904061c48101137505c60bd8171013513261978d1a898f035c0df87be81db03b443044c3847a154225bc3e719f512be6ef80d514ed12b659d8d0880eb043403a810e895707cc3ae44a7854a2432048c0eb01ce106c20a872f012112965198c1c894305fc170862b0bb615042a2836b08e9127e0ee8204893b06a45bb44678cfe052a223c0c701a22cec3c5442780a608220ecc6010f96308c51d87d50d12107c0ec8c710c69076630087d30f1207740ec842708ce19ec0ae84690a2635742778474884f18043e589c10faa1a242138be704b206c422340138be60a9400944938b06290a248c0030d01123e51d89c115b90fde3e583cf938228ec62a433986722bb21dbc2fb05ee123a1cfc5ff07123292007c2fb001d0cee2088190801f003c52543378a42097a190c29f066d09ce0ea838704bd08ee0028d251091007651a81a70bfe295400e87d50f961eec3748a3b0bb2174c1058c1f185a151c208840f004617141b7872b0f6500762fd8a550faa1f2c3dd86e91476069c10585470bb23284011839f003908e617a811c839b073415c412587da139a059c3091921023e18280b281172cec66c87cf039636fc436407f851a0c8203cc1251a3601e424888a905f625ac03f849308ee04d203fc30300fd01e624888a905ea238417d896b0c320a84178807904722d9203cc49111520bd447082fb12d6186415082f104e608ec047800d078e03341fb80790fbe022c19d832f12d90cee424833d118a0cec19a83cf02ca0eda249cd21026a13743ef449181ae2d9a1dbcac101d62582018c23d038e09f450c8031122905461db87de817302e419981510c950b6607a82d90431123e6de88a883f307e4036448d853e17d2244c36f090f1ca420e448598f601720d0c3630342110223fc2fb001e0d2a23ec72706dd11de6ca8b6488b316f41224075814a1162022c04500e9070602281c0801f01140074051808a01420cac04503290616022818488eb01144df4473808a37b200fc045003d11c60228b0488db01144794017808a005a234c0451719119e022867488c7011463f4461808a275a22fc0450d4511760228c9c88b7011461e4459808a2f4222ac0451785114e0228bd2889f01145084449808a1d12223c04509390f1602283c4888b0114546443b808a19da21cc0450e8110de02287488867011433e42ef808a0bba214c0450d3d021e0228086884b0114342441f808a2a6a20ec0450e85106e0228678882b011457b4413808a1a32206c37503e62bec10c434183e60d0215bc5e3056e158a1d7c3b1075d102606480d7019a0ff41ff8b3b0f51100e25584ad0be9) (ReplayFast.packedGroup 6 0x69c57a86e1145606d43dd82fb152e1db443041cb85f606d20dcc1b910c217dc43d8005106603540e58873037221841a685f710f60014419886d06a22bac43343518022193443c434d841a21ea19cc50510d9072e0dc81ca845f0d8c68f41cb8b0217dc430887b000a20cc19c8aeb14121934433886d10f2104425d800103770bec1a341a18bfa21da0c3c1bd034103be07784f880172a740058c8282ab2154001896a8297215442484bb0846345422040d39086000c49a401980320eba009c53b045e168a006cc17039e1552000c3d1001a034c009814b00022e5c06e400187a200340008cef1189000600683f90cb60f44295818701a60d4414f8b9b02a630640e581550f8a02ec530834d000105560ce8d0b09760554343819682ab12ec57c8c468027034c00683d10caa03745cb801307a2000c67740dd91762314001883881a7034c32689a881a7033443c800d01a21aa4066810701ba055c4d4885d0bee031c06880cd020e0f441a88daf02aa06ec0698a9d06e60f0402f860d06ca21b20aac7cf06ba0c040aa860719b9034e0668873019a0f444368359015a17dc0dd8a9d00be18340838daf0c5a1f843ac879506a212ec53a8d05019a1fbc0838daf0bee06ec54e805f09a60db429183510c1a18b400887db13a6060c23680d286b30d4400889d881bb195417f401386fe2122006c013001a14ac5f28d490a56339a009c00d01ae0344419400d8bee0d6406e81cb153a017c1fd800306b2037406b886106f60d441fd835901ba035c0e5800d020e195432d82b107fa21bc00983bd002224fa1fec423077a1834202401387320acc23c82d50c0a004c1de83870976198c3cf8b85101d0dee159835901ba0fec1bd800d1a150dee0e585f7056e017c15880350396024c1a880d7001a041c2f8855306f615543018215039e004c1de860d19b610121fdc3d106b2037406b886c86b30f44064886d01920d640dcc65510f5037608383d101ba14ac5b281b908110f7e2e08aa3175e1c621eac36d0a050dee2bf837a87a3350c21e8dbf06250ebe645840700350e161c280d51a050e960e587a0870b036c065804686ff10244194351841a0d421b8c3d512010d66001886086ab0a3447e431b8bde02fc4f1831a86a31a043b6840910f5040e08183fc830f061c1fe40b981720ff218ecad707f90c4e25683fc85ff111c1fe42f386fe0ff2045c08b07f9002600483fc85df0bcc1fe42db863a0ff2121c35107f9002e121800a8247090c091412b82560ff2060c2430181042e121810a805f00bc1fe42cd84860e12160c37107f904ce09983fc856f298c1fe42879aae0ff2136c26d07f909c659583fc84a309c41fe408d84860232119c243190d08c658f83fc80e701cc1fe422f84660ff2116c2430b7108ae2d483fc8423169c1fe420784620ff20e9c24303a5077e2d783fc83af16c41fe41cf8b5a0ff20ddc1bb07f9072e0e583fc82d7073c1fe4125850e0ff2084cab315fe037c5b082b680ff0a3403f8125075d03a610b822a81cf0bec116405380a6082a052c1e10dfe06940cf866f0e5a02944d282c10ac603ac1c540a5833e078437f81a50cde099c05282bf01ce0112052c2670e1a1cb400185e3052a158c1c58b35028e0c4a033c343028e1352026c22f07f9010e107821100ce088a010c6010086008402680a50ca203a40668c1310f103a66748020814b0b34010404d9352008602181e10f92273c0108857052a0afc07589d315660c441598c0f121e1f4c3c487d50dd2109c177877d04a2078421382ff082205aa010c7c90086273c07e804d107a02940108854814b183453b8b2f109102460528208809b010c0f082950f92273c15f80eb13a60bfc06f8ab306220c0c1598c0f121e03f43e589db13821f5437482cf0fe616f40eb84eb05b6271c32585eb0c26119423580e9070e08542b18b85073211bc2f081090d7a014c026809082130564084850b01c2110c10383df12ca06740ef42db91fa19444ba85bf084e18342148515036e10e2128c2510251075e02181e10f92273c4e982ff052a0acc60782bf121e1f4c3c487d50dd20b6c0eb42ff86aa0d642b142db83c209420ebc1e1084e32b40b5cbed0121010e02182950f92273c55980fd02d60b6c32e899482d705ac0eb42db8f92273c07e804302d72874171890680871f244e780fd008626a41718d188087010c159860d0f922f1c14a89cf03c20afc3e887390f9628ec3ea86e902d6215c4b6887b01d625dc0f083a505b626241fd8c45127d05ae3e481e1052a273c15f80fd02d60b8c41e416b81be03ac17188fb11fa10bc1e883ad08c9010e30687c9052a273c5598311121e03f43e589db0faa0bfc0b5821700860b8c196c40910c1010e3f985bf13821ba40f08857084e010c43242ff93520b8c166c7c9139e03f468c429185f2183414a8ab30df6276c31841d7860a24220d0c1d707f904a63668516824f049c0944017802e2d5c4294061865e018204ac29f0562376c04a4153935a0ff200bc017004220f2081c3190c322cac5cd80610726072c6c383608043194442b401799f620d442b86130a7e20cc2fe87cb0fa20bfc51d87390606005c41d8807065a26ac0d083fd02a6356c64380210522174c54b884f020616f44218a6d17760aae146833682a7054c5f241a19aae256a00bc83301b2)))) (q (q (ReplayFast.packedGroup 6 0x270c23f402b80561c6c1a1402b80f6295443b400b80f621dc2fe87cb001621e4663887b00b600f44308003106601ac42f812700f621dc2fe802b056e0344439806310b20bbc6a44063800620cc03d88770f96002c27f8867076a217430f82a100561f4439c8a3b0f921d8421e82e1015e174c2ec85bd0816021c101864b081a05c4199806309c2045468b807f0209021e01588630fde13ac084809910dd01ae01e886100f621dc0058c0110f100f603d88770bfa00f43e5405b80b6000c07a886080b701ec43b85fd0fa21ce43e589db0faa270c00588790056218c43d8051007a2182028c2fb0c5e379c5008cb10696060421d83c5027a1b243d9816900fa1714667403d801621e466382e2804f276c51d80cf1775002e015803d10ba00e4015803d10ba009c21e805110c212ac0054051807a217401380031066088443d400b8632040c07c800a807b014403d8877007a17f43e887390fa61e243e58a3b0faa1ba43e48761004e186401588630fde010c02d839909be218409c800310660624043886f011a031c035408d8846069c61685d31a6e307c08d4087851a03dc03581a70ace174c2a181d50b7a0cda035c0d11a9a0d84103814e80b7010c028807b10ee00f429e82010bfa1f4c39d802b10ce16241b38411074e0e8402c83871066034429b85bd048a031c1b0403d90f621cc01580270c3200f402d8dba80c3021c599405b847a00344fe824307da1f1a01ec02b047a01441008027087a19440468335007a016c1eb83e107e100f603d8877004e00ac11e83350c3217f43e887390fa61e243ea86e902c216ac43383c7082212c41fa83ed07d2146401e855502b209740ce825280b727f430c8b4b1876039454e4051804e0b3c42c80b3004e218442c8619059e28dc0e280a91b0d010630787f8804f009c26f8860807308f43458b9b091a02fc0724027804e010403d887704ee00ac001883300f621dc42e80c701a200e403580aa8083000c4cd8832805703d44308003106629fc02080f510c200ac43c80031066014442e805b00c221ea02dc99b10c1014603d887701ea218442c85fd0fa61cec3ea86e913861f244e98761139e218c3f7809103c22fb41048ab318fa1b1c356868f05322bfc0018349150a04ec0b4805b00a203c2048c07b10ee03d443085fd005621e443187ef061a21ec19a80ef00f621dc015887901ea218443d80410bfa1f244e780fd10be0cd419f87d30f12000c41984b30122144c57e886f09d6219c23d80b881df1f4439c8a12812313b45a8404181ea218403d8877008217f43ea89c3012221644cb80ee812301ec43b80f510c201042fe87d513860244649850d0fde1d9420d869108661f4439c87d30f121ba443d802b10f2009c00188630fe607840f485bf09ee0c0c234803c81df03d443080b3800612da048c02b10f2010e19a887a808321ec0158879066a01ec43b885d005621e407a886110f6000c419806110be218c2fe87cb13f62704021804102a603ec2118be704b2072421c404181ea218403d887710ba00ac43c887b000620cc030885f0bfa1f544e180b3053e21641128d3117be0104158852b0749010603d88770bfa1f2c4e080f510c2000c419829f0fde14e40208303034e06940cf8ad9058e0b1443780df03aa0404229404380f621dc2fe87d5138602cc3f78d3117be10a2015c07b10ee332403d887701ea2184001883310c61fbc021886f005621742fe87c90faa1f2c4e787610dd2276c0a281190c6618b431784bf0bbe1824077843909aa2a0406f809110b20efc26540918fe6078427e84290122292a0a2c0f510c20bec03d88770bfa1f2c4ed8b0110be0adc4398d890ce100ae021886f01ea21840018833053e051417d802b024e21ea0a2c0f510c221ec03d88770bf21f243e5876113b62c04316885f0592229c0ea80df099a2a042de8baa823301ec43b886310ce2d3c2fc87c90f961d844ed832b163218cc316862f028a12fc30484d4808703d443080031066010c10a817b10ba046443d417b80f621dc07a88610bf21f2c4ed8b0110be000c41983cb10c61fbc08480b910b2149c6d8404381ea21840018833079601ec43b817b10ba17f43e589db1602217c02182fb021202e40dc4109875a21ea05cc07b10ee1fcc2de85fd0f92274c4e7810906062c3443d404380f621dc07a8861000620cc228817b10ba17f43e589db1602217c15087c913a60e641e588630fde18cc316887b097e181c2ed841d075a1cbc251838b0a3a158c2af81d503c216f442c877f01722864021417b853e136c56c817b156d049e197861f199a031c13880d10642049a0dccdb110b106d617e870b086d03d626f887900f621dc43d8cc905c502a618f887a80f701ec48e4037841a03d413f82d9006d01ee1a6807b10e60004054883310f6195443083eb00061c744368739152e138c43340a990f601ec43980010caa03541b9886110da219c25d8411037501ee00081b910b2069c0da8a8b0f361e544e186f70dd21f8443d8655041a218426c821705f62a942e085bd10be091c42e8833167a02a410d807a836b06e442c800106a220cc056886706b2218417d887b036a08343dc8a9686b30d4441980ad10ce1db40088a8e86a306e442c8001034e0d44433848108020b5443680f510de12ec0cb868718910d460dc88590002) (q (ReplayFast.packedGroup 6 0x13c4b4870700d608344b2810512260e6401486e100b622340028aeb1091016e082804f12d21c1c035805b12ca069c35d8aa50c1a231402f81f510d9016e027896900d6193402d896a82130bec54b87dd0f71016e027806b00b608ec446405b809e25a4035820d020a0bec4b281a703960f7c3dc8849152e02b449a402993b628ec17d823f1552018c50a802900b5041e4b58913001d013e004804f1ba62232027c10512ca007402741059bbe04140008968820b259408180f912d601ac19a88e1102a18043e88739150e1f2c51d87d50d12270c0b289f10bb2174c54b8309060e103c21284330e4a1ed427a84e8820703e4080cc0111c101e603c87e91a3503f61ee854681f30c7400440d9875a01aa066c33d00120364066837081b303644b240f783961c6465840f5840e0bc2078c2f703d903be11e848c81db05b400440e585f2017a06dc22f0aa5033e1e980088197133c00440c982aa241a05fc8830006223205cc0d311e902de54b88f48167077c3ef40ab81da2412043c087110502a632a806a8133035c004409781920022048c64d00d50236106806a810f000c6e840838b7a0e0a03fc413021d01f625d873c80d70024252806b1732225c4c48083127e01fc03e89090d020d9c04382ff10ae016408b865c810f2624041893f0d020d9c03e890900fe2e6444b83cd0cb901fe579807f0922242203fc06b1732225c4ca8083127e262403d896d02e6020c49f806b12da26242fe87cb1476270462b80090962033403f408380122624043806b1732225c04182b3009d020e03e8989010e234c041806b1732007444b40839732225c03580870732020c4ca85fd0f9628ec5dd85db0bc6069c2a382e10faa1ba434487c9139e234c497882f06da2cbc066885700a6127c22a84150a35020e0358b99112e234c0d38909125e20bc156865d146a17e45288a550faa1f2c0ee87bb0dd228ec2ec85d3041630b42a384170b8a008c0ec8082810f00242958c1c80ff25b40358b99112e17f43e5892f105e128411a806b1732225c0708179001101f603d896d00062bca035caf31326041c03584670fb101ae083806b08ce242203dc0d9001101ae4c980011732225c497882f001212944c481a701b230744b682a30562064c0c6865b1a4e265449f84a109a210043dc8b8b05d1015e0668008809f069c52a86710f76174c015c6010017069c3ea87cb0dd228ec2b38c1f185a0b8410e81ea801301ec43b800b10da00ac439804f10b2002442e801d0625002643d802b10e601ec43b85fd0faa1ba4004800b10da16cc0ea85670625015613c820e809f002c19c404786c61f4439c87d30e762e2422c40438546230a015ca3300163424436400990f6002c4368861001221cc021804700f621dc035804f0f96276c03187d30f1228ec015833b10ce148c43185430a8206ac02a828f0b1601fc03e886f08de015a03fc00b10da059454a407d8a32144c1ee84ed0911015e005886d085e035441981651629015603d8877001221cc015852300d6013c3e58a3b0a820d8c005886d0676219c1cb886100860024439802b009e1f2c51d892910b2002c436805700aa217202bc86100f621dc021800910e600ac0358523009e1f2c51d8543034606ac3e887390faa270c005886d10c6035402b883280d7011c0218861009e1f2c4ed8063066a21e2031c2fb0c65011e02380630962010c03d8877001221cc015852310c2002c43688630fde013c3e487cb13a628ec4ed89290a86150412a81a306c60f8c02d84e7089213041cc886f0ee62d3c1cf86d90ce6079c2c7842b1855018e021807b10ee0024439802b0a46218400588630676013c3e58a3b13b6150c2a081ab00b70f8c1b784890e521dcc26282fb1401015606a87970709013e03d81a0808f01ec43b89bb008e21e4309800b10da0024439802b00f621dc24c849b092a12c429189e90526013c21785f5066a0cec433846f03160e52023c86100f621dc0238042809f126424d802b001221cc291807b10ee27a43b084970776010c00587ef10de025c2fc84570f9602dc51d85430a8206ac0d1866a8087002c189886c801301ec43b80430012073c43c800b10da077c1088b4b086221841c285fd0f96276c580885f0c4613ba004c04300120adc42f400990f601ec43b886100aa2174021802b004221640e1800b10da036c1c28009054614d4027405590f6010c430800b10da015429a838480ab002c43682f3182e0e1414f8009009f09442e485f48087018c42e807b10ee21842fe87d50d121f24021802b001621b443180d5070a016c4198183037e21640b2849302260434433804f00aa079420a406380f621dc43085fd0faa1a24021800b10da03541c2883302ca043406f805b1482216202dc07b10ee010c005886d01aa20cc4308385037e14d42fe87d10e721f5434489c300560fac4f88b5d10f2050c433837900c61552021c8610086016c43c406390c61fbc2d285ab0ba617645a585c30b7e125443d8b630669015e0b2839b09e1001e03e8057000d016e03d8877008f17f43ea89c30016218c23f403d8fa21ce43e58a3b0a2100ae005886d0626218401e885f124200ac181830510ba0a7c1628861001621b40fb8384807b01ec43b85fd001621b443182a101aa032c158883301b6011c1b0818f007a053c43c403d8faa) (ReplayFast.packedGroup 6 0x1f2c4ed8b0110760a840268161003209b400480bd0037026400d4019800610f429f80c90bf21f2c4ed8b0110761f4439c8a3b0faa1ba43e489cf0962033c0a88019031a0e640b7813101b90636421836707ee18020c5c32d016105d64ed81750c65062602b80b102f205ee001800110a505e601a890482ef1f2c51d89db047d05ce17d81a702e61e6c3f38aa8826317642e98d0501fe05fc315836b0bbe182c27e84390e9a1eb420c85c5194231ba026c04d0262026a0bac9db147603fc315817f06d6182c30681b482e7270c0e0834a82e3049c175416f822e08c209cc5990b2e0b72066c139130e03340878900809b0a84026414d829e0d3a09cc139130a05342fe87cb00f6331c4b2416d843e047c04d414d819a0a6a09cc0cd0152240209ac4bb07ca2a5a099c109022e029c17582cd058904c6084813902610136084813b009904c608f82ec823317c45d282a516d9042e2fc8a5500160902026c04d05d503e61ee80f881eb113468640e5826604c404d40c581320d7a05dc01916e501164e786ff178e243c022407381ca2642004c073001102c603d8004814f042408b806a806b00d466a4095818a17d2049c25f01b20862032c065076201cc0584035812a055c0008d19006a2e6c0498901006628dc14280a7031a0d1444182d511ea01641d983670f321cec34383a3141e0e1c210825f02321232019c03303a61ea405d814c812700d407a8b9a806b00d4049890101eb06fc0524093806a067407a8092806b03d400080351202042c049c09502ae220c0008aef11ea09ac09a8093050a0292049c24f048a07542de85671262174a01ac8bb012a055c21e82810986024c1b183ef006a0e040b68387051a23f40758b19186a1d8a0b6c23d050200041228aab0b2e08b209ac15715de23d445d809502da05ac2e987670b7a04d20b6c8bb0f6e1f043b086e902d6358204ac095110603d651b80a58132337a04ac0010402055c3ec816d0732346447888031556241c25d80f511fa025445d80a5064503d655589070002055c3ec816d073203d45cd8ba3033a134448040f591e2200c45d80f5014b07843aa875f0eb6273c3b089d30dd21ce410280a50ba503d645d8a35120212ec478880316ea05bc46a810901ea026452787a9084213ba0b7c1e1042e0a443f38311061e1ba402240f58542129c09080f505e105b63ec816f02ae10f40b9816d02e20a7c16582b082e323d402c88bb03c20824515817082e7346447e83db02e62bb4441417391ea0e240ab8b430e6e05c63dd80b682db05bc21e816d110505be47a89010fb20044555890682db16040e3812e82d70e1c1468c5d11f904d634189c515ea2f0415a4009826a00220b2c16f001105860bb800882a30eac004407380e600220a7c1750011051626e8008823f047c004412182420022035c64b00d5050e171806a827f0a24035413b866201aa09cc33300d504ce194806a82630c9c035412b8a0201aa093c31f00d5048e192806a823b191403541198c9201aa08bc32f00d5045631e806a821f1944035410d8c3a01aa084c61f00d5041e2f0846c820b2f8426b4075977a01d2074c0e90451040e2918254820334ec6dc40fb827a04fa047c4bf0a6101a6047806880530a5401440f986a61222011c023090903d60cc812281c708f429640d780023602059c29f06ed028e0c78130800b001447d408f81f60dd4228821880f318bc6618a0108c1016e19a806a809f0fbc1164029860a0aea007c25d00d5001604788c5005225a4007804f00f22384010888d060a3494424800512d60edc3a34005801e001404788c5005225a4027807911c200844468d25109205940e3853d00d6184c30082390fa60b9c3c484b115fa002449a858300b501e6014800f067a0f6401489690e4200a44b4806b0542187c00280091ac6028c03c87de814711dc1f8408f8052003c19e83d9011e001429e806b0c260b9c0048c1702662d92047c02912d2003c047811d1bbd023e002806b05ea0edc470896b04ae0024153832f100e13244d58d6301ae054202dc61306fa0a1c01787de801f016c014896900d6244c19a896b001e03e202dc06b066a028c4b5404f809e0014035805b020202cc04740c5818a0bb2047c23d054217d41348c17011e0c6c20180f4816700a44b4806b000a013c02d8101020e08f415085f504d2090c0b080b3018a33b41788645065e096c11981fb0b4a038a080c05b005225a400288e1014625ac121872105ea01ac19a85c11bbd02ce11e852d04d20a3425382af0f9e1f7c21a8042814700a40808968811f023c0b581bd0f9e04ac05182db0fbd023e13482b9005e02ca02dc06b00b6041402d802912d2023c0814105866a25aa047c02912d201ac19a810680b724d4014833b12d1013e014896900d6187c31e8641000a1a2c4b583b711c2181c2f6808f118a0d0444683f301a20b1416381f71bc900a62fb8a1b00021c1c0148935152e1f044e183eb1bbd00a602789db001201ac2fb802903ea0b0a014c8c505f600a44468005009e0dcc424891313b618cc25a8cc3144e2b143168a010bbe11141e286950dda170438e87390e3628ac38b89cf0ba62a1c5fd84fd0a11013e00287190f720fac54b884906e624d2014c06b0bee08ea002c06b12ca041402789690e0e083400289350212069c6ea888c800b))) (q (q (ReplayFast.packedGroup 6 0x966e485fd0f96009427f893c8057048c059402584f617f43e88739077a020c2e940238066002a00ec1a714aa056c3dd84bb0ba6007401540178c021f2c02087d10e722a1c4ed81b7042e1f244e787f30076068c0d585d9081e005c04082650dfe2f8a00bc7d10e72176420787d50d121f244e78415002e10b40118024807718043e5804100271f4439c85d90c021f2c51d81af0a1e00ea008c0cd007a29b4004803d019a002c02b8029025a17ec3388a310fa206740d181ab0e722a1c0088013003333246e8401399920fe403d801911c100460668009009617ec3e58a3b1a0a148c3e489d3007e1f4c3c489db0faa1a244e7801100263742025ccc914f1010625d8084807b00a402b800b0012033401981a70152249c429899112521e6c3ca86f70dd21f843dd8217036e174c54385d900be16fc2078127002a10dc10d869b04922b2c037403381522d4a014c10f0015007e04b80c48033049c08481ff153e0a9c08f816d05060532009c0cd0a46150400485f700160cf44d0845d0022005c09b815d085a0a0c009804b07320e7411182131705005e22f81010851004e0268111097a008a008c52300220062005c0b1002e015c41e801f0026002c00480cd005200f445d8b9b146e00ca01ec5fd0f96270407985fd0fa21ce43e4876111ea05ac13d85d30b7a02240524029907a23c410085230bf61f243ea87cb0fa2274c3448a3b0e72150c510819d034606ac5438b9b117600664d0845d036201fa00bc057003e0064005800900f600140018017107e1fac41c85f909f606443e587d10822270439c80d30ba616f416b827b0706006a012c03d03b6017200fc00b02f2015c51b801a8033007c009800900ae0064067807b05f60604002401f82f2002c1008009019a007c5a9805700f6001406e80c90022034c24187970035007e03d817900260334004800b000a000c02b885510a61fac17d8b7f00221f9c069848313861bdc1c889570eca0d0c1a58ac50296059c181805f06d61a5c00a821b0049004e009800b00ae054c03d80dc8027062c098801f0316002c00480cd0026015c53b809110a617e43e987890f9628ec4e087d513861f240f289d3139e1fac41f8201000a015441d8305052a00a415e81e309e612cc25c867109fe040c0d681070d9e0104222401380f6007c0c5868b00120334002800f0bf21f2c02b883f0fd6004c02a883b09fe210c02d863b028a014a02dc5f90f92273c14a8305057a037c3e887390f9628ec4e087d513861d8400281d70176016c1c8842300820a5a02dc43502560a34235405584da006a009c0570d1608ac09f80130035014e06580ba803f062c0988cd10012003c03d8cc90009002e005808714d2002e00480cd00aa007c0d38a5500b629b430087bb0ba6014c005401f803e04c40c5405582f204c400fc0cd00aa055c004801f00b729543dd8a87034e19c43f9860119761f243e5800b139e28ec55684fb09fa18d4030401f803e02442e7405582ae015c295801b812e006a029c01d02f217fc3e587d114761ce42ec892915ca2eec07e85210bc223d40bc85ff0f9628ec61687d10e721f5437487c90ec223c440185670bb2174c0ea81dd082e16f408d835504bd007e00f8131003101360db851902fe03e407f403b8c021f2c4ed81b714761f5434481af0a8e150c25e8525090e13d200fc01f14ee035400f40198032002200fc0cd001229a400c8005003e015c064401f8976007c008800f0c021f543e587d30fa21ba44e089db011e1e2439c8b3f044e05fc51c81b7046e174c20e84390d2213dc132844f02ce144c0a389e4803f069c17d84bb039603dc0318c67068e1b843f3815f081e159c10586f704c6007c1264019806a02aa00ac1091ad100260a18008801f00042e7400980f6003c002800900ae013400a80d900760a7c0018019026628c441d403b800600643f5883905f6000c0f48a4b06160c3404f8190802b003c02b80cd000a00240018019009a0bec1c88015053e26d4303860d1076045c0f840158006006400a82fb0fd620fc41c85fd0f921f543e589cf0ec2270c37b89db011e00ec0ca8a010c5e147c1e2872f00ce03ec37684a908e60e3405086710496068c074404d80060234429401586ce05dc2fc4009801e03340048057000a05ec00180190bfa1f2c4ed8b0109fe20ec069804d02c20494032400f80b6015c007818b002a03640bc86010f960a7c4ed8133018100560bc85f90f96276c06082a7022e04240f8400f80f6016c48380cd0316002402b883d02f222ec002805511ea17f451887d50f961f4446a86891382198c39c84b1091e10fc00788fd01d61dc40be81050a5e01d2007c2a1021203641e4800f002a05640b281610292044c04d8121009634b4029400f81b2042420583b10ba216f4007806a810b023c4ed8a3b13822dd41e781af02fe18ac1b681a30c1611d202ac08502f1014e084813b00d609bc02a404d85420132004c0570012021c41a400980a6015c0668009017a039c00c8131800602c2029c057019a02f4004883d11e2200c05881a714aa1eec2e986710c0232ec3e487d50f96002c4e786890dd2308c0298205183e115420f851a817b015c0bc805b017a033e03d8154817b05e400480b1019a000c0b940198a7e2152004c0cd00ae06240c580b1087a000c29f80c90bf2) (ReplayFast.packedGroup 6 0x85c46a85d3022e04242de8020802b0024005807b0192001405580031af60602005c07b0016048c5cd803d069e009404b801f0286028c01f8529002a038200dc29f03e601a402d8bb6800f18043e589db0faa1ba44e18343149628043178de7027a11141e286c50db6001c0b44019817e20d2004c0570012050c00bc03d001b006c01e80a480130034004807b12d2043c00b400d801201ec4b4800d002f112c482400d80122644006893b00f604d44b4400d80f600244b4800d1322005c00e897300ee313400c805f00e6335a00ec06100d6017416e8065004604fc0278026803301ec0358109024e05c404a81fb00b5005e004807b12d2005c49d841101ae017c4f98c10802f0024041807b12d201ac030807700ea009c03f8363021a30ec3de8c3904da01c2008c023178900360d9800980f60024006805701b9003603d800900220034002806b002e000c2fe87d51386266402b883b007a0e4a00bc0090022005c2fe87c90fa21d8439c80b700ae018403d8005107a00f40b5808e802f01ec10080170f56037200bc07b00d6004c037802706c601b4014801901021a2c00285fd0f921f543e58761138627040238017000626641f3883b168a27f200bc06b15c62dcc47a883d187601ec002807702d61ea40f78062802301ec00480050156005c00888d105f6060200bc009015601ec00286010f96276c00888d11b1a03c445c401180220024055807b0c021f543748b3f0f96276c4e18057000a000c0648d7b107e01e2008c00900de004c018807b000a01ac06485fd1446005a004c10f0011003e1ae8356801300b403d8009118a332446840098012003c2fe87d50fa61f44374873b0e72332444a801119a1005e0138363005d003e03d888d126a33ac30088490faa1f4c02c86890dd21cec3c489d5001d0026035806100ee00742fe87c90f961d844e080091992005c011835700ba1f141c389751632031c0758854802f01840358017004e0d8c1f7822d145a04e44ba40098bfa1f2c4e0806100d6020c03a802706c600bc004802b021a17d421083a8805f12ec58d8b2e803b01ec03b806100d625ac2ff87d10e72007451885d311c223642de8109024e008616e8094803b01ec03b806100d6020c03a802f00421f7c0868c3b0039003e2088059168610b41e1800e801b0214043868b0c7601ac00683ed01e900b60378033146e004c152802d06b6012a018c06f00f601ac01880c7002607bc01380d106b501b6009806c80cb01ac030828d06ae0192015c02100562fe2047c06b05a1011e208806f00d601b4023802680130464004408b81de0022044c0db0011011e0238008806f00dc004403980720022021c043001100360068008810f090c0044085839e0022041cc1700110206160800880ff0ee4004406980d2002203bc0e3001101d60e68008806300c4004406f84fa0022036c19b001101ae11e800880cf04bc004406585720022031c2df00110186134800880bb0b4c004405b85520022029c18700110136140800880970da4004402f805e0022020cd3f001100fe3658008807b28cc004402d805a002201dcba3001100ce52980088057084400440298b4a0022013c553001100960e88008804706fc004402183be002200cc5ab0011005e2a880088027071c0044011801208f449e85d300b22d0c2de82730411003e1c7892d0e5e058c3bd8128801703b40a7828b03f2026a004c00f0012009401180cd002e002c0088021067a18043e58019147634143ea868900f6025c04c8bbd118a1aa43e78123058e09b406f88e1157e2b040ae8012803312ec00c40218c021f2c51d8d050fa61cec4ed89c10faa1a243e489cf00f6025c04c81b1177a33143e7826d11c20084009805913aa07f2012c023001e002c0088001002e0024066802700f625a4015802501ae017a012c33d097600643c18c4b0df6000441389270c1a28e43f087590f2a0092013c001104e249c100833d004e00a41fc806d062a005402f860d1b9e12ec51c80190fc21e7c3ca8c4305c20f5420240298002373c0f08523067a12ec00c86fb0f3e1b8424e842703c21bfc0008927178a035c0c1805f08ba0612013c001067a0c0c093812301ca017c467809d004e00046e7402596ea02bc170867308b60092013c60d097628e400c87e10df61e54057802588c61012011c009002e008c0088cc900f6022a00ec52b0f9d003e00480170022003c66484ae803328ec6828174802718043e589db0c1a18ac28a87d10e722a1c0db8a3b05c212843ea86890f921c0400981a91842006429785d308ea0984133829d016a0b9200cc44f085211f45f940138026180200bc029002214ac1de4011802e006406680090022007403d8009002e0334012802912d6349c49e40258032033400b801100ae00a401282b3021500961cc81a712d6215446885fd14aa32ec52887cb0f7605040ea8a3b171625d41558542803301ec00580090032033400b81a7002202a4493882712d212ec01381970f721a1c2ec85d3081e015c4298b75004a00ae467812300ee01b2012c4bb004e1b840d38bfd183e1ebc20e85c514721b946164019801602a40878990802f00240148023002e006444a40178016004401580cd004600a419e800900ae0fe40128cc9009617f43e587d114761ce46828033152e005a019c07b1029)) (q (ReplayFast.packedGroup 4 0x49c08482ed0242010454e400790a6000406b805f052a07844938bc509ca060c00387550ebe273c374890f057e2fb420a40079a3e293c1b1842100a604340214005999200f41de400380f625a4424896b0c021f2c3e889db0e7233cc0118bcf102a244c0d882750003001c0488007009a01ac000829f0c0a000c068848b062e091408a811d01160c0406182c6800701ec0008009000a001c01a8003001a01343028037019202e46bd807c8013001c026860500d62e6c01e8097004a0022006c007000202b4008803b068a0032000c007011a015c0008007009a01ec035803d00ce025c0098025001d0006003807b000217dc0358077002200d400280c901ba0bec25d8015003a141c558830300be23640848094802b001c00082fb097618cc3f08759009a01ac00980888023001c03b804d00d600f4302809700130d7c1ae8048800f0024003800b80222e6a003c0090072015c00482b300f6006c00580050192006400a801f017200840018d7b107e001a010c009003601ec00c80b90c021f4439c87cb13b61f54374806b107a062c02c85d3042e08242de88d503aa024c053401f80f6002400580c9000a007c0018d7b107e26d42fd860d0faa1f2c3e8883b1386276c39c805100a9007e030807b00120a7c03586010f961f444ed87390316) (ReplayFast.packedGroup 1 0x15c00b810f0152050c02b8003000a209c005899110a62d4c1fc84bb000e000402f82a10011000600081e10c1a085c14887db0fce0c4437480448013))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478461 : (runProg 6 (evenMask 217) (s2478461,get4 s2478461 0) p2478461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h24 h28 h44 h52 h54 h56 h58 h59 h63 h64 h74 h90 h92 h94 h122 h123 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3908,(R u1 Z5 1),(R u1 Z5 1)⟩,Z970,(R u37 (R u7 Z1973 7) 37),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z314 7),Z3983,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1210,Z2263,Z3333⟩,⟨⟨Z540,Z4073,Z540,Z540⟩,(R (R Z1526 u14 14) u26 26),Z2420,Z3589⟩,⟨⟨Z810,(R Z4152 u63 63),Z810,Z810⟩,Z1760,Z2688,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3928,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1028,Z2064,(R u121 Z3149 121)⟩,⟨⟨(R u7 Z336 7),Z4004,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u121 (R u90 Z1268 90) 121),Z2299,Z3385⟩,⟨⟨Z631,Z4092,Z631,Z631⟩,Z1584,Z2488,Z3619⟩,⟨Z868,(R (R Z1839 u44 44) u52 52),(R u101 Z2745 101),Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3947,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1075 u69 69),(R (R Z2138 u44 44) u58 58),(R u128 Z3241 128)⟩,⟨⟨(R u65 Z424 65),Z4039,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1366 u28 28) u59 59),(R Z2351 u14 14),Z3446⟩,⟨⟨(R u7 Z716 7),Z4114,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1627 u24 24) u28 28),(R (R (R Z2562 u52 52) u54 54) u58 58),Z3663⟩,⟨(R u90 Z901 90),(R u37 Z1880 37),(R u56 Z2810 56),Z3832⟩⟩,⟨⟨⟨Z183,(R Z3965 u14 14),Z183,Z183⟩,(R u7 Z1145 7),Z2209,(R u128 (R Z3311 u120 120) 128)⟩,⟨⟨Z494,Z4056,Z494,Z494⟩,Z1471,Z2377,Z3509⟩,⟨⟨Z775,Z4132,Z775,Z775⟩,(R u101 (R u65 Z1704 65) 101),(R (R Z2616 u52 52) u59 59),Z3716⟩,⟨Z926,(R u37 Z1909 37),(R u57 Z2926 57),Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3913,(R u65 Z19 65),(R u65 Z19 65)⟩,(R (R (R Z995 u24 24) u28 28) u52 52),(R u101 (R u71 Z2000 71) 101),(R u57 Z3110 57)⟩,⟨⟨(R u71 Z319 71),Z3988,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1222,Z2268,Z3339⟩,⟨⟨Z551,(R Z4078 u63 63),Z551,Z551⟩,Z1556,Z2437,Z3603⟩,⟨⟨(R u1 Z821 1),(R Z4157 u63 63),(R u1 Z821 1),(R u1 Z821 1)⟩,Z1773,(R Z2699 u120 120),Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3934,(R u1 Z45 1),(R u1 Z45 1)⟩,(R Z1046 u5 5),(R u57 Z2076 57),Z3168⟩,⟨⟨(R u7 Z343 7),Z4008,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u121 Z1276 121),(R u101 Z2317 101),Z3401⟩,⟨⟨(R Z647 u69 69),Z4098,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1589,(R u57 Z2499 57),Z3635⟩,⟨Z880,Z1846,Z2788,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3951,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R Z1099 u24 24) u54 54),(R u74 Z2152 74),Z3252⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4043,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R (R Z1391 u92 92) u123 123),Z2359,Z3472⟩,⟨⟨(R u71 Z739 71),Z4118,(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R (R Z1631 u24 24) u28 28) u64 64),Z2568,Z3670⟩,⟨Z906,(R u101 Z1890 101),Z2850,Z3858⟩⟩,⟨⟨⟨Z189,(R Z3969 u14 14),Z189,Z189⟩,(R u71 Z1158 71),(R Z2221 u123 123),(R u128 (R Z3316 u120 120) 128)⟩,⟨⟨Z500,Z4060,Z500,Z500⟩,(R Z1494 u94 94),Z2381,Z3515⟩,⟨⟨(R Z780 u14 14),Z4137,(R Z780 u14 14),(R Z780 u14 14)⟩,Z1727,(R Z2641 u123 123),Z3722⟩,⟨Z940,(R u101 Z1933 101),(R u121 Z2939 121),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3919,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1018 u92 92),(R u56 Z2028 56),(R u57 Z3124 57)⟩,⟨⟨(R u71 Z327 71),Z3994,(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1234 u120 120),Z2273,Z3353⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4084,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1565,(R (R Z2456 u44 44) u64 64),Z3611⟩,⟨⟨(R u65 Z845 65),Z4165,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1799,(R u37 Z2716 37),Z3775⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3938 u63 63),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1054,(R u121 Z2096 121),(R (R Z3183 u54 54) u58 58)⟩,⟨⟨Z386,Z4012,Z386,Z386⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z2329,Z3427⟩,⟨⟨(R u74 Z685 74),(R Z4102 u63 63),(R u74 Z685 74),(R u74 Z685 74)⟩,Z1594,(R u121 Z2516 121),Z3651⟩,⟨(R Z888 u26 26),Z1867,Z2799,Z3823⟩⟩,⟨⟨⟨Z157,Z3955,Z157,Z157⟩,Z1115,Z2170,(R u128 Z3294 128)⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4048,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,Z1448,Z2368,Z3489⟩,⟨⟨(R u71 Z746 71),Z4122,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1659,(R Z2589 u122 122),Z3696⟩,⟨(R u90 Z910 90),(R u101 Z1896 101),(R (R u56 (R (R Z2880 u52 52) u54 54) 56) u64 64),Z3862⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u14 14),(R Z3973 u14 14),(R (R Z271 u5 5) u14 14),(R (R Z271 u5 5) u14 14)⟩,(R u71 Z1167 71),Z2252,Z3320⟩,⟨⟨Z515,Z4065,Z515,Z515⟩,(R Z1498 u94 94),Z2389,Z3528⟩,⟨⟨Z791,Z4142,Z791,Z791⟩,Z1735,(R Z2646 u123 123),Z3743⟩,⟨Z948,(R u101 Z1938 101),(R u121 Z2943 121),(R Z3898 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3923,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1022 u92 92),Z2033,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z332 71),Z4000,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u57 Z1251 57),(R u37 Z2281 37),Z3375⟩,⟨⟨Z618,Z4088,Z618,Z618⟩,Z1580,(R (R Z2461 u44 44) u64 64),Z3615⟩,⟨(R u65 Z856 65),Z1818,(R u101 Z2732 101),Z3782⟩⟩,⟨⟨⟨Z88,Z3943,Z88,Z88⟩,Z1067,(R u121 Z2109 121),(R u128 Z3198 128)⟩,⟨⟨(R Z410 u10 10),Z4034,(R Z410 u10 10),(R Z410 u10 10)⟩,Z1358,Z2340,Z3436⟩,⟨⟨(R u7 Z707 7),Z4109,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1603,(R u121 Z2529 121),Z3656⟩,⟨Z894,(R u37 Z1873 37),(R Z2803 u120 120),Z3827⟩⟩,⟨⟨⟨Z161,(R Z3960 u14 14),Z161,Z161⟩,(R Z1128 u94 94),(R (R Z2194 u44 44) u59 59),(R u128 Z3302 128)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z4052,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,Z1452,Z2373,Z3501⟩,⟨⟨Z758,Z4128,Z758,Z758⟩,(R u37 (R u1 Z1678 1) 37),Z2594,Z3710⟩,⟨Z919,(R u101 (R Z1904 u69 69) 101),(R (R u56 (R (R (R Z2885 u24 24) u52 52) u54 54) 56) u64 64),Z3868⟩⟩,⟨⟨⟨(R Z296 u69 69),(R Z3978 u14 14),(R Z296 u69 69),(R Z296 u69 69)⟩,(R u71 Z1174 71),Z2257,Z3325⟩,⟨⟨Z525,Z4069,Z525,Z525⟩,Z1509,(R Z2408 u63 63),Z3572⟩,⟨⟨Z800,Z4147,Z800,Z800⟩,Z1752,Z2681,Z3752⟩,⟨Z961,Z1957,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3909,(R u1 Z6 1),(R u1 Z6 1)⟩,Z973,(R u37 (R u7 Z1974 7) 37),(R u128 Z3095 128)⟩,⟨⟨(R u7 Z315 7),Z3984,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1213,Z2265,Z3335⟩,⟨⟨Z541,Z4074,Z541,Z541⟩,Z1553,Z2430,Z3598⟩,⟨⟨Z811,Z4153,Z811,Z811⟩,Z1762,Z2689,Z3759⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3929,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1032,(R u57 Z2067 57),(R u121 Z3150 121)⟩,⟨⟨(R u7 Z338 7),Z4005,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 (R u90 Z1270 90) 121),(R u101 Z2304 101),Z3386⟩,⟨⟨Z632,Z4093,Z632,Z632⟩,Z1585,(R u57 Z2490 57),Z3620⟩,⟨Z871,(R (R Z1842 u44 44) u52 52),Z2748,Z3792⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3948,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1076,(R (R (R Z2140 u10 10) u44 44) u58 58),(R u128 Z3245 128)⟩,⟨⟨(R u65 Z428 65),Z4040,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1384,(R Z2353 u14 14),Z3449⟩,⟨⟨(R u7 Z722 7),Z4115,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z1628 u24 24) u28 28) u64 64),(R (R (R Z2563 u52 52) u54 54) u58 58),Z3665⟩,⟨Z903,(R u37 Z1885 37),(R u56 Z2813 56),Z3833⟩⟩,⟨⟨⟨Z185,(R Z3966 u14 14),Z185,Z185⟩,(R u7 Z1146 7),(R Z2217 u123 123),(R u128 (R Z3312 u120 120) 128)⟩,⟨⟨Z496,Z4057,Z496,Z496⟩,Z1472,Z2378,Z3510⟩,⟨⟨Z776,Z4133,Z776,Z776⟩,Z1712,(R (R Z2618 u52 52) u59 59),Z3718⟩,⟨Z932,(R u37 Z1910 37),(R u57 Z2927 57),Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3914,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R (R Z996 u24 24) u28 28) u52 52),Z2011,(R u57 Z3111 57)⟩,⟨⟨(R u71 Z320 71),Z3989,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1225,Z2269,Z3341⟩,⟨⟨(R (R Z567 u10 10) u28 28),Z4080,(R (R Z567 u10 10) u28 28),(R (R Z567 u10 10) u28 28)⟩,Z1558,Z2439,Z3604⟩,⟨⟨Z833,Z4159,Z833,Z833⟩,Z1787,Z2700,Z3763⟩⟩,⟨⟨⟨(R Z61 u10 10),Z3935,(R Z61 u10 10),(R Z61 u10 10)⟩,(R Z1049 u5 5),(R u57 Z2080 57),(R (R (R Z3179 u54 54) u58 58) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4009,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u121 Z1277 121),(R u101 Z2320 101),Z3403⟩,⟨⟨(R Z651 u69 69),Z4099,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1590,(R u57 Z2503 57),Z3639⟩,⟨Z883,Z1852,Z2796,Z3806⟩⟩,⟨⟨⟨Z141,Z3952,Z141,Z141⟩,(R (R Z1100 u24 24) u54 54),(R u74 Z2156 74),(R Z3263 u123 123)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z4044,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R (R Z1392 u92 92) u123 123),Z2361,Z3477⟩,⟨⟨(R u71 Z740 71),Z4119,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R (R Z1632 u24 24) u28 28) u64 64),Z2573,Z3689⟩,⟨(R u90 Z907 90),(R u101 Z1891 101),(R Z2853 u120 120),Z3859⟩⟩,⟨⟨⟨Z191,(R Z3970 u14 14),Z191,Z191⟩,(R u71 Z1161 71),(R Z2222 u123 123),Z3317⟩,⟨⟨Z503,Z4062,Z503,Z503⟩,(R Z1495 u94 94),Z2382,Z3519⟩,⟨⟨(R Z782 u14 14),Z4138,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1729,(R Z2642 u123 123),Z3724⟩,⟨Z943,(R u101 Z1934 101),(R u121 Z2940 121),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3920,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1019,Z2029,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z328 71),Z3996,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1235,Z2275,Z3359⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z4085,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,(R Z1577 u63 63),(R (R Z2458 u44 44) u64 64),Z3612⟩,⟨⟨(R u65 Z847 65),(R Z4166 u63 63),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1813,(R u37 Z2719 37),Z3776⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z3939 u14 14),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,Z1056,(R u121 Z2100 121),(R (R (R Z3184 u54 54) u58 58) u64 64)⟩,⟨⟨Z387,Z4014,Z387,Z387⟩,Z1341,Z2330,Z3432⟩,⟨⟨(R u74 Z696 74),Z4103,(R u74 Z696 74),(R u74 Z696 74)⟩,Z1595,(R u121 Z2519 121),Z3652⟩,⟨(R Z889 u26 26),Z1868,(R Z2800 u120 120),Z3824⟩⟩,⟨⟨⟨Z158,Z3957,Z158,Z158⟩,Z1121,Z2183,(R u128 Z3296 128)⟩,⟨⟨(R u74 Z481 74),(R Z4049 u63 63),(R u74 Z481 74),(R u74 Z481 74)⟩,Z1449,Z2370,Z3491⟩,⟨⟨(R u71 Z748 71),Z4123,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u37 (R u1 Z1666 1) 37),(R Z2591 u122 122),Z3706⟩,⟨Z913,(R u101 Z1898 101),(R (R u56 (R (R (R Z2881 u24 24) u52 52) u54 54) 56) u64 64),Z3863⟩⟩,⟨⟨⟨Z287,(R Z3974 u14 14),Z287,Z287⟩,(R u71 Z1169 71),Z2254,Z3321⟩,⟨⟨Z519,Z4066,Z519,Z519⟩,Z1499,Z2404,Z3530⟩,⟨⟨Z796,Z4144,Z796,Z796⟩,Z1737,Z2675,Z3745⟩,⟨Z952,(R u101 Z1939 101),(R u121 Z2944 121),Z3899⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3924,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1023,Z2048,(R u121 Z3142 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4001,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u57 Z1253 57),(R u37 Z2284 37),Z3380⟩,⟨⟨(R (R Z620 u5 5) u14 14),Z4089,(R (R Z620 u5 5) u14 14),(R (R Z620 u5 5) u14 14)⟩,Z1581,(R u128 Z2464 128),Z3616⟩,⟨Z859,Z1819,(R u101 Z2736 101),Z3783⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3944,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1072 u69 69),Z2112,(R (R Z3209 u94 94) u122 122)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4035,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R (R Z1363 u28 28) u59 59),Z2341,Z3437⟩,⟨⟨(R u7 Z710 7),Z4111,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1604,(R u121 Z2532 121),Z3658⟩,⟨(R u90 Z895 90),(R u37 Z1875 37),(R Z2805 u120 120),Z3828⟩⟩,⟨⟨⟨Z163,(R Z3961 u14 14),Z163,Z163⟩,Z1129,Z2198,(R u128 Z3303 128)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4053,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,Z1468,Z2374,Z3505⟩,⟨⟨Z764,Z4129,Z764,Z764⟩,(R u101 (R u65 Z1692 65) 101),Z2607,Z3712⟩,⟨Z921,Z1905,(R u57 Z2923 57),Z3873⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z3979 u14 14) u63 63),(R u7 Z304 7),(R u7 Z304 7)⟩,(R u71 Z1175 71),Z2258,Z3327⟩,⟨⟨Z529,Z4070,Z529,Z529⟩,Z1515,Z2411,Z3574⟩,⟨⟨Z802,Z4148,Z802,Z802⟩,Z1754,Z2682,Z3753⟩,⟨Z964,Z1958,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3910,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z992 u24 24) u28 28) u52 52),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨(R u7 Z316 7),Z3985,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1219,Z2266,Z3336⟩,⟨⟨Z545,Z4076,Z545,Z545⟩,Z1554,Z2432,Z3599⟩,⟨⟨(R u1 Z814 1),Z4155,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1763,Z2693,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3930,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1038,(R u57 Z2070 57),Z3155⟩,⟨⟨(R u7 Z339 7),Z4006,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 (R u90 Z1271 90) 121),(R u101 Z2307 101),Z3388⟩,⟨⟨Z635,Z4094,Z635,Z635⟩,Z1586,(R u57 Z2493 57),Z3632⟩,⟨Z876,(R (R Z1843 u44 44) u52 52),Z2784,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3949,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1097 u24 24),(R (R (R Z2141 u10 10) u44 44) u58 58),(R u128 Z3246 128)⟩,⟨⟨(R u65 Z431 65),Z4041,(R u65 Z431 65),(R u65 Z431 65)⟩,(R (R Z1389 u92 92) u123 123),(R Z2354 u14 14),Z3469⟩,⟨⟨(R u7 Z723 7),Z4116,(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1629 u28 28) u64 64),(R (R Z2565 u52 52) u58 58),Z3666⟩,⟨(R u90 Z904 90),(R u37 (R Z1888 u5 5) 37),(R Z2832 u63 63),Z3835⟩⟩,⟨⟨⟨Z186,(R Z3967 u14 14),Z186,Z186⟩,(R u7 Z1148 7),(R Z2219 u123 123),(R u128 (R Z3314 u120 120) 128)⟩,⟨⟨Z497,Z4058,Z497,Z497⟩,Z1473,Z2379,Z3512⟩,⟨⟨Z777,Z4134,Z777,Z777⟩,Z1723,(R (R Z2619 u52 52) u59 59),Z3719⟩,⟨Z935,(R u37 Z1912 37),(R u57 Z2928 57),Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3916,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1000,Z2022,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z321 71),Z3990,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1230 u120 120),Z2271,Z3351⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z4082,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,Z1559,Z2444,Z3608⟩,⟨⟨(R u65 Z840 65),Z4160,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1788,(R u37 Z2712 37),Z3764⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3936,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z1050,Z2086,(R (R (R Z3180 u54 54) u58 58) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4010,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u121 Z1279 121),(R u101 Z2322 101),Z3424⟩,⟨⟨(R u74 Z679 74),Z4100,(R u74 Z679 74),(R u74 Z679 74)⟩,Z1591,(R u57 Z2506 57),Z3644⟩,⟨(R Z885 u26 26),Z1854,Z2797,Z3820⟩⟩,⟨⟨⟨Z155,Z3953,Z155,Z155⟩,(R (R Z1102 u24 24) u54 54),(R u74 Z2161 74),(R u128 Z3291 128)⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4045,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R Z1393 u123 123),Z2362,Z3479⟩,⟨⟨(R u71 Z742 71),Z4120,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u128 Z1642 128),Z2579,Z3690⟩,⟨(R u90 Z908 90),(R u101 Z1892 101),(R Z2855 u120 120),Z3860⟩⟩,⟨⟨⟨Z247,(R Z3971 u14 14),Z247,Z247⟩,(R u71 Z1163 71),Z2250,Z3318⟩,⟨⟨Z509,Z4063,Z509,Z509⟩,(R Z1496 u94 94),Z2383,Z3524⟩,⟨⟨Z787,(R Z4139 u63 63),Z787,Z787⟩,Z1732,(R Z2644 u123 123),Z3739⟩,⟨Z945,(R u101 Z1936 101),(R u121 Z2941 121),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3921,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1020 u92 92),(R u56 Z2030 56),(R u121 Z3136 121)⟩,⟨⟨(R u71 Z330 71),Z3997,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1248 57),Z2276,Z3372⟩,⟨⟨(R Z597 u92 92),Z4086,(R Z597 u92 92),(R Z597 u92 92)⟩,(R Z1578 u63 63),(R Z2459 u64 64),Z3613⟩,⟨⟨(R u65 Z849 65),(R Z4167 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1814,(R Z2722 u54 54),Z3778⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3940,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,Z1058,(R u121 Z2102 121),(R u128 Z3186 128)⟩,⟨⟨(R u1 Z398 1),Z4015,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1352,Z2332,Z3433⟩,⟨⟨(R Z702 u94 94),Z4105,(R Z702 u94 94),(R Z702 u94 94)⟩,Z1597,(R u121 Z2523 121),Z3653⟩,⟨Z891,Z1869,(R Z2801 u120 120),Z3825⟩⟩,⟨⟨⟨Z159,Z3958,Z159,Z159⟩,(R Z1123 u94 94),(R (R Z2191 u44 44) u59 59),(R u128 Z3297 128)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),Z4050,(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1450,Z2371,Z3498⟩,⟨⟨(R u71 Z749 71),Z4126,(R u71 Z749 71),(R u71 Z749 71)⟩,(R u37 (R u1 Z1672 1) 37),(R Z2592 u122 122),Z3707⟩,⟨Z917,(R u101 Z1899 101),(R (R u56 (R (R Z2883 u24 24) u54 54) 56) u64 64),Z3864⟩⟩,⟨⟨⟨Z288,(R Z3975 u14 14),Z288,Z288⟩,(R u71 Z1171 71),Z2255,Z3322⟩,⟨⟨Z522,Z4067,Z522,Z522⟩,Z1502,(R Z2406 u63 63),Z3531⟩,⟨⟨Z798,Z4145,Z798,Z798⟩,Z1749,Z2676,Z3746⟩,⟨Z954,(R u101 Z1940 101),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3900⟩⟩⟩,⟨⟨⟨⟨Z35,Z3925,Z35,Z35⟩,Z1024,Z2052,(R u121 Z3143 121)⟩,⟨⟨Z334,Z4002,Z334,Z334⟩,(R u57 Z1254 57),(R u37 Z2285 37),Z3382⟩,⟨⟨(R (R Z621 u5 5) u14 14),Z4090,(R (R Z621 u5 5) u14 14),(R (R Z621 u5 5) u14 14)⟩,Z1582,(R u128 Z2471 128),Z3617⟩,⟨Z864,Z1822,(R u101 Z2740 101),Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3945,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1073 u69 69),Z2117,(R u128 Z3239 128)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4036,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,(R (R Z1364 u28 28) u59 59),Z2343,Z3439⟩,⟨⟨(R u7 Z713 7),Z4112,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1606,Z2541,Z3660⟩,⟨Z897,(R u37 Z1876 37),Z2806,Z3829⟩⟩,⟨⟨⟨Z164,(R Z3963 u14 14),Z164,Z164⟩,(R u7 Z1141 7),Z2205,(R u128 Z3306 128)⟩,⟨⟨(R u74 Z488 74),Z4054,(R u74 Z488 74),(R u74 Z488 74)⟩,Z1469,Z2375,Z3506⟩,⟨⟨Z765,(R Z4130 u63 63),Z765,Z765⟩,(R u101 (R u65 Z1698 65) 101),Z2613,Z3713⟩,⟨Z922,(R u37 Z1906 37),(R u57 Z2924 57),Z3874⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3980,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1177,Z2259,Z3328⟩,⟨⟨Z535,Z4071,Z535,Z535⟩,(R (R Z1521 u14 14) u26 26),Z2414,Z3577⟩,⟨⟨Z806,Z4150,Z806,Z806⟩,Z1755,Z2683,Z3754⟩,⟨Z966,(R u37 (R u7 Z1962 7) 37),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3912,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R (R Z994 u28 28) u52 52),(R u101 (R u71 Z1999 71) 101),Z3105⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3986,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1220,Z2267,Z3337⟩,⟨⟨Z546,Z4077,Z546,Z546⟩,Z1555,Z2435,Z3601⟩,⟨⟨(R u1 Z817 1),Z4156,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1765,(R Z2694 u120 120),Z3761⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3933,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1041,(R u57 Z2074 57),Z3158⟩,⟨⟨(R u7 Z341 7),Z4007,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1274 121),(R u101 Z2313 101),Z3390⟩,⟨⟨Z644,Z4097,Z644,Z644⟩,Z1588,(R u57 Z2497 57),Z3633⟩,⟨Z877,(R (R Z1844 u44 44) u52 52),Z2786,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3950,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R Z1098 u24 24) u54 54),(R (R (R Z2143 u10 10) u44 44) u58 58),(R u128 Z3247 128)⟩,⟨⟨(R u90 (R u74 Z469 74) 90),Z4042,(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R (R Z1390 u92 92) u123 123),Z2358,Z3470⟩,⟨⟨(R u7 Z725 7),Z4117,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1630 u24 24) u64 64),(R (R (R Z2567 u52 52) u54 54) u58 58),Z3668⟩,⟨(R u90 Z905 90),(R u101 Z1889 101),Z2843,Z3854⟩⟩,⟨⟨⟨Z187,(R Z3968 u14 14),Z187,Z187⟩,(R u7 Z1149 7),(R Z2220 u123 123),(R u128 (R Z3315 u120 120) 128)⟩,⟨⟨Z499,Z4059,Z499,Z499⟩,Z1487,Z2380,Z3514⟩,⟨⟨Z778,Z4135,Z778,Z778⟩,Z1726,Z2630,Z3721⟩,⟨Z938,(R u37 Z1914 37),(R (R (R u57 Z2929 57) u58 58) u59 59),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3918,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z1017 u92 92),(R u56 Z2025 56),(R u57 Z3123 57)⟩,⟨⟨(R u71 Z322 71),Z3992,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1233 u120 120),Z2272,Z3352⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z4083,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,Z1564,Z2450,Z3610⟩,⟨⟨(R u65 Z843 65),(R Z4161 u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1791,(R u37 Z2714 37),Z3769⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3937 u63 63),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1051,(R u121 Z2093 121),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4011,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u121 Z1280 121),Z2325,Z3425⟩,⟨⟨(R u74 Z683 74),(R Z4101 u63 63),(R u74 Z683 74),(R u74 Z683 74)⟩,Z1592,Z2511,Z3645⟩,⟨(R Z886 u26 26),Z1866,Z2798,Z3821⟩⟩,⟨⟨⟨Z156,Z3954,Z156,Z156⟩,Z1103,(R Z2164 u122 122),(R u128 Z3293 128)⟩,⟨⟨(R u74 Z479 74),Z4047,(R u74 Z479 74),(R u74 Z479 74)⟩,Z1447,Z2365,Z3488⟩,⟨⟨(R u71 Z745 71),Z4121,(R u71 Z745 71),(R u71 Z745 71)⟩,(R (R Z1653 u92 92) u94 94),(R Z2588 u122 122),Z3691⟩,⟨Z909,(R u101 Z1895 101),(R Z2856 u120 120),Z3861⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u14 14),(R Z3972 u14 14),(R (R Z269 u5 5) u14 14),(R (R Z269 u5 5) u14 14)⟩,(R u71 Z1165 71),Z2251,Z3319⟩,⟨⟨Z512,(R Z4064 u63 63),Z512,Z512⟩,(R Z1497 u94 94),Z2386,Z3527⟩,⟨⟨Z788,Z4140,Z788,Z788⟩,Z1734,(R Z2645 u123 123),Z3742⟩,⟨Z947,(R u101 Z1937 101),(R u121 Z2942 121),(R Z3897 u14 14)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3922,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1021 u92 92),(R u56 Z2031 56),(R u121 Z3137 121)⟩,⟨⟨(R u71 Z331 71),(R Z3998 u63 63),(R u71 Z331 71),(R u71 Z331 71)⟩,(R u57 Z1250 57),(R u37 Z2278 37),Z3373⟩,⟨⟨Z599,Z4087,Z599,Z599⟩,(R Z1579 u63 63),(R (R Z2460 u44 44) u64 64),Z3614⟩,⟨(R u65 Z853 65),Z1817,(R u101 Z2729 101),Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3941,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1060,(R u121 Z2106 121),(R u128 Z3187 128)⟩,⟨⟨(R u1 Z401 1),(R Z4016 u63 63),(R u1 Z401 1),(R u1 Z401 1)⟩,Z1355,Z2335,Z3434⟩,⟨⟨Z705,Z4107,Z705,Z705⟩,Z1598,(R u121 Z2525 121),Z3654⟩,⟨(R u90 Z892 90),Z1870,(R Z2802 u120 120),Z3826⟩⟩,⟨⟨⟨Z160,(R Z3959 u63 63),Z160,Z160⟩,(R Z1127 u94 94),(R (R Z2193 u44 44) u59 59),(R u128 Z3300 128)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4051,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1451,Z2372,Z3500⟩,⟨⟨(R u71 Z751 71),Z4127,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u37 (R u1 Z1677 1) 37),(R Z2593 u122 122),Z3708⟩,⟨Z918,(R u101 Z1901 101),(R (R u56 (R (R Z2884 u24 24) u52 52) 56) u64 64),Z3866⟩⟩,⟨⟨⟨Z293,(R Z3977 u14 14),Z293,Z293⟩,(R u71 Z1172 71),Z2256,Z3324⟩,⟨⟨Z523,Z4068,Z523,Z523⟩,Z1504,(R Z2407 u63 63),Z3534⟩,⟨⟨Z799,(R Z4146 u63 63),Z799,Z799⟩,Z1750,Z2677,Z3750⟩,⟨Z958,(R u101 Z1941 101),Z3052,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3926,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1025,Z2055,(R u121 Z3144 121)⟩,⟨⟨(R u7 Z335 7),Z4003,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 (R u90 Z1265 90) 121),(R u37 Z2291 37),Z3384⟩,⟨⟨Z628,Z4091,Z628,Z628⟩,Z1583,Z2483,Z3618⟩,⟨Z865,Z1831,(R u101 Z2742 101),Z3786⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3946,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1074 u69 69),Z2122,(R u128 Z3240 128)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4037,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R (R Z1365 u28 28) u59 59),Z2346,Z3443⟩,⟨⟨(R u7 Z714 7),(R Z4113 u63 63),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1609,Z2551,Z3661⟩,⟨(R u90 Z899 90),(R u37 Z1879 37),(R u56 Z2807 56),Z3830⟩⟩,⟨⟨⟨Z178,(R Z3964 u14 14),Z178,Z178⟩,(R u7 Z1143 7),Z2207,(R u128 Z3309 128)⟩,⟨⟨Z493,Z4055,Z493,Z493⟩,Z1470,Z2376,Z3508⟩,⟨⟨Z768,(R Z4131 u63 63),Z768,Z768⟩,(R u101 (R u65 Z1703 65) 101),(R (R Z2615 u52 52) u59 59),Z3715⟩,⟨Z924,(R u37 Z1907 37),(R u57 Z2925 57),Z3875⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3982,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1209,Z2261,Z3331⟩,⟨⟨Z538,Z4072,Z538,Z538⟩,(R (R Z1525 u14 14) u26 26),Z2418,Z3578⟩,⟨⟨Z807,Z4151,Z807,Z807⟩,Z1758,Z2687,Z3756⟩,⟨Z969,(R u37 (R u7 Z1971 7) 37),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3907⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478461 ok2478461)
