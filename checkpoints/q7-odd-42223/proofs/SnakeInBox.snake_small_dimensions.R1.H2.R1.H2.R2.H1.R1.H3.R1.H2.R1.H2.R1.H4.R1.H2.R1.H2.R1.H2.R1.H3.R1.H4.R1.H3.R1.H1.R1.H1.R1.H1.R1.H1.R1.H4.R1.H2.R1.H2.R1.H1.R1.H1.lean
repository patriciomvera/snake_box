import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s2470950 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 138550008840236) (lf 286725) (lf 286725)) (lf 29140078338053) (lf 119311039013061) (lf 1908937)) (node (node (lf 139271) (lf 15436636262) (lf 139271) (lf 139271)) (lf 59926403964965) (lf 8265082710607389065360) (lf 15906513073)) (node (lf 1237015) (lf 1482805) (lf 16846151899) (lf 3227907)) (node (lf 2214846487) (lf 140200686117047) (lf 1013431976446263456) (lf 3187075))) (node (node (node (lf 2483101701) (lf 12214288438) (lf 2483101701) (lf 2483101701)) (lf 125906229502117) (lf 1679555) (lf 16846250155)) (node (node (lf 1187857) (lf 15034081376) (lf 1187857) (lf 1187857)) (lf 7449485359) (lf 14832836805) (lf 2056371)) (node (lf 118209782161559) (lf 34088551858198) (lf 15101305037) (lf 3326223)) (node (lf 14966579351) (lf 12953575601) (lf 59930430972003) (lf 1105987))) (node (node (node (lf 1105927) (lf 13422362682) (lf 1105927) (lf 1105927)) (lf 8486322024707295297670) (lf 3984911095072614285324) (lf 16980484325)) (node (node (lf 7674638256168252833928) (lf 138553498501216) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622125) (lf 122610110881943) (lf 16980599019)) (node (lf 88520954929301) (lf 549473243359494170) (lf 105785658228184424664121374) (lf 3277119)) (node (lf 53330676293657) (lf 55530236715013) (lf 1892455) (lf 16912539772))) (node (node (node (lf 10268778629) (lf 125357211287616) (lf 10268778629) (lf 10268778629)) (lf 32438747504683) (lf 1712335) (lf 16040943847)) (node (lf 1677893651) (lf 1466419) (lf 14564270233) (lf 69827176546398)) (node (lf 3959676955) (lf 35738356211759) (lf 53332622934048) (lf 3342675)) (node (lf 2886000675) (lf 127008023060679) (lf 1071984270166769830) (lf 126454038577176)))) (node (node (node (node (lf 1106053) (lf 105565196386356) (lf 1106053) (lf 1106053)) (lf 10773348923200854310916) (lf 8560262142083443769540) (lf 7449960547)) (node (node (lf 647215) (lf 17047249022) (lf 647215) (lf 647215)) (lf 59926403915789) (lf 12470404365078690807826) (lf 130857723101360)) (node (lf 47830836387863) (lf 29140413874196) (lf 9224371956933029675162) (lf 3293443)) (node (lf 4228112411) (lf 140200551833759) (lf 7181475939) (lf 11543085063))) (node (node (node (lf 4630814725) (lf 109963377180726) (lf 4630814725) (lf 4630814725)) (lf 1368103) (lf 1925327) (lf 59930565189677)) (node (node (lf 5435957257) (lf 15436734566) (lf 5435957257) (lf 5435957257)) (lf 7449600047) (lf 120960776290500) (lf 137454121795762)) (node (lf 6715326495144419672198) (lf 105015642841239) (lf 1135030266232520908) (lf 3244315)) (node (lf 4362346527) (lf 1597507) (lf 486445941139456068) (lf 1695751))) (node (node (node (lf 581639) (lf 15033172026) (lf 581639) (lf 581639)) (lf 11879637129) (lf 14832738501) (lf 16980484269)) (node (node (lf 3422724115) (lf 139653278580836) (lf 3422724115) (lf 3422724115)) (lf 11879702701) (lf 999917878962176150) (lf 2072701)) (node (lf 119307817394327) (lf 12953493677) (lf 123710025195679) (lf 3227975)) (node (lf 123708011454623) (lf 125907840344261) (lf 495453140528414790) (lf 98966247473176))) (node (node (node (lf 110511187435657) (lf 13422362691) (lf 110511187435657) (lf 110511187435657)) (lf 96218878664867) (lf 1712209) (lf 16040911023)) (node (lf 3556974613) (lf 3557187603) (lf 6376104027) (lf 140204578824415)) (node (lf 10604470418) (lf 69823350956063) (lf 123710025212113) (lf 3318163)) (node (lf 11208532131) (lf 1646665) (lf 57731273498697) (lf 100067101294636)))) (node (node (node (node (lf 1204359) (lf 12080242740) (lf 1204359) (lf 1204359)) (lf 125905692565667) (lf 8560262142083443753096) (lf 16040960235)) (node (node (lf 1433745) (lf 123158724870216) (lf 1433745) (lf 1433745)) (lf 11879686285) (lf 14698602707) (lf 1007699)) (node (lf 84022336846697872777953286) (lf 12148170901) (lf 8389369947) (lf 3211529)) (node (lf 6375858207) (lf 1581121) (lf 15504023779) (lf 12214255623))) (node (node (node (lf 13221568645) (lf 123157516910646) (lf 13221568645) (lf 13221568645)) (lf 10847144907794593103878) (lf 1053962173398220994) (lf 59930162339885)) (node (node (lf 9731940489) (lf 17047347326) (lf 9731940489) (lf 9731940489)) (lf 11745452199) (lf 120960776175764) (lf 8389615707)) (node (lf 1253401) (lf 104465887019174) (lf 53332690034719) (lf 3309863)) (node (lf 2214797329) (lf 811075) (lf 130307497681093) (lf 14362402902))) (node (node (node (lf 1630343) (lf 17046683706) (lf 1630343) (lf 1630343)) (lf 15637717129) (lf 14832738445) (lf 130307497500845)) (node (lf 3025491222364862709779) (lf 11879686289) (lf 15101272279) (lf 68727664902236)) (node (lf 119307817394313) (lf 12886376620) (lf 140202699612375) (lf 3260747)) (node (lf 123708011454609) (lf 15369609413) (lf 495452590436827174) (lf 10201096216))) (node (node (node (lf 3020038157) (lf 1695939) (lf 3020038157) (lf 3020038157)) (lf 128654538801323) (lf 12396576851988690042896) (lf 140203773452463)) (node (lf 99516071190675) (lf 3959840803) (lf 8255168603) (lf 140204511707358)) (node (lf 6241394709) (lf 69823216705583) (lf 123710025113761) (lf 3162479)) (node (lf 15235080355) (lf 468414498119122952) (lf 128108608659657) (lf 13087637548)))) (node (node (node (node (lf 1597603) (lf 125356405981236) (lf 1597603) (lf 1597603)) (lf 15369347237) (lf 876623) (lf 16040943843)) (node (node (lf 1433759) (lf 139651399532616) (lf 1433759) (lf 1433759)) (lf 1433647) (lf 14564352197) (lf 679987)) (node (lf 100615582834835) (lf 34638307680279) (lf 8389369933) (lf 3211535)) (node (lf 14966595743) (lf 4362584096) (lf 15504007331) (lf 12885426183))) (node (node (node (lf 11074183301) (lf 139650191573046) (lf 11074183301) (lf 11074183301)) (lf 12282355879) (lf 7315529805) (lf 16980484331)) (node (node (lf 14026940553) (lf 138552827412566) (lf 14026940553) (lf 14026940553)) (lf 16040452263) (lf 51682885648406) (lf 8523833403)) (node (lf 17593863946260) (lf 855784546461073558) (lf 69825364451415) (lf 3178801)) (node (lf 6509830161) (lf 1859779) (lf 1062977070778040484) (lf 15301927012))) (node (node (node (lf 9739988966106397196292) (lf 12885549120) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 127554490237064) (lf 663631) (lf 69826438324327)) (node (lf 10403111059) (lf 12953460881) (lf 123709622509721) (lf 139105000063196)) (node (lf 972861642219094152) (lf 35738356244535) (lf 9371950412022486253726) (lf 3293521)) (node (lf 1335331) (lf 1630279) (lf 131407143297191) (lf 13892780056))) (node (node (node (lf 112711552868493) (lf 15033983072) (lf 112711552868493) (lf 112711552868493)) (lf 26941055131685) (lf 14027432081) (lf 16040960177)) (node (lf 10268876933) (lf 12148170899) (lf 14832853203) (lf 1148555359906676926)) (node (lf 50579279872012) (lf 96114251527134608856825886) (lf 1013431976714764496) (lf 3285391)) (node (lf 1351717) (lf 119310502125765) (lf 15638257865) (lf 117659287601196))))) (node (node (node (node (node (lf 548869) (lf 139649520484396) (lf 548869) (lf 548869)) (lf 55528894341157) (lf 114912455598217) (lf 1925227)) (node (node (lf 253969) (lf 16912449603) (lf 253969) (lf 253969)) (lf 26941055082509) (lf 1728595) (lf 130857723298000)) (node (lf 30238247673875) (lf 29140480991253) (lf 14967070875) (lf 3252619)) (node (lf 4228128799) (lf 140200686117039) (lf 1013430876934635680) (lf 3219847))) (node (node (node (lf 4630585349) (lf 105565330604086) (lf 4630585349) (lf 4630585349)) (lf 125905692565637) (lf 1794253) (lf 9224444023324234498218)) (node (node (lf 3288473613) (lf 15301640271) (lf 3288473613) (lf 3288473613)) (lf 7449468971) (lf 14832836757) (lf 1859795)) (node (lf 100615985488019) (lf 30239925518358) (lf 16980386013) (lf 3326229)) (node (lf 14966841503) (lf 12953575585) (lf 59930162520133) (lf 1597575))) (node (node (node (lf 73735) (lf 647226) (lf 73735) (lf 73735)) (lf 11879637157) (lf 14027432133) (lf 15906676941)) (node (node (lf 1204243) (lf 139653010145376) (lf 1204243) (lf 1204243)) (lf 35737416605713) (lf 122609976631495) (lf 16980599003)) (node (lf 84122774184073) (lf 549473243359428634) (lf 105785658223678075989245982) (lf 3350935)) (node (lf 53330676293649) (lf 55530505150469) (lf 61029942616103) (lf 17046683655))) (node (node (node (lf 110511187370117) (lf 126456722931776) (lf 110511187370117) (lf 110511187370117)) (lf 32438613270563) (lf 1695943) (lf 17114718443)) (node (lf 29138736029715) (lf 3691421747) (lf 123709622395033) (lf 69827176546366)) (node (lf 3959644179) (lf 35738356211743) (lf 53332622835744) (lf 3211615)) (node (lf 3422871587) (lf 7896134315035445444742) (lf 1071983720075411622) (lf 138548666662936)))) (node (node (node (node (lf 1204357) (lf 12080144436) (lf 1204357) (lf 1204357)) (lf 11611185315) (lf 8560226109437932765320) (lf 8255299691)) (node (node (lf 9961593105864873607174) (lf 13422420040) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 486415151055323148) (lf 1761491) (lf 130857454665904)) (node (lf 47832447000599) (lf 29140413874196) (lf 1810525) (lf 3326211)) (node (lf 6375596059) (lf 864796144030826654) (lf 6778806307) (lf 11543830572))) (node (node (node (lf 2508919334607006007301) (lf 12214460470) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 56628540137507) (lf 1794243) (lf 68726792478765)) (node (node (lf 3288604689) (lf 16912449615) (lf 3288604689) (lf 3288604689)) (lf 11879702699) (lf 120960776290452) (lf 2056315)) (node (lf 7895918115861830975622) (lf 100617327796375) (lf 1826911) (lf 3178789)) (node (lf 35736342749209) (lf 565315) (lf 486445941139456036) (lf 1105999))) (node (node (node (lf 1122439) (lf 15301640250) (lf 1122439) (lf 1122439)) (lf 15637815463) (lf 15906480325) (lf 15906480301)) (node (node (lf 5570207763) (lf 138553901154406) (lf 5570207763) (lf 5570207763)) (lf 12953460911) (lf 972895731106496662) (lf 68727664902236)) (node (lf 119307280507017) (lf 16980123829) (lf 140202833862871) (lf 3162443)) (node (lf 106113677861009) (lf 15369576645) (lf 495453140528414758) (lf 100065759117336))) (node (node (node (lf 13490069641) (lf 13423370312) (lf 13490069641) (lf 13490069641)) (lf 129204361715875) (lf 53331750395977) (lf 17114718383)) (node (lf 29138736029701) (lf 3959873587) (lf 6241869907) (lf 140204578824383)) (node (lf 14631026843) (lf 34638576148527) (lf 123710025212065) (lf 3342687)) (node (lf 15235063971) (lf 44535120453701) (lf 7047274569) (lf 11543199788)))) (node (node (node (node (lf 1335431) (lf 13893009460) (lf 1335431) (lf 1335431)) (lf 125906229436579) (lf 647245) (lf 15906726115)) (node (node (lf 1695889) (lf 125357748158536) (lf 1695889) (lf 1695889)) (lf 15906218149) (lf 14430134419) (lf 1007667)) (node (lf 84023517438318590189256710) (lf 12148056213) (lf 68725987057741) (lf 3227913)) (node (lf 10805829787) (lf 35738356162593) (lf 15772459235) (lf 12214919222))) (node (node (node (lf 10000375941) (lf 125356540198966) (lf 10000375941) (lf 10000375941)) (lf 11745419427) (lf 1679437) (lf 68726792233005)) (node (node (lf 10805715085) (lf 123159664394326) (lf 10805715085) (lf 10805715085)) (lf 12819226795) (lf 1761367) (lf 8389615675)) (node (lf 18143619768341) (lf 104465887019158) (lf 69825498701911) (lf 3326247)) (node (lf 4362346521) (lf 1614019) (lf 128108474179749) (lf 15033171975))) (node (node (node (lf 1122313) (lf 12885450816) (lf 1122313) (lf 1122313)) (lf 96768164659336) (lf 15906480269) (lf 139104127393965)) (node (lf 10134659219) (lf 1450157) (lf 14564384969) (lf 8389492828)) (node (lf 720660063086346376) (lf 16913006764) (lf 140202699579551) (lf 3342667)) (node (lf 864779649745617040) (lf 13758931077) (lf 131407277777063) (lf 13087473688))) (node (node (node (lf 3020005381) (lf 14362001475) (lf 3020005381) (lf 3020005381)) (lf 128654404575394) (lf 12396644407632502292496) (lf 9372022478413690945710)) (node (lf 10268876947) (lf 3959840787) (lf 6376087579) (lf 140204511707326)) (node (lf 17593931038732) (lf 69823216705567) (lf 123709890961617) (lf 3211631)) (node (lf 12013887651) (lf 468418346611163144) (lf 15638257893) (lf 109962706092076)))) (node (node (node (node (lf 873787397950718084) (lf 126455917625396) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148056197) (lf 876635) (lf 16846282987)) (node (node (lf 1695903) (lf 14362001487) (lf 1695903) (lf 1695903)) (lf 3288719403) (lf 14832787653) (lf 67076786634802)) (node (lf 118207768879251) (lf 30239992635415) (lf 15101305051) (lf 3244303)) (node (lf 10671579287) (lf 35738289045536) (lf 15772442787) (lf 12886007872))) (node (node (node (lf 13221666949) (lf 12885426234) (lf 13221666949) (lf 13221666949)) (lf 15503581351) (lf 6241755205) (lf 15906726061)) (node (node (lf 11879587985) (lf 139652339056726) (lf 11879587985) (lf 11879587985)) (lf 16040583343) (lf 47834259308566) (lf 8255266875)) (node (lf 13745371906056) (lf 34638576050203) (lf 52232909938719) (lf 3244337)) (node (lf 6510092321) (lf 1613893) (lf 1044961022799544484) (lf 15435874311))) (node (node (node (lf 9740205138888510980100) (lf 13893107776) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 127555161342088) (lf 647239) (lf 69826438291503)) (node (lf 12013756563) (lf 1581233) (lf 119311441666201) (lf 2089087)) (node (lf 972865490711134344) (lf 35738356244527) (lf 1843297) (lf 3195219)) (node (lf 2617548835) (lf 56630687899719) (lf 1071984270166999238) (lf 117657945423896))) (node (node (node (lf 94567664820356) (lf 15301640259) (lf 94567664820356) (lf 94567664820356)) (lf 26941055131661) (lf 15101206729) (lf 16040927409)) (node (lf 12147957909) (lf 12282388643) (lf 16846135515) (lf 3162371)) (node (lf 50579682525196) (lf 96114251522628260181950494) (lf 8302034753247350751392) (lf 3309935)) (node (lf 29140078338083) (lf 110514274869385) (lf 15638241481) (lf 123156845821996))))) (node (node (node (node (node (lf 548899) (lf 100067638165556) (lf 548899) (lf 548899)) (lf 55528357404677) (lf 119310502109321) (lf 7449976939)) (node (node (lf 647185) (lf 16913031292) (lf 647185) (lf 647185)) (lf 59926672416805) (lf 6107619411) (lf 130857723297968)) (node (lf 47830433718291) (lf 3557179428) (lf 14698569883) (lf 3260675)) (node (lf 6375612447) (lf 140200686117023) (lf 1859683) (lf 10200743943))) (node (node (node (lf 2483200005) (lf 12214362166) (lf 2483200005) (lf 2483200005)) (lf 125906229436549) (lf 1925325) (lf 1941613)) (node (node (lf 2214731785) (lf 15302516836) (lf 2214731785) (lf 2214731785)) (lf 4228243495) (lf 14564237461) (lf 1859763)) (node (lf 118209782145171) (lf 34088551759894) (lf 139103322218701) (lf 3211543)) (node (lf 1318945) (lf 12953460897) (lf 59930162520101) (lf 13422362631))) (node (node (node (lf 188423) (lf 1695802) (lf 188423) (lf 188423)) (lf 11208532105) (lf 14832771277) (lf 15906676909)) (node (node (lf 1543675923) (lf 126459138850916) (lf 1543675923) (lf 1543675923)) (lf 1369121227842879504) (lf 122609976631447) (lf 17114816747)) (node (lf 119307280507029) (lf 549471593488007194) (lf 123710025195735) (lf 3178821)) (node (lf 106113677910169) (lf 11953832472922519257092) (lf 61029808365607) (lf 17046757502))) (node (node (node (lf 13490004101) (lf 138551351017536) (lf 13490004101) (lf 13490004101)) (lf 58827831877675) (lf 1827023) (lf 16040943791)) (node (lf 3556941843) (lf 3959857203) (lf 1008925627905540248) (lf 69827176415294)) (node (lf 6107389979) (lf 69823350956087) (lf 53332488618016) (lf 3244383)) (node (lf 6644097059) (lf 8486430125394151096454) (lf 1908841) (lf 139648178307096)))) (node (node (node (node (lf 1335429) (lf 13087703092) (lf 1335429) (lf 1335429)) (lf 12148056227) (lf 8560262138234951729288) (lf 7449960491)) (node (node (lf 1187975) (lf 13893173320) (lf 1187975) (lf 1187975)) (lf 11611234469) (lf 1794259) (lf 129757943038128)) (node (lf 47832446984211) (lf 3557064724) (lf 68725987057755) (lf 3350935)) (node (lf 4228112407) (lf 1144019871287591070) (lf 7181492323) (lf 12080021511))) (node (node (node (lf 10000343173) (lf 13893025846) (lf 10000343173) (lf 10000343173)) (lf 56628540203047) (lf 1925315) (lf 68726792429645)) (node (node (lf 5436088337) (lf 16913129596) (lf 5436088337) (lf 5436088337)) (lf 12819243183) (lf 118761350267028) (lf 8523849851)) (node (lf 7896026205551489900678) (lf 105015642742935) (lf 53332690034775) (lf 3211559)) (node (lf 53328528793625) (lf 581699) (lf 468429893160960036) (lf 1695879))) (node (node (node (lf 1237127) (lf 15435874362) (lf 1237127) (lf 1237127)) (lf 11879620745) (lf 13758931085) (lf 139104127590605)) (node (node (lf 5570224147) (lf 139653412798566) (lf 5570224147) (lf 5570224147)) (lf 1450159) (lf 999917878962077846) (lf 8389607532)) (node (lf 88520954912905) (lf 16980123821) (lf 123710025162911) (lf 3195211)) (node (lf 123705863905425) (lf 13490495621) (lf 468430992672604198) (lf 10201022488))) (node (node (node (lf 13490135177) (lf 1695811) (lf 13490135177) (lf 13490135177)) (lf 95669055742114) (lf 53331750395921) (lf 140203773485287)) (node (lf 3556941829) (lf 3691405347) (lf 8255152219) (lf 140204578693311)) (node (lf 2214813717) (lf 34638576148511) (lf 123710025179345) (lf 3178861)) (node (lf 11476983971) (lf 40136939708425) (lf 7047258185) (lf 105564659515436)))) (node (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (lf 12148121765) (lf 630851) (lf 16846266603)) (node (node (lf 1302663) (lf 126457259802696) (lf 1302663) (lf 1302663)) (lf 15906218125) (lf 14698569875) (lf 811091)) (node (lf 84023517546408279781031942) (lf 99517749035156) (lf 6510321741) (lf 3293449)) (node (lf 10805829783) (lf 35738289045536) (lf 15369789603) (lf 475143))) (node (node (node (lf 11074117765) (lf 126456051843126) (lf 11074117765) (lf 11074117765)) (lf 12282290339) (lf 5436448837) (lf 13429720636300764741676)) (node (node (lf 10805715081) (lf 125358687682646) (lf 10805715081) (lf 10805715081)) (lf 16040452267) (lf 52232641470487) (lf 8523833451)) (node (lf 18143619751945) (lf 100617260679318) (lf 53332690001951) (lf 3195179)) (node (lf 6509830169) (lf 1630403) (lf 130307497435301) (lf 15033491552))) (node (node (node (lf 40133852209157) (lf 13087801408) (lf 40133852209157) (lf 40133852209157)) (lf 127555161342116) (lf 8707854109071898083468) (lf 9298226494919463764140)) (node (lf 10403094675) (lf 12953460909) (lf 14564384921) (lf 16980599021)) (node (lf 7969714099905612644488) (lf 16912908460) (lf 8265145767599913156766) (lf 3178833)) (node (lf 1008894837821472912) (lf 15369543813) (lf 128108608413863) (lf 109961363914776))) (node (node (node (lf 5167751181) (lf 14362894422) (lf 5167751181) (lf 5167751181)) (lf 128654538793122) (lf 14027432137) (lf 16040960233)) (node (lf 12147925139) (lf 12282405043) (lf 6107586587) (lf 140204511576254)) (node (lf 50579682574356) (lf 69823216672815) (lf 123709890961569) (lf 3244399)) (node (lf 15235113123) (lf 468418346611146760) (lf 15638257865) (lf 11543371820)))) (node (node (node (node (lf 1089541) (lf 138550545711156) (lf 1089541) (lf 1089541)) (lf 15369412773) (lf 12175328519692063703106) (lf 16040943787)) (node (node (lf 1695919) (lf 14362992726) (lf 1695919) (lf 1695919)) (lf 3288719399) (lf 14832787605) (lf 2056419)) (node (lf 100615985504407) (lf 34638307581975) (lf 139103322218715) (lf 3260687)) (node (lf 12819095707) (lf 35738289045536) (lf 8634112179769926238370) (lf 548871))) (node (node (node (lf 13221798021) (lf 548922) (lf 13221798021) (lf 13221798021)) (lf 15503646887) (lf 7315497029) (lf 139104127639781)) (node (node (lf 14027071633) (lf 125359358771296) (lf 14027071633) (lf 14027071633)) (lf 8781505959783715651750) (lf 51682885550102) (lf 8255135803)) (node (lf 17593863946248) (lf 279255615845777434) (lf 69825364418591) (lf 3309873)) (node (lf 35736342700049) (lf 55530505183301) (lf 1062975421309026468) (lf 15436144742))) (node (node (node (lf 84122371432581) (lf 117660629778496) (lf 84122371432581) (lf 84122371432581)) (lf 127555161325704) (lf 778319) (lf 13503516619794991923246)) (node (lf 7748434236364146507923) (lf 1450129) (lf 15101272265) (lf 69827243663423)) (node (lf 972865490711117960) (lf 35738356244511) (lf 53332622934096) (lf 3227987)) (node (lf 2885984291) (lf 98530627489893313900199942) (lf 1071984270166999206) (lf 123155503644696))) (node (node (node (lf 112159850864772) (lf 15302418532) (lf 112159850864772) (lf 112159850864772)) (lf 59926672416811) (lf 14027399313) (lf 16040730801)) (node (lf 12147925125) (lf 12282388627) (lf 14832853147) (lf 3187075)) (node (lf 1302559) (lf 106115691372719) (lf 1013431976714764448) (lf 3342703)) (node (lf 55528357404707) (lf 119311039013063) (lf 1908965) (lf 125355869110316))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 12080070708) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894275589) (lf 119311039013001) (lf 7315742819)) (node (node (lf 647199) (lf 17046683715) (lf 647199) (lf 647199)) (lf 59926672416781) (lf 5839151123) (lf 1071986469257216176)) (node (lf 30238650343447) (lf 3557179412) (lf 16846119067) (lf 3285391)) (node (lf 2080595991) (lf 140200551833775) (lf 6913040483) (lf 10201653272))) (node (node (node (lf 4630683653) (lf 13087719478) (lf 4630683653) (lf 4630683653)) (lf 8412526040113556504708) (lf 1794255) (lf 68726792478821)) (node (node (lf 3288473609) (lf 15435874383) (lf 3288473609) (lf 3288473609)) (lf 7449468967) (lf 14832672917) (lf 1728691)) (node (lf 118209782210711) (lf 105015642841255) (lf 16980353229) (lf 3277079)) (node (lf 2214846489) (lf 106115624206496) (lf 55531981545509) (lf 13422878792))) (node (node (node (lf 319495) (lf 14362001466) (lf 319495) (lf 319495)) (lf 15637733541) (lf 15906513101) (lf 16980484301)) (node (node (lf 1812111379) (lf 138553766936676) (lf 1812111379) (lf 1812111379)) (lf 11879702701) (lf 999917878962176198) (lf 17114816731)) (node (lf 88520954929289) (lf 4501284809600976371738) (lf 140202833862875) (lf 3227973)) (node (lf 123705863954585) (lf 13758963909) (lf 61029808136231) (lf 94568200896536))) (node (node (node (lf 10268844169) (lf 139650862661696) (lf 10268844169) (lf 10268844169)) (lf 10994736874783114616866) (lf 1958095) (lf 17114718439)) (node (lf 1677893637) (lf 3557187619) (lf 1794139) (lf 69826371108926)) (node (lf 10404369013426501148690) (lf 69823350956079) (lf 123710025212121) (lf 3277151)) (node (lf 3615787041520735256611) (lf 8486466157489704943750) (lf 7047274597) (lf 98967589650476)))) (node (node (node (node (lf 1597573) (lf 109963242962996) (lf 1597573) (lf 1597573)) (lf 15369281699) (lf 8560262142083443769480) (lf 4501501009324950700074)) (node (node (lf 1302673) (lf 117661166649416) (lf 1302673) (lf 1302673)) (lf 15906218155) (lf 1728659) (lf 1007715)) (node (lf 47832447049751) (lf 12148170917) (lf 6510321755) (lf 3178761)) (node (lf 6375596055) (lf 1144019320927797406) (lf 6913024035) (lf 12080701492))) (node (node (node (lf 11074084997) (lf 117659958689846) (lf 11074084997) (lf 11074084997)) (lf 10846928735012479320070) (lf 1925339) (lf 68726792429613)) (node (node (lf 5436219409) (lf 17046683727) (lf 5436219409) (lf 5436219409)) (lf 16040468655) (lf 120960373522580) (lf 8389615723)) (node (lf 7896026205551422750854) (lf 855784546461073558) (lf 69825498701915) (lf 3227943)) (node (lf 53330676293663) (lf 680003) (lf 486444291670442020) (lf 14362001415))) (node (node (node (lf 1368199) (lf 16912449594) (lf 1368199) (lf 1368199)) (lf 15637815461) (lf 15906611405) (lf 139104127590573)) (node (node (lf 5570256915) (lf 139654889193596) (lf 5570256915) (lf 5570256915)) (lf 12953460911) (lf 999917328870719638) (lf 8389607516)) (node (lf 119307280490633) (lf 16980025517) (lf 140202833862815) (lf 3244363)) (node (lf 123708011454617) (lf 125907571875973) (lf 495453140528185382) (lf 105563317338136))) (node (node (node (lf 7379382255801213173892) (lf 1597519) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053937981860438178) (lf 53331750363153) (lf 140203773485231)) (node (lf 10182836929063844724740) (lf 3691405331) (lf 6241869851) (lf 140203773386943)) (node (lf 6241345557) (lf 69823216705591) (lf 123710025179297) (lf 3244397)) (node (lf 12013854883) (lf 468418346611163204) (lf 15638257893) (lf 11543273516)))) (node (node (node (node (lf 1597587) (lf 123157382692916) (lf 1597587) (lf 1597587)) (lf 11611185285) (lf 745551) (lf 15906726059)) (node (node (lf 1433735) (lf 138551887888456) (lf 1433735) (lf 1433735)) (lf 8707655931444491223180) (lf 14832836819) (lf 811059)) (node (lf 87421443301523) (lf 1499191) (lf 8389402717) (lf 3162383)) (node (lf 12819112095) (lf 4362584112) (lf 15772475619) (lf 1105978))) (node (node (node (lf 13221601413) (lf 138550679928886) (lf 13221601413) (lf 13221601413)) (lf 15503515811) (lf 6241787981) (lf 15906726117)) (node (node (lf 11879456905) (lf 126458199326806) (lf 11879456905) (lf 11879456905)) (lf 12819226791) (lf 51682885648454) (lf 8523833435)) (node (lf 144128933447761928) (lf 104465886920854) (lf 69825498701855) (lf 3309867)) (node (lf 4362346513) (lf 1728707) (lf 1062977070778040516) (lf 15301640199))) (node (node (node (lf 40133852274697) (lf 109964048269376) (lf 40133852274697) (lf 40133852274697)) (lf 1044931881714614408) (lf 1695823) (lf 1957999)) (node (lf 12013707411) (lf 11879686289) (lf 123709622509769) (lf 16980484317)) (node (lf 972865490711134356) (lf 1564735) (lf 9371954918371161129118) (lf 3211601)) (node (lf 1008911880453079184) (lf 8412634141899923931268) (lf 131407143526599) (lf 10201194520))) (node (node (node (lf 95117487743109) (lf 15033172035) (lf 95117487743109) (lf 95117487743109)) (lf 1417261) (lf 15101206733) (lf 16040960209)) (node (lf 99516071190661) (lf 12148170915) (lf 14967087323) (lf 140203706269886)) (node (lf 50579682574348) (lf 96111964126363120197550110) (lf 123709622460577) (lf 3260783)) (node (lf 8338730055520019054755) (lf 114912455614661) (lf 1908967) (lf 13892943916)))) (node (node (node (node (lf 1409359877) (lf 139650057355316) (lf 1409359877) (lf 1409359877)) (lf 15369281669) (lf 1695949) (lf 15772442795)) (node (node (lf 927837191354318982) (lf 15033172047) (lf 927837191354318982) (lf 927837191354318982)) (lf 4228259887) (lf 14161584277) (lf 2056403)) (node (lf 118208171548823) (lf 34088551858214) (lf 16980353243) (lf 3293455)) (node (lf 12819095703) (lf 4362469408) (lf 1876069) (lf 1597447))) (node (node (node (lf 7231862348606289805445) (lf 1597498) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 127005875298467) (lf 7315628109) (lf 130307900350637)) (node (node (lf 14027202705) (lf 126458870415456) (lf 14027202705) (lf 14027202705)) (lf 1450033) (lf 122610110881991) (lf 17114833147)) (node (lf 17593863929864) (lf 549473243359494186) (lf 105784551419033653416149022) (lf 3326257)) (node (lf 53328528744465) (lf 42336097181701) (lf 1062977070777794724) (lf 16912449543))) (node (node (node (lf 9731907717) (lf 123158187999296) (lf 9731907717) (lf 9731907717)) (lf 1400875) (lf 909391) (lf 13503584176538449985582)) (node (lf 1220629) (lf 12953460881) (lf 15101272217) (lf 69826438225983)) (node (lf 1269787) (lf 69823350956091) (lf 436900847076114464) (lf 3277139)) (node (lf 6644080675) (lf 98531217785703672605851654) (lf 1044962122311188646) (lf 125354526933016))) (node (node (node (lf 112161729912964) (lf 15435874371) (lf 112161729912964) (lf 112161729912964)) (lf 24741897609229) (lf 15101206673) (lf 15906709713)) (node (lf 810731505810817156) (lf 819754100241744018) (lf 14967070931) (lf 3195139)) (node (lf 2214846491) (lf 106115691372703) (lf 1013431976714698912) (lf 3252619)) (node (lf 55528894275619) (lf 114912455614601) (lf 15638241481) (lf 126455380754476))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1582468c3cb0951 0xc82469c50f0a5a 0xd8c46ac4b90d32 0x12ea46bc10f0a6a) (w 0x10b400d48d98216 0x17dc11e825a885b 0x83410d801a91b7 0x1b14363843091bb)) (q (w 0x238628b855c91bf 0xb1438b87810e71 0xb4c34248e38116 0x239e35986cc91cb) (w 0x1c2e003870d0e15 0x23a623f82dd0d15 0x902475c2bf072d 0x23b612d825d03d2))) (q (q (w 0x1b62477c6250d99 0x37c18a48f18a46 0x1c043bf874e91e7 0xe2a47ac007083a) (w 0xe6247bc08f0122 0x23ee1ab88f98376 0xc8247ec2e30611 0x149c21848ff8202)) (q (w 0xb8c18349018a3e 0x241617283049207 0x1c380c7030e01 0x1bfc3c187188e07) (w 0x584483c0070116 0x5ec0ba807302c6 0x242e0f5859c9213 0xb7412e80b90d19)))) (q (q (q (w 0x243e10e890d8bfa 0xe62488c35911f1 0x11fc2bf49138366 0x245e10e8314922b) (w 0xc1a48cc1c10731 0x18bc2d5491b85ca 0x247e32285b8923b 0x248632282210b71)) (q (w 0xb6c04f806711d9 0xb6c12a48ed870a 0x7240e8809e9247 0x249e1698254924b) (w 0x902494c22904ad 0x80c182492b83da 0x24be0fc8304925b 0x1c82498c5170ac1))) (q (q (w 0x1b4a386c08b0e1a 0x24ce31287218a16 0x16c38b87810e1d 0x6cc1cf49358116) (w 0x24e6029813c926f 0x24ee16d81c5074d 0x27a476c38111d9 0x7e412e493d839a)) (q (w 0x123c255493f860a 0x122c263494181e6 0x251624686a89287 0x1b824a3c48b0991) (w 0x14cc2b049498a56 0x66c06c81289297 0x16442f985dc81b3 0x253e2fe85b8929b))))) (q (q (q (q (w 0x132a4a8c1bb0ac1 0xd941cb49538916 0x255e29184aa92ab 0x126635184990b75) (w 0xcc419a819f0255 0x256e3c1874c92b3 0x2576045841d0e32 0x1a2a4afc36f0dc9)) (q (w 0x13840ac496185b6 0x17f4449496381f6 0x259e2fd881892cb 0x22f24b4c2db0d09) (w 0x6a4b5c861039e 0x23724b6c83f0f2e 0x37246ec86b0f4e 0x3cc00d496f891e))) (q (q (w 0x25ce35184a892e3 0x25d62c385e70b59 0x1ff24bbc47b081d 0x1e0c39a4979842a) (w 0x138407981588e6b 0xb4c16d87ec92f7 0x25fe07a896e92fb 0x12b24c0c47b0d19)) (q (w 0x25c6351859512e2 0x89a4c1c48d0955 0x261612e825b03d2 0x96a4c3c2cb013d) (w 0x27a4c4c2cb0472 0x2636156898b832e 0xcbe11a82fb065d 0x8e44c7c37d066d)))) (q (q (q (w 0x264e171831e9323 0x6c1d983b50819 0x265e1c086f2932b 0xcd24ccc23504a5) (w 0x16ea4cdc23505f6 0x25d4430499d8796 0x268635986ce933f 0x1ab44d1c62f0d99)) (q (w 0x269e1f084ca934b 0x1b624d4c6670de5 0x19ac04f49ab8d7e 0x26be11e8258935b) (w 0x26c622584490db1 0x9724d9c3890665 0x74a4dac21505a6 0x15e42c189b78332))) (q (q (w 0xb4c324868c9373 0x26f632085b89377 0x16da4dfc64f0b71 0x83c12c49c18b22) (w 0xb4c10c825c9387 0x271e166825a938b 0xcd24e4c239013d 0x7a412e49cb846a)) (q (w 0xe1404f49cd84b6 0x138c2c149cf8706 0x1b0c21849d188f6 0x1a8c25549d38d82) (w 0x275e29986e493ab 0x219a4ecc0a7073d 0x152c37a49db86de 0x277e172830a93bb)))))) (q (q (q (q (q (w 0x16e24f0c74d0839 0xf2c2db49e38b2a 0x279e16d825c93cb 0x1b824f4c6930d9d) (w 0xdbc19049eb8cb2 0xae4157825a93db 0x19ac166868a93df 0x27ce34986e493e3)) (q (w 0xfba4fac6b9067d 0x16a24fbc3f10152 0x8ba4fcc6050c12 0x6740b449fb83b6) (w 0x27fe35686cc93fb 0x28061f385f907c5 0x16aa501c7830dfd 0x1d2c20e4a058b0e))) (q (q (w 0xabc04f46fd8dfa 0x11f404f4a078176 0x261e16f89869413 0x26a2505c6010d19) (w 0x1a7437949a98d7e 0x199c11e85dc941b 0x18c1e6840c941f 0x284e07c84ac9423)) (q (w 0x18dc50ac5930b6d 0x2866166809e942f 0xe6250dc48d0951 0x73c2c14a1d834a) (w 0x151424884c6943f 0x19842cb85da9443 0x289631c86829447 0x26b60e481d11359)))) (q (q (q (w 0x9b2512c6631449 0x16e411b823b0432 0x19b431e85dd0c46 0x16ea513c6bf0b22) (w 0x16ea514c21f07aa 0x28ae2c883cb0be2 0x12a2516c48d095d 0x2ec04f4a2f87a2)) (q (w 0x1de43a04a318332 0x22c1bd87418e3a 0x72c16c83a686f7 0x28d628f8a2c9467) (w 0x28de2d5868f0d99 0x28e602280470645 0xcd251dc5f304a9 0x71c49e4a3d8242))) (q (q (w 0x28fe0808138927b 0x9d2520c3cf0b75 0x173213ac2b103da 0x1c1c3a84a438452) (w 0x8d41984707883a 0x291608c801a8ea3 0x1a32523c14704a5 0x6941cf4a4985b6)) (q (w 0x293609083329497 0xcc2527c5f30b71 0x14ac2af4a5186ae 0x295609084ca94a7) (w 0x233252bc5870b51 0x1d3c20e4a598bee 0x296e0ce816a8e9f 0xe7a52ec1250669))))) (q (q (q (q (w 0x8f41984a5f8376 0xd5c1ac883914c3 0xaac1384a638d42 0x299e1ac831e94cb) (w 0x8d441c8a6985d6 0x46c06e4a6b8452 0xd64198883894db 0x12a2537c6a106ae)) (q (w 0x137c538c5830886 0x1a7c5384a738d3e 0x29d6074830694e3 0x29e640f8a7785ca) (w 0x29ee35f88510696 0x1afc53d81b310cd 0x29f6101890494f7 0xd5c1d34a7f903e))) (q (q (w 0xd3449688029503 0x1a7c25783d11192 0x29cc46181bb10ce 0x274c1728901034a) (w 0x1b0442888891162 0x2a0e35f8a7b0fca 0x2a0c542c0df1235 0x207a541c6bf10a2)) (q (w 0x6ec4338a830696 0x29ec3f28a731186 0x222448089d3034a 0x29ce35f88b10d82) (w 0x25d44668a630731 0x2144350831503f2 0x12bc1e888c90776 0x222448080fb13a6)))) (q (q (q (w 0x1afc34f88b10d82 0x1afc539834b10ce 0xccc5358a4494c7 0xd5c1ac88390662) (w 0x1a7c25783d30732 0x29163e288890d42 0x291453dc0df060d 0x29ec2574a4585ca)) (q (w 0x29cc4808a449507 0x22c44e98a63103e 0x1afc36088511112 0x2a1e2c385c8948b) (w 0x200c4288a6314fd 0x1afc5228867069a 0xf4454284ae948b 0x298c40f8a451192))) (q (q (w 0x24044e988510d3e 0x1afc45886c11112 0xc4c482881e948b 0xf4425785bd03f2) (w 0x29dc4284a638c9a 0x1afc52287e514ff 0x19cc15c8a6e9513 0x1a3434485f70732)) (q (w 0xd2c4338a5f057e 0x2144360844b0886 0x29cc44488b113a6 0x2a2e35f8a89103e) (w 0x219c5358a6f0731 0x6c53988510696 0x2a2c25780fd01ea 0x1a7c45886c11202))))))) (q (q (q (q (q (q (w 0x1f144448a89103e 0x1c640454a6f8d7e 0x20e453583348e33 0x4e400d81010216) (w 0x1a8406f80f501fa 0x1a32535c7c51112 0x23342fb85df0486 0xc5434e81f912ea)) (q (w 0x29ac25783bb0d42 0x137426888bb07c6 0x240442887c50d3e 0x219c23b8a730d82) (w 0x191c52287e50696 0x230c44488b113a6 0x19ca535c6bf14de 0x1a3434481f70ba6))) (q (q (w 0x24405d801b04e2 0x26e41e980f50626 0x29ac25484ab14e2 0x191c23b834b069e) (w 0x1f14350869f0d3a 0x1b04444890113a6 0x29bc4618a451162 0x1f944288a790d7e)) (q (w 0x23222e9c6bf148a 0x1a7c34e85d314c6 0x222448089d310a2 0x174e35f88b10d82) (w 0x1732480c3591225 0x42c19049d387b6 0x298e11a8958948b 0x29ae0838103120d)))) (q (q (q (w 0x23d2537c2e30609 0x1b42539c58d0b1e 0x1a9c2564a798d26 0xd5c19c4a89862a) (w 0x2a361ac83989517 0x262a547c6b31345 0x262e19a8333056e 0x12aa548c51f0a11)) (q (w 0xc8a549c48b09a6 0x18443454a9585c6 0x1d4e3a9841c952f 0x1acc54cc5170d9d) (w 0xb40a6806e9537 0x12442ab414d816a 0x1b6254ec4cb099a 0x16643544a9f8c8e))) (q (q (w 0x2a8e33385da9543 0x12ea389c77f0e25 0x1b412d4aa58202 0x1d1e3bf8746954f) (w 0x2aa63c086fb000d 0x12da555c6ad0dc9 0x96a556c4850a5a 0x2ac616e8aaf80d6)) (q (w 0x9ba559c21f0b71 0x164c339426f8c3a 0x14ac264461d8b22 0x27a41834ab58202) (w 0x20fe41f88de956f 0x2a8a46fc797013d 0x1ab43674ab98b22 0x2af62fd85b69577))))) (q (q (q (q (w 0x177255fc9e90609 0x1a2a560c23b0ce2 0x1f7a561c46708c2 0x19c0604ac58406) (w 0x2b261ed84ba958f 0x2b2e1c38389013d 0x2b361d983b50811 0x27a53cca790609)) (q (w 0x2522567c37f06fa 0x13dc2634ad18cae 0x184421844f989f2 0x2b4e345868d089e) (w 0x54a56ac2390661 0x4744e44ad78232 0x2aea4e4c3330662 0xc42dd4ad98a16))) (q (q (w 0x2b7608d84c895b7 0x103a47fc35711fd 0x18ec3444adf80a6 0x199c3454ae18cc6) (w 0x2b345694ae38bea 0x2b4e3258688959b 0x21244288533108d 0x8a40fc825695cb)) (q (w 0x199c5068aa295cf 0x2bae18e84ba95d3 0x22a38ec7790e39 0xde61bc87418e82) (w 0x1bca576c10102ad 0x8642df4aef8cda 0x37c0aa4af18c8a 0x15741f584b695e7)))) (q (q (q (w 0x14f429c895c95eb 0x2be62fe868c95ef 0x1aa257dc06702a5 0x11fc3444afd83de) (w 0x19142df4aff85be 0x2c0e4d0883a9603 0x2c16222844f0d11 0x237a583c06d02b9)) (q (w 0x48426648df908a 0x2c2e28589a09613 0x1bd2586c66b0d11 0x1bd2587c4fb09ee) (w 0x49c1994b118d42 0x1144019807e9627 0x2c560338ac702ba 0x19743a687830ee5))) (q (q (w 0x1c04394474d883a 0xb2404f4701800e 0x19f437b4b1785ae 0x11ec26b85789633) (w 0x18d258ec54b1637 0x10743a587810eda 0x1bec3c0872a8e97 0xcca37dc0070412)) (q (w 0x1ab4365476d824a 0x2c8634b85aa963f 0x7da591c69d0bb9 0x2ec4c64b258b2a) (w 0x2c9e32b85ca931b 0x1a594c05f04a5 0x42c42346ff8dfe 0x10744ad87629657)))))) (q (q (q (q (q (w 0xdde3a08376883b 0x1d060038a030e49 0x1c74045495b8226 0x280e1f085da8e3b) (w 0x2102596c54b0af9 0x172a597c84d0bd6 0xe041d34b318b0e 0x36602680d89667)) (q (w 0x9ba0a6c04b0299 0xed41f2426f856a 0xf962338672856b 0xf9a1f1c3b507c5) (w 0x11942aa43e7876a 0x156623285588aab 0x242a2cec3b90b39 0xecc1eb46738772))) (q (q (w 0x155e232855687af 0x24aa120c04f0481 0x134096490b8562 0x4a60268128825b) (w 0x4aa097c04d025d 0x1184240412b809a 0x1be025806e8903 0x281a495c4651461)) (q (w 0x119c30e4a0788ce 0x44e02281128c3b 0x11ca08ac0450229 0x1241ee447388b2) (w 0xf7e02483de87bb 0x16a02cc04300b1 0xeac1e2405b8086 0x150622e8540878b)))) (q (q (q (w 0x150a29fc45d0a7d 0x117c32e454388ba 0x11c622c84708cbb 0x122232fc45f0cbd) (w 0x11c1184489875e 0x44602281108463 0x2712117c047045d 0xbac4f649c58bfa)) (q (w 0x28061da8a0093db 0x27ea518c5e71409 0x138450849fb8086 0x2a462468a909423) (w 0x2ac24e8c1cf13a1 0x14845384ab18c02 0x24d6021893494e3 0x29ca4b8c3b912e1))) (q (q (w 0x117c3a64a738762 0x29ae0228a6a8e9b 0x1a566cac31599 0x1c2400347058e0a) (w 0x1c2638d808a800f 0x22a38bc7170115 0x1d6c244408b8e3e 0x1c7e3af84888e37)) (q (w 0x12223adc7610911 0x1e043b844898eba 0x1c5e3c087168ebb 0x278237fc7830dfd) (w 0x1e0c38d475f8f06 0x1d263bf87488e37 0x1222397c77f0e5d 0x1de43bb44898efe))))) (q (q (q (q (w 0x1c163bc87048ec3 0x1d6238ac7690e29 0x1da400347598ed2 0x22e3b4808a800f) (w 0x1cca391c7430e45 0x1d0c39f47338e86 0xee61dc801a8e7f 0x6a1d9c3b30035)) (q (w 0xedc00d44218842 0xea61d4801a876f 0x6a1dac3b50035 0x1e7c00d442b8856) (w 0x1da6437801a8e87 0x6a3b8c8710035 0x1fc400d477790d6 0x1dfe444801a8ef3))) (q (q (w 0x6a3c0c87d0035 0x21d400d47839102 0x1fc6406801a8f3f 0x6a406c8550035) (w 0x1f4c00d4827904e 0x2156442801a8fa7 0x10c200dc8790035 0x3c2184017802e)) (q (w 0x6600c8430801f 0xf72218c7a30861 0xeb41ef43dd875a 0xf7622d83dc87bf) (w 0x1dc21efc45b07bd 0x118c15a47718f5a 0xf8e23183e2856b 0x242a1f3c46307cd)))) (q (q (q (w 0x1e841d447a3809e 0xed602883b48753 0x1da23a1c0410e85 0x1eb421847698f56) (w 0x1eb62318a008863 0x1dda435c6c31521 0x1e2c3bc47778f4e 0x1dfe3e2877e8ef3)) (q (w 0x1e0a3c0c7b90f01 0x1ec43cf47838f7a 0x1e9e3c787f08f3f 0x209a3f8c79b1019) (w 0x1e1c3e9480d8f26 0x209e3e088548fa7 0x289a00dc7b50035 0xe0c47648558be6))) (q (q (w 0x1d3c316820890df 0x82655487030e56 0x12ba395c03700f9 0xb8c19048718766) (w 0x21e635384ae90eb 0x5740a984d5025d 0x220634f84ac90fb 0x144428c86af0e9d)) (q (w 0x1a6a442c6d30d9a 0x1c1c38f870b0b16 0x222629785330ea6 0x12ba476c05f0181) (w 0x1c0a485c44f0896 0x29b24f0c2e705d2 0x164c3544a0181e6 0xb4416388de944f)))))))) (q (q (q (q (q (q (q (w 0xc1c0808af294db 0x241a548c2e310ea 0x188a579c3a90ed2 0xc8a59ac66d0b2e) (w 0x160a576c22915da 0x1ecc4834b3788fe 0x12aa59cc877113e 0x19b42ed4b3b8d3e)) (q (w 0x9861308906967b 0x25b259fc2650e99 0x1f4a5a0c019002e 0x1de25a1c019002e) (w 0x99a5a2c0170032 0x183439bc0070e6e 0x2d2617b8826968f 0x1fc25a5c6bb067d))) (q (q (w 0x2d3600c8017001e 0x6400b800f0f4d 0x2d4600b8780969f 0x191c5a2c00f1689) (w 0x163c0f34b538fee 0x14dc4ae4b5584c6 0x68c2844b578a5e 0x3c5a04b59833a)) (q (w 0x2d6e2c385cc9683 0x2d76384874907bd 0x2d5e237846b16ad 0x275a5afc2251481) (w 0x5c4064b618d72 0x2d8e4168019001e 0x4ea5b2c0d30255 0x204c5a74b678202)))) (q (q (q (w 0x1ae41af89d6969f 0x11c437e875496d3 0xd9c1b4870888e3 0x114021813a96d7) (w 0x2d3642d8b4c96db 0x4fa5b7c35f1225 0x14ac2844b7180a6 0xf2455e4b7382be)) (q (w 0x2af61b986e48793 0x1b923acc7590e61 0x195c2ee4b7586be 0x1ae429b8abc96ef) (w 0xebc1d8869a957b 0x117c22e86e096f3 0x60c0c286e496f7 0x4563a0811496fb))) (q (q (w 0xe625bfc7630a7d 0x158a5c0c1ab06ba 0x1aa25c1c45908ba 0x4f25c2c3b70772) (w 0xd025c3c0450086 0x1b0c5a14b8985ca 0x4e25a1c7d90d82 0x2e360d68b8b831a)) (q (w 0x2d3a5c7c1c1073d 0x1ff25c8c6c10d86 0x8a42e54b938c82 0x2e5e3208818972b) (w 0x191c00c800f16a1 0x191c5a64b51914a 0x2d463208b509733 0x2d0a5cdc6410db1))))) (q (q (q (q (w 0x1b0c36087d9001e 0x2e7629586e49687 0x640078017104d 0xdb41904b9f915a) (w 0x2e8e17583409743 0x16f25d2c1ab0731 0x6f43844ba78b2a 0x2eae17583209753)) (q (w 0x1aa25d6c057027d 0x1edc4ae4baf8922 0x1e425d8c8a310f6 0xbe44064bb39472) (w 0x77e0ef869a976b 0x2ede3d9887712b9 0x2ee63e1888712b9 0x1b8a1a3c36f068d))) (q (q (w 0x8fc2ee4bbb86de 0x1c0a5dec5f50b32 0x1bc25dfc74f0b16 0x17325e0c6630d8a) (w 0x41c5d04bc38d2a 0xa843a64ba185d6 0x5fe0bf8340978b 0x14fc32e87610ecd)) (q (w 0xd740bf83988ec3 0x6040c7856082ff 0x2f263328688978f 0x1b825dbc89f176d) (w 0xbe43544bcb8cae 0xdac3844bcd892a 0x182434d436d86da 0x2f3e11287788c13)))) (q (q (q (w 0x1b925e8c5330dc1 0x1a8c2564bd386ca 0x2f5e2a5894297ab 0x2f661e58bd50b75) (w 0xb5e16b847915a5 0xbb617682ef0dfd 0x11e63a7853b0e11 0x2b4e17d82fd0765)) (q (w 0x23d25edc12112a5 0xcd25eec485090e 0x1a4c3714bdf85ea 0x22042248b3a97c3) (w 0x2f8e01d83d69103 0x2f9e2548be58956 0x15825f4c1950251 0x28625f5c139156a))) (q (q (w 0xae43794a1985ba 0x6940ae4bed856e 0x6bc1cc4bef81be 0x20da5f9c36317e3) (w 0xeca5fac8210d66 0x13842564bf787aa 0x2fee2fe89bc97f3 0x12aa5fec5d31735)) (q (w 0x16442ef4bff8d4e 0xbe417b8bf69803 0x16fa5fbc3151512 0x6d409c4c038892) (w 0x301e17b8a62980b 0x25b2604c48b0d51 0x1562605c0f901e6 0x195c3784c0d8332)))))) (q (q (q (q (q (w 0x30461ed85c8981f 0x1a3434182af07c9 0x291434c84b8855f 0xf345094c138216) (w 0x305e28f84aa982b 0x3e4256803102b1 0x306e2cb86a89833 0x12dc60ec6950b91)) (q (w 0x308615f8252983f 0x14c1f94c2380a6 0x309e35b895c984b 0x2782614c48b0951) (w 0x1ad46134c2b8782 0x30b621183d6984f 0x2a7435381a31625 0x4a254ec4cd0996))) (q (q (w 0x131c0d08c2f81a6 0x37c2564c318996 0x199c50685e29867 0x2c465888332941b) (w 0x12aa61ac0fb1511 0xf6c1f94c3781be 0x30ee06281109873 0x24c261ec2290b9d)) (q (w 0xf412c4c3f836a 0xe412c4c418062 0xeec2574c43805a 0x7e406f830c988b) (w 0x2e5632b8b94988f 0x2c42624c6270e9d 0xc12588c1950332 0x38c1834b219642)))) (q (q (q (w 0x1c6438486ff13c2 0xc1407589e09897 0x1a3c2d44c4d861a 0x14d4296895c989f) (w 0xd840e1895c98a3 0x314e1cb839f17e6 0x1d3a41fc881107d 0x1b3c366843f0a1a)) (q (w 0x315635886ce9103 0x16541204c578a1a 0x3843814c598b22 0x3176085813c98b7) (w 0x25b262fc6990975 0xc8a630c2f705f2 0x42c1ed84bb0d32 0x4041ec84ca98c7))) (q (q (w 0x4a2632c3230b9a 0x142c6224c678342 0x1434289875e988b 0x31ae3b1854098d3) (w 0x2572636c3db0979 0x2cac09e4c6f8cb2 0x1d3c0ed87029657 0x257431982c498e3)) (q (w 0x1b3c36986af0d62 0x1b32639c7170e72 0xb1463ac6af0c56 0x31cc28685130ea6) (w 0xd8c38687170e72 0x76c182473986c2 0xe9c4d686f698e7 0x31de035840a935b))))) (q (q (q (q (w 0x2c3263cc6010d15 0x26b64d689250ae2 0x2942b14b0d874e 0x68c3794c7b8152) (w 0x31fe3338c7d8de2 0x1b32640c54b0de1 0x17bc55c4c4f989e 0x2b8c63f8a089573)) (q (w 0x320e23d868a9413 0x321633085970bb9 0x321e33085971405 0xd42644c5ef1381) (w 0x80c1624c8b8c92 0x323e0ff8702991b 0x324618286970b59 0x1bfc649c0e5060d))) (q (q (w 0x32560ff820713c2 0x17dc4dd86cd109d 0xc1410185a50fd6 0x161c426868f0d2e) (w 0xc142d28c4e992f 0x11a464b4c998d2e 0x16842d18c98992f 0x103a2d0c68f0d9a)) (q (w 0x24b43f545a380da 0x168442786971376 0x1b412e45a188f6 0x3a40fc87cd1377) (w 0xe7c1838305057e 0x1a5c2d088490376 0x16862c3884d0bf2 0x276264cc5f71545)))) (q (q (q (w 0x1c441fa8059036e 0x3a407685a70dfe 0x17b4183830501ca 0x162c64b85a11082) (w 0x162e3ca883d0d2e 0xb841718a611041 0x16a431286d88b43 0x37c59d84b10776)) (q (w 0x137c29185a1060e 0x6cc3e6839706ae 0x297c424858b073e 0x315410445a78bda) (w 0xe7c44281710c4e 0x20f442180e50e06 0x80c10381ff0f2a 0xc1c1ab85a0992f))) (q (q (w 0x169c4278c97072e 0x237c14c87088b4f 0x47403381a9036e 0xd5c19a82530732) (w 0xb843ca88430b42 0x325e1718821047a 0x4e41cc81011515 0x8f464b87cd0366)) (q (w 0xb8417189e11042 0x2a2e3ca883d060e 0x46417d806112d9 0x8f419b833104a6) (w 0xf8c2fb8ae8992f 0xc8c42881130966 0x325c410836506c6 0x1f3415f81f90f2e))))))) (q (q (q (q (q (q (w 0x213414f823106ae 0x208411e825495d3 0x1c6414e89930bee 0x2ba41cc81a9036e) (w 0x1c1437f87310e4e 0x3940748303000e 0x21342d382bf1516 0x21043ca883d1086)) (q (w 0x169e10381ff03f2 0x2a2e150829d0b95 0x1c2438189e11925 0xe640d481b71516) (w 0x5ec277816695d3 0x20c0db80a302e6 0x1ca439d8c8d0107 0x81c18382e913c2))) (q (q (w 0x2a2c64640a39516 0x12b264dc58b0bda 0xf6c423848b09aa 0x29c1fa83f30776) (w 0x1f3439e8c9b015e 0x37c07280e9000e 0x162c3ca883d0146 0x1e10381ff0bda)) (q (w 0x6a40db83610e11 0x1c0a051c39f072e 0xb8c051830701ca 0x326e39787088147) (w 0x17242e682a9045e 0x20845ed884707b6 0x6dc3e684df0146 0xe7c1cb81a90366)))) (q (q (q (w 0x21243ca883d1086 0x170415a800714be 0x1e5c0ff82070b4e 0x1e42085ed0b16) (w 0x142c29189e9109d 0x1f34051c4df0962 0x16b406f80e90776 0x297c4248305061a)) (q (w 0x1c42085ed0b16 0x2bc0c887088b4f 0x2f6e14f85650ac2 0x3276257869f0db1) (w 0x2f6c2858517109e 0x28c42481bb0732 0x1f3431287951086 0x3a407683bb0e06))) (q (q (w 0x16ac17382e901be 0x20f4182830d0b5a 0x21042f6858b0f2a 0xf12003c5a7000e) (w 0x28e2d685ab087a 0xcd412d811d1431 0x179c426823d00da 0x1f343a280a30bca)) (q (w 0x3a407688211552 0xb8417182e705d2 0x1e5441e8305061a 0xfa42c588450f2e) (w 0x65450c40a3800e 0x8f412d815d02b2 0x5740ca81588b4f 0x328608e815a993f))))) (q (q (q (q (w 0x2e3409f80a71895 0x2e3614f81bb01d2 0xe7c15f860104b9 0x2e343e6806d0376) (w 0x210c0dd8399073e 0x7e40038795107a 0x2e36051820703fe 0x95c4f8893d15d9)) (q (w 0xe7c15f847b0c02 0x3943818709036e 0xd84183885101be 0x210c171836306ca) (w 0x21143cb8795107a 0x302c0ae4ca380da 0x1e5c11c8235127a 0x24f46504c0b908a))) (q (q (w 0x302c12982c714da 0x21143cb8ca31042 0xe5a49ec06d09ba 0x63409b4a6d95d2) (w 0x1c44041805b1896 0x278454586ff0e52 0x6cc183839f05d2 0x29b449e87cd01d2)) (q (w 0x210c2f38b8d1092 0xfa42c58795107a 0x81c0ff81f9000e 0x16e05182030fd6) (w 0x95c0808053026d 0xb8c410823d0672 0x1c2fc81f905c2 0xe7c15f835701d2)))) (q (q (q (w 0x16c42681b30732 0x20e07483070146 0x138449e8a1d1521 0x26bc41082030fd6) (w 0x17e404187cd00da 0x7e402d884d000e 0x162e05181ff040e 0x664333883f0df1)) (q (w 0x28411d8aed11be 0xafc428870904ae 0xe7c1ab836506c2 0x1e544218bf30732) (w 0x6ec4d78821108a 0x394381858b1092 0x2084171830701be 0x1f34270806d135e))) (q (q (w 0x16c42685f90106 0x28c0fc81ff040e 0x1e0038795107a 0x16e33883830de5) (w 0x20e55487450789 0x26a44c383831411 0x265a051c6bf18fe 0x14b457a458b8cc6)) (q (w 0x1ca61a687ea8ce3 0x3a4186883f8406 0x1b6249ec0071076 0x189426f85231676) (w 0xc3434b80df0b56 0xd343f58203060a 0x1f32536c0071076 0x160a49eca6d127a)))))) (q (q (q (q (q (w 0x2d04492851d09ba 0x260433086690c8e 0x213423d82db1906 0x17942f685e71082) (w 0x20ec4228797127a 0x1a4c366493d800e 0x80c31783051303 0x144428c8c4894db)) (q (w 0x27a43818a918d9a 0x394076869305ce 0x2a42574c30d060a 0x2a4634989e913c2) (w 0x1d3c576c51118a9 0x1c0c442862d0c4e 0x81c548830701ca 0x24f44278ae903fe))) (q (q (w 0x24f63ca883d1086 0x236c0fc8a6f1041 0x2a4616d806d04ba 0x145c57ac0e9156d) (w 0x81c0728208971b 0xc14605cab703fe 0x27a435886270c5e 0x20f442186d30d9e)) (q (w 0x24f442485170f2a 0x59e38081669893 0xe9c19b819503a9 0x236c558806d159e) (w 0x1f32380c2db047a 0x20841718a751522 0x179c420884d0e02 0x21143cb85e50bda)))) (q (q (q (w 0x1c0649e80071076 0xb8c548c83f0609 0x1c41d8c49109e 0x48426a895298ab) (w 0xad433888471907 0x20c38183e90e9e 0x1a6417382e901da 0xc14186843d0c52)) (q (w 0x210c1018a3112ea 0x20843cb8795107a 0x170449e884918aa 0x328e08c897a8ce3) (w 0x312442786710e51 0xcda338c0071076 0x2b3c04f8729823a 0x236c652c2d90596))) (q (q (w 0x2084338884d047a 0x2114003883b18aa 0x24bc64b4ca78f2e 0x329c0338acf0b42) (w 0x19c4426823d194a 0x21143cb8c551042 0x59a2d0c0071076 0xba41038bc709e6)) (q (w 0x4e40ba856105ce 0x3a40da8a75061a 0x1e5441e85a10f9a 0x20ea0b3c93d1092) (w 0x31244278007107e 0x18941dd8c9c8b43 0xc342d585ad01be 0x59c28586970b42))))) (q (q (q (q (w 0x2a443808c49109e 0x312442780071076 0x59e2c48bbe800f 0x1686287852f0ac1) (w 0x2c82338c2e31259 0x189c36647018406 0xbfc5c247978d5e 0x20fe00b800f0862)) (q (w 0x24f600b800f01fd 0x35624a80d50a11 0x2eba41fc019107d 0xf842f04a918d8e) (w 0x148c5f34baf8bf2 0x1b825dfc48b09a2 0xf6c29985c90d1e 0x83c1da85de9893))) (q (q (w 0x297262ac591043e 0x1ab454c4a5d85fa 0x95405b8258992f 0x327617d83b4816f) (w 0x329e0ab802d02b5 0x32a617d823f0669 0x32ae2a386c70de9 0x241a4abc4d112ad)) (q (w 0xe4c19f81dd0536 0x1ac12e4cad8386 0x32c60918332995f 0x1bc2659c61107c9) (w 0x27a65ac46708ca 0x32c617e8acf1962 0x1bca29bc5370dc9 0x157265bc3830cd6)))) (q (q (q (w 0x3d41d94cb988d2 0x1d4a65dc4ab0952 0xbf43f84cbd8e7e 0x8744de4cbf85f6) (w 0x83410d877e937b 0x330e225868c9983 0x194662c21f04b9 0x332609189b2998f)) (q (w 0x332e1b3865b0dc5 0xcd2666c1fb0e05 0x2f0c25d4ccf847a 0x123c06984ae9787) (w 0x334e35184ae99a3 0x9723a8c2fb0ea1 0xb4402f8cd5842e 0x298e17d8a6299af))) (q (q (w 0x96a66cc6190d51 0xcc266dc255005e 0x159266ec239070e 0xcd266fc1b50a2e) (w 0xf5a670c04d009e 0x338e25684ab0892 0x3396106821b076d 0x123c67286a70629)) (q (w 0x30860fc8c2099cf 0x1bcc37881a30aa9 0x33ae17e812a99d3 0x1732676c03104a5) (w 0xcc2677c5870456 0x12da678c335033e 0x33ce29989d70d22 0x33d61de83c111e9))))))))) (q (q (q (q (q (q (q (q (w 0x17a44e9c58713a5 0x33e6237856299ef 0x33ee23781c30ac9 0x33f62498125099d) (w 0x183a67fc3d7095d 0x54531460f84ca 0x2d6e2f48b5a94c7 0x34062cc82370bb9)) (q (w 0x17e16c805f04b9 0x962681c6a7098d 0x27a682c0b700de 0x2622683cacf1626) (w 0xf8a684c09100de 0x33844ac43e380a2 0x3424017825492b3 0x34264c482390596))) (q (q (w 0x2852600c5f31801 0x1e9a50ac3cb0bfe 0x2ca2685c2fb05fa 0xb645944d0d842e) (w 0x343e16c8cae9653 0x12ea688c23d1801 0x17a42d54c1d983a 0x5c3bf4d138b0e)) (q (w 0x16b268ac8b10032 0x6268bc3c1040e 0x56a68cc51b0a42 0x346e0478067025e) (w 0x12b268ec10b1809 0x327c0974d1f8796 0xc52691cc191a43 0x349e07b8d258436)))) (q (q (q (w 0x3456458800f1a29 0xe7c1ad81c30e11 0x14415a4d29872e 0xf9e02883e6856b) (w 0x1caa3d6c0510f59 0x21145a0472b889a 0x2d163fb8b449683 0x2cd259ec5971679)) (q (w 0x19245c94b358d8a 0x32263208c889727 0x2d4a643c5f5190d 0x124c5004b538c92) (w 0xf2632183c89403 0x331a527c591149d 0xb446864cc78bfe 0x2d561788b549a1b))) (q (q (w 0x298a588c3891621 0x17cc62a4a638026 0x262e670898a98ab 0x2f725dcc8af1771) (w 0x546034bdd875e 0x20e1d58082980f 0x2bca658c0111961 0x117457b4af38e86)) (q (w 0x11e622e847895ef 0x2d5a628c45d18a1 0xeac67a4b5788ba 0x169e2fb85a699eb) (w 0x22225edcb8317b5 0x119c2f0488988ba 0x1b1c5a04d2b88c6 0x122c4ab4d2d8d8a))))) (q (q (q (q (w 0x301e0098c0692af 0x1b62444cb791111 0x34c62e98d2f8a3e 0x2e7a699cbd50b6d) (w 0x2dda69ac64b0c76 0x18dc5cf4b778452 0xacc1c64d378c86 0x34e6678833103ee)) (q (w 0x34ee31685130da5 0x2d8a56ec49315b9 0x18dc2dc4d3d8c72 0x35060af833c9a7f) (w 0x1b823bdc08b0ef5 0x2ed26a1c6e50552 0x198c37b4bb585ee 0x351e101830c9a8b))) (q (q (w 0x1a22184c2030611 0x2aaa6a4c6370cc6 0x1b326a5c52b06ae 0xb941a283050502) (w 0x1a2c22386848503 0x353e1ea88789a9b 0x12c26a8c6a1196d 0x3b44f04d538886)) (q (w 0x355e1b7831e9aab 0x626acc0e90619 0xb8c5224d5b8ca2 0x356e31f8d5a9abb) (w 0x30ea6afc6ad13ad 0x2aa438747418e82 0x2ad655a86e49877 0x355a6b0c697063d)))) (q (q (q (w 0x17dc6954d5785d6 0x17f416d8ac29a57 0x35961ab83969ac7 0x16aa6b3c2031461) (w 0x17941a588130406 0x1894230846712c2 0x34ac6b4c8a90b0e 0xe5c13c8a309ad7)) (q (w 0x1bdc45886b9067e 0xc5c17583590716 0x27404d846508ce 0xcc26b6c84510b6) (w 0x7e45184d6f871a 0xbd465a8d6e9ae3 0x359c4098d6d105a 0x189404e809b0daa))) (q (q (w 0x26e6b58d2b1152 0x2d4204ec6bf1969 0x26e21384290136 0x1d7c16082c30e31) (w 0x17f410e89229a57 0x1b343598b409ad7 0x35be2138429083e 0x26c4568d738c4a)) (q (w 0xd9418f409b8fee 0xd641cb4d7585c6 0x21141af83969aef 0x35e615f809d1162) (w 0x2dbc3ec4d7b9586 0x274c44e4d7d81ee 0x22c46be877119fa 0x8d418a86d5196a)))))) (q (q (q (q (q (w 0x35b4422882d05ea 0x180412388a9111a 0x118c23285e50bee 0x35ec1c882290c4a) (w 0x20b415f8954908b 0x22a42fb823d1586 0x22c24e9c2031462 0x274c409409d813a)) (q (w 0x167c32a809d108a 0x1fdc3128429083e 0x2d446b78d36813b 0x109c214809d114a) (w 0x35a204dc09b0c4a 0x1a2c45286550bee 0x26c42d82db1ac6 0x10a4230841f08ce))) (q (q (w 0x18944ff409b8fee 0x10a6161895c813b 0x22c2422c0c50645 0x274e35586ad196a) (w 0x109c3248d731a69 0x404267409b8136 0x2b0e26a8942884f 0x216c65ac2db0d11)) (q (w 0x216e04d846108ce 0x1c326b1c5fd1149 0xafc6b24d698386 0x119c34486f71acb) (w 0x119604d846108ca 0x17bc4468c111151 0x181431388a50bf6 0x1fda446c5e50c0e)))) (q (q (q (w 0x17f445282d31346 0x94c0f682969153 0x3d4037807d0ee2 0x85418a80fb01fa) (w 0x229445489a30fee 0x24c20f85fd0c02 0x24e4e982f50136 0x13a45be80ab12b9)) (q (w 0xe6430282a1087e 0x1b9437189ff1576 0x22c4356836512aa 0x21b43d4845708ca) (w 0x216c049882d083f 0x1dc64e986ce8127 0x22863b885171141 0x394452c1ff11e9))) (q (q (w 0x320c44e888d0e96 0x118c22b80e90fb2 0x118e21f886d0f52 0x1b8c37083690a7d) (w 0x1f663a78605111a 0x118c18289e10eca 0x1ab443687a908ae 0x156c13b8aed087e)) (q (w 0x22c44ff841f105a 0x115c3ec441f88ca 0x2bb43b286ad10da 0x1ea420f830713c2) (w 0x27fc21f855b10da 0x358a20fc4651162 0x3b41864457840e 0x1dc4450841f08ae))))) (q (q (q (q (w 0x107e42d80931026 0x107c3fb8a6d1ac5 0x32b2049c0931026 0x941cb8399018e) (w 0x246c1af86b90682 0x107e1728abd120a 0x23e222bc0af12b9 0x35e4344446386ca)) (q (w 0x22b4230809b08ce 0x297a049c85b0126 0x119c3414465857e 0x24e049809b08c2) (w 0xc5204dc1190669 0x40425e446185ea 0x1d9624783b688cf 0x1b4a3b8cd550619))) (q (q (w 0x76c48347a98a32 0x1fde1ed84b68fb3 0x204e07180eb0e15 0x158a416c35f0731) (w 0x12c221bc561086e 0x1914400485b8796 0x134c468486d9726 0x227628086a8911b)) (q (w 0x228605c80bf04b5 0x164462a8a291a09 0x12ac4d88be29153 0xec25548ad8952) (w 0x17cc45448b18952 0x241e62a8a3a9153 0x16be2d783bb0961 0x21ba04fc093013d)))) (q (q (q (w 0x24c492486f8126 0x261e0498986924b 0x2c5a4c5c0931315 0x24c4e449d38126) (w 0x273e04989ce9393 0x263251dc0931595 0x24c567498d8126 0x6604980189597)) (q (w 0x3a00bc093002d 0x24c50c400f8126 0x28e04980a29433 0x2a722d3c0930b4d) (w 0x24c5044a9d8126 0x26b604989ac9413 0x341a567c0931619 0x24c6584b0d8126))) (q (q (w 0x20fe049883e962f 0x329249ec0931279 0x24c68c4be38126 0x24e0498d5a994b) (w 0x7da446c48b1119 0x164448f46218c42 0x23642a1491f8432 0x319e63384c691b3)) (q (w 0x32b6351849b0b79 0x1772658c5271699 0xd5c19b4d078cce 0x312a6aac2291a33) (w 0x8642dd4d5b853e 0x37c09c4d638b22 0x13402783369adb 0x13402884ca9adf))))))) (q (q (q (q (q (q (w 0x191c23a86829ae7 0x2e6631c8b989af3 0x1a0a6bdc0190eed 0x3fa6bec6670bea) (w 0x19442df4d7f81a6 0x16543544d8187a2 0x149c32689aa9b07 0x6400787829b0b)) (q (w 0x641d94d87802e 0x362e2188d89802e 0x6a6c6c3d507a2 0x363e00b800f0032) (w 0x3c00b80190f3d 0x29c62688a709b23 0x160a49ec93d0959 0xed44a14d539aa6))) (q (q (w 0x1344652800f002e 0xbf464e4d938a42 0x365624986a8993b 0x365e293851f1a29) (w 0x27a6cccd8d0b75 0x18942d44d9b8472 0x8f464e8c009b3b 0x36862938d8e9b3f)) (q (w 0x16445148d9f0d51 0xfe42574da38be6 0x1b1451343f98956 0x177c66d8c9c9b4b) (w 0x16f26d3c6a5047a 0x165c2f14da98c7a 0x2c8c6404dab8cda 0x17dc33385e09647)))) (q (q (q (w 0x364e28d8d929903 0x1eb62f187ad0bb9 0x2c8e33385f71645 0x94a5e2c6051789) (w 0x329c0ac898d0072 0x17cc5144dad80c2 0x310c4c681529b5f 0x8f419b83351b4e)) (q (w 0x1740ae4db180c2 0x36ce29586f680bb 0x36326dac3570cae 0x2440eb4db7944e) (w 0x270e11a89c29b73 0x36ee6708a3b1391 0x35f26dec23f0bbd 0x190464483e307ee))) (q (q (w 0x2fc3424d7d9572 0x236a6dfc683017f 0x643c04dc19432 0x188a6e1c00f002e) (w 0x19c04f4dc583e6 0x371e0ab815d023e 0x26fa6e4c0170fa5 0xd5c1cc49bf8432)) (q (w 0x373611d809e9b97 0x1bc26e7c11b02b1 0x23926e8c6c70aa2 0xc467148e58bee) (w 0x27a6eac4ad1ba7 0x16f26ebc1cb038a 0x2bba111c3d50446 0x8f45f14aef8d8a))))) (q (q (q (q (w 0x376e08e89b29bb3 0xcda509c3d51425 0x327419a4ddd847a 0x377e11e8db11802) (w 0xfba6f0c63f0b79 0x378e1dd868708d2 0x372600780191b91 0x13546418ca71939)) (q (w 0x149c6e44de58242 0x1a946d78d9e9bcf 0x320c60c83b49b3f 0x1fea60cc12109aa) (w 0x17dc6d84daf8406 0x37a63f88db18012 0x37ae1f889f700b1 0x3e464e89cb0f05))) (q (q (w 0xad4036897b02b2 0x272e09084d51906 0x37b607a80fd1709 0x306a6dec5991b79) (w 0x86c6714def8d82 0x1d343704df1862a 0x52c6e04df39a86 0x1a9419a8df599e2)) (q (w 0x37de11e85f70bbe 0xee26fcc91b12d9 0x10c40078019002e 0x149c24b8def0d52) (w 0xd7c47c4dfb8a3e 0x1dc63b883049bfb 0x2fc25aec45b16b9 0xba46494dff86d2)))) (q (q (q (w 0x6e60dc8cf89927 0xe5c15f85f71b4d 0x4846ee833506ae 0xb845284cf9847a) (w 0x7e415f8305072e 0x1b42fc89af04b6 0x1a943d64a51847a 0x1b841ab86570662)) (q (w 0x3806299823d13ae 0x29746548db10f4d 0x212a6d8c23d0242 0x6ec4168e03800e) (w 0x33e452883e31802 0x1f146fb4e05847a 0x33e452883e31c0a 0x36c45b4881499f3))) (q (q (w 0x33e667c881f100e 0x294426a83e31bed 0x33e667c88170f6a 0x48452e8ca91bd1) (w 0x1ae47004db1847a 0x36c46f4c85d1076 0x33e667c885f10ce 0x1eb26d8cb691095)) (q (w 0x37d45ef4df78576 0x33e417a8ce1047a 0x37d63238b4e99f3 0x12f2702c2c3073d) (w 0x442703c0450092 0x14cc25b4e098e4e 0x382e1d683af10e6 0x21345bac6b916e9)))))) (q (q (q (q (q (w 0x383e50e81529c1b 0x366e6b78d9b066d 0xfc2438c3b710e1 0xf6c6794e1187b6) (w 0x1b9435c8841108e 0x21c4285895099e7 0x384e1ab833292a3 0x168437086590ea5)) (q (w 0x2e0c3d78c270e1a 0x31bc6244e15886e 0x211c3ca8b2f08de 0x2e0c2b184371082) (w 0x6ec2d0835f06ce 0x135470588f91bfe 0x384c1cc4b2f99f2 0x3832709c1bb18df))) (q (q (w 0x29ca597ccf9165e 0x2d5c07685650a2a 0x172c34b858d060e 0xd9c36f83370452) (w 0x6ec649839906ae 0x1ebc439888f0bd6 0x117426a88b7102a 0x33e459785330a5e)) (q (w 0x309c4f5895c965f 0x10dc6ff8367015e 0x16841cf83990ac6 0x2cba4f5c5330376) (w 0x12e44234b2f89c2 0x211a70bc6910d72 0x1b941af884118da 0x107a706ce0d1c2e)))) (q (q (q (w 0x14cc40a87af10e6 0x2b967068ae508ba 0x37fc1cc83671c29 0x383644781bb0372) (w 0xe7c2b1843708ad 0x332c0dd83690cb2 0x121422d86e50dc2 0x381c25c84bd0d22)) (q (w 0xb1222bce0b1c1a 0xc1439e80ed199a 0xd9c5b5808b060e 0x37fc1cc81b90d32) (w 0x6ec649839f0972 0x21fc4538895116e 0x115e22b881b0f76 0x40409084e115c9))) (q (q (w 0x173239eccf9165e 0x1a4434a86e51aaa 0x17ac1ed8ae5896e 0x135442e84e110ae) (w 0x2cbe39e8cf910c6 0x21742708c6d10ad 0x218c59781010242 0x2172597c73d19f2)) (q (w 0x1cf4597853309aa 0x2cbe07b83148e7b 0x2104425822919ed 0xd5c1af8337108e) (w 0x3ec18a821d19e6 0x333639e84d505ea 0x33ce45b8b691099 0x142c39180ef02e9))))) (q (q (q (q (w 0xf0431484af0ea6 0x25d468983bb077a 0x123c4b781bb02be 0x1fe43cf88b50186) (w 0x14bc2998873111e 0x8746798ccd08ba 0x7e410682150436 0x33e409880fb062a)) (q (w 0x1cf426a82f50602 0x14cc4a840ef89c2 0xc54106821b0f3e 0x86c3cf472385ea) (w 0x5143914951841a 0x3bc02681210232 0x346437240ef8e7a 0x12dc5ad86910452))) (q (q (w 0x3ec18a821d10c2 0x217417a885707b6 0x135442e853309c2 0x3bc67c88630e7a) (w 0x83410d87f08e47 0x4640a28315199b 0x1cf417a80ef0e46 0x1bfc396822e81df)) (q (w 0xb9c66585cd0e47 0xc1407686930d2e 0xcda39ecc93061a 0x30f61ab86df187a) (w 0x173454581db1671 0xfc421a802914e6 0x6dc0a9805307e6 0x30f41cc8397034a)))) (q (q (q (w 0x2b9429c853d0e7a 0x22442f583db1926 0x1ecc43b889f062e 0xe5a679c4e11166) (w 0x30f439e82351842 0x3e40798ae50036 0xc5c44885eb07b6 0x53c45987b310ee)) (q (w 0x22fc26a84e119e6 0x30864978252829f 0x1a542e682291432 0x17ac1ed84bb0d32) (w 0x22cc40b87b51122 0x48408e814b09c2 0x22fc40b814f0202 0x53e077885f19f2))) (q (q (w 0x230419b8a3514b5 0x25d44d282290776 0x6c45e896f16b6 0x85410d821d0ff6) (w 0x3ec18a81f9041a 0x224426a88b307b6 0x6a679c2f5117e 0x33ca68cc20d0436)) (q (w 0x3bc67c814f09c2 0x51468c831499e7 0x53c17a8cf30232 0x8e412940ef81de) (w 0x65c6dc838c829f 0x82c4e9825299e7 0x3b429a87409aab 0x163c18384b70976)))))))) (q (q (q (q (q (q (q (w 0x8a42e686970d2a 0x324c1cc8357066e 0x1f0c18b81310376 0x1d061ed85eb110e) (w 0x1f146dcca1904a5 0x1a542e68229125e 0x4740a584bb0d32 0x22641ed85eb0202)) (q (w 0x22643a088cd09c2 0x135445d88cd09c2 0x3bc43388c319f2 0x38563b9865e9c1b) (w 0xa9c1de86290ebe 0x33dc2e485ad1462 0x200c4648587155a 0xc540fc8215043a))) (q (q (w 0x22642f583db01f6 0x22ec46188af110e 0x383440f82f509c2 0x3bc67c84d5119a) (w 0x1a9c64e8a5481df 0x3836234856499f3 0x20a70bc0af0ac5 0x2d44c54e19887a)) (q (w 0x386e090815902ae 0x1022031c0631939 0xad270ec3cb0bf6 0x2a7470d815900c6) (w 0x63425c40638242 0x32c628f8cb09c3f 0x103a54ec1211539 0x120c25b4e2188fa)))) (q (q (q (w 0x2b962338ae49c47 0x2b92712cb691081 0x14cc713c5eb07b6 0x25c1c68d6e9c53) (w 0x4047094e2b812a 0x211a22bc53308ae 0x226c3d78873083e 0x25b2716c8151c27)) (q (w 0xbec47c8a1306be 0x36c422b86a705fa 0x3bc15a8a9d1c5a 0x13244958cc688af) (w 0xcdc3538cf90472 0x1b4090815b0666 0x4840ad8e2b19e6 0x25ec60c492b80da))) (q (q (w 0x30664cd81210916 0x262a6d8c06d0242 0x2b4c08c815b017a 0x103c20683cf132a) (w 0x38be03685ff1386 0x1edc43d89eb1169 0xf9c71788c51146 0x38ac07784571b62)) (q (w 0xf6c2998ae488af 0x206c40788150bce 0x23e41af80069c63 0x3bc15a8a9d1c62) (w 0x33cc19b4e3188ae 0x161c2f385cc99e7 0x38c40368c189c67 0x116c4f54c198242))))) (q (q (q (q (w 0x38d64e6899493d7 0x14cc5728e0713d5 0x27ae2f38e0b1c26 0x21fc453841f000d) (w 0x38824f5c9eb0f76 0x30644f54ae58c02 0x1804207445788ae 0x6ec2b1846913d7)) (q (w 0xf9c22b88150a66 0x3bc718806d1832 0x3066025815888af 0x1b41e585ff0819) (w 0x28645088e34881b 0xed2709c06d0c02 0x29746ee899b1b5a 0x388611e8121153a))) (q (q (w 0x37c0808cf302ad 0x1a4c34883070972 0x38ac710823d1c02 0x37da700c53301de) (w 0x2dd44034df78b32 0x388471685331c02 0x26ba700c0ef1c56 0x38ae11e85f318aa)) (q (w 0x218222bce0108ad 0x2a741ec892b1c66 0x1b40ad8cf30452 0x2a7415a812101de) (w 0x1fc2495c86301de 0x5644bd8a9d81f2 0x384a700c06d1336 0x1e6c7008119023a)))) (q (q (q (w 0x21742998e2710ae 0x3bc431892b07ce 0x24ac7108de89257 0x115e07784570f36) (w 0xed2495cc971039 0x21924bdc97b01f2 0x246c4244de9992e 0x36be6aa8dae9c03)) (q (w 0x30f661e8a1d02b5 0x1b7c1838bef0731 0x40425d8c1d0d32 0x389c1ed85eb187a) (w 0x173432c8c7097df 0x10d40148a730b92 0x2fbc02983f107e6 0xf6c713873d0a72))) (q (q (w 0x10d664983170bd6 0x1b40ac80df1c01 0x10d464188b28e7b 0x21dc44f8891056a) (w 0x384a21ac8bf0f66 0x48408c811d07ce 0x1ed407784350e7a 0x10d622b881710be)) (q (w 0x32a419a82fd0035 0x27c6fb87508e7b 0x1cf408c811d0036 0x8f43da806100ce) (w 0x2fbe679815a8e7b 0x6a61ec82d1091 0x37c07c830d1b5e 0x47461e81a502ba)))))) (q (q (q (q (q (w 0x300445e8bef0232 0x8f442f8a5107c6 0x10d43da8e210e7a 0x10d60778457102e) (w 0x115e078811902b1 0x1cf611a85951a71 0x83467283b30959 0x56418a8d27009a)) (q (w 0x1d946714a5181f6 0x3ec18a820d043a 0x1d9603680610096 0xbd43b2845714a1) (w 0x10d6077843508af 0x1c625f7c2bf073d 0x300663a86cf18d2 0x2f6a61ec2031921))) (q (q (w 0x142c07681db0e06 0x12ac18383050b9a 0x12ec24186990d2a 0x221c3e187410202) (w 0xe641ed8c9314be 0x115c40f81bb0bd6 0x1a64552832e8e83 0x3cc07c83070efe)) (q (w 0xe641ab874101be 0xad464188bb07b6 0x115c40f81bb1132 0x266c4bd4741919a) (w 0x1b40908c8300c6 0x75c05e89ea80c7 0x25ee036815d193e 0xc343bf81f91331)))) (q (q (q (w 0x25ec06f80f301f2 0x18c1f3839f057e 0x230c0dd874100da 0x219c0778457103e) (w 0x1846104063886a 0xcc408c877f05c2 0xe641ab8ddd0ea2 0x18c11e839f057e)) (q (w 0x207c43388c30376 0x18e21a80ef08ae 0x3be671803d0959 0xd9421ac35f1041) (w 0x195c11485e08e83 0x26665ab83ee92f7 0xf5a4f5c0ab1c2d 0x11c1924037806e))) (q (q (w 0x6bc6b44b57808a 0x31a628f8da09843 0x31c610982250f05 0xc7a679c2c30739) (w 0x35a614e82a117c2 0x36326d0c1a50735 0x11b43864daf8a3e 0x11b632e874d0efa)) (q (w 0x2de26fbc2f70765 0x21d2700c8830d5a 0x3cc54e4e13956a 0x388606f89029c2f) (w 0x38b64f081fb0609 0x2a1a718c0af0ac9 0x16444de4a878bce 0x38ce2ca8bfa937b))))) (q (q (q (q (w 0x57464f80bb03ad 0x1c2464a87709c6b 0x1d041cc4c958e32 0x38e60318e378376) (w 0x26f25f2cbe51851 0xd941cc49bd8bee 0x1d9408d8df69c77 0x5740ab804b00c2)) (q (w 0x8746f84df781f6 0x6642ab4df1862a 0x38fe3b28a509c7b 0x94c15a85d504b9) (w 0x51c10d8c151c6a 0x340c2648d730766 0x38f456e8e3f05ee 0x12b4255851f1bee))) (q (q (w 0x5720a3c0fb0916 0x123c6f84a1d943a 0x294607d876514a2 0x335a71acc97106d) (w 0x75c15a8d0d0baa 0xd4c1da811f182a 0x38fc17b8d030992 0x112429484f715ba)) (q (w 0x122c25684ab1bee 0x256a2eac0fb09aa 0x264c43a81db178e 0x1d6e385875a92b7) (w 0x20ea5e3c59317f5 0xc144ad8d0d86de 0x4c41838c9301da 0x12cc171879910a6)))) (q (q (q (w 0x38e4031850b1046 0x29ec24584d50956 0x18c71c882305c6 0x1bfc0dc871892b7) (w 0x76c086810f054e 0x14cc4c988750dce 0xc1c1828d0d004a 0xb8c3cc885310b2)) (q (w 0x18c411895b10ba 0x17b44fc4df79c72 0x37de6fb88569c7b 0x37da720ce211045) (w 0x171c43185e10bf2 0x1a4432b84b707b2 0x264c4eb86e70452 0x217403188230a66))) (q (q (w 0x305a4adce3912b6 0x34344ad4c17891a 0x202471c80631046 0x2d8442e495b9c72) (w 0x34326fbc4d51a1b 0x20ec1b78df7028e 0x256c71c80631046 0x2aca4adce391bd2)) (q (w 0x36a2559c5930c7a 0x3c418a4d0d8b26 0x3b459c4da985f2 0x76c14e81a90156) (w 0xe5c1cc8307018a 0xd9453788751aea 0x7e45374de985c6 0x18c6f488309bef))))))) (q (q (q (q (q (q (w 0x95a6f4c95b10be 0xaa71cc20b046e 0x2ce44ae8053077e 0x5b416181a502a6) (w 0x183413d827902ca 0xe641158101021a 0x5fc66586e3072e 0x355c4f689f50682)) (q (w 0xd943d98877113e 0x1b8a13dc2eb0d72 0x1ae42fb8d5712f6 0xf8c448827b117e) (w 0xd9426a84e11166 0x3ec1a787fb1092 0x6c0308d2284f7 0x3ec67382f905ee))) (q (q (w 0x1d9450e43bf8f6a 0xd9413d8147077e 0x37a440b885f01f6 0x51e031895b1062) (w 0x1a6c6ba85c50dc5 0xc5213dc2e306ca 0x12d455543bf8d4a 0x1ab41b2827b10ea)) (q (w 0x10fc3028bb684f7 0xe644ff80ab0542 0x14e41b28abb12aa 0xd9455586e30a7a) (w 0x175445986ad1062 0x51c4608de9102e 0x51e031895b10be 0x264c055829d0fb1)))) (q (q (q (w 0x230a2e2c3970732 0xd6442845d591f2 0x219c03188390baa 0x3e44b84063828e) (w 0x17564888850828f 0x9443a80c50b89 0x31d42148c528b8b 0x34ac629476597e6)) (q (w 0x14bc37247d997e6 0x2784182495b8d6e 0x29c0108c4a92f7 0x4fc611839c943b) (w 0x2ede2c985b8873b 0x95a611c07102e5 0x10a2629c22900a6 0xa942e5442998ea))) (q (q (w 0x83410d87d29a47 0x37a61af87cc9a57 0x33c46dc4e4391f2 0x391670686889b73) (w 0x1322723c6270d95 0x1a32724c493024a 0x84c4f14e4b8c8a 0x355c5bb86e293c7)) (q (w 0x10a6160842896ef 0x854106821b0ef1 0x213c1a787ea9c9b 0x394636f8c1c9c9f) (w 0x394e1d683b10b91 0x33ca4bbc60112ed 0x8344134e55836e 0x39663128a309caf))))) (q (q (q (q (w 0x1a742cc8d271709 0x3976033815c9cb7 0x1b624bbc3e712ed 0x310c6824e5f8a4a) (w 0x398611a82549887 0x180450c8caf013d 0x32bc11c8254995f 0xaa731c6011432)) (q (w 0xae039820500aa 0x1ce1d583b10b51 0xcfc732c1e10461 0x2ea60d58ba89ccf) (w 0x35ee00b800f1af5 0x27a734c6130b39 0xbb41904e6b858e 0x134093809e9cdb))) (q (q (w 0x39c617483069cdf 0x2ed2739c06704a5 0x113401b4bb585ea 0x11363208d36806f) (w 0x21b269ac6491a69 0x148c634486d8b3e 0x2bee0e58afa98d3 0x247a69bc5f31ac5)) (q (w 0x1ac572491f8bde 0x30562708c1495cb 0x354a5aec04916b9 0x4c6aa4d538a42) (w 0x17ce2f98dde9aab 0x59a6b1c0091b59 0x33846dc41678762 0x34e617d8d389b5b)))) (q (q (q (w 0x11b239ec2fb0e79 0xf04015446d88be 0xa0635982808057 0xaa39ec20f0e79) (w 0x28f43d6402b81ce 0x1eb611e869d0d42 0xbac35c8e671aad 0x2df434983209b73)) (q (w 0x645c24ddf8302 0x2f845224e67801e 0x187c0fa859c97c3 0x187e11e833883eb) (w 0x39d645c81210fc5 0x1df273bc62d0b51 0x18346dc865d0e66 0x355c4fa86e3054e))) (q (q (w 0x11c2e64e7985d6 0x86c72b40498092 0x17ac2f388929caf 0x3dc11283149cf7) (w 0x3f407a87d29cfb 0x1b40308ce29cff 0x17607c805c9d03 0x12a269ec6471a79)) (q (w 0x1c147044e839b1a 0x3a1601e83b29c13 0x3a1e1ea80f90961 0x3a263008a191399) (w 0x51e4ce814717b1 0xa5a745c3cb0bfe 0x3a3601b83d70896 0x12da69fc5931a7d)))))) (q (q (q (q (q (w 0x1e0a747c4e9090a 0x32ea748c0fd01ea 0x317c5224cbb9162 0x1ae455a89ec98bf) (w 0x3a4e57b86e0956b 0x238a74ac48f19c5 0x42c62f4e9793d6 0x14fc38d876298bf)) (q (w 0x18142c685c88e37 0x3f407a801a8b1b 0x3a6e32185b69d33 0x3a7638b875508e5) (w 0x1d4a74fc0fd0629 0x1434315c6330c56 0x10fc2748bc49d43 0x14225e2c9ff1576))) (q (q (w 0xc32751c4cf01b2 0xbac5224ea583f2 0x1b043618e829d4f 0x166465d4e838d3e) (w 0xf1c6c54ea98d46 0x304a6c5c8b10952 0x16546f64c138a66 0x8742dd8bd90d3a)) (q (w 0x29aa755c3cb0bfe 0xc7c190822d0456 0x1d7c5bf8df29d5b 0x1b44da4b7f96f6) (w 0x3ac600388069d5f 0x3ace00880090fa5 0x16a2593cb270d09 0x18047574eb58c62)))) (q (q (q (w 0x9e413e8d129d5f 0x38b6716870284f3 0x25d275bc2010619 0x29c4714eb983f2) (w 0xbc413189f49d77 0x2dec35688aa84c7 0xb143ce8cbc9d7b 0x3aec09f4cbd91c6)) (q (w 0x3afe31686d29d77 0x21dc44389dd10e5 0x7960f2832293bb 0x2572760c6330da5) (w 0x1a6a761c8730f5e 0xbb42a081e50d62 0x1c2438c87670e06 0x7045c141e58e3a))) (q (q (w 0x3b0e44d8ec29d8b 0x387a5c5c1831715 0x5c7334e1f8322 0x13fc3544ec78862) (w 0x3b2e05389349d93 0x1aa2766c359106d 0x8142d54ecf8b3a 0x21241ac88309da3)) (q (w 0x3b5648188369da7 0x26c64d8864d1381 0x2d424e0c2510181 0x18e46c74ed78c72) (w 0x12442a88ea29db3 0xb8c17288209d47 0x3b7648188309db7 0x96a72fc6471cbd))))) (q (q (q (q (w 0x282a76fc98d016a 0x39a47644a0b88fa 0x1aa2764c7510dea 0x154427f8a631cd2) (w 0x2d4e31c8b529dc3 0x312a647c207191d 0x2f5a771ca6f0402 0x7ec7714bd789a2)) (q (w 0x80c6894ee394de 0x38b2773c62f1dcb 0x2e6a774c30701c6 0x1bbc48a4eeb8d7e) (w 0x3ba64f08ee89ddb 0x3bbe3a786b11101 0x95243ac10110e9 0x11145664ef1841e))) (q (q (w 0x3bd61238a5c9de7 0x3a6a640c23d1901 0x14ac25e4e9b9b1a 0x1a944ce4ef78202) (w 0x95277cceab0bfe 0x240a05bc0b71cd6 0xf2c5804e6b81d2 0x2cb277dc6010432)) (q (w 0x27542dc4b2d89a2 0x3bfe2a8886a9dfb 0x1be2780c2fd0ed9 0x18fc5db4f038d42) (w 0x3c161ab8912976f 0xe7c16187391231 0x190c34647398382 0x30065c08c009e0f)))) (q (q (q (w 0xad423f8dcd1645 0x2cb458e8579032a 0x35cc5eb8bc11b26 0x13442a5848b0992) (w 0x7c07081e4963b 0x4f425c83ad08b6 0x3b0c08584bb0272 0x1a443588bb30a32)) (q (w 0x79636686d30d26 0x34fc2df8cab1b19 0x2bb45d8821d0bfa 0x794312862f0c66) (w 0xd8c63a855b0db6 0x796702839906c2 0x79c10e85fd1251 0xa1413e8bdd1066))) (q (q (w 0x1b3c36685190c5e 0x14c34c86910d2a 0x2e2c09e84b9003e 0xe641bd818d0322) (w 0xe7c15f82c30582 0x7943c8882b105e 0x79663a86db1b96 0xd840f3c2c1072d)) (q (w 0x1ac42a084b89253 0x13a425c4b238d22 0x1b3c366862b090a 0x1c7438687671646) (w 0x7960d981e49647 0x17f469f8d8d0b7d 0x18ac41984e7043a 0x1b3438686250c5e)))))))))) (q (q (q (q (q (w 0xe7c16182c11702 0x2a3441287911056 0x7960f281b30d66 0x29c1b0836311c5) (w 0x2cb609e839f0732 0x364e17583591489 0x1fe408581b31659 0x7943c487f50fd2)) (q (w 0xd8c77141e5963a 0xe7c16182c10732 0x1ebc44d8873102a 0xeb41d784ba9b9b) (w 0x116c22e84bc9e13 0xd8c7848b239646 0xb0c1608399170e 0x1b6c6e6810b073e))) (q (q (w 0x24a47714dcd8ab6 0x1ebc44d8873102a 0x1e341718a389dc7 0x42c78489291646) (w 0x37340d581bd1dc6 0x24fa51cc55b0db6 0x4f425c80530d32 0xb041bd818d0322)) (q (w 0xe7c1cc82bf0586 0x3ba41008c4c927f 0x17f40d9893e9647 0x20bc53b8a6d1066) (w 0x28e43c8882b100a 0x6f4596493f8db6 0xd841b181db1896 0x3ac6ae832314de)))) (q (q (q (w 0x1fe4171810b060e 0x1fbc3fa87e90fce 0x2c740f2893f0f12 0x12ec243870283cb) (w 0x283446583db0456 0xfa419183e30452 0x1c2438c8ecb05da 0xb0400f835706c6)) (q (w 0x4f409c83990586 0x1efc44188ab073e 0x2c740d988b90216 0x7e0f288371002) (w 0x212441e88430e71 0x6cc5c3839906b2 0x24641ac87ea83cb 0x79600f81e50ff6))) (q (q (w 0x2e9239cc1bd1c09 0x644498493f86c6 0x20845fa8c00941b 0xb0c4158791104a) (w 0x1fa44188b8f0582 0x213a0f2c01f03ca 0x28e60e0839906b2 0x7c0f288371182)) (q (w 0x117c3bd865e803f 0x1dee21d85a883cb 0x13445eb8ef90569 0x4046b64b2d843a) (w 0x297455883e2974b 0x298411e8c811476 0xbd41984c0185f2 0xf6c2f585cc9b9b))))) (q (q (q (q (w 0x7346eb80629c0b 0x8742fe825c9d97 0x3ec26f815c9dc7 0xa6c13e88e29dd3) (w 0x1b3419f817f072e 0x10bc7674ef98d66 0x1422280c5550a02 0x1b1460d4ecf8d8e)) (q (w 0x3c2e0ca812a9837 0x1b4a786c6190de1 0x1fac4258f0f8c5e 0x3492788c6cf0d66) (w 0x31d43fe4d2585ea 0x1844384f138f2e 0x13460c4f158096 0x348669081589833))) (q (q (w 0x3c5e25586a714a1 0x94a78cc62f146d 0x1db25f6c2cd17da 0x1d9c46c476d85ea) (w 0x257438e837b075a 0x1a443578191015e 0x30fc2b28b830872 0x2a6c57686d30d9e)) (q (w 0x2aec5c7829f170e 0x2bea46cc1c10a2e 0x2e3e0058033025e 0xce2507c5f7141d) (w 0x119e37986a108ce 0x355261fc5fd1c95 0x31d44404e4b846a 0x12dc0878b5c9e37)))) (w 0x3d46664b5d8972 0x1e3b 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,6778470453),(7,128657491853445),(11,128657491853459),(12,128657491853475),(13,1008895386771816544),(15,9408974484765070073881),(21,454903697558937605),(27,125357748953229),(36,57181517660167),(44,1188963496839159812),(45,1148555359436677295),(46,972865490711093381),(47,1044941227429077125),(49,139653010686105),(55,900803498022609028),(57,59380608049219),(65,22972247214591635689095172),(69,14942214005766452543494),(73,1067479020399337635),(77,824256599484997779),(78,15905841277),(79,95668115996806),(81,9408979015304679530630),(91,8560068464207239299206),(95,1071986469257224337),(106,9224371956933029175443),(108,100065961246871),(119,8412688190593211605140),(136,10256632915856673923090),(137,10256777031044749778962),(138,1744450650320982405170890815881220),(148,819742003801809042),(149,963857191877664914),(150,963870386419859607),(151,963870386419851410),(163,574473397201488156204219965574),(166,109961968525449),(167,824255500577439880),(179,250093812170447533423001124868),(191,549474892626935839),(220,53332622778385),(239,549484237871685667),(242,38085258972452033805811718),(243,35738289037357),(250,126459139874987),(260,1393944955634238029669111417706056277599240196),(273,1062975421308838021),(279,1324087980348203042),(280,1324114368627269666),(288,1035927981531652258),(304,106179065807071620372715647736749119029252),(305,571991241496305699),(311,131403183644834),(314,15704875175),(316,3800484182881995169835),(317,38388006922701498422321205),(320,562982392571469850),(343,9372008967614943248592),(346,15436677319),(363,130855642439825),(374,14499438109751106387972),(388,454892702778368020),(407,104465886896278),(419,38387896044061079367925786),(438,119686534117683002794442758),(443,1582186424452580546205703156662278),(444,2555776748051376657561661292544006),(445,2555776747748960717202868393869318),(462,50176472338831350270468116),(468,89070240825411),(473,887298196832829572),(474,109412279795844),(475,950348591616016516),(476,1022406185653944452),(479,124806717800596),(482,1459208065542299652),(484,125909249663177),(491,1026932878649892996),(494,179226167279687),(495,179227241021511),(497,14362935495),(498,1144045712696983726),(499,15436792007),(508,990907380232937620),(518,1031443075414147225),(526,12950091770787864870978),(527,314466089307601593394048442374),(528,923326993851793540),(531,999917328870719511),(532,20771013044145257318815120054573842438),(533,986377388634980484),(534,1058434982672908420),(536,128657491853447),(538,819724955532386358),(539,53332622811168),(550,130307497607292),(555,118759538204825),(560,100617461989524),(561,69825498456119),(562,11879063617),(563,631421358132398008641660837958),(566,18445188629502782599727253331441336326),(568,262470492148165809933201719312),(569,1513262256791060496),(572,8032096675049588280127517135863814),(576,1008921229187940496),(580,1787978535861379090),(588,1044961022195687588),(636,995415928669397190),(640,4665518777205872441075110964904094),(667,572024229395415071),(671,12913153249393756520478),(672,12913288357932669026334),(673,12913288357382577635358),(682,1008928926708973726),(683,1144037465621479582),(684,1144036915530088606),(709,1148555359705112759),(710,490951190235635782),(718,1053968771944571042),(720,69825498669088),(721,8560262142083443769497),(723,69823435900427531747131526),(727,66498889738836572392669220),(738,12961311758887716257744121076692197382),(745,16980598910),(746,1143983581094748215),(761,8523427186984063516806),(772,549500184615862322),(775,36876296268389996135145517),(782,1144045712361414830),(783,1040435979809603734),(784,75868766168444007664091299),(789,123315045777652445849600045),(814,1648378493627318318),(815,1648386740300103726),(824,55529028624429),(825,1053968771944571045),(893,247607956756579826726766428164),(894,14352044320389790793794),(895,14499438098204019703812),(896,486445941139087405),(897,14647012050793696116740),(898,14794586003383372529668),(899,14794766178158820032578),(900,14610172612439680614406),(901,15089733908562725355524),(902,15089787958356128956422),(905,3252489),(906,3318025),(907,14351918195407746891782),(908,14462598659850004201478),(909,29017724957496356041375762),(910,14794640053176776130566),(911,1801489334743490578),(912,14832083052),(913,163424407381511107640194809860),(916,855784545655709849),(917,13221625997),(919,3252519),(921,3350823),(922,3219755),(923,2150098839976533167854894152990724),(924,35737148006417),(926,1144040212319887523),(927,3350833),(928,100064081485887),(929,89070240825351),(931,3252549),(932,3252551),(933,269902968788186869195566759980),(934,33551602663466231138893870),(935,14610298737421724516418),(936,12752183459),(937,15053020595190753755202),(940,2760999),(941,222855202038946936513196244996),(942,3187055),(943,14499618272979467206722),(944,2251609940124814520603068091187230),(946,170157302175528129783450955514526300479494),(948,89070240825423),(950,968378385771700371),(952,1787965339506868230),(955,900808995714924616),(956,774708206148550700),(957,3984965149814424313933),(959,1144003375592931454),(960,1026909785281298532),(961,1035916984536039526),(971,8389484645),(975,963859390498111574),(977,126456052408487),(979,810737003167514676),(980,8389492813),(982,1130534363857346713),(1001,729666712316706840),(1004,17614238560734473457059873699915997190),(1016,864780198695960640),(1019,463922444504809545),(1030,819744202422255670),(1033,123615100264523036400721926),(1043,1134996176338190460),(1046,69823350923296),(1055,9224425999028039631028),(1058,247725469846380563),(1066,1148557008972865765),(1069,1031445275444060308),(1077,139103120875674),(1078,130307496837164),(1079,77077581325616841105809542),(1080,8117297056945496178820),(1082,83017289097269),(1084,120959433859220),(1086,55012028462222078203019400),(1088,119688268377364150849486914),(1090,1783494179163848770),(1092,172883715272957970601425144716768766377988),(1094,125908847091913),(1102,1017936126030790834),(1104,127557375934609),(1106,144296506903534699018170883200149044117508),(1108,8523427196330784784530),(1110,76473782489603825892737224),(1112,120960776290437),(1128,1031445275444134089),(1129,53332421566496),(1130,423386197889835030),(1131,436896996973273119),(1132,563003284097851417),(1133,127005875372168),(1134,900819442350571592),(1135,95668115996730),(1136,68725987065936),(1137,23575861470594266571079686),(1138,130857723289773),(1139,8389492795),(1140,130857454805137),(1141,11878801470),(1142,7674638256168252833925),(1143,15905824890),(1144,139105000063201),(1145,99517749035029),(1146,2150158270771006118228631549427716),(1147,105565935550609),(1148,6510092350),(1149,12818587713),(1150,30240126828564),(1151,105013494341682),(1152,35738087776281),(1153,3691421716),(1154,3959857188),(1155,1040457419816485010),(1156,125236872338649382154235876181535344427014),(1157,130306222432404),(1158,129757741351057),(1159,129757741490321),(1160,53330676506679),(1161,4362584089),(1162,1013431976714305681),(1163,125906229543060),(1164,53330676531225),(1165,3959857172),(1166,4612154448320548675620),(1167,15504023725),(1168,1044961022799421613),(1169,127556302192804),(1170,1013416030708703366),(1171,127554960015524),(1172,35737819275309),(1173,1135006070667485236),(1174,55528894382125),(1175,11073396786),(1176,68725987065888),(1177,15906611325),(1178,23576710020813959689478148),(1179,4362469401),(1180,75318694191126),(1181,106115624067225),(1182,579421832812666273870426570904),(1183,35737819144217),(1184,120960775823507),(1185,122060287959238),(1186,137454121869490),(1187,122060287959190),(1188,122604070322286),(1189,572010485164728352),(1190,130857387729062),(1191,129757741858980),(1192,963869837133758550),(1193,118761685827734),(1194,69823350890544),(1195,139103322169492),(1196,7896030720147173081234),(1197,69825498669118),(1198,2150158270771006118235229424582662),(1199,572024229194063927),(1200,130857454665921),(1201,905323041172668552),(1202,128106527227976),(1203,1049449226176331828),(1204,130857723297985),(1205,8412440461270913384512),(1206,89070240825402),(1207,801725406134829203),(1208,69219378967632266308665476),(1209,124809335472324),(1210,56631627382820),(1211,8486515702584170848392),(1212,1026920231916568620),(1213,14647012061240264540164),(1214,11878793260),(1215,815249399424925843),(1216,8389492787),(1217,120960977666196),(1218,70126110063690805182267524),(1219,106114751643782),(1220,1044941228704391304),(1221,824256599149428880),(1222,105015240040582),(1223,869295345141858454),(1224,106115154436246),(1225,34088551882790),(1226,574469467638996418572978274436),(1227,1148555359906439351),(1228,172881056776391677436787119654297764478982),(1229,12282257558),(1230,1044961022799585444),(1231,8412580045369423429668),(1232,8389361723),(1233,68727664844845),(1234,69827377799213),(1235,8523368657784919367830),(1236,140204712976574),(1237,140204713017564),(1238,631420754960805335682658869382),(1239,1044962119425228936),(1240,9335178528762728587469),(1241,1148518522240098454),(1242,127555496943752),(1243,1004408280825659536),(1244,68010194893607204887396496),(1245,1044945626281050265),(1246,139103724937397),(1247,1139538264443338925),(1248,70427603630811067465212044),(1249,1044961019913592968),(1250,15369347208),(1251,127555094233224),(1252,7010587004608242122886),(1253,1035946124077375590),(1254,127555161317512),(1255,1148524020670529670),(1256,1013430875927879833),(1257,97318390186118),(1258,124809335472276),(1259,572024229395619902),(1260,35736275525641),(1261,9371810715761507786807),(1262,9224227790059651907651),(1263,32439150084116),(1264,14647012061241271173124),(1265,1062977070777671843),(1266,1062977070778040521),(1267,127556302176392),(1268,8389361715),(1269,53332622581777),(1270,69822948237334),(1271,131407210209416),(1272,140203303501999),(1273,69825297104947),(1274,571991241496346666),(1275,468414498119122961),(1276,499958389490360388),(1277,10846928735012479344649),(1278,12819062930),(1279,8523849836),(1280,968371786755547283),(1281,8781695141208057897161),(1282,486445941273698340),(1283,1076457628526428294),(1284,77078245412911491317088390),(1285,129755862401169),(1286,563003283963379743),(1287,140203236540599),(1288,1044945627757355141),(1289,1031443076017758341),(1290,129758144536777),(1291,129208187396292),(1292,11879563398),(1293,120960977666244),(1294,106179065685387067177924971431675125899270),(1295,8302025743848535761049),(1296,1013430327178879174),(1297,129208187412678),(1298,1148557008972873936),(1299,1126029114828538034),(1300,127558718603397),(1301,127008962584740),(1302,120960977502356),(1303,1031445275444134093),(1304,59380540940324),(1305,106115624018065),(1306,139102919360660),(1307,563009334029361188),(1308,9297717512834084429849),(1309,1148522920622030982),(1310,968374537145335961),(1311,83015275585556),(1312,8560320698774203957381),(1313,752158319288533062),(1314,391847256133091353),(1315,6494001601654664929431),(1316,129757943038145),(1317,10805059632),(1318,968378385771675801),(1319,129757876101284),(1320,972887482822967449),(1321,1004356049392238624),(1322,7969961829224420925593),(1323,486445941273698372),(1324,139653614125158),(1325,14631297179),(1326,118209782268051),(1327,6510092336),(1328,127006345191602),(1329,117660026429592),(1330,128654740127915),(1331,292766415063498790),(1332,35738087776294),(1333,1582191373794443236556237485244420),(1334,68726255165485),(1335,3691421732),(1336,1130527215958204576),(1337,255045572327589054522597621764),(1338,3557179417),(1339,3959857177),(1340,563009333223661604),(1341,9999654962),(1342,55529297059885),(1343,139646432878617),(1344,106114684551231),(1345,990907379896197170),(1346,9999704117),(1347,60480052568134),(1348,972885283799597204),(1349,468430992672432175),(1350,35738087776288),(1351,68726255214637),(1352,1148542164492017842),(1353,120960709107860),(1354,30240126844950),(1355,1067482319874031792),(1356,8389607521),(1357,8389402683),(1358,7084279391566741782592),(1359,139104999932109),(1360,1126026914529951907),(1361,1148545463832297670),(1362,83018967040070),(1363,1044945626281066649),(1364,14351864145614343290884),(1365,69827377741886),(1366,53332421566534),(1367,1044945626281066641),(1368,13490241681),(1369,1139539913912131717),(1370,65289927304967415438729271),(1371,68725651185684),(1372,140203236565190),(1373,8523849820),(1374,69825498406943),(1375,68725651185700),(1376,1148545463832297647),(1377,122060220711065),(1378,8412399873894994190360),(1379,7674638256168789745804),(1380,463918595878494230),(1381,869299743725060230),(1382,70125851980432551737630896),(1383,77077728877051432578449542),(1384,131406605836410),(1385,887309743919513732),(1386,104465887019183),(1387,6752228991040648011912),(1388,14832099453),(1389,8560320698771720708229),(1390,999917878961709203),(1391,8560262142083443769353),(1392,1148547111555825837),(1393,1148544912532775088),(1394,118760746303633),(1395,1044931879700324389),(1396,37782658456577109414674438),(1397,3210102802482041643047),(1398,1024091),(1399,140203505017022),(1400,127558718357677),(1401,3286111874179291240596150509764612),(1402,68725651185689),(1403,2576128491667288936085706539925510),(1404,129757741711536),(1405,869278850789572753),(1406,1126024165750792355),(1407,1071986468787331217),(1408,1044961020786090148),(1409,105561505628224),(1410,130856716443824),(1411,972888031169290388),(1412,8191327264457341984921),(1413,14832083003),(1414,64986884071755370049175686),(1415,140202565394622),(1416,140200014782623),(1417,968378385771675807),(1418,547234787033035534247176380561),(1419,869295345074593936),(1420,1148539964797468849),(1421,1013431976714756297),(1422,17114603735),(1423,69827377856604),(1424,486445941139087396),(1425,14647012061240868675590),(1426,8449410519962276364451),(1427,71335183439204038474481702),(1428,869285998554652805),(1429,7895467702564793032712),(1430,77077507534154540437119110),(1431,815249400096039045),(1432,495453140528439334),(1433,1148524020133920928),(1434,1148547663124029610),(1435,1013430876934242449),(1436,554626153516774707917492453380),(1437,138003475005588),(1438,1148547113166889158),(1439,2251600032976984778332598683672619),(1440,128657491853370),(1441,1139548708125474840),(1442,1053962173263740972),(1443,2251510887994791519974630409420804),(1444,9297974263098257735804),(1445,481919248948936746),(1446,1053962173263904832),(1447,1053962173263806516),(1448,1139541013557887076),(1449,139104127500332),(1450,3800295016303744548899),(1451,4161200135),(1452,9224362949183414984863),(1453,463926291855884326),(1454,252568180981081323446043262992),(1455,8560320698774204096645),(1456,572010484828979259),(1457,1053962173263822902),(1458,963857191877664917),(1459,83014805782536),(1460,572010484829003835),(1461,119688341966159519812812806),(1462,1677885447),(1463,69823350923289),(1464,75318694191124),(1465,9224362949183414198299),(1466,69825297129531),(1467,574474002032999537931796832311),(1468,8187830322),(1469,8523825231),(1470,69827175915551),(1471,21103969149531304465220683371974770718),(1472,35738087579673),(1473,6510207008),(1474,9224173766658688598148),(1475,2147688455),(1476,549473243359518746),(1477,34636696854548),(1478,68725986730009),(1479,529896674200265659208277532805),(1480,1139548708125704244),(1481,139104126533676),(1482,1076452127142633570),(1483,1139541009933041716),(1484,1139541012483932224),(1485,139105000005852),(1486,122604070322238),(1487,1135035763589218428),(1488,32439284260889),(1489,549473243359535130),(1490,83023127379993),(1491,1062975419295498403),(1492,119686534126683053747281926),(1493,34088820334614),(1494,328780366661976081),(1495,1071983719337238694),(1496,564532698138107373520033136656),(1497,12214222855),(1498,99517815881782),(1499,1058473471150235812),(1500,628911625031406149845175746576),(1501,572024230267805751),(1502,1071983718397567139),(1503,9335079445721561792712),(1504,17114685662),(1505,3837386685926659637270),(1506,38388006958738543791849521),(1507,139103993372836),(1508,1062978718635786415),(1509,131400163344478),(1510,1126024166354886803),(1511,69217681669002059599462444),(1512,572024230268117079),(1513,572024229194113079),(1514,124809066872980),(1515,140202833797318),(1516,8560320693276645818516),(1517,119687235224564391571881990),(1518,262469585527588075253608267780),(1519,100617462005910),(1520,4685968438514153873433),(1521,7121267468501616107654),(1522,68916889258322026267508936),(1523,8412706208290927378632),(1524,819743653069250706),(1525,534855084482157975776111304724),(1526,1148555355678343304),(1527,11878801440),(1528,53330676531231),(1529,53330676473887),(1530,138550679920694),(1531,8449581662795296047238),(1532,945866435820986516),(1533,139103590695076),(1534,139103590645886),(1535,120960776036500),(1536,9408879909723255758982),(1537,8707908163813372436644),(1538,53327991848980),(1539,963870937719267480),(1540,137454121836722),(1541,1393944955634461170844327495498267018135904262),(1542,1144036915530088609),(1543,140204511576175),(1544,4058752127208774099017),(1545,4685909891718998056985),(1546,115462211051653),(1547,139102919524500),(1548,118757524668551),(1549,1148547113099608242),(1550,4058752127208035762198),(1551,4058752127208505663558),(1552,123616244075262640916799494),(1553,202679577162711057),(1554,617050328923709510),(1555,2576170576490284032236265043787782),(1556,120960776331460),(1557,982954919263072627079889969158),(1558,1026941124987101316),(1559,819742003801809045),(1560,65289927305006456155340949),(1561,118761350266901),(1562,972885283799597209),(1563,120960776290325),(1564,3837386685927331012616),(1565,9777071615334374490116),(1566,468429891147571245),(1567,125908041466029),(1568,127556570628229),(1569,8560190061397178253461),(1570,115458653790277),(1571,11074183221),(1572,38387453524891685003911241),(1573,12961311729172318836749695477174288388),(1574,14647012061240264695814),(1575,563009334029361220),(1576,2150175607069896720337866078683142),(1577,1044931881579372553),(1578,1040457419145388178),(1579,8389402715),(1580,1031449121452834983),(1581,119988322720105807885680644),(1582,391843406298685448),(1583,391851654649405465),(1584,99517815881786),(1585,3800421132487614578713),(1586,4381532852078096441550817540325414),(1587,534855084482612888824553070738),(1588,139103926198368),(1589,14462814860124271362078),(1590,463922444504735766),(1591,824256598410534944),(1592,8486533697737938059366),(1593,29140413898787),(1594,8389484589),(1595,8560226109437932765329),(1596,130855843995824),(1597,53332622319625),(1598,140204511707295),(1599,140204511649951),(1600,140203236311223),(1601,118210789040281),(1602,129208187412646),(1603,129208120172745),(1604,139103724937412),(1605,139104127287476),(1606,91882088771732427979923472),(1607,119989614136321549866778630),(1608,468429891147571236),(1609,434195),(1610,250087464424338234599222149126),(1611,8523849825),(1612,140203236540614),(1613,10883930309550351187974),(1614,109413689352324),(1615,972864940955304072),(1616,7969817686545936883848),(1617,905324140684271752),(1618,128657961754787),(1619,972865490711134341),(1620,127005875265686),(1621,140202833830078),(1622,1062975420973605028),(1623,905319193620234374),(1624,1139539363417817152),(1625,1144045712898310318),(1626,130857723101377),(1627,140204511338671),(1628,114905475432540),(1629,8117540285412583686278),(1630,2150158270771006041674036698923024),(1631,864791745782644800),(1632,1144013822228578430),(1633,1044949476518174896),(1634,1044961019443609733),(1635,125907571703941),(1636,1148518522240098451),(1637,572024229798092847),(1638,864790645331607616),(1639,127005875388566),(1640,120959433629843),(1641,124809335308436),(1642,1044931882184147077),(1643,127554959843461),(1644,1126031314254446770),(1645,127555161342085),(1646,140200014921903),(1647,68725986951193),(1648,12282380423),(1649,8412688190593211465860),(1650,950359038251647110),(1651,116010624647302),(1652,9408965508355631825110),(1653,7896030720696392024215),(1654,887305894756647045),(1655,3837386693623241170979),(1656,100617260679327),(1657,292768063659704337),(1658,2150185509078721673959301611405318),(1659,463926292795432998),(1660,7969961814379738636420),(1661,436899746289295377),(1662,999917328065290387),(1663,68916889231294380517785732),(1664,130857454854307),(1665,999917878962077875),(1666,8560190061397178253444),(1667,1148545463832297638),(1668,8560190076241860485272),(1669,824257699868868660),(1670,1139539913710534820),(1671,1044945627421900945),(1672,127008962560183),(1673,486445391383437348),(1674,1144042962843959422),(1675,3837377684774920298501),(1676,1008905833407463520),(1677,65289890285396626502729873),(1678,436896996301938708),(1679,1031443076018151572),(1680,65289890285392777876488328),(1681,4058752127208773902383),(1682,100617461858437),(1683,99517748945029),(1684,980477830443131674390876635142),(1685,815242252465094680),(1686,140204578537530),(1687,139105000063195),(1688,139104060399742),(1689,8707908163813036818580),(1690,130306759041148),(1691,127008962543789),(1692,76775128338642014221664419),(1693,68726255525965),(1694,1139541012483850294),(1695,129208187396260),(1696,698092031062720554),(1697,69827176415279),(1698,140203504943294),(1699,55528894341140),(1700,1148547112965374128),(1701,122608365330557),(1702,130857454641328),(1703,1031445272960598149),(1704,140200686018735),(1705,1013428677172789396),(1706,779214005940240520),(1707,69822948237350),(1708,3557064729),(1709,106179065888221067641339624942728562917380),(1710,391847256133115929),(1711,572025878663061566),(1712,54429986775078),(1713,7969853718641088053381),(1714,12819243073),(1715,486445391383273517),(1716,571991241227903023),(1717,125907034874022),(1718,81915763957782),(1719,12752183431),(1720,90716957892709),(1721,118761685926023),(1722,571992890495377446),(1723,35738087776304),(1724,1139541563179376841),(1725,1053962173263970376),(1726,1148557008704413910),(1727,810731505945059460),(1728,1044961021390069924),(1729,1126025815018324131),(1730,140204712960205),(1731,1053968771273293926),(1732,8634058123378244501636),(1733,8634067138275356328137),(1734,128658230165701),(1735,1053965472738410592),(1736,1053962173935091798),(1737,391848905669009433),(1738,1126024166086426771),(1739,1144053409278304382),(1740,8634121187518869880996),(1741,855784545118765200),(1742,1067410293070250052),(1743,127008962437299),(1744,88515048620080),(1745,1126026915805282487),(1746,1148547112965390514),(1747,1044962119425351856),(1748,99516809420947),(1749,1148547113099509926),(1750,824256599485087880),(1751,1139539363954925765),(1752,118210990366873),(1753,140203706007647),(1754,140195182403647),(1755,9224403481030305554610),(1756,88860733674071217379139630),(1757,1148518522240049296),(1758,1044962120432017571),(1759,130857723297937),(1760,1040432129840840838),(1761,1053967671761666148),(1762,75566645439072129009475747),(1763,65289927142855976902885510),(1764,1053962173263577112),(1765,12818325536),(1766,104465887043750),(1767,7969961797884983795848),(1768,140203706245335),(1769,68916741657339591616790665),(1770,8412688190593211465865),(1771,869290396399902854),(1772,8523265057399088816262),(1773,1148518522240098457),(1774,127006345191574),(1775,571991241227771935),(1776,8671001163216125796516),(1777,589330793883374830065117896774),(1778,968374537212395673),(1779,9335106465120503660568),(1780,684616966711271448),(1781,79792941346134117385961476),(1782,9224187286254737596550),(1783,1139539913844867250),(1784,7969939305727585042580),(1785,314473646127153998485709750338),(1786,9335119983066211582004),(1787,11073413173),(1788,729663412841652244),(1789,9335178528212301586610),(1790,69825498456123),(1791,69825498456095),(1792,138546988474418),(1793,15301296181),(1794,463924643527991334),(1795,6308945927),(1796,1338772741642229448518014897012740),(1797,117656267792451),(1798,114905475416096),(1799,5645379307872216162366),(1800,3837386685926861209608),(1801,534855084482293100259620347957),(1802,1765480330611736622),(1803,864780199165861952),(1804,32945885226412326380421124),(1805,7969961814379671527572),(1806,1031443075883933894),(1807,47834259251231),(1808,9999671349),(1809,116004785676358),(1810,7379269639968649707585),(1811,6752080344761529720905),(1812,6752080344761731047497),(1813,1040457420286083208),(1814,119988322805685195720671236),(1815,69218973071709751813021830),(1816,436899744678412305),(1817,139103590187171),(1818,1135007170179113014),(1819,100064081748033),(1820,8560329678483788947592),(1821,69823350890528),(1822,499958389288804420),(1823,972877037260972178),(1824,864791194013007925),(1825,684616968858771480),(1826,8781713125361339564064),(1827,563017030812082268),(1828,999917878961954963),(1829,824253850504642696),(1830,99516876472364),(1831,99514124288044),(1832,314468205850253739165141688342),(1833,60480119693379),(1834,35738289020945),(1835,1135006622973837436),(1836,130299040931876),(1837,69823841719803698333499526),(1838,972865490711117969),(1839,139104999973069),(1840,1044935730676400291),(1841,905324141422559366),(1842,1324114368627302439),(1843,75566497784037700388667526),(1844,1067479570826682530),(1845,3691421721),(1846,118779397026608461018873860),(1847,968374536876777616),(1848,3556933651),(1849,792724804889419921),(1850,9297983254902872915992),(1851,4612154448320548937796),(1852,4686022489956019560503),(1853,125357748199527),(1854,1031423832416788613),(1855,815240603197677592),(1856,8412688190590057349257),(1857,1139548709803753688),(1858,887299847174111366),(1859,1031445275443667077),(1860,905313145903448198),(1861,8449581673790412365958),(1862,564561111473924030507882152068),(1863,51133398310982),(1864,1035927430970384486),(1865,21103969159436033373218885481657401350),(1866,8412688185092163657860),(1867,240188780256037494288187375622),(1868,1008905833206161504),(1869,8634121187518869881037),(1870,237708971168674583382570696710),(1871,99517749035141),(1872,1010196855010560369844457848877),(1873,631424986016823653483358371992),(1874,11073396756),(1875,391847256401567769),(1876,8523418200130002002054),(1877,8449581673791553421446),(1878,2089281327771814240621441486815236),(1879,110513066713241),(1880,12080422970),(1881,89070643503128),(1882,3837377684775188856877),(1883,29140078198789),(1884,90716622331972),(1885,1582149281112950643513230092304390),(1886,16912474191),(1887,68726255485005),(1888,68725651382317),(1889,529870376669163829950157144080),(1890,53331616079897),(1891,1126028564334477490),(1892,5172633490588159989625807951028402),(1893,9371729704300569567366),(1894,9297978736455878959163),(1895,9408839397670125191322),(1896,3984965149814423920645),(1897,1008906378532102207),(1898,1135007169977425940),(1899,139104127500388),(1900,9335119977568653639776),(1901,12214247475),(1902,1008906378532003860),(1903,8560149529000330535046),(1904,42374213554898206635032649076252754072),(1905,125906229526664),(1906,3984960646213118894125),(1907,4612149944719243649069),(1908,1013409432699347080),(1909,140204712960220),(1910,77077839557530718309712017),(1911,119688268305301607734149186),(1912,1044961019443855523),(1913,70125851980432551536304304),(1914,1049456922959585427),(1915,122605680648262),(1916,309508586273183539191775100934),(1917,15369576621),(1918,71335183677958597983371412),(1919,1148557007898992794),(1920,118210252169363),(1921,1148548761762906291),(1922,12818325529),(1923,1044961021591658672),(1924,5839020054),(1925,963858841145106578),(1926,1148555359705391326),(1927,68726255484973),(1928,125355869315164),(1929,125355869315179),(1930,8117297059694409564297),(1931,8117540279915025473684),(1932,563007134804320292),(1933,119688268377359201771995181),(1934,864790645331632192)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2470950,get4 s2470950 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2470950 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3c7e211842f0ca9 0x12f2790c4d11851 0x17dc6834e519ca2 0xcfc15186e29e47) (w 0x311c40442a386e2 0xacc13643719e3a 0xcc45588a3a988f 0x3c9617a89169e3b)) (q (w 0x38ca669ccd30b79 0x144c3a74e338426 0x379a793cc750da6 0x62c3724de78a3e) (w 0x1d2a0c5c3730682 0x1b34367843f0b1a 0x1f5c20f87cc86e7 0x107e3ee87d10f0a))) (q (q (w 0x1f2a2c6c5ed1641 0x23e41ab836514c2 0x1f243ee8e3705ea 0x2f141cb441f883e) (w 0x2f163568aab0dc6 0xc1406f86970b5d 0xd7c5e245af861a 0x3cae23e868a9e53)) (q (w 0x3482723c6af1c8d 0x36d425e4f2d8062 0x36d60858c5f183a 0xf8a516c3bb1459) (w 0x14ac63644bf897e 0x3cc6359869a9e5f 0x2ad25ddc6b91775 0x2a9419a4ab586de)))) (q (q (q (w 0x312a552c6a70906 0x305c7634c4b804a 0x89c00a80fe9e67 0x28644c28e6300da) (w 0x160c2bc81990c02 0x22c426e852308f6 0x15e42a38b9b0f8a 0x174c478864908f6)) (q (w 0x3cd626e8523091a 0x66479a83131cc5 0x15e42a387c50b06 0x3cd626e852308f6) (w 0xc4c4dc8091195d 0x160c0cc80fb0696 0x11ec2bc85470f8a 0x23f23e2c4dd0a46))) (q (q (w 0x20e43e2881f0406 0x151c46488031e6a 0x23c432485791736 0x13742e9852308f6) (w 0xedc25447c581be 0x6400780170766 0x1f1460b44318862 0x23c472f86390862)) (q (w 0x1f1629184dd0ba6 0x1f9c47eca770fd5 0xf2c75285bc9373 0x3a9632684309cbf) (w 0x1034514820f0769 0x362279ace8b0bfe 0xc126c4c3cd078e 0x34c5f44f379db6))))) (q (q (q (q (w 0x33643794be98282 0x12746734cd98d8a 0xbe407a8df09e73 0x26fe2fe89be9e77) (w 0x2bfe4e78eed15fd 0x1b8c06281db168d 0xdbc4f68d5713ea 0x1cda062c2a3004a)) (q (w 0x1b8c30681dd018e 0xa8c01289f50682 0xc7c0c6811283bb 0x33d473b41138646) (w 0x1cde243848517ba 0x338c256800b1e59 0x1a6c68b8736968f 0x3bb64c383a69cef))) (q (q (w 0x27d40b0816304c1 0x16f20b0c6b90682 0x9861ea8225077e 0xefe2fb8da714c1) (w 0x1a6a02fc21f00bd 0x18a796c2e50d72 0x12442638a210aa2 0x1abc5768c0a9443)) (q (w 0x302e369862f0d9e 0x96279ec4eb0d35 0x39c22fcc06d0bf2 0xf6c6da4f3f81c6) (w 0x276409f4db58bd6 0x31366478c4c93b3 0x4fa49ec51b1279 0xd9c173830d143a)))) (q (q (q (w 0x244c183839f06d2 0x1b3250ec1b301d2 0x2e9a750c6cf1d42 0x123475240938126) (w 0x2e9e2548ba71a1a 0x3624360863911e1 0x28fa478cb1b0a8a 0x2efc53884cb034a)) (q (w 0x1ef447888ad056a 0x1f8406f8f210916 0x23c62cf895701f6 0x23c44628e831735) (w 0x29c62478e3e91e3 0xa740558c9b1cc9 0xe6418f833f02fe 0x1acc1ac82eb1aee))) (q (q (w 0x2efe45387bb1637 0x326e1ac8bf30b89 0xbec11a8e731b75 0x39ce78787fe9ccb) (w 0x23e2741c21506a5 0x3a963f088d991b2 0x36a43c18e4b06a5 0x36ec033808f1a4e)) (q (w 0xafc1cd4f2185ea 0x3d063a88e6506ae 0xbd47a08b2f0f05 0x2cbe6d488630376) (w 0x87410a8e731189 0x3a944658517165e 0x3362597c8631196 0x149c79c8d871b96)))))) (q (q (q (q (q (w 0x23343de86d91a62 0x540b44e738ba6 0x1aa41c4886b0b3a 0x12347648ee11d4b) (w 0x191c31c86411b0e 0x1f840e082f51ce6 0x1672739c8cd0ba6 0x23c35485011e1a)) (q (w 0x272c6738f25041a 0x3ec18a87bd1b76 0x174c739855b05ea 0x140643188cd165e) (w 0x218c2808dfd1099 0x23345b7884c8a03 0x137c22b4b2f90c6 0x140445f8b2f0fc2))) (q (q (w 0xcdc1ab839c965f 0xe763f081390202 0x12ac256851b1b19 0x298c7484da59b4a) (w 0x3c9410e8b2d1e42 0x2cbc28088bf0f7a 0x2cb42918eea965b 0x2cb65978501117e)) (q (w 0x151c655848d1d49 0x191c31c8d870d7e 0xbd429186bf0db2 0x2cb45978501117e) (w 0x8d40d9839c8a03 0x3ec07a87830fc2 0x3a0c18a80df01fa 0xe7643182f50a02)))) (q (q (q (w 0x313a280c0f115ad 0xd2c4654ad78c5e 0x18bc10e88c4965b 0xd243ff86b30d9a) (w 0x3a7c3c14b2f873a 0x3d418a4cab85ea 0x278a655c2f51956 0x18bc31288c50bfa)) (q (w 0xe741a487ff0d9a 0x2cbe3598b2f1956 0x21345978b2d0739 0x2cb6359884c873b) (w 0x2cbe36186c11b0d 0x1acc1a489a30ffd 0x268e426834b1196 0xc3c638848f1b49))) (q (q (w 0x3522638c7bd17ee 0x15cc6c38d450742 0x32ae290851b0ace 0x190c31b85471b0d) (w 0xe8c4e78aff122a 0x153c77649158f7a 0x19f42bf4aff8ade 0x1bdc3358925074e)) (q (w 0x1ef4655891515fe 0xe9433b89ac924b 0x26b62be85790dee 0x2b3c32186371b0d) (w 0x26b42a3854f130e 0x16f248ac7bd122a 0x24542538ca50c6e 0x3f407a87830b2a))))) (q (q (q (q (w 0x24564928c710626 0x11fc4e78b19074d 0x245446249258b02 0x2dfa48ac8bf1346) (w 0x14445228ba118ea 0x1acc1758abb0a32 0x21fc48a88cd06de 0x232c426839d106a)) (q (w 0x2a641a487ff0696 0x21341a588cb0d66 0x69470689f0922b 0x24ec51983a7013e) (w 0x2132437c2db10de 0xd2c46589a39536 0x1d3428c8aba935b 0x1b8c4fa82a304ca))) (q (q (w 0x21fc55585390d66 0xd243ff836f05d6 0x20d4426834b1196 0x2c5459b4acf873a) (w 0x261c1d389cf08fe 0x22fc0e789250a9e 0xd2448a87e1135a 0x2b3c46684df0f7a)) (q (w 0x26b445f89150fc2 0x24962a58924959f 0x1b8c13281650ec1 0x62c15183411556) (w 0x23341b786b313ea 0x2b3c45b84d9124a 0x1f844d688bf039e 0xd243ff87bd122a)))) (q (q (q (w 0x232c1ce883505d6 0x4e23b0c84d0696 0x2c7a083c107034e 0x137470e41a78c4a) (w 0x1ae44af491588f6 0x257e17c897e924b 0xe7441a89111099 0x38fa4bfc76110c6)) (q (w 0x137c4a084ab0d4e 0x29143f049ad8a46 0xbac4ab88b7135a 0x20d45df88cb06b2) (w 0x255e3b08863073a 0x291445b84d111e1 0xbac4ab80fb0fc2 0x2efc465852306b2))) (q (q (w 0x1d84431839d106a 0xe76426897f117e 0x2c923b0c21d0b7d 0x29f446248f18452) (w 0x29c0108d5a92af 0x4fc1cc839f031a 0xb9c18681c10272 0x9dc74b497f860e)) (q (w 0x1afc37a83510a56 0x213454d835d1196 0x297c47c8357053e 0xe741c888a70f76) (w 0x28743f049ad919a 0x1eec4d686db00c6 0xe442ad88a710fe 0x1f824d6c39d1036))))))) (q (q (q (q (q (q (w 0x145c5c688cd10de 0xe7440d87bd192e 0x361a437c9ad10c6 0x2ff433184451a62) (w 0xb6c342868d119a 0x232c32089ad10c6 0x20d2567c5fd10de 0x2f441b788b71906)) (q (w 0xc1c07487e10dc6 0x195c1728acf0d72 0x232c3208685109a 0xad41ce881b10de) (w 0x26b443182db07d2 0x246c426486f8bfa 0x2b3e1ce881b01d2 0x7e41ce83051035))) (q (q (w 0x2b3c3f0806d04ba 0x17ec4d6886305b6 0x2132437c86f112a 0xe7440d886f05ca) (w 0xf2c270814690df 0x21be43788c4828f 0x3c6a57fc0eb1d6d 0x13542554b199646)) (q (w 0x8d47784b378916 0x31c60308cc496ff 0x28cc6eb8d511b75 0xc2a652c2db1666) (w 0x32cc5054cab81be 0x11f404886010d16 0x213453e87fe9967 0x1f8656787e0998b)))) (q (q (q (w 0x218c437834d1989 0x232c1ce881b135a 0x14ac492486f9346 0xb9418488c49347) (w 0x1d3a184c39d1036 0x28ec3a849ad991e 0x1ef403080670f06 0x1036270840c8f07)) (q (w 0x5266eb81491321 0x19c3c182fd1b75 0x29605283f28f07 0x2b3e25084a702b9) (w 0x3120eec6b903b9 0xe0437a40c58d72 0xb6c1d34cc58d7e 0x23d42888ab69aa3))) (q (q (w 0xc1c18682e7040e 0x3a4313862d1e7e 0x369615d83e49ab7 0x192436c8a851675) (w 0x21bc45f84df0a46 0x1ffc1ce881b0fc2 0xe744ab881a950b 0xe741c8835092af)) (q (w 0x21345428e7384ee 0x7fc28c88f4950b 0x29bc07680e51816 0x302e3cb8aed1206) (w 0x2efc41a8db112ed 0x2a14465884d00da 0x1f8443788bf09be 0x7fc2d28e7692ef))))) (q (q (q (q (w 0x272c31388b7120a 0x2efc2f688350d9a 0xb943f088a70f76 0x2134359839d1036) (w 0x25dc44a8a851196 0x39cc4e287fe873b 0x23321cec39d118a 0x20d41ce87831e52)) (q (w 0x232c3f0887f177e 0x22fa1cec84d150a 0x1e0e3f0886f09be 0x23323ddc249066d) (w 0x2b2c4e788351cf2 0x73c3de83a706ae 0x22fc3f0839d10c6 0x2cb436747bd90de))) (q (q (w 0x213240dc50b1196 0x232c16d8b2d0f7a 0x206c3c18a1f08fe 0x21bc45f839d10c6) (w 0x2e6c1eb47bd8fc2 0x73c2c18443165e 0x1e0c3de852301f2 0x22fc1ce88630fc2)) (q (w 0x18f4184481b90de 0x1b642238d87109a 0x206c254869f091a 0x1f840e785230b06) (w 0x1ffc3c1886f117e 0xe7443187bd069a 0x1f8429189d101be 0x22fc1ce88630f7a)))) (q (q (q (w 0x255c426430990de 0x354c6c386d90c7a 0x1ffc1848c171676 0x1f840e78523069a) (w 0xe7443187bd0f06 0x237a184c86f117e 0xe7604a808d012e 0x7e41298d65066d)) (q (w 0x1e3c1ce804b120a 0x13c3c9804d17be 0x245da8ce08f07 0x73c3da47bd8f26) (w 0xc1c06f815313ae 0x1fc23dac04b009a 0x4c00880090f06 0x320c3da87b08f07))) (q (q (w 0x1e3c0288a750f0e 0x134027833706ae 0x1ef43c782e50f26 0x1461ce86b90f06) (w 0x1443bf83811add 0x4c00480110f06 0x19043b040518f26 0x1d8607d8c18873b)) (q (w 0x1f023c1c2eb11bd 0x441a5896d1536 0x6c3c9c0130012 0x1ed600980090022) (w 0x1e6a3dec35911bd 0x3423c9c1c10f26 0xa42d440d1890e 0xd2c3e047e19462)))))) (q (q (q (q (q (w 0x1e4e3c9801a8f83 0x1ffe00480110026 0x3ac0718c7315e5 0x1e3c0d681bf0276) (w 0xc8419182a50ffe 0x4400d8eb300a2 0x240a075c0130012 0x1ffc3c780eb026a)) (q (w 0x3ae0098eb300a2 0x3acc07581331205 0x3782075c0510026 0x1e4a099c2210b26) (w 0x4c75980090022 0x94a075c0eb0f1e 0x1ef41cc413585b6 0x14404b8095011a))) (q (q (w 0x4400487f101d6 0x1e3a075c7b50026 0x4c75980eb14ea 0x25c04a80510f06) (w 0x75c0a940eb811a 0x254046804b009a 0x3ae3da80eb01f6 0xc1c1828c9b11bd)) (q (w 0x1e843d5805105c6 0x25404680970082 0x24008801b0fe2 0x106075878f0026) (w 0x104027804b0269 0x1e3c171830503f2 0x35ca020c05101d6 0x3ae020848b09a2)))) (q (q (q (w 0x1ee209ac1cf1dd1 0x1b343c5862f1ad6 0x13c25c86910692 0x10409a8eb30216) (w 0x1ec402880130096 0x146420e404f81d6 0x31d457686cf0a82 0x1e2c4f686b31742)) (q (w 0x24008834912da 0x1443d087ab0026 0x3acc085855b009e 0x12c020879b026a) (w 0x3ac3d880510026 0x237a027c79b0f82 0x23404b80951b26 0x14402780eb0f62))) (q (q (w 0x1e1c26f8760809f 0x1fc2027c041009e 0x5540d281cf151a 0x1e1c18384df01be) (w 0x24026801114ee 0xb8c020804b0026 0x25b4028804f0f1e 0x2600480110026)) (q (w 0x2be2008c1810731 0x17bc184401385b6 0x12e46d83088083 0xf92026c5c10569) (w 0x17041f3404f8b82 0x2362c8830880a3 0x167204ac5970611 0x170433940978b82))))) (q (q (q (q (w 0x4d6333830881d7 0xc220aac5db0611 0x177418441ad8bbe 0xad62f08308837f) (w 0x9021f2c5e30611 0x17043d142418b82 0x10762fa830887cf 0xc222c8c5f10611)) (q (w 0x8f418445978bee 0x16662cc8308847b 0xc222cec5d70611 0x19b418445d78cc2) (w 0x177633483088bb7 0xc221f0c3e10611 0x8dc184423f847e 0x17662ec8308846f))) (q (q (w 0xc2211dc23b0611 0x215418445df934e 0x178e51583088bc3 0xc222f7caa30611) (w 0x2b8c18445f19542 0x17de56083088beb 0xc22330cb3d0611 0x2ef41844667966a)) (q (w 0x19b655c83088cd3 0xc22051c0a30611 0x26bc184467398fe 0x1e0e64483088ec3) (w 0xc223c3c9a90611 0x3214184478b949e 0x1e4e64383088f1f 0xc222d3c5a70611)))) (q (q (q (w 0x2824184479b9406 0xabe2e082ae8f43 0xc2202dc05b0611 0x2ebc18447a398aa) (w 0x1ec645483088f57 0xc223dac9070611 0x36f418445f38be6 0x1ef669b83088f73)) (q (w 0xc223e0cd7d0611 0x36ac18447ff9b46 0x20d657783089037 0xc22426cddd0611) (w 0x247c18448559b82 0x21be472830890c7 0xc2243fcda70611 0x253418448959b3e))) (q (q (w 0x22a66ec8308914f 0xc2245bcdef0611 0x38ac18448bf9952 0x232e6fd8308918b) (w 0xc22466c9bd0611 0x344418448db9c72 0x2396530830891bf 0xc22483cccf0611)) (q (w 0x1704734491f9cb6 0x1eb63d68308929b 0xc224abcd010611 0x288c184461f8c3e) (w 0x269e754830892ef 0xc224d4cb770611 0x320418449af9362 0x26f668383089363)))))))) (q (q (q (q (q (q (q (w 0xc224e5cf230611 0x300418449d1941e 0xefe1df83089407 0xc222fcc5f90611) (w 0x107c1844a099836 0xc2664c8308883f 0x32ca0fac5c103e9 0x17046d24a0f8b82)) (q (w 0x19ac1c186f68b83 0x288e3568b18943f 0x119a515cc670995 0x8f40d644679b66) (w 0x11f463b41ad8b2e 0x3a46fc4a4f8c02 0x3fc4384a618f4e 0x2ed2542c0090262))) (q (q (w 0xd2c3f88e671202 0x1084215842d150a 0x2a16004896d0d7e 0x156c26f8c690861) (w 0xc4618880fe9543 0x10846968ded01fd 0x2a8e00483110efe 0x2e1435f8b6f0efd)) (q (w 0x29844b68d93176a 0x2dbc5a04ab98012 0x24210842b085a 0x2a16542877e9583) (w 0x5d42798ab90a85 0x1594057871d0ece 0x6443a1839f053e 0x70428585610732)))) (q (q (q (w 0x10b45608a8518d2 0x2ed23b3c0090ed2 0x298435f8b851222 0x2d04004842d18d2) (w 0x1084215842d10e2 0x37c3b34a618012 0x25b23b3c77f14c2 0x298600488711616)) (q (w 0x2a8c1ac83331019 0x4e41ab81010622 0x298406f81b30732 0x1d9a188cac10262) (w 0xc4618888271582 0x10b436d8aa100c5 0x1f4c1c884210856 0x1e023b3c0090622))) (q (q (w 0x1ddc67d8c9517f6 0x12b443884e10a16 0x24141ae80df03f2 0x23e414f896d1236) (w 0x1d0c1d483b314be 0x6c1db83b90ed2 0x10b418887d31542 0x1d0e004842b0842)) (q (w 0x20360048bb51709 0x1e9c40689111681 0x1d9c3bf86bf0e86 0xc443e98aa10036) (w 0x242158421085a 0x20360748c048e87 0x4524b6c4d3098d 0xd6c0f34115808a))))) (q (q (q (q (w 0x7ec1838b811896 0x18aa0f3c2e5060a 0x1b344d0828109de 0x1ce40f34a618d66) (w 0x1ce61ed8dea83cf 0x2a1667c8121194d 0x261a550c5170da5 0x2404f49878012)) (q (w 0x25c60048970813f 0x274a503c009140d 0x244e449d38012 0x273e00489ce9393) (w 0x263251dc0091475 0x24565498d8012 0x108600484209547 0x10b21dbc009076d))) (q (q (w 0x244ca442d8012 0x10ae004842a932b 0xeca1dcc0090771 0x245c243b38012) (w 0x2b060048bf69573 0x2b4a50cc0091431 0x240514acb8012 0x169e00485a68147)) (q (w 0x2c323d0c0090f41 0x246724ad38012 0x2bbe0048be295c7 0x17ca579c0091bd9) (w 0x2442a45f38012 0x2be60048dc690ab 0x22a2585c0091bad 0x2443848a98012)))) (q (q (q (w 0x2c360048e2e90e3 0x247a58cc00919cd 0x24731491f8012 0x2cbe0048cba965b) (w 0x3a2259ac009195d 0x247454b3d8012 0x269e00489a696ef 0x2da5c2c0091d55)) (q (w 0x2476f40b78012 0x2ed60048f34975f 0x3c725dec0091d09 0x245014bbf8012) (w 0x2f8e0048d889407 0x51a5fbc0091d95 0x2465241478012 0x26004814897f7))) (q (q (w 0x2cda0a4c2d9158d 0x42c4f642d981f6 0x4600885c49803 0x17e22e2c11d013d) (w 0xe045fd45f9847a 0x301655183a697f7 0x30661df80671545 0x12c19a805316cd)) (q (w 0x21225b3c23d10fe 0x28ec1c54c1b94ee 0x1a146df81a3055a 0x2122625c6f30de2) (w 0x165c6254c5594fa 0x6a41cc4c67826a 0xc041a84c7386ba 0x287263fc39118ef)))))) (q (q (q (q (q (w 0x107c3d98877113e 0x319a20fc8c300c6 0x192420f8c818d7e 0x107e460839118fe) (w 0x18c642ca770fb9 0x2a2c1cb4c878722 0x161c6398c9506b6 0x1bcc64188f69913)) (q (w 0x1342408ce9190a 0x2b8433186850c02 0x26ac6988c690a4e 0x212464386db0d7e) (w 0x31fc16986490722 0x315662a88bc95c3 0x107e4608ae1083d 0x2b866d8804d1905))) (q (q (w 0x1aa263fc34d10bd 0x321e2cc8c8585f6 0x4fc09d81b114d5 0x230420f8c7e9933) (w 0x10844cd8edc98ff 0x51406f80f301f2 0x31a46c784a9095e 0x56a0a2c69f0d82)) (q (w 0x2e45634c9b9616 0x2a8c4e68b0b0162 0x8d43a88aef06fa 0x32960a28a9e8163) (w 0x24b40fc8d0d1179 0x2ed2654c2e314de 0x3b6436c4bb589c2 0x32960a28ca5195f)))) (q (q (q (w 0x2c2c0e5837d1391 0x2a8c4e44cb38d4e 0x32cc0ae80671977 0x125e3538497093a) (w 0x3e400d859b1909 0x125c63484ad01e6 0x5861318160990b 0x1aa42cd801b003a)) (q (w 0x2bec17281190652 0x2a8c46188490142 0x21dc44f83570702 0x128c24b8c690f66) (w 0x4743dd8152999f 0x2466783a7130e 0x1a123ddcc850946 0x321616d86390bae))) (q (q (w 0x5143dd8ca91061 0x165c642414598d2 0x18f631e8a148f77 0x1fec42f81451949) (w 0x22f40fc8bc6828b 0xb8c3fd892d060a 0x1b042128cae942b 0x8e433282bc978f)) (q (w 0x2b3c58583a3074a 0x126c25084a71d02 0x284c56586a8990b 0x284e24d84a10b26) (w 0x8e41358bbd04a5 0x56458583a50232 0x284c7408c85159e 0x129c250849b0d82))))) (q (q (q (q (w 0x20c21d2c85f178e 0xe960a283a5142a 0x8f43ff848f0f69 0x1a344ba85968943) (w 0x110c45e820305b6 0xe946c78d8d0896 0x1fec42f81450776 0x2542eb8622828b)) (q (w 0xf2c3c143a58d82 0x107c0a288c08f6b 0x31a46c5414598fe 0x51460d87dc883f) (w 0x1ffe4fe86f4828b 0x147c3618b9b18a9 0x230463f81450ff6 0x5141a58816828b))) (q (q (w 0x2dbc4614a139182 0x33a25e3c7dd142b 0x10bc3318c4b1dea 0x1afc35480eb129a) (w 0x87468c8b19178e 0x284c42f88490626 0x51440b82f51182 0x306c5018bc69837)) (q (w 0xbd469283150036 0x284c42f8e991092 0x257a501c145102e 0x28c4080827d1a82) (w 0xe561758321072a 0x3744345840109c9 0x3b6450c8f33146a 0x4d43398a090c8e)))) (q (q (q (w 0x174c1ca8c810b2e 0xc3c45e8b6f1186 0x21240fc821d1a32 0x23040d9834f0ff6) (w 0x284c42f87dd1d32 0xe2a5e3c145102e 0x165c3c386730bee 0x17dc6798eac8bef)) (q (w 0x6c00e8b6f1186 0xc5435286a105f2 0x20c476982eb178e 0x6cc74c8b191406) (w 0x227c1a788490ff6 0x23040a2881710ee 0x230e509885f0fba 0x280e3ee8d931165))) (q (q (w 0x3b6477f85510ffd 0x166c63486d90c8e 0xbdc00a848b0d52 0x230435f8145102e) (w 0x212450188308fff 0x284c3ff8c0710be 0x28540a288171186 0x284c42f87dd1092)) (q (w 0x230e26985de8fff 0x171c501c5970569 0xc941ec86570452 0x42c1b28c5f17c2) (w 0x286433d8c7c864b 0x17dc120825304b2 0x6c030806317da 0x1a9435082f505ee))))))) (q (q (q (q (q (q (w 0x1ffc4608da91426 0xc522fbc145102e 0x1ffc2fb8a1581f6 0x5a2fbc145102e) (w 0x3ac32386a9092a 0x54c05e8a250d1a 0x2f7c0338243048e 0x241c03186bf1b76)) (q (w 0xc4c4608a130232 0x8743ff830f1a32 0x90e0a288170bee 0x2ce403683c11121) (w 0x6940d481b702a6 0x8b41158101072a 0x30c18f832112ea 0xffc240439585d6))) (q (q (w 0xadc4f8825b056a 0x191c47b838b1432 0x165c3c381350ce6 0x21241ca86bf1902) (w 0xc4c0fc834f0ff6 0x17dc10e88bd1a32 0x51440b88c11da6 0x90c418806310be)) (q (w 0x1bc2031ca130ffe 0x135470d4145826a 0xe5617a8e7c8487 0x6a1ffc6410f15) (w 0xc5200dc2f705f2 0x2343544495894a 0x1ffe09a86f28bef 0xf2c5ec8499095d)))) (q (q (q (w 0x10404689bc8933 0xb6c65b87a09183 0x26f62ca83b88f43 0x12b2509ca911b19) (w 0x1444ca848b01e6 0x2ddc206820f043e 0x1042512c3cb00da 0x197a548c449088a)) (q (w 0x1b241aa4b398552 0xefa5bbc0630602 0x8f416d8ab11546 0x18c47388489563) (w 0x80c2f38a36978f 0x1b41f14bd98c5e 0x241a5f0c9b110aa 0x19c12e4bed85ea))) (q (q (w 0x312e28582d89837 0x3b0262ac4d514a1 0x161c1844c698a32 0x397263ec5a90b0a) (w 0xbac7984c7f8396 0x29062ff8a409903 0x6a642ce990629 0x17f464286a51452)) (q (w 0x32965bb8817043a 0x131c37b804d0269 0xbdc10683149953 0x8dc2cb8922995f) (w 0x17ec4ce4ccf841a 0x17f44f18ca499c3 0x22f43128b77102e 0x2f1c03187fb0c5e))))) (q (q (q (q (w 0x2dde1b28bc48ff7 0x2f1e10e809d0f15 0x1d42652ced31225 0x329417a8c851e0a) (w 0x3aea642c7fb042a 0xe7c1cc829f031a 0x227c09c87fb04ee 0x321440b80e90f66)) (q (w 0x13042844c858366 0x26e17e809a8983 0x7e410a8905102d 0x323a652c8490ff6) (w 0x1ecc183830501ca 0xeec39c4ce590ee 0x6c43c8b1b003a 0x118418a85ed1062))) (q (q (w 0x3abc07d88b31122 0x1c3c67288171896 0x1ecc3cb86fd0e9e 0x32943fd889f10ee) (w 0x1b3c28586cd087e 0x32143ee8aed0d66 0xa5a00dc84900c6 0x95439586fd84ea)) (q (w 0x17f469f80671602 0x205a395c2d3138a 0x6c17082e5142a 0x32943fd872b117a) (w 0x32143ee86cd0c4a 0x6e03188490d66 0x90239cc6011375 0x4419048318572)))) (q (q (q (w 0x461718a6f060e 0x1fea448c62511cd 0xf8461848b38692 0x241457688a49897) (w 0x18b431380ed01ca 0xb9435986cd060e 0x18c44f88770f66 0x217a031c8171092)) (q (w 0x18c00dc01b1166 0x3a439587dc80c7 0x22f410c8645060e 0x6c40b806305ca) (w 0x12a00dc8490ff6 0x291c4c840639832 0x3fa395cb0b0472 0x25c23d9c015001a))) (q (q (w 0x1d2a3eec3cb09c2 0x37fc21447fb935a 0x205e55d850d0a26 0xdda29bcb8b0a6d) (w 0x14cc4eb8c7b1a86 0xb9c0108537022a 0x4fc18689030d26 0x29dc07481b5060e)) (q (w 0x26a208acf3f101a 0x144c2b2437786de 0x2bc628453788d6 0x1722406c5650ac2) (w 0x2232424c45b08be 0x285c028848b127a 0x217e1e5891509ba 0x13742908c2900a1)))))) (q (q (q (q (q (w 0x217e42f83cb122a 0x21de2fe84e31449 0x2a9a44fc2db154d 0x17f444f885908ca) (w 0x11640da8562914b 0x22943eb801b08ba 0x21dc42f48a58036 0x17f418088a510bf)) (q (w 0x17442f582291116 0x174622f845b1092 0x174445185e71091 0x17443478b7a8ba3) (w 0x117422d84b690ef 0x22ce3888058914b 0x222c3fb8bd71135 0x22bc34a845d009a))) (q (q (w 0x217a43bc5d110ee 0x228c18088770bf6 0x338242fc5d10b0e 0x228c34b8585125e) (w 0x2a0a43bc5d10b0e 0x11642ae850b0916 0x226c1f783bb08ba 0x21dc44585eb0fee)) (q (w 0x1a5c34a885f0036 0x117422d84590ba2 0x5c60b883068ba3 0x12dc42fc6951091) (w 0x11640b8855c90ef 0x210a0b8cb8308ba 0xfba0b8c17105ca 0x210a45ec45b08b2)))) (q (q (q (w 0x27a48acb7b0d72 0xad434e823b0ce6 0x23a458e83e30bde 0x165c48a88af026a) (w 0x5c400d83e90ba2 0x17be10c878a82e3 0x1f160b887c51115 0x1a7c36086c3083d)) (q (w 0x1f1648a87c491d3 0x7e43eb806d0ec1 0x222c20e89051d8a 0x216442185d102e2) (w 0x222c55887c50036 0x22ba3b0c5d102e2 0x1744051892f922a 0x2412051c1711116))) (q (q (w 0x35dc15f899315ce 0x1f5c036884306b2 0x20ac05188591d8a 0x5c4445841d0ec2) (w 0x28e3e2801b0ba2 0x6400b800f0ed1 0x1f162278c028ec3 0x6a26ec4dd0035)) (q (w 0x137c00d45238a46 0x159e2b3801a89bf 0x6a292c5250035 0x11dc00d45218a42) (w 0x152e2a5801a88ef 0x6a2a3c5470035 0x153c00d45498a92 0x15362a6801a8a9f))))) (q (q (q (q (w 0x6a2b4c5690035 0x11ec00d456b8ad6 0x15c62b8801a88f7 0x6a23fc47f0035) (w 0x15cc00d45778aee 0x15b62b6801a8ae7 0x6a271c4e30035 0x136400d44d789ae)) (q (w 0x1346268801a89b3 0x6a2b7c56f0035 0x15d400d41cf839e 0x146e28d801a8aeb) (w 0x6a28ec51d0035 0x72400d45458a8a 0x71e0e3801a8393 0x6a0e8c1d10035))) (q (q (w 0x160c00d41cd839a 0x15e62bc801a8b07 0x6a2bec57d0035 0x15ec00d457f8afe) (w 0x6e2c0801a8af7 0x155a2aac55b0aa9 0x156c24045578ab6 0x13962ad84e48903)) (q (w 0x75a294c55b0a51 0x156c0ea41d78ab6 0x156e2fe8af083ab 0x23a22c0c09117ed) (w 0x72c0a448e989ba 0x227e300889e8293 0x3a6a20fc4dd083d 0x11c391493d8846)))) (q (q (q (w 0x60e0c18dde8e47 0xa8a0c5c6b90315 0xdbc6dc42a38d72 0x26b62cb8b669353) (w 0x289627181cf0b05 0x27c4c385dd0d15 0x28c1a58810948f 0x137476287d695cf)) (q (w 0x2f8c2564af189c2 0x244c1ab8786963b 0x22bc3eb8ae710b2 0x142c2ae85228f0f) (w 0x116425b84830956 0x2bc407d845d08b6 0x2c725b3cae710b2 0x19861f0848b0cc2))) (q (q (w 0x305c3308b671135 0x2164578878701f6 0x148a330c8af15ce 0x2cdc60b87878aae) (w 0x1e1c2554b1d81f6 0x1ee41884787982e 0x1e1c07e80f51896 0x250c0d08b1d0fae)) (q (w 0x1b6c1f0848b0996 0x2b9c42c866115e2 0x23a471186a88997 0x1f5c17b85991d8a) (w 0x3f407a80fb0ece 0x2b9c42c845d08b6 0x1e1e265889b0cc2 0x3b142918e230955))))))))) (q (q (q (q (q (q (q (q (w 0x29c258ec45d08b6 0x318445b4a718d4e 0x30542918be31bfa 0x305c53884ab095a) (w 0x21645788b1d0fae 0x132c44d878715ce 0x2042265c41d0cc2 0x1b9a051c4cb0146)) (q (w 0xd2c42c884306be 0x5c4408845d08be 0x22b2265c0a31116 0x12342a8854709ca) (w 0x1b5c32386390ec2 0x4d44668c670de2 0x4c426588af0d7e 0x222c0b888110696))) (q (q (w 0x229444d46618146 0x12b42aa84de8f0f 0x15542914843946a 0x16a431286d91a62) (w 0x120c34a88430776 0x228c2f680fb0f0e 0x19cc33087d70f82 0x22bc35f81350de2)) (q (w 0x222c0b888110996 0x6ec5c146618146 0x2164330854b0f0f 0x1afc09a86f10696) (w 0x5c440884cb115e 0x1fda051c0a31116 0x1a32265c45d10be 0x116c43b466188f6)))) (q (q (q (w 0x17ac26547c188ba 0x217e33b86f08997 0x28a43bc5230af2 0xe72452c89b0f82) (w 0x179c4458bb10796 0x21445285e50bd6 0x105c2098089010e 0x28c2e888110832)) (q (w 0x1e1c1a58858873b 0x1e1e05185d11022 0x21663c384d10739 0x122c25580fb03a5) (w 0x11ec02684cd032a 0x20442be8579017a 0x2b9c1ce80a30ba2 0x1b62266c78710b2))) (q (q (w 0x107e20f88e90c72 0x107c44585eb1179 0x28c2458c290776 0xe74266854510b2) (w 0x152c5e040a38f0e 0x1e1c29180a2873b 0x15f405e85788147 0x1e1e1f0896c899b)) (q (w 0x1da43b082f71411 0x3f407a85210a36 0x279242cc4ad0952 0x178a2c8c591011a) (w 0xeec42c48a5843a 0x22f675e88ae90b3 0x132e26580a30cda 0x20aa3e0c5ed0f81))))) (q (q (q (q (w 0x3af408588af1362 0x228c3e0c7c1097a 0x1f5c44583e30996 0x134426f84dd1136) (w 0x20ae051845d08b6 0xfbc2418859115d 0x116c22c84b71d7a 0x5c440880a308ba)) (q (w 0x233623f89ce90b3 0x23a641585ed10b1 0x279623b85210af1 0x22f2538c48b17c9) (w 0x29c428d87611782 0x21c04288e91d86 0x106420b84130112 0x228c41580a313ca))) (q (q (w 0x1bdc45e40859116 0x1d8456685d7131a 0x11ec2bc801b0a36 0x20ac4f28085083a) (w 0x161c42440858146 0x214044c5e7010f 0x146c3b040859146 0xf2c2fd8579142e)) (q (w 0x21441589e508f6 0x2484156826c8827 0x188c2fe868513c6 0x204433186c50dee) (w 0xab62c9863702e2 0x22f220bc21d1a7d 0x104c44580a3055a 0x1a044f142ad810a)))) (q (q (q (w 0x12ac0a685fd1dc6 0x146c2be8579165e 0x20441568761091a 0x214209888b02e2) (w 0x173a042c82b13ca 0x1da411482370bd6 0x3f407d80f51886 0xfa422f845b1582)) (q (w 0xab60b88811043a 0x134425f84cb1135 0x17f4156441387d2 0x12a2156c0850826) (w 0xf22209c4f709fe 0x104c3b0852112e6 0x13741e585fb142e 0xf24156888a8793))) (q (q (w 0x28642fa42ad810a 0x2454457854f010e 0x21415688a308f6 0xf260e78156810f) (w 0x21c445808910b1 0x21e44d82ad1146 0x12fc3eb87c11115 0x226c04384df09ba)) (q (w 0x228c051845d08b6 0x24ba043c085055a 0x21e04280870a96 0xf843c98be30811) (w 0x22623d84dd0a8a 0x106634582490569 0x175c04f85490ec1 0x103c1e384190bba)))))) (q (q (q (q (q (w 0x13740428ae50812 0x14842c1441988f6 0x27c20981990ec2 0x1374042806b07f6) (w 0x152459e8b2e87f7 0x10445f184f709fe 0x137404285dd07f6 0x104222dc41908f6)) (q (w 0xb342a483fb17c6 0x21422d868b1432 0xfee20c847b09ba 0x1a2c50c854f1179) (w 0x222c23d83fb0bae 0x21c2f285ed0bce 0x21415688a30146 0x153c4d288ae810f))) (q (q (w 0x1fd405188ab1432 0x17d445e43fb85a6 0x1744445847b07f6 0x214043881102e2) (w 0x21605182ad1146 0x122c504808d1425 0x117422c88e0810f 0x21605188ab010a)) (q (w 0xf843c984f917c5 0x36a2051c4d3134e 0xd2c41b4171843a 0xfee10e8978855b) (w 0x106628285070d51 0x381222cc4ff1139 0x16da18dc6970636 0x363434e85fd0c82)))) (q (q (q (w 0x1d9a22dc6c10d86 0x2d3400b8019001e 0x3c29384ae88bb 0x1b0c360869f0072) (w 0x7dc06e842088bf 0xcfc114815f04be 0xdbc6ab81010682 0x61c70444cb93da)) (q (w 0xae43444187808a 0x13fe11e88a689f3 0x237c11e8a5d07c5 0x141e23b85828a0b) (w 0x24d22e8c0851211 0x2141bd45f5810a 0x1a060428a6a86f7 0x22123b0c08514e5))) (q (q (w 0x2141044767810a 0x1c2604287088413 0x1c5a3a7c0850e9d 0x2140454717810a) (w 0x1c6604287188117 0x1c3238ec0850e39 0x2143a9470d810a 0x1d7e042875e8ea7)) (q (w 0x1d2a383c0850e0d 0x2144ae474b810a 0x1f060428b6a8ed3 0xde21b6c08506d9) (w 0x2145ee4379810a 0x1fd604288808faf 0x33d2408c08515d1 0x214694482b810a))))) (q (q (q (q (w 0x21660428c209093 0x309a0b3c08502cd 0x2143b24881810a 0x1f6604287d88ecb) (w 0x10a2442c08511c5 0x21464a4429810a 0x226e0428ba89117 0x3a7244ec0851d59)) (q (w 0x21465e48a3810a 0x22ae04288f4914f 0x3be2315c0850c55 0x21423848af810a) (w 0xdce042837288e3 0x3c9a45ec0851ced 0x21439b48e1810a 0x238e042897e8e6f))) (q (q (w 0x288a0f3c08503cd 0x21453048e9810a 0x24260428b1a91eb 0x356a48ac0851439) (w 0x2147504921810a 0x24d60428c88925f 0x5824aec0851931 0x2146054161810a)) (q (w 0x46042801092e7 0x205a3fdc0850ff5 0x21408a4817810a 0x2160428eee822b) (w 0x25e6048804f0d11 0x34824bfc11917bd 0x1d3a4d3cb371282 0x284e1e28a098e8e)))) (q (q (q (w 0x1aa23c3c48b0f0d 0x3840ba4a1d85ea 0x1074044417582c6 0x22624583e112da) (w 0x25b6290851b1a29 0x288e246851b11a1 0x291a530cd3f1b31 0x11ec523c1d10392)) (q (w 0x5746e98a8894d7 0x2932539c0fb01de 0x56c54280691546 0x1172034c121039e) (w 0x1d2a526c51d0a4a 0x1972544c43f0c0a 0x32c183465d8eea 0x323c2d282e90d36))) (q (q (w 0x2ba650c868a95cf 0x1982578c54b0de9 0x309412946618c02 0x2c6e1ed8cf70452) (w 0x35dc1cc80ab115d 0x1b4258ec2eb06b2 0x2442404b3d8d66 0x11fc00d4b67809e)) (q (w 0x2dee23d840e96d7 0x1a125c1c62f1461 0x116c5cd4ba98c02 0x2f5e2a285789763) (w 0x2f760e481d1013d 0x28725efc9d30d11 0x21ba5f2c5ab0b0a 0x152c2634bf7826a))))))) (q (q (q (q (q (q (w 0x2fc61ae8bf09807 0x85411e8597124d 0x177409a838c924f 0x58c0b288aa9817) (w 0x30862e986f29833 0x161c39b8c510fed 0x309608684ba8e6f 0x309e10283c10b59)) (q (w 0x2b32628c75b0d35 0x27c2630c60105b6 0xbd46ed49f18c02 0x283e16e8a0e990b) (w 0x6a644c1c11c75 0x1552647c1c90a9a 0x27a64ac1450ce6 0x151c0a24c1b9836))) (q (q (w 0x32961b289129933 0x16e434282b90c39 0x11fc5ce857e8c3b 0x1ab43678a990a16) (w 0x144c2868764997b 0x16dc22186828a1b 0x24d62f3893499cb 0x42673c6b90681)) (q (w 0x17ac6084ce986b2 0x33ce50c86889823 0x23162f981191189 0x33d617d82fd0efd) (w 0x38b2680c5230db1 0x9c1864d078402 0x33d465d4d118052 0x2cf63178b3c9977)))) (q (q (q (w 0xe5412c82cd0481 0x874006806118e2 0x1b5c54d88ce872b 0x1dfc13083d510f2) (w 0xc5426f82f710a2 0x8740b880fb1582 0x346654c84de84c3 0x2d1c0ae856b1a05)) (q (w 0x2a64694c4df0956 0x30540308461009a 0x2c646d482f70efe 0x3ec18a88510d66) (w 0x34a2696ca5904c2 0x219c52c804d1222 0x98469688cf0696 0x18442884611072))) (q (q (w 0xc5417b877f182a 0x296607d8b191b52 0x8a453382db10cd 0x18452c825d04b2) (w 0xbdc41c88510efe 0x36a418a846105c2 0x34640774a5981f6 0x2a640e74a6787d2)) (q (w 0x299c44c84e102ba 0xd2c46788510d66 0x3ec58c826114b2 0x1acc533889900da) (w 0x9841a588cf10a2 0x299e52c80fb1632 0x75c2918f0f119d 0x25040ae850b0b02))))) (q (q (q (q (w 0x1b44b184e1022e 0x8544018cc101f6 0x299c13088c914b2 0x3bc2ea84de822f) (w 0x20e45338867022e 0x98452c80fb1632 0x258e3af8e14822f 0x28c415386310c0a)) (q (w 0xf6c5568cf70b92 0x241c44c85e70b0e 0x46426f84e11176 0x221c08b84570486) (w 0x7e407d82611192 0x8544018cc1061e 0x7f4455411794b2 0x98615381e48487))) (q (q (w 0xa240fe8c1902ed 0x165c11e878e94b3 0x33061a588ce94cf 0x90e31886290485) (w 0xbd411e8cf110a9 0x271e11d89c69a33 0x34a6300847b0821 0x219a213c4270271)) (q (w 0x24459a4d2d8696 0x24043f24d3783a6 0x20e408b886710a2 0x318628d8c609a83) (w 0x239c4284d4388f6 0x35ac2fe861c9aa7 0x189431788c9043a 0xd2440182db1aa6)))) (q (q (q (w 0x35046608d410c3b 0x2a8c56a8ad29983 0x233c30e886695a7 0x2dc4129461d9a5a) (w 0x8d456ac937057e 0x3f407a83110366 0x18745b8c46101be 0x34b666081170fca)) (q (w 0x28c46a0cf0511c9 0x1f9430e8cc105ea 0x200c31781f9022e 0x34b410e88c9042a) (w 0x1f94489861c9a5b 0xbd44728357022e 0x6cc56a4d539982 0xc4411a831301be))) (q (q (w 0x45c3f280fd01ea 0x5da56accc10c3a 0x2ee425781650a16 0x18c414383bb06ba) (w 0x244c16082c30c52 0x7e41cf8a3112ea 0x354c56a8b1908c2 0x6cc428834f1006)) (q (w 0x1f946608d2d119e 0xf5a143c61d022e 0x3d459784af09ba 0xc4256ac00b002a) (w 0x3c9407e80f51c66 0x34b446782871192 0x45c3f28cc10c3a 0x33d424d86a8822f)))))) (q (q (q (q (q (w 0x365c5598a170b26 0xa1e22d85fd1736 0x181e30386051821 0x286230ec6af0d9a) (w 0x8f4250889519e2 0x138403685a68943 0x37c07488390fca 0x2264182830d05c6)) (q (w 0x2ee651b8a310bda 0x27140fc88111191 0x221c3e1806d04ba 0x330640182d30c02) (w 0x1a4c46489210d99 0x1f9407483071df6 0x200c44387c31982 0x33062ec86869243))) (q (q (w 0x33d6101862f1771 0x248646782771241 0xc1c2d480e51055 0x1a4c34786af0d62) (w 0x2262696c5ed0d9a 0x2ee40ff8d2d1242 0x1fea490c8cf0f86 0x18b43138aed1926)) (q (w 0x200c49088110ff7 0x233c44387c319ea 0x10ec41580829243 0xc1c2d486d301ca) (w 0x1a4c34786af0d62 0x1b244904bb98d9a 0x33d608b881e9243 0x28ae35382f91455)))) (q (q (q (w 0x3652696c08d037d 0x18bc2c64d5385f2 0x30ac042458d8406 0x28dc31383051922) (w 0x28de33f86d8810b 0x30ae2858cfb0a45 0x108607a80fd0841 0xe9a008c3650021)) (q (w 0x1d2432e4d5b839e 0x1a4435a84b707be 0xf7e29989d70dce 0x31ec1fa843b0e99) (w 0xf6415a85e507be 0x11b42ae82290cae 0xa9c34884b70b8e 0x235408789f3063e))) (q (q (w 0x12cc70586e70d6a 0x14cc4eb86b716ae 0x164000823087bf 0x1c3c398843b07ea) (w 0x1c5c0458b5d1102 0x11b42f2855d07be 0xa9c1ec85c7056a 0x195c18f84b70452)) (q (w 0x43c34886b70d6a 0x23544eb86e713e6 0x14cc2598b571c16 0x13840ae40019826) (w 0x2734418423180da 0x20ea1efc68500da 0xdbc403843b8696 0x2ec2236c00106ca))))) (q (q (q (q (w 0x1c2b0884b0a16 0x20ec16d83a7034a 0xd941ab846d0a66 0x12e2236c00106de) (w 0x280a18cc6990632 0x87c520465d8cae 0x69e28581a68d6b 0x213a373c2cb1615)) (q (w 0x325c236800106de 0x1c3e23d86828003 0x25023a6c4e3160d 0x12c2418c4df0a46) (w 0x8a46ab48818a46 0x137423d858293e7 0x2c1e2ac857e9483 0x179432b85c31a59))) (q (q (w 0xa7444245c38452 0x81c3fd8bb8853b 0x3a1c1db47fb83fe 0x137c0ec84ab1282) (w 0x1d9c28585170e06 0xb0438447678da6 0x73404f4b578586 0x2ee613b835096bb)) (q (w 0x7ec3818b571091 0xeda424c90517e2 0x1fec4084c13891e 0x103402888c48ff7) (w 0x2a92206c06d1b62 0x31ee250823507b6 0x34b60e681c7013d 0xc3463a82011155)))) (q (q (q (w 0x10f421c83ee9acb 0x87c1ea8cd29adf 0x300e2458c029ae7 0x2b9c3fa4d7d89a2) (w 0x144c3668627010a 0x238a042c6cf0bda 0x2e2c1bd48e381d2 0x19c15d8e6e9b0f)) (q (w 0x17cc44a88e507c6 0x17ce46f88c509fe 0x94c39580671809 0x18e45480629b13) (w 0x32ec7148ae10f3d 0x18c3958b331ab6 0x19c551806d0eee 0x22a617e82fb00c2))) (q (q (w 0x22a6454824915dd 0xe9a599c0f9104d 0xb6c129872b064e 0x1a5425d48a99152) (w 0x21c234ac3db1c0a 0x13dc2aa48719ae6 0x1ddc714877e9977 0x13464180f30f3e)) (q (w 0x1e7a6c5c0f91ae7 0xf6c5e14d8f81f2 0x36ec1c08a329b2b 0x1b9c39548a99152) (w 0xcb46c58afa8dcf 0x36241d382351546 0x1b9c454806305b6 0xcb4519809e8e57)))))))) (q (q (q (q (q (q (q (w 0x2bbc6c448a9823a 0x2bec11c88a895f7 0x1b4270815a9153 0x1cae45486e70e56) (w 0x362603684e302b5 0x1b9c03382491809 0x1a3c2e54afb95f6 0x362e2fe8818980b)) (q (w 0x2bec0ad872b09bd 0x363a373c6e71152 0x2a8c19b472b81e6 0x22a6373824500ce) (w 0x2bee4c88b0b02a5 0x1dda64dc9911935 0x266c57d8d8f8072 0x241d34d998dce))) (q (q (w 0x1b9c353832901de 0x2a8c05081608653 0x1fcc194833106ae 0x93c00e8039042e) (w 0x2fec44c88690f4a 0x1b9c123884105ca 0xca65b084de82c3 0x2a8c1948cab18fd)) (q (w 0x5843bb875106ae 0x2104172809b1b32 0x223c373824703f2 0x2fec44c804d1906) (w 0x3cc57d416180c6 0x5844074b618232 0x1b9c107820d02c3 0x86c10f81609957)))) (q (q (q (w 0x1b9c5b08cab0eee 0x73c26f815c82c3 0x2454086e49957 0xc2c06580ef1112) (w 0xb9435c8f2d092e 0x189431488470db2 0x25d4518845f077a 0x1fe42c389a51cea)) (q (w 0x4c471487af116a 0x134641824f03f2 0x85c01c803d003a 0x117e03186e7043e) (w 0x9865e182611839 0x3ad224bc4850975 0x1641f94a81877a 0x36661ed874f0e26))) (q (q (w 0x1aec19fc265067d 0xb9424b8a811b32 0x284476885108d2 0x4c41d383571546) (w 0xd400e824f0bca 0xf6c10b8803110e 0x1b9c10f88c90b0e 0x3ba01ac06317f6)) (q (w 0x22ec01a8cb30012 0x2fec01c8c8308be 0x13408086e7043e 0x38a440f400980c6) (w 0x2fec6558009102a 0x1b9c10d803915f6 0x18c0268c8302c2 0xd671480628013))))) (q (q (q (q (w 0x2a8c23f8b150b05 0x1b9c127820b1ab6 0x2dac551445f839e 0x10ac2ac81cf1ab6) (w 0x73c26f8ca108be 0x320c373824f006a 0x1b6c5b08063009a 0x117e26f845e806b)) (q (w 0x222438181b90e11 0x345c07283bd0c52 0x2af418589751462 0xb9435c845f0546) (w 0x1fe445a8587108e 0x20540ec820b041e 0x1ebc439879f12a2 0x179437381f9006a))) (q (q (w 0x18c0268c8302c2 0x214201ac00916c2 0x8345fd881f120a 0x1dfa0b0c6e703f2) (w 0x2401a816117f6 0x2732004c60116c2 0x28446508995130e 0x2d844c48b0b09c2)) (q (w 0xd60318ae100a2 0x1ddc3cf82290d29 0x4044c389cd04b6 0x26245858c9b1942) (w 0xd45b0806315c2 0x2bec5fd8d7282c3 0x1e7c3bb86950202 0x8a45b0806315c2)))) (q (q (q (w 0xd40b084df04b6 0xdfc394403585b6 0x7a457789cc82c3 0xcb451941e98dce) (w 0x4744c3809f04b6 0x1b9c01a803915f6 0x2600481e91312 0x195c15e828d04e5)) (q (w 0x1ddc2f583db183a 0x1b4031879f085a 0x9140b0809f005e 0x2a8c09081190202) (w 0x2412688a900ce 0x94405840358dce 0x2600486e7006a 0xaac1698d3f04e1))) (q (q (w 0x8d41078b2516fe 0x924678403585f6 0x27a031c2fd1432 0x18c0ce82550472) (w 0x3cc4b7833300ce 0xd43bb811905fa 0xb94673406380c2 0x3cc4b7815f1082)) (q (w 0x18c122833706ae 0x4644078dbb1132 0x19c3bb817105fa 0x2102031c03500c2) (w 0x286412e81f9120a 0x3cc4b781530326 0x46417e85e500c6 0x179c4498171101e)))))) (q (q (q (q (q (w 0x292c0a940b18bd6 0xafc50c811d01f2 0x18c058877718e2 0x179c42b8893006a) (w 0x2c600485e50bd6 0xd43bb846518e1 0x38620b0c00910ae 0x34440f4c2e70192)) (q (w 0x351c61e83051462 0x9263d282458406 0x952126c06119a9 0x1ddc11a82738416) (w 0x119412487f3049a 0x215c05881611126 0xeec44041618012 0x26944ba84df112e))) (q (q (w 0x82c6dd87f31132 0x18c3bb889305f6 0x95412d8cdb03f2 0x58450c809f0472) (w 0x71c26f8156851b 0xa360b0828d023a 0x161c5188625164d 0x1ddc114821f1126)) (q (w 0x9744e6825b03f2 0x9ca155c06705ba 0x8d412487f305a6 0x18403187771126) (w 0x27346c742738162 0x137c0ad430b84ba 0xc2c50c811d038e 0xaac146816104e6)))) (q (q (q (w 0x83412c41618162 0x3dc6924273846a 0x9ce139877701ef 0x1843bb820d1429) (w 0x58440782f504e6 0x237407d846082c3 0x20c174830484e7 0x28c44ba8027087a)) (q (w 0x76410587f31a8e 0x922146c1f90f4a 0x1ddc10b87f30162 0x203c0b08965051a) (w 0x20c61e428d84e6 0xba41018b210c62 0x1e94058892d05ce 0x1b1413a42ab803a))) (q (q (w 0x1b1468042758df2 0x8240078555112e 0x12e42438459090a 0xa5c0fa82750a56) (w 0x16a44fc81ff0c4a 0xfc1dd83d31922 0xcac196809f00ee 0x21a43d28101023a)) (q (w 0x195c3f9801d0b0e 0x308203bc0f9111e 0x2a6c1cc889706ae 0x54c42084df034a) (w 0x1b6c07c807702b2 0x8a42c385cb0cae 0x94c11c80b115c2 0x18415587f305a6))))) (q (q (q (q (w 0x246a03bc00910ae 0xb941af890503ba 0x77643487a51082 0x24b461e81e91461) (w 0x22640ee82031a8e 0x1e94058801d00ee 0x203c0b089650bfa 0xa34004885704e6)) (q (w 0x399416e8dba80ef 0x9140ee41e985f6 0x1dc3bb81e91132 0x2594139880f051a) (w 0x2442b80b102c2 0xbec6dd40778f4a 0x53e163814e82c3 0x7760a981a518dd))) (q (q (w 0xbf4004885701e6 0x18a0fac0770232 0x2c4124889312ca 0x389426f406383ea) (w 0x203c5708457111e 0x19c6dd889900c6 0xbf4004885703ea 0x8546d4406380ee)) (q (w 0x1ae41af8b8883eb 0x2442b8841048b 0x3cc08c896f02be 0xd5c707424985fa) (w 0x22646dd833300ce 0x46417e80f30492 0x2442b81f5101e 0x18e03b80630fe6)))) (q (q (q (w 0x3cc08c82fd03b9 0xb9c37d407780ce 0x23d414388ce83bb 0x232401281fb0e16) (w 0x30c53e891b120a 0x1dc6dd88870f86 0x1dc6dd885105fa 0x163c37d41f585fa)) (q (w 0xe32124ce0519ee 0xcdc391819d0532 0x22ec124822903b6 0xc5c0768ae112de) (w 0x46417e80c30012 0x246c48288870f86 0x36ec0fa80f310a2 0x1de03182fd00ee))) (q (q (w 0x2d720fac2a70e45 0x184129815d0472 0x9ce50c81e90f3e 0x18403381610f3d) (w 0x9ce26f827282c3 0x221213ac2e5108d 0x212452f88f9053e 0x284047827318e6)) (q (w 0x39407688730f5e 0x37c18281f9108e 0x2c440a94287860e 0x94c0a7832b013e) (w 0x297c42482bf0ff2 0x3b40b088730f5e 0xc140fc884701ca 0xa1c6dd830701be))))))) (q (q (q (q (q (w 0x9ca143c6db00ee 0xa1c0b084df193e 0xc1c06f830503f2 0x2b8413a86db00ee) (w 0x9140b6891a84e7 0x19c04f416d905a 0x22ec0b68846848b 0x3c9213ac00910ba)) (q (w 0x9f4518428781f6 0x1ae41af83430736 0x25bc483815f108e 0x25440dd87f90232) (w 0xc5426f81f9042a 0xa1c45a80fb08ae 0x22ec13a881505ea 0x217213ac00910ba))) (q (q (w 0x9f613a800904e6 0x9f446f4287902a 0x3de07b881507c6 0x5c413ec0771029) (w 0x2442e80f70f3e 0xf8c46f82750db6 0x83c0b08dac81ef 0x3dc00a82fb046a)) (q (w 0x241440a40f784ea 0x2cd42da868c851b 0x36ec66e808f05ba 0x17fc1e78acb0802) (w 0x1b44628051161a 0x1ad43cf42ab84ea 0x293c6dd86a505fa 0x23144e180510556)))) (q (q (q (w 0x9d407b806d0bfe 0xbec60a879e81ef 0x8f2155c6a705fa 0x36ec5df8a4f00a2) (w 0x24b2155c2750556 0xb1e17a881505c2 0x932185c0f7116a 0x1e7c18587f905a6)) (q (w 0x2f82185c2fd05f6 0xcae13a8dbb011e 0x286412e8951050d 0x27321e7c067011e) (w 0x9d46dd806705ba 0x253420c816a8803 0x54c05e868d12de 0x1e7c4c2811901e2))) (q (q (w 0x36ec0478a1900ce 0x2c1e7443d84ea 0x36ec07b8401087a 0x9f21e7c32b04ea) (w 0x335c12e879f042a 0xcac1e78e4b05a2 0xc2c6dd808f00ce 0x1b6c004885d0556)) (q (w 0x9cc40a427d84ea 0x91c395827388c2 0x9d4004885d046a 0xa1e6928286848f) (w 0xaae13e85970c02 0x7e44a8828d108d 0x9d404d81e983d2 0x1e7c39582aa8617))))) (q (w 0x1804123809b0616 0x9ca123c27d0b2e 0x2174169804b0e72 0x91c01d82750012) (w 0xecc3fc827502c2 0x139c247177a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69825498636343),(3,6778470453),(4,12953510041),(7,128657491853445),(8,4685770268035451887622),(9,129757741711553),(11,128657491853459),(12,128657491853475),(13,999917878492004448),(15,9408974484765070073881),(21,454903697558937605),(26,127558718251171),(27,125357748953229),(32,15638241382),(36,57181517660167),(37,100617126215782),(38,13423403111),(39,1144045712696524903),(40,14362927207),(44,1188963496839159812),(45,1148555356886392934),(46,972865490711093381),(47,1044961020584534149),(49,900820541056540744),(52,65289927264471310797054048),(55,900803498022609028),(57,59380608049219),(59,495231329715765264220884049973),(65,22972247214591635689095172),(66,309521885785522507104397991942),(67,9408870920117261058150),(68,118210989703264),(69,1823983139865886726),(70,15369789542),(73,8449590678241492107427),(74,15772442726),(75,1053967672365301863),(77,100616455266451),(78,15905841277),(79,11678236816),(81,8375790193898161610854),(82,3837283095438648680465),(88,900820541056557159),(91,1044930232447172766),(95,1071986469257224337),(98,2576029445582633020405649082851334),(104,3209958663101958225939),(106,9224371956933029175443),(108,100065961246871),(117,1053967672365326439),(119,8412688190593211605140),(123,1031441974694191190),(131,30238650343444),(136,10256632915856673923090),(137,84023517550922875531362322),(138,38386973738387539285450758),(139,17047134334),(148,819742003801809042),(149,963857191877664914),(150,963870386419859607),(151,963870386419851410),(153,1058471819668267181),(154,17114718310),(162,140204511576166),(163,1044961021121560729),(164,936854835633987724),(166,109961968525449),(167,824254950687408264),(170,1071984269831225446),(176,77076917031139011822952534),(179,30529029805961730265759748),(182,69823350923317),(184,125906229338259),(186,414363603458793491),(191,549474892626935839),(193,69822679621663),(195,163424406938735201178414628868),(197,69822948196383),(211,130306959990909),(214,124258102992998),(220,53332622778385),(223,1071984269830963302),(227,88521357598816),(228,106113677910112),(230,88520954880096),(231,106113677860960),(232,106113677795424),(234,725166411626971233),(235,864779649745551457),(238,2028404384470501588559092529545220),(239,549484237871685667),(242,38085258972452033805811718),(243,19949674366112481717460998),(244,77076917031144509850927190),(250,33550126707739511895506948),(260,170159296342070068353503555246717845684228),(273,1062975421308838021),(279,1324087980348203042),(280,110511657263252),(283,11208515686),(285,11745419366),(286,12282290278),(287,100616522457190),(288,819750800901554279),(289,2211032737889233837254991509766148),(290,95668116070537),(291,963878084678983766),(292,17115575196125504194137196443079852036),(294,1044931882184286341),(304,20937491126553073296562810781847126022),(305,571991241496305699),(311,131403183644834),(313,64684283587380900614815788),(314,1144031965378453590),(316,3800484182881995169835),(317,38388006922701498422321205),(320,562982392571469850),(323,529898789857320952209030832214),(326,963869282075631652),(334,1807979099049630498822),(337,69822948196399),(342,869294795788353590),(343,9372008967614943068263),(346,1071984267951915110),(355,7896030720692566278189),(363,130855642439825),(364,120960708944025),(374,14499438109751106387972),(388,140202900766822),(392,729663412841750553),(396,423386197956943923),(397,3800421132487614685207),(402,572004985794387993),(404,8006576048557760430139),(407,104465886896278),(415,4501487473234079531053),(419,38387896044061079367925786),(438,14610105065593773359110),(440,105564190449728),(441,2535603289261916225449469965516844),(443,70126036037994038581223479),(444,311980235037580650697946431494),(445,311979932621640291905047756806),(458,8560320674031970852967),(462,140203504885856),(466,1139540463868788838),(468,89070240825411),(473,108312768168068),(474,109412279795844),(475,116009349562500),(476,124805442584708),(479,104465887002726),(482,1459208065542299652),(484,7969862718693315870816),(491,1026932878649892996),(494,179226167279687),(495,584377823656648007776172449895),(496,118210990497894),(497,14362935495),(498,1071980969417031782),(499,100067035111527),(508,990907380232937620),(509,99516876095532),(511,139103590187110),(518,125907571761305),(521,122610245107908),(523,129208187396277),(524,124259512238235),(526,15638012006),(527,9335043413075916562528),(528,112712089878677),(531,67103316034428389850030100),(532,2535524052635556007099489067450374),(533,120407396073604),(534,129203489095812),(536,1053963273715253452),(538,819724955532386358),(539,53332622811168),(541,139100368142394),(550,130307497607292),(555,118759538204825),(556,124259781009586),(557,16980599013),(558,9335106463470297022591),(560,100617461989524),(561,69825498456119),(563,77077802506396241289207878),(566,1139480531223371831),(568,32039854998554296940249104),(569,1513262256791060496),(571,14027432032),(572,8032096675049588280127517135863814),(573,14027399264),(575,14026940512),(576,941364485729419361),(580,1787978535861379090),(586,977389433182896292),(587,50033618108438),(588,8560320695475669074068),(592,137454322901094),(607,122610110759111),(608,619036518643420245669688066199),(613,2520270078687252070289832651417957198429872178),(614,999920078052008032),(616,14564384864),(619,119311441666144),(620,119311441272928),(622,14564270176),(623,14563876960),(625,119310501748832),(626,977398780306587745),(636,1062963873081319591),(639,130857253134438),(640,6752323570481449033864),(642,1031434278112747622),(643,990910679035936864),(646,2535541388934040735788810249805830),(653,14832853088),(654,139103053766752),(656,14832738400),(657,16980353120),(658,139103053652064),(660,1135028616763637857),(667,563003284903239712),(671,12913153249393756520478),(672,12913288357932669026334),(673,12913288357382577635358),(674,122610245099616),(675,140202699612256),(676,122610244640864),(677,140202699579488),(678,122609976205408),(679,140202699120736),(682,1004422578033639521),(683,1144036915529629793),(684,1144036915530088606),(685,15369535661),(691,122610379333728),(692,122610379268192),(693,122610378874976),(694,122610110832736),(695,122610110439520),(696,122609573568608),(697,121510599204960),(698,121510598811744),(699,119311038685280),(700,999920078052524128),(701,8191345279406278180960),(702,999920078052130912),(703,999920077515260000),(704,139648782508177),(705,990910679237263456),(709,1148555359705112759),(710,563005483657895981),(712,129757741654118),(715,1908838),(716,15235047526),(718,131406874861670),(720,69825498669088),(721,8560262142083443769497),(723,7969817682696907849830),(727,8117540229332121067556),(736,1144045712696664167),(737,125901531324455),(738,824254399589310608),(744,15287460736651202491602309000133214214),(745,16980598910),(746,1143983581094748215),(747,16040943718),(748,131404995551334),(749,140203773485158),(750,16040452198),(751,7969961829224621981798),(752,1148557008972849254),(753,125907571605606),(759,129757741424742),(760,1126015367510253670),(761,1031434278112796774),(762,2656538328690782707716),(763,1126025815018324070),(764,905324141422518374),(771,490951190168395849),(772,549500184615862322),(775,36876296268389996135145517),(782,563008784206323785),(783,855784546460942438),(784,75868766168444007664091299),(789,15053106174029839482925),(798,139103993372873),(814,108862792130662),(815,1648386740300103726),(816,129755862401120),(819,1148547663123529830),(820,1071967224515027046),(822,140203102093414),(824,55529028624429),(825,140204511060070),(832,163424709612943488351884935172),(842,463918595274227734),(893,247607956756579826726766428164),(894,71335257226218270759354508),(895,14499438098204019703812),(896,486445941139087405),(897,14647012050793696116740),(898,14794586003383372529668),(899,1806001730732261442),(900,1783450743219552262),(901,15089733908562725355524),(902,1841997538375368710),(903,1071986469257158752),(905,3252489),(906,3318025),(907,1751925545827958790),(908,1765436344710070278),(909,29017724957496356041375762),(910,1805968741356404742),(911,1801489334743490578),(912,14832083052),(913,19949268479188367631859716),(919,3252519),(921,3350823),(922,3219755),(923,766327098550714920461138449639992085228683463467408080900),(924,110512731095193),(926,1144040212319887523),(927,3350833),(928,100064081485887),(929,1139499775965560897),(931,3252549),(932,3252551),(933,32947139744651717296799788),(934,905311496300560480),(935,1783483732595408962),(936,12752183459),(937,1837526928123854914),(940,2760999),(941,222855202038946936513196244996),(942,3187055),(943,1769972933713297474),(944,31133492715769044853112836),(946,20771155050723043823357217581513940998),(947,4645050653623121351632791376281604),(948,262470491963644309505084358662),(950,968378385771700371),(952,1787965339506868230),(956,774708206148550700),(957,3984965149814424313933),(959,1144003375592931454),(960,1026909785281298532),(961,139103590449254),(963,122060220735590),(965,129757741351014),(967,129208186880102),(969,129207046316134),(971,8389484645),(973,8781695138458540515430),(975,963859390498111574),(976,1148555357423411302),(977,1031415585207107686),(979,810737003167514676),(980,8389492813),(981,1071974922304405606),(982,1130534360635875430),(984,8449509596954115588198),(985,98966986490005),(986,139103590490214),(988,1044943977483362406),(989,139103993077862),(990,125907236135014),(992,14610393299268996825094),(994,1044961022464073892),(1001,729666712316706840),(1003,32039744327097051387052036),(1004,2150175605558333572413412574863366),(1006,1031449122727731332),(1008,3984965150914137309189),(1016,864780198695960640),(1018,14610384323408709820482),(1019,463922444504809545),(1021,37782769240624343101571078),(1023,140204511314022),(1030,17614238565688953697295518918458474502),(1032,4612140918277193105414),(1033,123615100264523036400721926),(1035,314474552489315170598563192838),(1037,1148547110884655206),(1043,1134996176338190460),(1045,262473817026188621641226010630),(1046,69823350923296),(1048,139098489774176),(1050,140203504681062),(1055,9224425999028039631028),(1057,626465065388998261907626598548),(1058,247725469846380563),(1060,1967557159286619224573112345477124),(1062,104465886789734),(1066,100615918256230),(1068,15089873537195483340806),(1069,1031445275444060308),(1071,1148555359839568081),(1073,15369347174),(1077,139103120875674),(1078,130307496837164),(1079,130857722814566),(1080,8707894648062728110226),(1082,83017289097269),(1083,77078356178964120791089248),(1084,120959433859220),(1086,55012028462222078203019400),(1087,1044935730877825126),(1090,1807988108997664309254),(1093,30527812154203187353616390),(1094,125908847091913),(1096,15905824827),(1098,125906363768934),(1101,14610114065644726198278),(1102,255035597656455968619560566788),(1103,110513871962265),(1104,127557375934609),(1105,29017208385589903601303558),(1106,125907571744870),(1107,262470491963567748312358699024),(1109,262470491963644302907209203716),(1110,76473782489603825892737224),(1111,37781330218942359796842502),(1112,120960776290437),(1113,1765424249142583300),(1115,1139539912435318886),(1118,1393962650317601929158577436838118042936557574),(1119,100616253915238),(1120,140203101831270),(1121,968389382095683686),(1125,9335178522714474692710),(1126,1148532816898154592),(1128,1031445275444134089),(1129,53332421566496),(1130,423386197889835030),(1131,436896996973273119),(1132,68725986828313),(1133,8560081978854344818790),(1135,125907370434662),(1136,119688268314308807794114605),(1137,3578965623612744343558),(1138,104465887019110),(1139,8389492795),(1140,314474552489315164001224826886),(1141,11878801470),(1143,15905824890),(1144,8449410519962142138407),(1145,99517749035029),(1147,105565935550609),(1148,6510092350),(1149,12818587713),(1150,94561557119001),(1151,105013494341682),(1152,35738087776281),(1153,3691421716),(1154,3959857188),(1156,4612145421327467470854),(1157,130306222432404),(1158,129757741351057),(1159,129757741490321),(1160,53330676506679),(1161,4362584089),(1162,4685770268035317440518),(1163,125906229543060),(1164,53330676531225),(1165,3959857172),(1166,4612154448320548675620),(1167,8375637058863494217830),(1168,1143983582974091317),(1169,127556302192804),(1170,69825297080375),(1171,100617462063206),(1172,35737819275309),(1173,1135006070667485236),(1174,55528894382125),(1175,15053106181177134825517),(1176,68725987065888),(1177,15906611325),(1178,255046175904996590160470736902),(1179,4362469401),(1180,75318694191126),(1181,106115624067225),(1182,1053969871523299533),(1183,35737819144217),(1184,120960775823507),(1185,122060287959238),(1186,137454121869490),(1187,122060287959190),(1188,122604070322286),(1189,572010485164728352),(1190,1067478471247413351),(1191,129757741858980),(1193,118761685827734),(1194,69823350890544),(1195,130857454297190),(1196,7896030720147173081234),(1197,69825498669118),(1198,163424709612943488351683543044),(1199,99516138307731),(1200,130857454665921),(1201,38085258972476226149040174),(1203,1049449226176331828),(1204,130857723297985),(1205,8412440461270913384512),(1206,1144042963044647008),(1207,801725406134829203),(1208,8449631221634798133380),(1209,4612140918277327462406),(1210,56631627382820),(1211,129208187142246),(1212,76775497462688417328537703),(1213,14647012061240264540164),(1214,11878793260),(1215,824258248752439443),(1216,8389492787),(1217,120960977666196),(1218,70126110063690805182267524),(1219,12953460894),(1221,824256599149428880),(1222,12819243169),(1223,869295345141858454),(1224,106115154436246),(1225,34088551882790),(1227,1148555359906439351),(1228,172881056776391677436787119654297764478982),(1229,12282257558),(1230,1044961022799585444),(1231,8412580045369423429668),(1232,8389361723),(1233,122604069806135),(1234,69827377799213),(1235,8117540270017541734536),(1236,10847257528572945293358),(1237,140204713017564),(1238,824255495677354004),(1239,9335178528762594173030),(1240,140201021595750),(1241,1148518522240098454),(1242,127555496943752),(1243,1004408280825659536),(1244,98967589584921),(1245,1044945626281050265),(1246,125909316288644),(1247,139103590695085),(1248,70427603630811067465212044),(1250,15369347208),(1251,127555093987430),(1252,855784546460967056),(1253,140202900504678),(1254,127555161317512),(1255,140200686117008),(1256,140202900643942),(1257,11879686302),(1258,124809335472276),(1259,572024229395619902),(1260,292751569643012113),(1261,9371810715761507786807),(1262,9224227790059651907651),(1263,32439150084116),(1264,14647012061241271173124),(1265,1062977070777671843),(1266,122060287877216),(1267,127556302176392),(1268,8389361715),(1269,53332622581777),(1270,69822948237334),(1271,131407210209416),(1272,140201692831919),(1273,91817744228407),(1274,571991241496346666),(1275,468414498119122961),(1277,10846928735012479344649),(1278,12819062930),(1279,8523849836),(1280,968371786755547283),(1281,130855172620390),(1282,486445941273698340),(1283,131403519107230),(1284,1463728159052103746),(1285,129755862401169),(1286,563003283963379743),(1287,139651466797159),(1288,1044945627757355141),(1289,32039854976034099578814468),(1291,129208187396292),(1292,1450142),(1293,120960977666244),(1294,1126024165750923445),(1295,140202632290479),(1296,8080646800015084748953),(1297,1031444725688246368),(1298,8117504251668567629920),(1299,1126029114828538034),(1300,127558718603397),(1301,65289927250954464466985112),(1302,120960977109061),(1303,1031445275444134093),(1304,59380540940324),(1305,106115624018065),(1306,139102919360660),(1307,1139548160316375249),(1308,9297717512834084429849),(1309,140200551833744),(1310,968374537145335961),(1311,83015275585556),(1312,120959769247840),(1313,752158319288533062),(1314,391847256133091353),(1315,8560226105037402456160),(1316,129757943038145),(1318,9335106465118758625376),(1319,110514207752337),(1320,972887482822967449),(1321,1004356049392238624),(1322,7969961829224420925593),(1323,486445941273698372),(1324,1215534909826863055777139390102380245076197380),(1325,14631297179),(1326,118209782268051),(1327,6510092336),(1328,1044961022799724708),(1329,117660026429592),(1330,128654740127915),(1331,15772082278),(1332,35738087776294),(1333,8560194579840010862688),(1334,68726255165485),(1335,3691421732),(1336,8412706208291262922952),(1337,68916741657339590543147161),(1338,3557179417),(1339,3959857177),(1340,563009333223661604),(1341,9999654962),(1342,55529297059885),(1343,139646432878617),(1344,3837377684775188897837),(1345,990907379896197170),(1346,7969961814379738693785),(1347,60480052568134),(1348,33551713334925124348428332),(1349,468430992672432175),(1350,35738087776288),(1351,68726255214637),(1352,8560284664479895593096),(1353,120960709107860),(1354,30240126844950),(1355,1067482319874031792),(1356,8389607521),(1357,8389402683),(1358,7084279391566741782592),(1359,139104999932109),(1360,8389492833),(1361,106115691372688),(1362,950360137829900358),(1363,1044945626281066649),(1364,14351864145614343290884),(1365,69827377741886),(1366,53332421566534),(1367,1044945626281066641),(1368,110513872101478),(1369,1139539913912131717),(1370,7969961829219655180343),(1371,68725651185684),(1372,1125997774250328196),(1373,8523849820),(1374,69825498406943),(1375,68725651185700),(1376,1031443074071691412),(1377,122060220711065),(1378,8412399873894994190360),(1379,7674638256168789745804),(1380,463918595878494230),(1381,108314177724548),(1382,70125851980432551737630896),(1383,995403830282887304),(1384,131406605836410),(1385,968380035039117456),(1386,68916889231294379242709088),(1387,563007134804508717),(1388,14832099453),(1389,8560320698771720708229),(1390,999917878961709203),(1391,8560262142083443769353),(1392,118209782161511),(1393,116010624786578),(1394,118760746303633),(1395,982961267451935292378220634118),(1396,130857454665886),(1397,3210102802482041643047),(1398,1024091),(1400,1148555358362910816),(1401,1125999424591642773),(1402,68725651185689),(1403,2576128491667288936085706539925510),(1404,7969961809430661243028),(1406,1126024165750792355),(1407,29140078239749),(1408,1044961020786090148),(1409,105561505628224),(1410,130856716443824),(1411,628940038920796285070933737568),(1412,8191327264457341984921),(1413,106114550341785),(1415,140202565394622),(1417,968378385771675807),(1419,869295345074593936),(1420,14161453204),(1421,435804463624444750185036906569),(1422,562985691509088262),(1423,69827377856604),(1424,486445941139087396),(1425,14647012061240868675590),(1428,869285998554652805),(1429,7895467702564793032712),(1430,110513200857246),(1431,990910679371653282),(1432,495453140528439334),(1433,9297888680411887976572),(1435,120960708714644),(1436,1648386740300103743),(1437,138003475005588),(1438,563005484933013549),(1439,2251600032976984778332598683672619),(1440,128657491853370),(1441,1139548708125474840),(1442,1053962173263740972),(1443,564565947804544924762248519828),(1444,9297974263098257735804),(1445,481919248948936746),(1446,1053962173263904832),(1447,1053962173263806516),(1448,1139541013557887076),(1449,139104127500332),(1450,3800295016303744548899),(1451,14610114067294798987270),(1452,9224362949183414984863),(1453,463926291855884326),(1455,8560320698774204096645),(1457,1053962173263822902),(1458,963857191877664917),(1459,628945781908712744723743039585),(1460,572010484829003835),(1462,1677885447),(1463,69823350923289),(1464,824258248617500697),(1465,9224362949183414198299),(1466,69825297129531),(1467,4686036000755170156599),(1468,8187830322),(1469,8560262138234951237728),(1470,69827175915551),(1471,1044961019913699491),(1472,35738087579673),(1473,563006585048506404),(1474,1031443075414007986),(1475,2147688455),(1477,34636696854548),(1478,68725986730009),(1479,529896674200265659208277532805),(1480,1139548708125704244),(1481,139104126533676),(1482,1076452127142633570),(1483,1139541009933041716),(1484,1139541012483932224),(1485,139105000005852),(1486,122604070322238),(1487,1135035763589218428),(1488,32439284260889),(1489,549473243359535130),(1490,83023127379993),(1491,76473007690321732706795683),(1492,130857723044016),(1493,34088820334614),(1494,328780366661976081),(1495,1044940128051798161),(1496,16980418780),(1497,12214222855),(1498,1031448572971917458),(1499,1058473471150235812),(1500,12886376493),(1501,69826370822199),(1502,108312969625746),(1504,17114685662),(1505,3837386685926659637270),(1506,4686036000755170156606),(1507,1031423828994007142),(1508,1062978718635786415),(1509,131400163344478),(1510,1126024166354886803),(1511,69217681669002059599462444),(1512,572024230268117079),(1513,572024229194113079),(1514,124809066872980),(1515,8117553799512282759264),(1516,563006585048571949),(1517,119687235224564391571881990),(1518,106114550341728),(1519,1071986467646316702),(1520,9408803348528047005798),(1521,128657491828933),(1522,619033495000543447372092186660),(1523,8412706208290927378632),(1524,100066363891861),(1525,534855084482157975776111304724),(1526,100617461874790),(1527,11878801440),(1528,53330676506655),(1529,53330676473887),(1530,138550679920694),(1531,140203571650662),(1532,945866435820986516),(1534,139103590645886),(1535,120960776036500),(1536,572004985391734809),(1537,1148536666665304160),(1538,554003234286264358),(1539,963870937719267480),(1540,137454121836722),(1541,1076465876876902502),(1542,1144036915530088609),(1543,140204511576175),(1544,495452590436966473),(1545,14161297540),(1546,115462211051653),(1547,139102919524500),(1548,262466260354309245034119086084),(1549,8560081979404167921817),(1550,4058752127208035762198),(1551,4058752127208505663558),(1553,202679577162711057),(1554,391858252256043027),(1555,3837377684774920232965),(1556,120960776331460),(1557,1139532206659084305),(1558,1026941124987101316),(1559,819742003801809045),(1560,65289927305006456155340949),(1561,118761350266901),(1562,972885283799597209),(1563,120960776290325),(1564,3837386685927331012616),(1565,9777071615334374490116),(1567,125908041466029),(1568,127556570628229),(1569,8560190061397178253461),(1570,115458653790277),(1571,105014904578210),(1572,38387453524891685003911241),(1573,534855084482626399623435165798),(1574,119989614136321549061472262),(1575,563009334029361220),(1576,20272714834716326337170184912934846468),(1577,1044931881579372553),(1578,968383883195596953),(1579,8389402715),(1580,1031449121452834983),(1581,119988322720105807885680644),(1582,391843406298685448),(1583,391851654649405465),(1584,8154433772461833592928),(1585,3800421132487614578713),(1586,4381532852078096441550817540325414),(1587,1148555359772213350),(1588,8389238829),(1589,14462814860124271362078),(1590,463922444504735766),(1592,1044961019443748997),(1593,4362559519),(1594,8389484589),(1595,12886310965),(1596,130855843995824),(1597,75566313285060220022349897),(1598,9408731249698698731588),(1599,972883632652976273),(1600,563003834994483255),(1601,118210789040281),(1602,1148518522441425049),(1603,1126015367845797990),(1604,572010483352526873),(1605,139104127287476),(1606,91882088771732427979923472),(1607,7969961828124573556832),(1608,468429891147571236),(1609,434195),(1610,9408965497359843508321),(1611,8523849825),(1612,1148555358630625376),(1614,109413689352324),(1615,972864940955304072),(1617,905324140684271752),(1618,69823350890521),(1619,972865490711134341),(1620,77077212327697068034949310),(1622,1062975420973605028),(1623,12148039828),(1624,1139539363417817152),(1626,130857723101377),(1627,140204511338671),(1628,114905475432540),(1629,1004424227301081185),(1630,720655663496142910),(1631,864791745782644800),(1632,71335183583371458252169318),(1633,1044949476518174896),(1634,1148557008100139191),(1635,125907571703941),(1636,1148518522240098451),(1637,572024229798092847),(1638,864790645331607616),(1639,106115020120166),(1640,120959433629843),(1641,8707894648065009942676),(1644,1148547111690158258),(1646,140200014921903),(1647,68725986951193),(1648,125909249630372),(1649,8412688190593211465860),(1650,8781713156156524609741),(1652,2435262984144724336646),(1653,7896030720696392024215),(1654,887305894756647045),(1655,3837386693623241170979),(1656,100617260679327),(1657,130857723101342),(1658,17046683700),(1659,463926292795432998),(1660,7969961814379738636420),(1661,436899746289295377),(1662,999917328065290387),(1663,68916889231294380517785732),(1664,139105000063072),(1665,999917878962077875),(1666,8560190061397178253444),(1667,119988322805685196995837958),(1668,8560190076241860485272),(1669,824257699868868660),(1670,1139539913710534820),(1671,1044945627421900945),(1672,4630945797),(1673,486445391383437348),(1674,1144042962843959422),(1676,100617461760102),(1677,65289890285396626502729873),(1678,436896996301938708),(1679,1031443076018151572),(1680,65289890285392777876488328),(1681,4058752127208773902383),(1682,100617461858437),(1683,99517748945029),(1684,972888033585070176),(1685,815242252465094680),(1686,95668317397088),(1687,139105000063195),(1688,139104060399742),(1689,8707908163813036818580),(1690,130306759041148),(1691,7416455898930454184088),(1692,76775128338642014221664419),(1693,68726255525965),(1694,1139541012483850294),(1695,129208187396260),(1696,824256595189309465),(1697,995414278395142240),(1698,140203504943294),(1699,55528894341140),(1700,1148547112965374128),(1701,122608365330557),(1702,130857454641328),(1703,1031445272960598149),(1704,12953567392),(1705,1126024166086451347),(1706,779214005940240520),(1707,69822948237350),(1708,3557064729),(1709,869299193499557984),(1710,391847256133115929),(1711,572025878663061566),(1712,54429986775078),(1713,7969853718641088053381),(1714,20771013039190474367419136225029799942),(1715,486445391383273517),(1716,571991241227903023),(1717,125907034874022),(1718,81915763957782),(1719,490949539156009030),(1720,90716957892709),(1722,571992890495377446),(1723,35738087776304),(1724,1139541563179376841),(1725,1053962173263970376),(1726,140202162569312),(1727,810731505945059460),(1728,1044961021390069924),(1729,1126025815018324131),(1730,140204712960205),(1731,2555739608036477271283402713202694),(1732,905311496300576864),(1733,128105185050676),(1734,128658230165701),(1736,1053962173935091798),(1737,391848905669009433),(1738,3837386685926860963862),(1739,1144053409278304382),(1741,855784545118765200),(1742,1067410293070250052),(1744,88515048620080),(1748,99516809420947),(1750,824256599485087880),(1751,1139539363954925765),(1752,118210990366873),(1754,9408303396187145691161),(1755,9224403481030305554610),(1757,1148518522240049296),(1761,1053967671761666148),(1762,75566645439072129009475747),(1764,1053962173263577112),(1765,12818325536),(1766,104465887043750),(1767,7969961797884983795848),(1768,140203706245335),(1770,8412688190593211465865),(1777,589330793883374830065117896774),(1778,968374537212395673),(1779,1139539363417489432),(1780,684616966711271448),(1781,79792941346134117385961476),(1784,7969939305727585042580),(1785,314473646127153998485709750338),(1786,9335119983066211582004),(1787,11073413173),(1791,69825498456095),(1792,138546988474418),(1793,15301296181),(1794,463924643527991334),(1795,6308945927),(1798,114905475416096),(1800,3837386685926861209608),(1801,534855084482293100259620347957),(1802,1765480330611736622),(1803,864780199165861952),(1804,32945885226412326380421124),(1805,7969961814379671527572),(1806,1031443075883933894),(1807,47834259251231),(1808,9999671349),(1811,6752080344761529720905),(1812,6752080344761731047497),(1814,119988322805685195720671236),(1816,436899744678412305),(1817,139103590326435),(1818,1135007170179113014),(1819,100064081748033),(1821,69823350890528),(1822,499958389288804420),(1823,972877037260972178),(1824,864791194013007925),(1825,684616968858771480),(1826,8781713125361339564064),(1827,68726658211932),(1828,999917878961954963),(1829,824253850504642696),(1830,99516876472364),(1831,99514124288044),(1832,38387232159450402956763158),(1833,60480119693379),(1834,35738289020945),(1835,1135006622973837436),(1836,130299040931876),(1839,8707894651363879460884),(1840,1044935730676400291),(1845,3691421721),(1846,118779397026608461018873860),(1847,968374536876777616),(1848,3556933651),(1853,125357748199527),(1855,815240603197677592),(1856,8412688190590057349257),(1859,1031445275443667077),(1862,564561111473924030507882152068),(1863,51133398310982),(1865,21103969159436033373218885481657401350),(1866,8412688185092163657860),(1873,631424986016823653483358371992),(1875,391847256401567769),(1879,110513066713241),(1880,12080422970),(1884,90716622331972),(1887,68726255485005),(1888,68725651382317),(1891,1126028564334477490),(1894,9297978736455878959163),(1895,9408839397670125191322),(1896,3984965149814423920645),(1898,1135007169977425940),(1899,139104127500388),(1901,12214247475),(1905,125906229526664),(1906,3984960646213118894125),(1907,4612149944719243649069),(1909,140204712960220),(1913,70125851980432551536304304),(1914,1049456922959585427),(1915,122605680648262),(1917,15369576621),(1918,71335183677958597983371412),(1920,118210252169363),(1921,1148548761762906291),(1923,1044961021591658672),(1924,5839020054),(1925,963858841145106578),(1926,1148555359705391326),(1927,68726255484973),(1928,125355869315164),(1929,125355869315179),(1930,8117297059694409564297),(1931,8117540279915025473684),(1932,563007134804320292),(1935,1135037413527871660),(1938,125906363785364),(1940,4686036000755170156603),(1941,1071984268153323665),(1942,572011034249224245),(1943,1004359347591520278),(1947,12214247460),(1949,972892981656199315),(1950,549493036850831410),(1951,3556974611)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2470950 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x109422580790df9 0x2c65183d680f3 0x7e410a828c84fb 0x19c168827d00f2) (w 0xbf404d8dbb108e 0x3dc13a87f904e6 0x3cc4b74079848e 0x9f4211816b04e7)) (q (w 0x4646dd89b300ce 0x91c07b827505fa 0xa345de8b2c851b 0x9d46dd808f048e) (w 0xecc01d823d050e 0x22d41638247051a 0x1bca01dc07901ee 0x36b433d8a3b0d42))) (q (q (w 0x1e612c825305ba 0xec04d8161177a 0x7a201dc24704ea 0xee13a803b002a) (w 0x33f40ce850302d5 0x3de090849301ba 0x48403084d502b1 0x136c02680f682c3)) (q (w 0x29747808e1b047a 0x240b087f105fa 0x3cc07bc1211336 0x2407b8a9d0076) (w 0x3de01d81211336 0xec0908ae11099 0x734193898a82c3 0x5840908ca71ac6)))) (q (q (q (w 0x56a0f4c03b09b2 0x2c22123c067039a 0x27c6c481a3009a 0x8e411e82471316) (w 0x13640f48cf9147a 0xee0b0803b0242 0x5841ab88f901ed 0xca440340f78076)) (q (w 0x358c1ab80f7103e 0x161c60785c882c3 0x12bc65d89cb07b6 0x179410f8bbd1032) (w 0x54c4c68baf04a6 0x12cc27080f9101e 0x346b180610016 0xcd435286a10d4e))) (q (q (w 0x3dc0b08a3b0712 0x207c5b4880682c3 0x1e9a13ac0f703d3 0x5860b0899b0136) (w 0x207451a8bfd04f9 0x108c07986db1262 0xcf4349834284fb 0x1c741cd829b050f)) (q (w 0x9f429a81110e4e 0x5ac40784fd0d2a 0x3cc4b78ca302be 0x1e3409883170186) (w 0x8f4193822906ae 0x284403838901ee 0x9d451d81bb00ce 0x1a3c1a040c382c2))))) (q (q (q (q (w 0x9f670281118d2e 0x58c0c3858f1c09 0x1384407869504fa 0x1e9c00e80f902b2) (w 0x3dc09883170186 0x8f411483571016 0x9d451d8067100e 0x1da2061c161046a)) (q (w 0x6e432d865902fa 0x14cc6248d9b086e 0x1e34405881f0b02 0x58607b88d3109a) (w 0x66437c86570b9d 0x5f62f580f707b6 0xfe1ea821f007d 0x2cc01f8cf71031))) (q (q (w 0xccc350817d1b36 0x138440785eb02c2 0x18407c815302b2 0x30c42683370452) (w 0xcca01fc1bb01ee 0xcbc01f87a705fa 0x3c0c6dd403f8186 0x18146b840c39476)) (q (w 0x284033826104a6 0x195c29585350186 0xf6c1148c1d097a 0x203c5f08a1919ee) (w 0x474080878d0966 0x179436d8819007e 0x22820b0c60101ee 0x284420787a7046a)))) (q (q (q (w 0x96a0bec06709c2 0x203c67b822905ba 0x464259805102fa 0x19c40c80f7007e) (w 0xfc08e84b317c2 0x30a0bec16101ee 0x31044f784af1976 0x1a9c3d3806101f2)) (q (w 0x28ec6dd82390ea2 0x12cc0b0817d013e 0xfc08e811901ee 0x1e9a0b0c0f703d2) (w 0x5f650c803518e2 0x46408e81610bfa 0x138c5bd403f807e 0x146c0b5416180da))) (q (q (w 0x25bc0ab84ab038e 0xbf426f80f3091e 0xfc6c580350f4e 0x362c0be41878b3e) (w 0x167c0c38119023a 0x71c26f8ca6830f 0xfc6c5817d023a 0x5f60c3800b0b3e)) (q (w 0x27220c3c75f18d5 0x269440f41b98d4e 0x148c2b5881d0186 0x263450381b90956) (w 0x20640a782530fce 0x73404f823902fa 0xfc26f8c9f02ba 0x201c59e881c8187)))))) (q (q (q (q (q (w 0x12c43f3850b0a46 0x340618bbd042e 0x56408c817d1032 0xd42061c03f09be) (w 0x30c3d381b99c96 0x240ac8c9f0232 0xd42061c03f09be 0x3a345ea41e98012)) (q (w 0xbec105826903ee 0x98604c89d30472 0x9843d3848f1d01 0xfc26f817d03d2) (w 0x986061806100da 0x27c08e81c702ad 0x137c061806704c2 0x1ccc3a940c3807e))) (q (q (w 0x19641de822f04c3 0x2d6c2e483f10cb6 0x17a41ed8e270a72 0x36ec45f881f0b0e) (w 0x1b40338143101e 0x202c07b831700a6 0xbec0ec817d1032 0x30c07c80f30f4e)) (q (w 0x56c0e381b882fb 0x1e9c01f84df0012 0x5f406180f901e6 0x47472581e8807f) (w 0x3e407987a7007e 0x262a01fc17d0186 0xeec4ba40c3811e 0x148c5de84b082fb)))) (q (q (q (w 0xf920dcc4df1062 0xb4c39c41e987c6 0x586300816084d3 0xdfc5518987155d) (w 0x9f601e8cec84eb 0x1422146c90b15a9 0xcb466c419b8336 0x3ac217816b12be)) (q (w 0x123c17a86bf0d52 0x166c31086a88557 0x22c46bf84aa858f 0xc2e2ba83a685a3) (w 0xc9e09284d112a5 0xe9a195ca0f1545 0x134c028432d97ba 0x13bc368433d8822))) (q (q (w 0x137c1e443518682 0x130c65d85228737 0x7cc2f881ed1036 0x199c37881a3188e) (w 0x1b5c36088350bb6 0x7ce28f8a1a83db 0x147c361848d1159 0x173408687608793)) (q (w 0x1f1a086cbc3155a 0x22c43bc80f31372 0xf3e64384ab165e 0xc453b85a70f8d) (w 0x1de43f58a7b095a 0x287417082fd0fce 0x147c5a28095116e 0xf3e64383cf0a4e))))) (q (q (q (q (w 0x1f9c1f2c4e108ad 0xbd46e583308803 0x103e3e381b3046a 0xc4221ec59519c1) (w 0x1f1c07a80fd081e 0xd6c0578884881f 0x297c22fcbf10aca 0x12bc26e850b11f2)) (q (w 0x1e244ba83bb095a 0x2c640fc83fb1a82 0x1fac0d9840f08c2 0x2f3a207c7c705ea) (w 0x11ec2bc44658426 0x14cc29184dd0927 0x3c3435444c38a56 0x103a27ec6c105ea))) (q (q (w 0x10063f687e70802 0xeec2d681f908c1 0x232c3fe84af0bda 0x321c1e785f715e6) (w 0x103e17a86a90b0a 0x3c9466482ab14b9 0x140e17a84611c9a 0x2bcc09c81011335)) (q (w 0x6cc17a850301be 0x103c0268c830f8e 0x7c44ac440f8fe6 0x12ba0f8c2f5002a) (w 0x7c4579894d0b62 0xbd435485231a02 0x2d1429584fc83e3 0x305c28585270ac2)))) (q (q (q (w 0x301c17a8af3165e 0x4c40d981f109ca 0xaac04d44fd881e 0x3c9464283151c9a) (w 0xbd427e87c701f6 0x247c11e897e8557 0x367468044fd85ea 0x17b41dd84fd09ca)) (q (w 0x2bcc46587fd095e 0xaac64383cf0bee 0xbd43548585081e 0x2dbc3f542ab8fe6) (w 0x1fb420082ab1006 0x38a40dc43cf8fce 0x13f418a80f703d6 0x1aa41e787c701f6))) (q (q (w 0xaac40187f305ea 0x6e63f687e70802 0xc5407d8a6315e5 0x122c24782f515c6) (w 0x6e63f381b903d7 0x1f1c22b832901ed 0x200c3f5835f1226 0x1f9c3f681b90d7e)) (q (w 0x7ae34f81ea8373 0xd4a155cc9709bd 0x30420dccc770372 0x38621e7ccf703ea) (w 0x2c8417382e91a22 0x2d12200c3051922 0x200c3208d851a62 0x13f6153822e881f))))))) (q (q (q (q (q (q (w 0x1bfc2e485cd0e5a 0x172427e85cc8a07 0x14d65a98d0089fb 0x160615482a1072d) (w 0x197a2c7c4d11851 0x2cc411e45a78b02 0x149c36c45b18452 0x200454d87ea8b9f)) (q (w 0x162e362858a8bb7 0x334a2f8c69d13a1 0x26840fc80df0a16 0x15fa2fbc9051236) (w 0x1f1a310ca1f17ba 0x3b407480e50ece 0x1b34349830701be 0x1faa333c7ef0f12))) (q (q (w 0x23f43e3467b91ce 0x1ad60dc80090d2b 0x9d611e841d04e9 0x15fa373c5970d15) (w 0x1b3c54d850b08fe 0x14ac1a583a31002 0x2a8c1ab86b90dca 0x6e41c088030fd6)) (q (w 0x3ae237ec6b50fce 0x1ff466884610776 0x2b4c2fe812b16ca 0x24404c8d091322) (w 0x2394004832d0cc2 0x189454d82f50dfa 0x1acc367850b0d9a 0x1f9c1a588010fd6)))) (q (q (q (w 0xe444be81b90d6a 0xfec3c541b98372 0x1ad648187e687f7 0x1d3a177c2ef1089) (w 0x241237ec6af0d62 0x36d43e3471d818a 0x1fa426884df0ff2 0x36d43fc47278372)) (q (w 0x1cae28d8b448e53 0x3ec35a47618a42 0x6e43f48b3701be 0x72c16f80c08d6b) (w 0x6e471087e88183 0x18746b7874a8397 0x17ac1ed866715da 0x167c35a87f90fde))) (q (q (w 0xf444bb8b448ccf 0x325c26f84b11306 0x199c020866d1006 0x1ad41f483e30396) (w 0x137c78b41cb9002 0x1fa43bbc0010ccf 0xdca41ac0fb0372 0x17ac2cf87ef155a)) (q (w 0x14ac3fb484587b6 0x120c1e88b451782 0x137c25584b11306 0x19b43f586b3108a) (w 0x1f9c07d88351006 0x1ad41f187f90396 0x199a0e5c80107d2 0x30b2333c0fb07d2))))) (q (q (q (q (w 0x1a9464a84af1a4e 0xf8c184869d0d46 0x1cda336c7e701f6 0x27dc71e862d0042) (w 0xeec2d685a907e2 0x8ac2e48b19095e 0x161c67b83db045a 0x1fbc3c486670cda)) (q (w 0x1fe41f481b90fd2 0x1ff42f688010d6a 0x199e3f380fb0396 0x3ec33387771005) (w 0xfa40dc87e90fce 0x22f2333c6b50ff2 0x1ab44ff87970b4a 0x37aa336c1ff0bda))) (q (q (w 0xc241ed80e51876 0x137c4ea84b10776 0xfa41f181310fde 0x7fc481802501be) (w 0x17b4182866d1006 0x72c3fe866705c6 0x1fa435a87f91002 0x822184c7890372)) (q (w 0x1ac40128aa101ca 0x7fc18480850f2e 0x199c1718903060a 0x1e2440081cb0ffa) (w 0x2160dc87e90fde 0x2d4c51a83bb18f9 0x14d20e5c9ab0c4a 0xc2626f8b3b0792)))) (q (q (q (w 0x37c0e5880308da 0x2ec43fe85ed1206 0xf8c3fc81b90fd2 0x72e04283e90d6a) (w 0xd2c3f689110fd5 0x6e43f4859f0612 0x1f9c07d808507d2 0x2145d887fd0396)) (q (w 0x1de40f788c0810b 0x3a8c026808701b6 0xfa427285510a12 0x12341ea81b9010a) (w 0xd5c37a40878d8e 0xbac0dc87e9148a 0x1fe436385470fd6 0x2143e3898309a2))) (q (q (w 0x260c04381b90fd2 0x14ac0858c6c810f 0x1de461880d50ff2 0xfa40468595009a) (w 0x6e43f480850f8e 0xc1c3f340db891a 0xb8406b877905ee 0x37c25280db0d52)) (q (w 0x12341ea86c7010e 0x6e452287e8810f 0x78402a868081b7 0xf641a389f707e2) (w 0x14ac28484cf02be 0x1b9408085c3054e 0x1fbc1908d570dc6 0xdbc06d87f90d72)))))) (q (q (q (q (q (w 0xdda0e5c1b90fd2 0x133c026808d0082 0x36c080852b0ff2 0xbac1b789ed124a) (w 0x2143e386ad07d2 0x200c3f581b90fd2 0x72a0f0c48d010e 0x200422d87eb05d6)) (q (w 0x1f1c0dc87e903c2 0x200c24683bb010a 0x16ea043cd8d010e 0xfea0e5c08d0082) (w 0x6e43f486431b6a 0x9c447841e18b3e 0x72c04c82f718c6 0x3f423281690ef2))) (q (q (w 0x151c25780d51d9e 0x1fe45a2848d0d8e 0x1fac3598a990b1e 0x1fa404287c71002) (w 0x1fe40f080870372 0x2143e38a990b1e 0x1fac40086b3010e 0x23bc2fb40d59dd6)) (q (w 0x1f9c77588010d66 0x3563f5808701aa 0x1fb20e5ca9b1001 0x2ec40e541e18696) (w 0xdbc06d87f90b1e 0x1fac17580d51006 0x1fa404287c7010e 0x29dc3e340878372)))) (q (q (q (w 0x24043f640d5810a 0x36e0dc87e90696 0x1fa41b789130fd9 0x7be04287c70372) (w 0x1f1c06a80db0fcd 0x200206ac7eb010a 0x36e06a86250cf6 0x9c63f380850d29)) (q (w 0x291425c81910a81 0x1d7c3fc87630216 0x16a41dd83bd0b1e 0x1a4c34786910d62) (w 0x1fbc78989ff0d9a 0x1f1c04387fd0bda 0x20040dc87e9010a 0x15c340430981aa))) (q (q (w 0x4fc14c834780aa 0x160c0d28bdd0272 0x2bb45d6876886ef 0x1fb448983610366) (w 0x76406f810706ee 0x2cbc2558a710886 0x1e2424584d10b1e 0x2143e383e90fde)) (q (w 0x189c13881b90fd2 0x21c3fe83090c5a 0x333a083c0d51002 0x7643f687d71592) (w 0x3d409c87790366 0x42c3c480df01fa 0x15602a81b90fd2 0xdde1ab8ea70fd5))))) (q (q (q (q (w 0xfee0dc87e9074e 0x200c32b86ad1d25 0x15dc14c8a1f0d12 0x2cbc1fd8bdd0ade) (w 0x1fb44be8caf1632 0x200a1fdc7ef0f12 0x1541fd8325003e 0x1fa404287c700ae)) (q (w 0x189c13880db0372 0x21c3fe83090c5a 0x41c3fc80d51002 0x18b406d83fa80ab) (w 0x4f409d80df0366 0x1fa43fc810b00aa 0x9c431381070372 0x1ff418480850f8e))) (q (q (w 0x6c406a8801010e 0x1fe40858055027a 0x1fa404287c7020e 0x3540e540558372) (w 0x1d4a02ac0550fd6 0x36e72386cb0c5a 0x35443b84dd0fe5 0x1afc4d58b530a8e)) (q (w 0xe640d28a4081ab 0xd641c881ef0fe6 0x35440181b90fd2 0x6e43f489110a46) (w 0x41e07d823081ab 0x6e43f487891639 0x3563f580d51002 0xf140138023027d)))) (q (q (q (w 0x9e1b183208047 0x288a09dc60b0c11 0x189455041b189ba 0x122c26884aa8397) (w 0x9c639487fe83df 0xe744f2872b0af1 0x122c70943098a96 0x169479e874e864b)) (q (w 0x18b41828abb15ce 0xfee35689ff0c4e 0x214232c0e90f8d 0x1e2406287ea88db) (w 0x31648182e30fde 0xc1229ac42f16a5 0x6e43f482e3018a 0x148c5358a40818b))) (q (q (w 0x1ff42f0840e8a83 0x103e40185ed0bd6 0x147c29381ed1689 0x22ac2358b1a83db) (w 0x76c556897d0df6 0x1fbc3c4824907b6 0x1bca2bbc1f901aa 0x1fe426a895311fe)) (q (w 0x7b402686630aee 0x148c2938b450c06 0x3943e380850a3e 0xc1448180e901da) (w 0x1fa417186bf081e 0x1fcc06288030372 0x20044d087ea818b 0x240c236850b018a)))))))) (q (q (q (q (q (q (q (w 0x3160dc87e90fe6 0x25f430089bb08c9 0x7e418380c501aa 0x6e43f482e3060a) (w 0x7b64be8ba8818b 0x103e1e680fd0959 0xdde0dc83770fd1 0x159435784390e95)) (q (w 0x6d428b8a991542 0x1f1c62b87ef0b3e 0x3c42232c4dd09c2 0x119626e84650a2e) (w 0x1fb4232834b1001 0x119606287e701aa 0x3543f6834b0bb5 0x1fb2236c0c50fce))) (q (q (w 0x119423680d51a86 0x200404e86888aef 0x15145a2841f0cca 0x30a42bc8bdd078e) (w 0x200c4c385771482 0x11942458309191e 0x11b423d80d50fda 0x169623d89f08aef)) (q (w 0x16942ac8d6d1305 0x15e40d281c917ba 0x11ec06a87ed1482 0x6e43f487f90216) (w 0x1fb4232857718c2 0x1196236847b01aa 0x1f1c07d81cf0e99 0x3543f6846d08ca)))) (q (q (q (w 0x4ba232c0c50fce 0x1a32236c48f0916 0x29cc56086370b66 0x6844c3846d095a) (w 0x148428d801b168a 0x21426f81cf0736 0x1fb43f981b901f6 0x261c6a4439b81aa)) (q (w 0x2aec5a288030a9e 0x200428585210a36 0x1fb406287e70696 0x261c5e4446d81aa) (w 0x21c0e48bdd0c6e 0x11943f9846d0b06 0x16a043c0d50fda 0x1fe42ac86151b6a))) (q (q (w 0x10bc3328a710d12 0x6e43f487f3084a 0x15406a87ed130e 0x1fb40e48bdd0ad6) (w 0xe6c3e387f301aa 0xdde1bb87fe80b7 0xc2436287f91b6a 0x20045a28abb1006)) (q (w 0x142c29185210a36 0x1fcc043805b0b06 0x1f9c232839b0f8e 0x16e0dc87e9018a) (w 0x206c401836f0fd5 0x8a402a81b90fd2 0x12f418c83db0646 0x14ac0dc87e911aa))))) (q (q (q (q (w 0x12fc3fc810b0ff2 0x1fcc02d84d10ace 0x1f9c232839b0f8e 0x16e0dc87e9018a) (w 0x1faa043c0d503c1 0x188440181e193da 0x3543f681b90fd2 0x1b1439383768613)) (q (w 0xc242858abb1006 0x6e43f4810b00b6 0x13443fc80871002 0x3143f3839b0f8e) (w 0x152184c4650fe6 0x2aec40140558ec2 0x15e45ee850b143e 0x16c02a83090036))) (q (q (w 0x3543f680871002 0x3143f384650fe6 0x200c4e78d4480b7 0x200428585691576) (w 0x1f9c06a87ed010e 0xc2602d847f018a 0xe7436289cf04e1 0x1fb43f981b90fd2)) (q (w 0x42c0f040d581aa 0x7860dc87e91006 0x122c2688ab50fd5 0x1f1c40181e10ff2) (w 0x1fcc0dc87e9010a 0xc2404287c701aa 0x16c23f84650fe6 0x2a6423287f300aa)))) (q (q (q (w 0x200202ac7eb0d66 0x3143f38055010e 0xd045b9892480ab 0x16e175836f0d72) (w 0x133a042c23b154d 0x8ec129408781b2 0x20140008814818b 0x366107843c81ab)) (q (w 0x1b043618be3095d 0x19a40f441b98d3e 0x253a0f0c599047e 0x116c36c8cb10b26) (w 0x2fe05f848083d3 0x7e4537821d1011 0xc120f4c64103d2 0x1b3471686930402))) (q (q (w 0x98c60c427191c2 0x2ad2184c6b90682 0x261c342431989a2 0x19cc09a859718ce) (w 0x37ac38a873086ef 0xa94117439b89fa 0x16b4142839e854b 0xe762c385ed0b52)) (q (w 0xe72154c2a91a45 0x63c3fb439d8376 0x1cc4243808b0976 0xa9c02484fd0e46) (w 0x4ea045c3db0b92 0x1c6437f82ed090e 0x12404588d70fb2 0xf6c2e482a7155a)))))) (q (q (q (q (q (w 0x158c1f584fc887b 0x158a232c19106c6 0x33ec237846d89d2 0x1dd43e0865e897f) (w 0x1a6c0f18b5a8aef 0x158c27684eb07d6 0x161c29884650ac2 0x78c27e44658bda)) (q (w 0x13ac1f5869b16b6 0x1b741b285610ac6 0x1cbc23281e50dbe 0x106c2c380490aee) (w 0xe6420dc5ed097e 0xbb41174465873a 0x11b42b241e383c6 0x12fe1f585c888db))) (q (q (w 0x11942b186df0a85 0x2d6c67b85cb07d6 0x1c343b581bb073a 0x12452f82c30582) (w 0x5ca232c5870bda 0x172409d80cb019e 0xd942a1856307d6 0xa0c1178703087a)) (q (w 0x1da43148a3103fa 0x78c386876b077a 0x1cbc38c81bb08ca 0x297c16082c30e12) (w 0x1241ce83ab0782 0x12fa067c5870bda 0x17b42c3846d0836 0x32c09d875e83c7)))) (q (q (q (w 0x1c8c0b9872d0192 0x3260fe8283045e 0x18a43af87731671 0x2d6c2e480c91462) (w 0x6440c4856307d6 0x78c0678dff17e6 0xf041de83ab0b0e 0xb040dd85ed073a)) (q (w 0x309a064c8f914be 0x18c43af40cf8bda 0xec3e841e38c52 0x13443ed439d904a) (w 0x1d4473f8df087d7 0x80c4bd441b85ea 0x106c3f287c90f82 0xfac24589430a96))) (q (q (w 0xc5c1ce803b0fb6 0x152c654441b86ae 0xfac1b2848b0fca 0x10f61ab87cb0fb6) (w 0x1196338836519e9 0x10d623284351071 0x211a25fc4d91805 0x10d425f882f06b2)) (q (w 0x106e026841b087a 0x148c4a98ba503dd 0x10d602684d1109e 0x3241f489a506be) (w 0x163453e8434887b 0xfa421e8117103e 0x13444a144358192 0x1346be8434887b))))) (q (q (q (q (w 0x22e221ac0c907d2 0x12fe35f8847151e 0x3b9c00f8dcd1029 0x340200fc2771172) (w 0x172c114801f0c8e 0x151c32b86631b22 0x12fc2c386f50de6 0x7e1ab80c90bda)) (q (w 0x7c45d835f108d 0xe64161841b086a 0xfa402480cf073e 0x7e06485870bda) (w 0xc1417482e7079d 0x220c40e820314de 0x239c403441b8b0e 0x1bca21acee70c5e))) (q (q (w 0x106c35f839906ae 0x172432b80cf086a 0x7c2f683db0b0e 0x2e4221ac39908ca) (w 0x148c36c868908ee 0x28c45c186250836 0xafc161808b03fa 0x3244058435073e)) (q (w 0x172432b80cf19ee 0x7c2f683db0b0e 0xeac161808a8837 0xc144ba839f05ce) (w 0x33dc2f6820314de 0x10d62c3801f019e 0x1b04361845d0ba5 0x1b7c71344bf9a02)))) (q (q (q (w 0x12fc41b8467022e 0x195c1ed868908ee 0x28c45c1862506ae 0xf6c2e480c90722) (w 0x7c67b82290b0e 0xafc1cc84350836 0x22a20dc5ed073e 0x106c0fe828500e6)) (q (w 0x33dc2f6839f0586 0x106e2c3801f019e 0x14ec35b83690dc9 0x228c31481e30cbe) (w 0x17b402485c91462 0xeac16083db0b0e 0x11cc3aa875d0eae 0x1fda21ac0c9077a))) (q (q (w 0x1c4c0f18479090a 0x18a41de83ab0e22 0x1214084876888cf 0x4261ed87f7097a) (w 0x7943b9853b03c5 0x1640848af70b4e 0x28c41f9862908ce 0x161c2f680490b92)) (q (w 0xef41d582c107b6 0x10d64ba84350782 0x1c0c02c81050975 0x1fda02cc0430e26) (w 0xf6c3eb805908f2 0x16602183bd0756 0x121c381810f0e11 0x119e1ed87f7097a))))))) (q (q (q (q (q (q (w 0x1c0c19083630e11 0x11e634c8487096a 0x11e409d831b0975 0x1724021805908ce) (w 0xeac67b808b07b6 0x1d5a021c5ed0b0e 0x11cc0c8818f1cda 0x10c1f988a308ce)) (q (w 0xf6c1d583bd0116 0x161c2f6804919ee 0x8140fe82850b52 0x161c2f682c1086a) (w 0x13c43fb40438192 0x4f202cc4850d36 0x4ee02b83f3015a 0x380a18dc0e91a8d))) (q (q (w 0x122c18c443594ee 0x119e1a680548633 0x9bc13682b1037d 0x11e62938a9e8563) (w 0x1bd2242c6391be9 0x1ba45ef44b59476 0xb5402a44ed8a9e 0x141411e87b085ab)) (q (w 0x13f6580805489e3 0x152c4a183f70af1 0x14c629185059852 0x107e23d8bd7083d) (w 0x14ee175836f13e9 0x3b022b0c6cf1039 0x24a42bbc7650a26 0x20642f6880e8b1b)))) (q (q (q (w 0x1e3448488068b4b 0x13a421445a79012 0x2aec1cc8b7d0c66 0x1ab44ff8aab12aa) (w 0x1346be45ad86ca 0x169c2d6881f102a 0x169e3c688091016 0x1e342d38c570aed)) (q (w 0x15de40489291016 0x1bd400d898d0d19 0x1d9423d84d70a96 0x18cc35586b112ce) (w 0x158440f86250c5e 0x202c3c68abb0da6 0x20622b0c9290d92 0x207a2d3c62f111a))) (q (q (w 0x135c2d389ff0a0a 0x158428685610a16 0x1e3440a89290aee 0x381226bc8091016) (w 0xf6c347869115d6 0x29605680a48a0b 0x2b64048359100d 0x2bb431587a90ea5)) (q (w 0xe5c1618c750e1a 0x6140c088d48a1b 0x24a405683990a1a 0x202c3c6880909ae) (w 0x60644a88e4815b 0x2e40c2c9cd0481 0x135e24088a10122 0x1522b0c68b1a9a))))) (q (q (q (q (w 0x16641dc42198432 0x3c00b83b48aef 0x84402a45a78032 0x16b623d8a248423) (w 0x16ce3c18daf1761 0x13640e7848b14e5 0x11dc0a0857a8b87 0x26aa2bdca7103de)) (q (w 0xfc40245db8a4e 0x17de28d8b4e8bc3 0x182626e852319fd 0x1a32305c64500a9) (w 0xe62322c2bf1c1a 0x142c72246679bd2 0x4ce09980548cdb 0xd7c02d8e550115))) (q (q (w 0xfac3ea87cd1c0a 0xeec24681f309ba 0x15422e802903fa 0x19243238a310b52) (w 0x1f4468086250c72 0x179c2c385230722 0x19ce26e87d48053 0x80c59085af0bda)) (q (w 0x14ac5e987ca8b5f 0x11ec5978579190e 0x1174246802909ba 0x1ae41c886390c8e) (w 0x1542d787c90f9a 0x148c68086250c92 0x195c11e82b48b5f 0xf8c02d86e30f96)))) (q (q (q (w 0x165c2d783c909a2 0x12343e686b906be 0x340431c864708ba 0x148c1c8859f0052) (w 0xa45cd87de8053 0xafc6d040298a46 0x148c23b86890afe 0x195c372852b1686)) (q (w 0x1f341af86ab0dc6 0xa45a186470052 0xbac16188ae8053 0x19ee1af85af9aee) (w 0x1f244f18e7f1e49 0x17f4473816d0c4a 0x1f7c3c2867b0f96 0x1f3401487e3134a))) (q (q (w 0xe640d4850c8cf7 0x18743ea46959252 0x1b8429f8efb0bde 0x1dac31386050fbe) (w 0x6a40db870d0ed2 0x19ec02a87850fa2 0x14444ff843f0c4a 0xa43f186ad0d9e)) (q (w 0xd9c5e2453f8cce 0x14fc2f7c6ad1996 0xa601487e30fa2 0x205c4978859073d) (w 0x117229fc5ef0d5a 0xa230ec6390c8e 0x88402a46679c86 0x19ee20e879a8443)))))) (q (q (q (q (q (w 0x372216bc2d700a9 0x1afc1bb46998c8e 0x1ad431c86988d6b 0x26c234cc1351ba2) (w 0x1a661f4869907c6 0x1f8c35988ef06ed 0x33921bbc7cd0d32 0xdda321c0410c86)) (q (w 0x191c2ed43778be2 0xf6c54387de8be3 0x154458787db1dd6 0x265c32b85f11b92) (w 0xddc1c08cc50b16 0xf6c543458b8d7e 0x15fc0d2801f0be3 0x147437886570cee))) (q (q (w 0x191c02a8dc90a8e 0x1afc1bb86490c72 0x1afc680858b0f9e 0x1f445ec87fa803f) (w 0x1f8c1bb85eb0f0a 0x17c43ed4699803e 0x1ad63798af10cae 0x16c42bf80b500f1)) (q (w 0x2f7c32b86ef042a 0x1b34285862f00aa 0x28ec23f83890d9e 0x1b3431286990f92) (w 0xddc2f587cd0d66 0xfaa03cc01f0fc6 0x1bdc32b8a8707b6 0x154276850b0af2)))) (q (q (q (w 0x1f8c36786cd0c5e 0x372423b86ab003e 0x1e435a86c50d8e 0x1f8c3e6889106ee) (w 0x2a6c3e6401f803e 0x1f3a05ac01f00f3 0x1f8c00f858b11f6 0x176c6e444ed816a)) (q (w 0x2a1c1ed87db0aa2 0x1bd437986570cc6 0x32402a86490d7e 0x7c1bb858b0f9e) (w 0x7e27680b50fc6 0x221205ac2030801 0x27f437b429b8536 0x1f546088ad50cae))) (q (q (w 0x19c426e83eb0f92 0x51443b886b0b0e 0x15436b86bf0a8e 0x123432087df0c92) (w 0xdde31c86471b92 0x1f941bb89110f99 0xafc33643778cce 0x1afc68043eb873e)) (q (w 0x151c35f885e89db 0x162e32386391b92 0xddc3e5801f0ce5 0x15e435f8b9b0fbe) (w 0x151c2c586210f9e 0x13b432386391b92 0xcac13a401f8a46 0x1f7c53e87cc8657))))) (q (q (q (q (w 0x1f241a680551762 0xa43e785230696 0x291a00fc01f0fca 0x602014c47b083a) (w 0x15142be418184ea 0xdde175869a84eb 0x1aa4323890d012d 0x3c042628dc91a56)) (q (w 0x198c04f87510aa2 0x239419986f50342 0x1afc37982f519ba 0x3c940758458898b) (w 0x13145b28555062a 0x1bcc37a81a10cc6 0x239419986bf003e 0x7c0dd8dcb05ea))) (q (q (w 0x3722262c6670fca 0x1bcc69885db0cc6 0x39442480550c92 0xe64183835701da) (w 0x7c3c287d10376 0xb9433387e50d7e 0x2ec2262c4c50f92 0x13143e6458b9bce)) (q (w 0x379c55987d2898b 0xb6c2fe8bb116fe 0x162a336c4c50f9e 0x19b417e848f144e) (w 0x29f43ef458b88b6 0xd343e480550b16 0x13143e787cd0696 0xd3e1a78054869b)))) (q (q (q (w 0xad2262c6670f9d 0x122c20f458b8452 0x24c02a441f8a46 0x14742a384928127) (w 0x19ce3208d008cdb 0x15e460b81c70ab1 0x138c29180fb1482 0x30543ee41c788f6)) (q (w 0xd2402a46998d46 0x56c069815c8693 0x56e1ac89da81a7 0x258a35ac0fb03dd) (w 0x1b3436786050a32 0x3402302c6b315da 0x1ade43286bf1732 0x17361d683b10b99))) (q (q (w 0x12b2365c0f71045 0x71457c46dd8766 0x9ac0fb41c58132 0x342119c59b0466) (w 0x346179816301c2 0x38c409862b04e1 0xc1462b830703f6 0x87456040e385c6)) (q (w 0x1ba658c8a7284d7 0x1bee24584d51c25 0x1bf2389c2e71ac9 0x15237ec6331c5a) (w 0xb4c02a4215842a 0x82e105805485a7 0x15210bc21700a9 0x193c02a42938526))))))))) (q (q (q (q (q (q (q (q (w 0x192632480548c9f 0x152325c64b00a9 0x9dc1aa463b8c76 0xd4e13b835286ab) (w 0x152113c277044d 0x194402a46538ca6 0xa5e14b80548ca3 0x1ea136c27704d9)) (q (w 0x9dc32a407b84ee 0x18fe31f80548cab 0x152147c28f00a9 0x9dc03f4295852a) (w 0xb26164805480ff 0x2612148c29100a9 0x26d402a471584ee 0x1c9e4e280548e47))) (q (q (w 0x9ba394c27714c9 0x34d402a426f84ee 0x1cc643180548e57 0x15239bcd8100a9) (w 0x3abc02a474d9aaa 0x1d5e77d80548eab 0x1522adc55b00a9 0x2dc02a475d976e)) (q (w 0x1d8661f8054816f 0x1523b2c2771e21 0x9dc78f476b937e 0x1dde43780548ee7) (w 0x1523bcc8db00a9 0x274c02a47838f7a 0x1e6e5fb80548f13 0x1523d4c92700a9)))) (q (q (q (w 0x2f7c02a42238446 0x9a613480548f63 0xac20a7c14f00a9 0x93402a427784ee) (w 0x112c22784a880ab 0xac66098ce2849b 0x1f4a225c0fb1cfd 0x5c00787bd8622)) (q (w 0x1f7603e82968f8f 0x193e110864f0b79 0x34fa3f3c3491075 0x643e347e98bfa) (w 0x2ce415285ca8f8f 0x2a2c0558c8c8fd7 0x1cb43f583970732 0x278437f873b0eea))) (q (q (w 0x161c2f3804905d2 0x1c7a174c1ff040e 0x61412d40cb8196 0x1cb61d985ba830b) (w 0x1afc39dc6491a01 0x34c42ed87c68fd7 0x43c01345db8db6 0x34cc01c8970804f)) (q (w 0x43e30584fd0b6e 0x11dc4f28c0d0b05 0x13f645883d70846 0x12a224ac4950b75) (w 0x195c2c544fd89fa 0x2e2c02b88848b17 0x21423f6c29f027e 0x342419647ef9236))))) (q (q (q (q (w 0x3c1a3f9c2db0bfa 0x1bf43fa47f988ee 0x9c61388c751c5a 0x4e23faca7f19e9) (w 0x26b23fdc10501c2 0x84404947fd85b6 0x61e0c781868127 0x1ec20c7c2d30cc1)) (q (w 0x15dc0aa421188ee 0x1ffe24588c28aef 0x3d407e83111cfd 0x2c8c384431181f6) (w 0x61e0c384ba9003 0x276225dc1ab1109 0x85423048039136 0x7f4041481381f6))) (q (q (w 0x205e2d585a9040a 0x35f426885310099 0x206e60383108a63 0x9c21f5c1c107d5) (w 0x360a41acf3f15fe 0x1804795484585ee 0x216617283fa909b 0x1f8c45c8ea7109d)) (q (w 0x218e3fa87e490bf 0x220641c886f8012 0x5740ab80670b89 0x248440f45c59a5a) (w 0x31ec4384889822e 0x137c59d84ab00ee 0x1b3c28586cd0c4a 0x12cc44c83e311be)))) (q (q (q (w 0x1acc08b881f0076 0x2443388891192 0x232420688cf1072 0x214441c88cf1112) (w 0x2484464403b81be 0x45c3f7881e90e3 0x214201dc8630076 0x1fbe08b881f14fa)) (q (w 0x8e40a78d391e29 0x137c41885c513aa 0x37c0fc80090a46 0x1f94428891b120a) (w 0xec41c87ef0fea 0x1fbe08b881f1192 0xec339c45b0ce5 0x3dc278403b8fde))) (q (q (w 0x13c646f83e30966 0x1f0c47147ef9072 0x224608b881f110e 0x365c68a864d0db1) (w 0x3e41ea8d0d146a 0x1dc39e877f043e 0x45c40f88910fca 0x116c3f7803b1072)) (q (w 0x24d203bc88110ce 0x192436c88511856 0x226406488870f86 0x232408b881f0ba6) (w 0x1dc01d888110ce 0x19361ab83be80ef 0x20e452f88f9057e 0x21bc03b88670076)))))) (q (q (q (q (q (w 0x2840eb40779072 0x37c4458231193e 0xa7c036891b18e6 0x214427088f914be) (w 0x219c01d88870f86 0x207c03b88390012 0x1034464473d822e 0x218c03b88390e7a)) (q (w 0x233c206887080ef 0x1f9408b881f00ee 0x2032206c8390fea 0x145c3578537053e) (w 0x2a640dd8a5f11f2 0x1f9407b840d1132 0x20e444387c30fea 0x233c01d888110ce))) (q (q (w 0xf9c3ee403b80ee 0x9c4398860b0e6e 0x954033822905de 0xc5c16d8c7104ba) (w 0x17f4183802518ae 0xec171830503f2 0x221c3e18117103e 0x2d9c34240779192)) (q (w 0xb4c30587370ec2 0x16343f485fd0e62 0x17f40a3807710ce 0x232462b830503f2) (w 0xec17188870f86 0x207c4908117103e 0x119c4674077822e 0x1754433414780ee)))) (q (q (q (w 0x207c171892d028e 0x365a0a3c03b022e 0xb8c18281f90fd2 0x45c40f8bb10076) (w 0x233c0a388c905df 0x19c439d407780ee 0x174c01d8117103e 0x51e03b82ef1192)) (q (w 0x2fe2177c2b904ad 0xf2c5da80f3091e 0x51c44488ce881b 0x18944b68efc8a6f) (w 0x39426f87670fd2 0x240c0fc802501be 0xb8c44387c3060a 0x51c46780770076))) (q (q (w 0x23242fe8117103e 0x147413a40258a6e 0x9601288628077 0x1de03380d31a35) (w 0x34e2c285870359 0x356a08bcc990049 0xd642d74147930e 0xf2c0d880928a6f)) (q (w 0x122c2698d1e8127 0x2bb463484288b1b 0x16be34a8363073e 0x8143478a130b51) (w 0x3c3c78c86cd0a32 0x17565768c750c5e 0x2b640280ad1039 0xbe352802f15b5))))) (q (q (q (q (w 0x340234ac56919e5 0x2d3239dc6bf0c72 0x74a39ec51d0a4a 0x148c26f857f032e) (w 0x12340f88bb88ecf 0x7c635f88f70a62 0x1cec32386490f8e 0x176c3b386bf028a)) (q (w 0x1ada298c4df0e76 0x15fc0e687eb03e2 0x1b243b385310e7a 0x73635f81450e76) (w 0x1bd20f8cad502d1 0x2ee20e6c6bf039a 0x19dc37b819d03e2 0x34043f5886b091a))) (q (q (w 0x1f1c35f85731736 0x6760e684770e76 0x161c6088ea310b9 0x6744308b4d10ae) (w 0x11ec02684770e76 0x7342b98b9b028a 0x51635f8c0f0d7e 0x67637b86771355)) (q (w 0x11fc25a84df0289 0x1f1a0a2c6bf039a 0x13b43238b9909be 0x51639d81450a8e) (w 0x5820e6c54710ed 0x3c00b87c7076a 0x12d639d866d0032 0x6400780170e85)))) (q (q (q (w 0x51439d84b50792 0x2d3225ac6470c82 0x1afc32384b5039a 0x1afc68081450e76) (w 0x73636b84ec828b 0x35ea25ac34b169d 0x2d442f685e70f42 0x672298c6470d7e)) (q (w 0x7340a28621119a 0x12142988700833b 0xd2c0ce854716a2 0x51427686250c92) (w 0x137c21841458e76 0x80c25a419d8a46 0x2d443248625140a 0xee40d641cd8c8e))) (q (q (w 0x3c00c8017076a 0x19c424244b58c8e 0x73425a8d3d0696 0x2d020e6c64916a2) (w 0x2d3c0ce801f14ee 0x356c21a801e896b 0x1a3434485970b82 0x11dc5d8814505b6)) (q (w 0x13b625a8525039a 0xc22298c6a10db1 0xdbc175853b04ca 0x1e3440588050bb7) (w 0x7c01585310662 0x170402782b91ab6 0x1a34344880f0b2e 0x206440382db0cc2))))))) (q (q (q (q (q (q (w 0x11dc5d8846709da 0x9425a84330a4a 0x7361a581cd028a 0x12d62c486290b55) (w 0x3402276c2db0cc1 0x7360e686390d82 0x191c5a885ed1af5 0x67407f86088a4b)) (q (w 0xd2c00780170862 0x1a3468084770d3e 0x17943dd85410a4a 0x148c5d882db039a) (w 0x3b5c2768892833b 0x2ec40ce85eb0bce 0x12fa0cec1cd0a46 0x74a0e6c4250c72))) (q (q (w 0x15e40cc8a1912f2 0x5140128a4d0a0e 0x1082292c4770c8e 0x92c394831503ee) (w 0x74c583424b849e 0x6740a284fd09be 0xb6426885248a83 0x13c04880990a82)) (q (w 0x14c41a7824b0d12 0x1a7423b82af149a 0x11743238d010d3e 0x6740a28025039a) (w 0x141c0a082d08497 0x50626881ef12a6 0x13c04880990a81 0x11dc5dc82d30d12)))) (q (q (q (w 0x340434f824b0282 0x73422e8a4d0c8e 0x1340ce8145004a 0x191c30082ae8283) (w 0x514012819d08ba 0x6740e6814108f6 0x73610282428283 0x161c2f3899f0b52)) (q (w 0x502121c79910a6 0x56c5d541418ce6 0x165c346415b8216 0x2fa40f7812c8497) (w 0x50412542af832a 0x67430e84bf08ee 0x92125c145004a 0x165c34142d19796))) (q (q (w 0x5042bf852b05a2 0x1aac29184bf08ee 0x940ce861d1a02 0x65430f42d1828a) (w 0x14c40a0898d1432 0x940ce861d0a46 0x117612582d1028a 0x2cec16480fb1771)) (q (w 0x340429184df1a5a 0x514012819d0c3a 0x15e2164c2d10496 0xcc03d4525936e) (w 0xce25284550522 0x1ca4106823703ed 0xf4c1d982d31772 0x64c01984af12de))))) (q (q (q (q (w 0x2ec212853103a6 0x117416482af0a4a 0x1a7c12582d10176 0x12fc68084770d3a) (w 0x6740a0861d0a46 0x13f2019c145004a 0x123426f86b5038e 0x14745d88145003e)) (q (w 0x298c215407b8066 0x2f940fc846101fa 0x215c2f6815b1046 0x1234361843b10ba) (w 0x106c47240bb8262 0xd5c3a0884105ea 0x6cc1cc8b6f08ca 0x212a05dc0250176))) (q (q (w 0x9405d886116de 0x15241898d368177 0x290426e85791306 0x123456a80bb08f6) (w 0xd3c0a28bb10846 0x147436186d90c4a 0x1ee03d81310066 0xea05dc19303e1)) (q (w 0x142421180bb09a2 0x14742a286c30922 0xcc28e8bb100f6 0x15f426681d28077) (w 0xec64586d880f7 0xee019851d0d86 0xbcc2d482651055 0x57c1a081110686)))) (q (q (q (w 0x98c372852b10d6 0x1c0a05dc6b909ce 0x44617982f10056 0xa406b809708b1) (w 0x29043d980ff0af2 0xf244c188b108f6 0xec1a5848d085e 0xa6019851d1762)) (q (w 0x212c45a8c011065 0x14745d884348283 0x34c2d4415b8066 0x22c082813a8327) (w 0xf6c67b85ed079e 0x34c67b8d1303b6 0xf0451a80df0ffa 0x300440281930776))) (q (q (w 0x201c40788150bda 0xf8c0ad880b1032 0x3404312802909ba 0xd2c0a28025003e) (w 0x14745d886c30076 0x107c53840298066 0x14745d8842309a2 0xf22014c0290066)) (q (w 0x2ec401485ad09be 0xa601d80330a3a 0x80c019c905000d 0x51611d82b48117) (w 0x28ba0adc5dd0d09 0xb8456941938a42 0x8d4621419d9052 0x7c638e891a838f)))))) (q (q (q (q (q (w 0x20da125c029112d 0x1e2a148c8b90002 0x49427242af91de 0x3742528e488593) (w 0x494245841908b2 0xb4628f8bb081bb 0x84e2ca82131339 0x1a32178c33d0815)) (q (w 0xbce55183a108fe 0xad219ec6290c1d 0x12aa1a1c5dd056e 0xf0624684df0a36) (w 0x2c2a05fc0bf0d05 0x174c4e783a7196e 0x122c67143cf804a 0x20cc00088b509aa))) (q (q (w 0x19c16d83cf0012 0x1a8419843cf80c2 0x1e040788dce8817 0x3c603684db0436) (w 0x7e40788a6f1031 0xb6c3008739139a 0x3c603680091066 0x9220fc6b31095)) (q (w 0xba43cd44598a96 0xb8c3cb8a6d0db6 0xba634986cd0c4a 0x17bc55588030f81) (w 0x82427482e9004a 0x81c1818b6d189a 0xb9c3cb8a6d1e7e 0x356434986cd13d2)))) (q (q (q (w 0x29c442420994ea 0x4fc5c5829f05d3 0x3a40d98913073e 0x29b4104879d0607) (w 0x4f42348ade8413 0x177c29581010ac6 0x122c20e878707c2 0x1a8c0c943e189a6)) (q (w 0x387450b85a7127a 0x13741e5847b0bf6 0x1d64239445d8362 0xfc41f7858113f6) (w 0x17ac4fb8e530b9a 0x240c34981f9055e 0xeac1d68307061a 0x236422e8869082a))) (q (q (w 0x826074820910f6 0x77a1f8c8011109 0x1dbc367870309d6 0x77e3a586350d62) (w 0xc7c6b08ed105d9 0xda41f8893685db 0x165c02a431f9226 0x2a543c8405585a6)) (q (w 0x24f2022c045008e 0x11dc6614047884a 0x3b407288aa87e3 0xd3467487ca882b) (w 0xfac3c287d10f9a 0x14d468089ab0cc6 0x20f43ca891488cb 0x1194012866714ee))))) (q (q (q (q (w 0x1f1c32985ce88cb 0x192436c446588ca 0x1f1a232c4650a3e 0x1f1a239c6510c7e) (w 0x2db417444918a36 0xa7c6a3813f1716 0xe7c0d980e91226 0x1edc48a42e98366)) (q (w 0x361a252c2e910f6 0x79c16182c105c6 0x3a41cf8913060e 0x1edc25281e78366) (w 0xc0a252c2e910f6 0xba617484a50f6e 0x49e093854d0991 0x2602181c50b15e9))) (q (q (w 0x37c72f83070c4a 0x1374468885b0d46 0x92181c30305d2 0x246c42044a58a8e) (w 0x2d5a181c0e90606 0x1fb41cc44bf8e06 0xc341428b6d0606 0x3a418386930d9a)) (q (w 0x13340de84ba899b 0x1a5c5b682851516 0x7e415785eb0d9a 0x3a41838693061a) (w 0xdea25dc30305d2 0x6f40d582a9063e 0x17ac25d839f072e 0x1a4c34b81f9055e)))) (q (q (q (w 0xc1c48d830d1206 0xba418180e916da 0x11920d5cb8d0412 0xc32104c13108b6) (w 0xe7c074817b0506 0x8245d881c10a16 0xee17483910076 0x1efc441891503cd)) (q (w 0x7720f3c1ab0076 0xc34183813f0042 0x3a40d981e71e7e 0x220c3df82e90b3e) (w 0x1f1a010c1ab0076 0x11cc111403b8a42 0x1a6420641ab8262 0x79e014886483bb))) (q (q (w 0xe92104c2f511c9 0x3f469242af8c72 0xc0e16e8a0a85d3 0x271a18fc2d30ec1) (w 0x17f420b43a58b2e 0x1a62718068881b 0x213201ac5fd0069 0x123c79d42dd85ba)) (q (w 0x11ce35686e2882f 0x30a1cac5fd0729 0xe0419540c3832a 0x12ee04686428657) (w 0xcf2266c3ab1425 0x2c646f8433d8d76 0x13a60048b8e89b7 0x342021c2c30085)))))))) (q (q (q (q (q (q (w 0x243f940d1820a 0x4560108114820b 0x3721bac3751ad1 0x161c3f040dd85fa) (w 0xd46358835089d7 0x15ea1f5c3eb0051 0x381c08444fd89be 0x142626989468213)) (q (w 0x9228ec6c50049 0x1bac01245258d8e 0x150637780248a6b 0x9209ac1350049) (w 0x19ac01245478cc6 0x152e37680248a93 0x921c0c3810049 0x1544012454d8aa6))) (q (q (w 0xe261c480248aa3 0x921c3c3870049 0xe1401243838706 0x154e3378024870b) (w 0x922a7c54f0049 0x1bcc012457b8dee 0x162637a80248b03 0x922d5c6f10049)) (q (w 0x1b6c2ac40258df2 0x13e36d804e8ab3 0xe3a2abc6db0aad 0x1b6c1c6438f8db6) (w 0x132e17584ca871b 0x170632b8c1110b9 0x129450c8a9717c5 0x290430085790332)))) (q (q (q (w 0x152404f45cd88f6 0x195c2f881348b9f 0x17be31d87b08bbf 0x21722f8ca1918f1) (w 0x85c3f845fb948a 0x8ec60d42178416 0x7e410180b70f12 0x182632b857a8477)) (q (w 0x155a307c1a10aad 0x1e1c62581a1182e 0x29c230ec48b0ffe 0x260a126c48b049a) (w 0x1074387461f8a36 0x134422c84c88c43 0x4d450146358916 0x266c0a18dac8c7f))) (q (q (w 0x8d407c8cbf06e2 0x2441c646439c2e 0x94c1988cf100de 0xb4c17d8235001a) (w 0xa217dc3710c86 0xb6c1df465191f2 0x2ec329c357077f 0x20643c6880f0b4a)) (q (w 0x119c36c86251762 0x201c246805b100a 0x3caa02dc51f0d86 0x165c52440bb883a) (w 0xdbc37d88b48b4b 0x212c41986b90002 0x21ec08a87df0012 0xa43dd85b30f6e))))) (q (q (q (q (w 0x26bc2eb80be8cc7 0x116c2d986410082 0x22c33145b38052 0x194c402466388ce) (w 0x1a1432b8bbb0dc6 0x194e35c859705b6 0x145403a83bd0881 0x121432940758c62)) (q (w 0x198c1a5880700b6 0x1ffc307878680b7 0x183e2cc8afc8883 0x147c29387bb0031) (w 0x3644261855c8ca7 0x119c329826d055e 0x147c22085270a16 0x1106234802900b6))) (q (q (w 0x16920adc2cf02b5 0x107436b815b0882 0x3417f42cf80b6 0xfe435480d701fe) (w 0x17642ce848d113e 0x3655885d70b4e 0x2b1206ac0d50051 0x3b6c1838f3701d2)) (q (w 0x2ec41a5846701aa 0x35602d8ab1059e 0xa406a84d30c39 0x168a06ac05b1562) (w 0x107400680d509c2 0x191c167834b00b6 0x3fa006c5a50daa 0x6e400b843109c2)))) (q (q (q (w 0x175c1a586d90d86 0x3433b805b08ea 0x6840cd40d7859e 0x3c36186d88337) (w 0x16c23a85d701ae 0x36167800d0cee 0x35e1fb83fd03e5 0xb3c5ac893b01a9)) (q (w 0x51206ac48d0d86 0x2ec345809f01ae 0x16c20e80d5130e 0x18e441f40d5801a) (w 0x9dc15741458daa 0x5c2bb41b9812a 0x19a40dc800f0b4e 0x5144b441b9883a))) (q (q (w 0x346bc80d50372 0x16c20e84670696 0xf401c8a34801b 0x2e441f871504ba) (w 0x1a146a6868b0c72 0x27c05d85b30702 0x119c1c289870706 0x174c09a85810696)) (q (w 0x55201ec597001a 0x149428e805b8b4e 0x2c7c41b40d58d3a 0x6e658f8b9e828b) (w 0x1a2a157c3810b11 0xdf41d0847f009e 0x137c00d42cf9546 0xfde0468a1c8743)))))) (q (q (q (q (q (w 0x2804026823f0769 0x1a46f28a55147a 0x1740b5801b0ab2 0xe04551837f08fe) (w 0x386c24e84df039e 0x6c27b8559150a 0xe04551837f08fe 0x14746e1405d839e)) (q (w 0x1f1c5a640698a4a 0xed62a4857a847f 0x2c0958d0315a5 0x2cb4129804d00de) (w 0x7242b58239131e 0xc2c1d3832d03a2 0x952185c2db077e 0x16a1fec597047a))) (q (q (w 0x2ba202dc0d5022e 0x16ac2c085690346 0x136409744318b2e 0x94c01c815d02a6) (w 0x258201cc00b00c2 0x1ba2097c60108f6 0xe0c04f415381f6 0x137c0a94441870a)) (q (w 0x3bc61a4153839e 0x85223ac0fb1632 0x522261c21d0caa 0x11041aa847f052a) (w 0x19c22042958052 0x157615d804f030a 0x55a1d0c6770741 0x3ec1d085670342)))) (q (q (q (w 0x19d43918067013e 0x130c12a41a19a5a 0x113c01481a10572 0x68633c86110cea) (w 0x8fa1d0cb1d0f99 0x113c0d083490a36 0x87453041a18c22 0x146c0078017137a)) (q (w 0x113c0d086550cea 0x16220d0c6110052 0xedc36e44c39b96 0x3ec0078019002e) (w 0x16a1dbc51b09be 0x142c01481b90b2e 0x5c1dc81a10c4a 0x113c28d8019001e))) (q (q (w 0x16c2cb897680b7 0x375407789e68373 0x122c307842d01fa 0x6fc09783e309a2) (w 0x18dc0d081b90b2e 0x6e602d86130c2a 0x4bc26d85730d15 0xbe407a859705b6)) (q (w 0x4ba0dcc1a10372 0x9fc14341a18342 0xc2c06f835702f2 0x5e60fc850b08c2) (w 0x5e40a2836f1745 0x16a435c83bd1832 0xac30181fd109e 0x1cac73d85871462))))) (q (w 0x11344638897173e 0x18943f187bf1106 0x142c0dc851b089e 0x18942858b1f0052) (w 0x28b 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69825498636343),(3,6778470453),(4,12953510041),(6,139101173964902),(7,128657491853445),(8,4685770268035451887622),(9,129757741711553),(11,128657491853459),(12,128657491853475),(13,999917878492004448),(15,139098422247448),(16,4362510361),(17,11953832472922518978585),(18,1126030763626053758),(19,391848905400533023),(20,2072672),(21,454903697558937605),(23,1044961019644944517),(25,6778429476),(26,15369429155),(27,125357748953229),(28,450663373160981159030606045280),(29,8634071641870687797313),(30,16980123750),(31,824257698123489332),(32,15638241382),(33,31133566489232894696235053),(34,12214247431),(35,127558718603469),(36,57181517660167),(37,100617126215782),(38,13423403111),(39,1076488965479981159),(40,14362927207),(42,84121565839404),(44,3800470681981268074546),(45,8744810654759314571360),(46,66801121396447848153948256),(47,1044961020584534149),(49,900820541056540744),(52,1130528864486801508),(55,900803498022609028),(57,59380608049219),(58,3726679196038817456173),(59,7969957310229080383633),(60,83571273113624),(61,67103500528887434631643232),(63,112159649464365),(65,22972247214591635689095172),(66,8560194570495101968486),(67,67103316034428399917424792),(68,118210989703264),(69,6778429485),(70,15369789542),(73,1031434826525966380),(74,15772442726),(75,1053967672365301863),(77,100616455266451),(78,15905841277),(79,11678236816),(81,8375790193898161610854),(82,468414498118836241),(86,9298023804345707298861),(88,900820541056557159),(90,3837377670479926894598),(91,1044926384022208556),(93,1071967224045117542),(95,8781713156154846675041),(96,7674714813513627435144),(97,100617260638367),(98,792729752691605606),(100,3800484196077745479725),(101,1801489334743490581),(103,454917443333496837),(104,47832715436051),(105,108863932899427),(106,9261337509270549151846),(107,1139531116275376327),(108,15369576611),(109,123315045836205289259089986),(110,8338914727845833400467),(113,309514328707688668331512111110),(117,1053967672365326439),(119,8412688190593211605140),(120,8412683682045312049252),(123,12282175574),(130,8449509611800073003104),(131,110513066606745),(132,17614360265098335764491118244803059728),(134,17282053273579747031963931282394628100),(135,8560320693276310183980),(136,8052366698602980249047719064313862),(137,84023517550922875531362322),(138,4685909880173521739782),(139,1126020311822418016),(147,7969961829223414095968),(148,819742003801809042),(149,963857191877664914),(150,963870386419859607),(151,130855374168160),(153,1058471819668267052),(154,16040050790),(157,3837251568588969656337),(160,8412679167995894595609),(162,586850379152370882291994452064),(163,869299192291598432),(164,936854835633987724),(166,109961968525449),(167,824254950083199020),(169,8412616123652049674336),(170,1071984269831225446),(173,1062977068361703526),(176,110514207400032),(179,30529029805961730265759748),(182,69823350923317),(184,125906229338259),(186,414363603458793491),(190,108308808376356),(191,549474892626935839),(192,1031434828539945062),(193,69822679621663),(194,8560109002102114680935),(195,20937491106743614927114551351960977474),(197,69822948196383),(199,129755861745708),(201,1031443076018184288),(205,9224362949183414722711),(206,64987142371189699713089587),(208,8744752096969848430688),(211,130306959990909),(213,69219342083116677621710873),(214,124258102992998),(216,125908779868256),(223,1071984269830963302),(226,7969961819875954598036),(227,70125077059526878655873173),(228,106113677910112),(229,15905824865),(230,269901457261869364899290955782),(231,106113677860960),(232,106113677795424),(234,725166411626971233),(235,864779649745551457),(238,15369576601),(239,1393944955634440848813387998661230381689257988),(240,1071974371340607590),(241,14499631789826468495405),(242,38085258972452033805811718),(243,105561438552128),(244,1139536612691542071),(245,14161469621),(246,1071986467175661612),(247,120960708673632),(248,314456719431473759023406612486),(249,139102919524548),(250,33550126707739511895506948),(260,104465887043686),(261,11074297900),(264,8781713141308351840300),(265,1044961021121700003),(266,12148056108),(267,864781847962845228),(268,15369281580),(272,125906229436460),(273,1062975421308510252),(275,8412526036265064235053),(279,1324087980348203042),(280,110511657263252),(281,1058443780712333475),(283,11208515686),(285,70123527397882609210400805),(286,12282290278),(287,1053962173263904920),(288,819750800901554279),(289,4624864789741232945426479289049106),(290,95668116070537),(291,972861642219069536),(292,17115575196125504194137196443079852036),(293,109959485063240),(294,8744783632614144270536),(304,1328620170230988866),(305,571991241496305699),(308,110511925698604),(309,125908578377876),(310,95668988559405),(311,131403116462125),(312,2535541388027346317029143402823684),(313,801725406336172179),(314,8117553799512282366048),(315,8560307157736134328365),(316,3800484182881995169835),(317,38388006922701498422321205),(318,108313707856005),(320,562982392571469850),(326,586852495510501532034829279328),(327,15906201644),(328,9298122883533953269857),(329,15906152492),(330,71635976115665725631217760),(331,8707655929794820931628),(333,1807979101248653754374),(334,1807979099049630498822),(337,69822948196399),(338,1324092928687398946),(340,468430992672546863),(341,119307280310397),(342,869294795788353590),(343,1126021965586817150),(344,8412688185093103190148),(346,1071984267951915110),(355,8670915568432913350819),(356,65591605235965421375610977),(359,579426063204399117739475394656),(360,16980418779),(361,1450028),(362,12953460780),(363,130855642210348),(364,120960708944025),(366,15973556369),(372,12282404997),(374,65300516050693242620359145851237744646),(375,8818588599115484266632),(376,8560226109437798056039),(377,8707908144020149690464),(381,495234050905736111799132487724),(385,15839338641),(388,21103644556690362094476323665446223876),(392,99516675170369),(396,968343745315954743),(397,55528894341145),(399,15369633836),(402,65289926931165897587875893),(403,968382783817932896),(404,8006576048557760430139),(405,110513872167095),(406,869299193499730016),(407,104465886896278),(414,4058765636908144353325),(415,4501487473234079531053),(417,1044943978020331622),(419,180759195041038193900940091401),(420,12953493548),(422,139100503080984),(423,16980025388),(424,4612172457219084214322),(425,16913006637),(426,16912908333),(438,14610105065593773359110),(440,105564190449728),(441,2535603289261916225449469965516844),(442,69822679752751),(443,549493036112371767),(444,311980235037580650697946431494),(445,311979932621640291905047756806),(448,106115691372670),(449,106115691307134),(450,106115691176062),(451,105015642808446),(452,105015642677374),(454,864796143493824639),(455,860287596064129151),(458,1031423830738903143),(461,17282053276051395648796103996287942660),(462,432392847724298264),(464,5608373184098944090118),(466,11745165414),(468,89070240825411),(473,108312768168068),(474,122058542801022),(475,8634071634176053026912),(479,106115624263782),(480,120406792110176),(482,1459208065542299652),(484,1139536064748912840),(487,5132014190835198863740035241115745),(491,1026932878649892996),(494,179226167279687),(495,584377823656648007776172449895),(496,7933005231301811503129),(497,14362935495),(498,110513200996505),(499,100067035111527),(501,9335124487765550964761),(504,1044947826713690208),(507,9224403476630446973030),(508,990907380232937620),(509,38388006913682753490141190),(510,100617126445158),(511,139103590187110),(512,3837377670479926820870),(517,138001461469350),(518,15772459189),(519,972892981723308165),(521,122610245107908),(522,262470491963644313353643532294),(523,118760679055507),(524,124259512238235),(525,31133566426178101128306720),(526,15638012006),(527,125352715182180),(528,112712089878677),(531,67103316034428389850030100),(532,2535524052635556007099489067450374),(533,120407396073604),(534,129203489095812),(536,9224444015070581407840),(538,15301255193),(539,53332622811168),(541,139100368142394),(542,122060220711008),(544,106115691053182),(549,99516675170328),(550,130307497607292),(555,118759538204825),(556,122609975935072),(557,16980599013),(558,15369576544),(559,1967621532168809665323795308871686),(560,100617461989524),(561,69825498456119),(562,9335178484771121963052),(563,16980123692),(566,53332421509152),(568,32039854998554296940249104),(569,69827377872958),(570,8412688185095385161881),(571,14027432032),(572,16980590797),(573,14027399264),(575,14026940512),(576,941364485729419361),(578,1139541012483833908),(580,1787978535861379090),(584,8634071634174106402881),(585,999920078052466784),(586,70126147164367076053106852),(587,50033618108438),(588,8560320695475669074068),(592,137454322901094),(594,122610244370528),(602,481942341511651364),(605,130857253314662),(607,1338799980857118997800977933844484),(608,619036518643420245669688066199),(609,1126021961089556512),(610,105563317854232),(613,307650156089752449986551837331293603323959),(614,3911115109379162546180),(616,14564384864),(619,574467352129663713993913327713),(620,119311441272928),(621,972887482822967444),(622,14564270176),(623,14563876960),(625,119310501748832),(626,977398780306587745),(628,64684652504247976229707909),(629,486445941273698309),(630,129755862540384),(632,125907504652390),(636,1062963873081319591),(638,564567761414657793586715877472),(639,130857253134438),(640,6752323570481449033864),(641,17282053276050488806794379043757146116),(642,4538362960727824130103),(643,990910679035936864),(644,122060220735638),(646,309504959495724688157089972230),(653,14832853088),(654,16846250110),(656,14832738400),(657,16980353120),(658,16846119038),(660,1135028616763637857),(664,139104060407987),(666,138004749869182),(667,4611978784842451361798),(669,69822948237354),(671,38388006895668355785924614),(672,131406606360702),(673,12913288357382577635358),(674,122610245099616),(675,16040943742),(676,16040452222),(677,138003676127358),(678,122609976205438),(679,122606217838688),(680,122610245099646),(681,131407411535998),(682,1004422578033639521),(683,1004422574275289185),(684,1004422578033639551),(685,15369535532),(686,4848075321335953630440586065682535),(688,71939646457140629971198049),(692,122610379268192),(693,122610378874976),(694,122610110832736),(695,122610110439520),(696,122609573568608),(697,121510599204960),(698,121510598811744),(700,999920078052524128),(701,130856783429758),(702,999920078052130912),(703,999920077515260000),(704,137454926938238),(705,990910679237263456),(708,137453853196414),(709,1044943972651024423),(710,125908511432852),(711,120960709066848),(712,129757741654118),(715,1908838),(716,15235047526),(720,69825498669088),(723,128657491853511),(725,137454927200382),(726,990902431893364832),(727,37781367125939106739388422),(728,824250548412547173),(729,139103590482022),(736,72241213793185400758018112),(737,68916704718811598559584352),(738,7969817694242115584096),(742,71636972352447244456149088),(743,131402243899518),(744,15287460736651202491602309000133214214),(745,16980598910),(746,4612154448318804017197),(747,16040943718),(749,314459742004295228125962354692),(750,16040452198),(751,1076429586952806473),(752,810732049928732724),(753,125907571605606),(759,1071985917890379820),(760,130855843995806),(761,1031434278112796774),(762,2656538328690782707716),(763,8634071634175985451060),(764,905324141422518374),(765,64684615187371430018170905),(770,4649142517555553329198),(771,490951190168395849),(772,122058542399599),(773,15906676780),(775,1126015366772056166),(783,120411019968608),(784,1071986467175972960),(789,15053106174029839482925),(794,118207567347808),(797,15906725932),(798,139103993372873),(799,108862792253542),(801,864791744037953600),(802,8707908091236946681888),(804,16980484140),(805,15906480172),(806,100617125937215),(807,9335083949869669720108),(808,16979075134),(810,9298226494919463764013),(814,108862792130662),(815,1648386740300103726),(816,129755862401120),(819,83571407069208),(820,1071967224515027046),(824,55529028624429),(829,1071980970558169190),(832,163424709612943488351884935172),(842,8781713151208184856672),(869,864775246866546742),(883,130855843790950),(893,64985408079997100309798965),(894,2535605766651786799972926737137668),(895,14499438098204019703812),(896,486445941139087405),(897,14647012050793696116740),(898,14794586003383372529668),(899,1806001730732261442),(900,1783450743219552262),(901,15089733908562725355524),(902,1841997538375368710),(905,20771013039190474367446163870107975686),(906,70126110063690802766315565),(907,1751925545827958790),(908,1765436344710070278),(909,29017724957496356041375762),(911,1801489334743490578),(912,14832083052),(913,127555496640556),(915,15369044012),(917,130306758639660),(918,70126147164337937719640196),(919,3252519),(920,15368765484),(921,3350823),(922,3219755),(923,1044961021389996076),(924,110512731095193),(927,3350833),(928,100064081485887),(931,3252549),(932,3252551),(933,32947139744651717296799788),(934,747687158945480748),(935,1783483732595408962),(936,12752183459),(937,1837526928123854914),(938,110513066549292),(939,15369576492),(941,222855202038946936513196244996),(942,1058473471150161964),(943,1769972933713297474),(946,125352714928173),(948,262470491963644309505084358662),(949,139103590694956),(950,968378385771700371),(952,1787965339506868230),(953,1135037413527871533),(955,130857722232876),(956,8560081973354974461996),(957,3984965149814424313933),(960,1026909785281298532),(961,125907235553324),(965,129757741351014),(967,129208186880102),(969,129207046316134),(971,8389484645),(975,963859390498111574),(977,1031415585207107686),(979,810737003167514676),(980,100617461481516),(981,1071974922304405606),(982,1130534360635875430),(986,139103590490214),(988,1044943977483362406),(990,729666712316706881),(994,1044961022464073892),(995,1053962173263577153),(1001,729666712316706840),(1003,32039744327097051387052036),(1004,2150175605558333572413412574863366),(1011,99510097756204),(1012,15772459172),(1016,864780198695960640),(1019,463922444504809545),(1020,1044961021390094432),(1021,47830903496723),(1032,4612140918277193105414),(1033,100617461899308),(1035,2190757759251544614304473008979974),(1037,7896030721795500974145),(1043,1134996176338190460),(1045,262473817026188621641226010630),(1046,69823350923296),(1048,139098489774176),(1050,309514329593181923465471664134),(1055,9224425999028039631028),(1057,626465065388998261907626598548),(1058,1126025815018348707),(1060,1967557159286619224573112345477124),(1066,100615918256230),(1068,38388006913682753892818950),(1071,9298122867041077018679),(1077,139103120875674),(1078,130307496837164),(1082,83017289097269),(1084,120959433859220),(1086,55012028462222078203019400),(1087,1044935730877825126),(1090,1807988108997664309254),(1094,125908847091913),(1102,255035597656455968619560566788),(1103,110513871962265),(1106,125907571744870),(1107,262470491963567748312358699024),(1109,262470491963644302907209203716),(1112,120960776290437),(1113,1765424249142583300),(1118,1393962650317601929158577436838118042936557574),(1132,68725986828313),(1135,125907370434662),(1138,104465887019110),(1139,8389492795),(1140,314474552489315164001224826886),(1141,11878801470),(1145,99517749035029),(1147,105565935550609),(1148,6510092350),(1149,12818587713),(1153,3691421716),(1154,3959857188),(1156,4612145421327467470854),(1158,129757741351057),(1159,129757741490321),(1160,53330676506679),(1161,4362584089),(1163,125906229543060),(1164,53330676531225),(1165,3959857172),(1166,4612154448320548675620),(1169,127556302192804),(1170,69825297080375),(1172,35737819275309),(1173,1135006070667485236),(1174,55528894382125),(1176,68725987065888),(1177,15906611325),(1179,4362469401),(1180,75318694191126),(1181,106115624067225),(1183,35737819144217),(1184,120960775823507),(1186,137454121869490),(1187,122060287959190),(1188,122604070322286),(1189,572010485164728352),(1190,1067478471247413351),(1195,130857454297190),(1197,69825498669118),(1198,163424709612943488351683543044),(1199,99516138307731),(1204,130857723297985),(1205,8412440461270913384512),(1207,801725406134829203),(1208,8449631221634798133380),(1209,4612140918277327462406),(1210,56631627382820),(1211,129208187142246),(1214,11878793260),(1219,12953460894),(1222,12819243169),(1224,106115154436246),(1225,34088551882790),(1228,172881056776391677436787119654297764478982),(1229,12282257558),(1231,8412580045369423429668),(1232,8389361723),(1233,122604069806135),(1234,69827377799213),(1235,8117540270017541734536),(1236,10847257528572945293358),(1246,125909316288644),(1248,70427603630811067465212044),(1254,127555161317512),(1259,572024229395619902),(1262,9224227790059651907651),(1263,32439150084116),(1265,1062977070777671843),(1266,122060287877216),(1268,8389361715),(1269,53332622581777),(1270,69822948237334),(1273,91817744228407),(1274,571991241496346666),(1275,468414498119122961),(1279,8523849836),(1281,130855172620390),(1284,1463728159052103746),(1286,563003283963379743),(1291,129208187396292),(1292,1450142),(1294,1126024165750923445),(1296,8080646800015084748953),(1300,127558718603397),(1301,65289927250954464466985112),(1302,120960977109061),(1304,59380540940324),(1305,106115624018065),(1306,139102919360660),(1307,1139548160316375249),(1308,9297717512834084429849),(1311,83015275585556),(1312,120959769247840),(1313,752158319288533062),(1314,391847256133091353),(1319,110514207752337),(1320,972887482822967449),(1321,1004356049392238624),(1323,486445941273698372),(1324,1215534909826863055777139390102380245076197380),(1325,14631297179),(1327,6510092336),(1328,1044961022799724708),(1331,15772082278),(1332,35738087776294),(1335,3691421732),(1336,8412706208291262922952),(1339,3959857177),(1340,563009333223661604),(1344,3837377684775188897837),(1345,990907379896197170),(1347,60480052568134),(1348,33551713334925124348428332),(1350,35738087776288),(1351,68726255214637),(1352,8560284664479895593096),(1353,120960709107860),(1356,8389607521),(1357,8389402683),(1360,8389492833),(1361,106115691372688),(1362,950360137829900358),(1364,14351864145614343290884),(1365,69827377741886),(1368,110513872101478),(1370,7969961829219655180343),(1371,68725651185684),(1372,1125997774250328196),(1373,8523849820),(1374,69825498406943),(1375,68725651185700),(1377,122060220711065),(1379,7674638256168789745804),(1381,108314177724548),(1382,70125851980432551737630896),(1383,995403830282887304),(1384,131406605836410),(1385,968380035039117456),(1387,563007134804508717),(1388,14832099453),(1390,999917878961709203),(1394,118760746303633),(1398,1024091),(1401,1125999424591642773),(1403,2576128491667288936085706539925510),(1409,105561505628224),(1410,130856716443824),(1413,106114550341785),(1417,968378385771675807),(1419,869295345074593936),(1420,14161453204),(1422,562985691509088262),(1428,869285998554652805),(1429,7895467702564793032712),(1430,110513200857246),(1431,990910679371653282),(1433,9297888680411887976572),(1435,120960708714644),(1439,2251600032976984778332598683672619),(1443,564565947804544924762248519828),(1444,9297974263098257735804),(1445,481919248948936746),(1446,1053962173263904832),(1447,1053962173263806516),(1450,3800295016303744548899),(1452,9224362949183414984863),(1453,463926291855884326),(1455,8560320698774204096645),(1457,1053962173263822902),(1463,69823350923289),(1464,824258248617500697),(1466,69825297129531),(1467,4686036000755170156599),(1468,8187830322),(1471,1044961019913699491),(1472,35738087579673),(1473,563006585048506404),(1474,1031443075414007986),(1475,2147688455),(1478,68725986730009),(1481,139104126533676),(1482,1076452127142633570),(1483,1139541009933041716),(1484,1139541012483932224),(1486,122604070322238),(1487,1135035763589218428),(1488,32439284260889),(1490,83023127379993),(1491,76473007690321732706795683),(1496,16980418780),(1497,12214222855),(1500,12886376493),(1501,69826370822199),(1502,108312969625746),(1507,1031423828994007142),(1510,1126024166354886803),(1512,572024230268117079),(1514,124809066872980),(1516,563006585048571949),(1517,119687235224564391571881990),(1518,106114550341728),(1521,128657491828933),(1523,8412706208290927378632),(1525,534855084482157975776111304724),(1526,100617461874790),(1527,11878801440),(1529,53330676473887),(1530,138550679920694),(1535,120960776036500),(1536,572004985391734809),(1538,554003234286264358),(1539,963870937719267480),(1540,137454121836722),(1541,1076465876876902502),(1544,495452590436966473),(1545,14161297540),(1546,115462211051653),(1547,139102919524500),(1548,262466260354309245034119086084),(1550,4058752127208035762198),(1551,4058752127208505663558),(1553,202679577162711057),(1554,391858252256043027),(1556,120960776331460),(1559,819742003801809045),(1560,65289927305006456155340949),(1561,118761350266901),(1563,120960776290325),(1564,3837386685927331012616),(1570,115458653790277),(1575,563009334029361220),(1576,20272714834716326337170184912934846468),(1577,1044931881579372553),(1578,968383883195596953),(1579,8389402715),(1580,1031449121452834983),(1581,119988322720105807885680644),(1582,391843406298685448),(1583,391851654649405465),(1585,3800421132487614578713),(1586,4381532852078096441550817540325414),(1592,1044961019443748997),(1594,8389484589),(1599,972883632652976273),(1600,563003834994483255),(1604,572010483352526873),(1609,434195),(1611,8523849825),(1614,109413689352324),(1615,972864940955304072),(1617,905324140684271752),(1618,69823350890521),(1622,1062975420973605028),(1623,12148039828),(1624,1139539363417817152),(1626,130857723101377),(1628,114905475432540),(1629,1004424227301081185),(1630,720655663496142910),(1631,864791745782644800),(1632,71335183583371458252169318),(1635,125907571703941),(1637,572024229798092847),(1638,864790645331607616),(1639,106115020120166),(1640,120959433629843),(1647,68725986951193),(1648,125909249630372),(1653,7896030720696392024215),(1655,3837386693623241170979),(1656,100617260679327),(1657,130857723101342),(1659,463926292795432998),(1661,436899746289295377),(1662,999917328065290387),(1664,139105000063072),(1665,999917878962077875),(1666,8560190061397178253444),(1667,119988322805685196995837958),(1669,824257699868868660),(1671,1044945627421900945),(1676,100617461760102),(1678,436896996301938708),(1680,65289890285392777876488328),(1683,99517748945029),(1684,972888033585070176),(1685,815242252465094680),(1686,95668317397088),(1687,139105000063195),(1688,139104060399742),(1693,68726255525965),(1701,122608365330557),(1702,130857454641328),(1703,1031445272960598149),(1704,12953567392),(1705,1126024166086451347),(1707,69822948237350),(1708,3557064729),(1710,391847256133115929),(1711,572025878663061566),(1715,486445391383273517),(1717,125907034874022),(1720,90716957892709),(1722,571992890495377446),(1725,1053962173263970376),(1733,128105185050676),(1734,128658230165701),(1736,1053962173935091798),(1737,391848905669009433),(1738,3837386685926860963862),(1748,99516809420947),(1752,118210990366873),(1755,9224403481030305554610),(1761,1053967671761666148),(1762,75566645439072129009475747),(1764,1053962173263577112),(1765,12818325536),(1766,104465887043750),(1777,589330793883374830065117896774),(1779,1139539363417489432),(1781,79792941346134117385961476),(1785,314473646127153998485709750338),(1787,11073413173),(1792,138546988474418),(1794,463924643527991334),(1800,3837386685926861209608),(1802,1765480330611736622),(1803,864780199165861952),(1807,47834259251231),(1811,6752080344761529720905),(1812,6752080344761731047497),(1814,119988322805685195720671236),(1816,436899744678412305),(1817,139103590326435),(1818,1135007170179113014),(1819,100064081748033),(1821,69823350890528),(1823,972877037260972178),(1824,864791194013007925),(1828,999917878961954963),(1831,99514124288044),(1832,38387232159450402956763158),(1834,35738289020945),(1835,1135006622973837436),(1836,130299040931876),(1840,1044935730676400291),(1845,3691421721),(1847,968374536876777616),(1848,3556933651),(1853,125357748199527),(1856,8412688190590057349257),(1859,1031445275443667077),(1863,51133398310982),(1866,8412688185092163657860),(1875,391847256401567769),(1880,12080422970),(1887,68726255485005),(1891,1126028564334477490),(1894,9297978736455878959163),(1898,1135007169977425940),(1899,139104127500388),(1901,12214247475),(1905,125906229526664),(1906,3984960646213118894125),(1913,70125851980432551536304304),(1914,1049456922959585427),(1915,122605680648262),(1920,118210252169363),(1924,5839020054),(1925,963858841145106578),(1938,125906363785364),(1940,4686036000755170156603),(1942,572011034249224245),(1943,1004359347591520278),(1951,3556974611)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2470950 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x113c0a98637076d 0xed45ee4145828a 0x116421e41798ad6 0x8bc2438c248373) (w 0x8143ba872f0e06 0x28c40ed82a70cbe 0x22e467b83db1822 0x10c402685870372)) (q (w 0xa43df8883112e 0x61c3fb427f8c4a 0x9fa0c3c3db077a 0x180c30a86111266) (w 0x9fe014844f0caa 0x142c13f86d3118d 0x10c213fc0290c4a 0x1ac42d48187026a))) (q (q (w 0x1aac34786910d5e 0xea43cf85ed0da2 0x6400b8d7b0372 0x1cac6e185a7001e) (w 0x1894285827f0c76 0x16aa00cc51b089e 0x146c226418788b2 0x4a200cc0191266)) (q (w 0x15ec0cf823f0702 0x116426384cf09b2 0x5e200bc0170b4e 0x1602094cbdd0706) (w 0x180400c4179870e 0x263426e801a84ff 0x11ec2f8854f0af6 0x9fc00c847b0d16)))) (q (q (q (w 0x11ec26e8acc84ff 0x9fc33c86750032 0xe94696427f8a36 0x9fa143c06d020e) (w 0x165c3c741a7834e 0xc4451581f68617 0x122c2568a1d01f6 0x1b7c1cb41f789a2)) (q (w 0x10c3eb87f71822 0x7dc40e40438b0e 0xef40218ee51172 0x16a40fc81fd0776) (w 0x1342c38a3109d6 0x17b430187bf0616 0x1312021c029112e 0x37c07d883712ba))) (q (q (w 0x134424584ad143a 0x22e41f6865b0776 0x33dc5ad85cb0b52 0x7de2f688830b0e) (w 0x395416081830e31 0xd9417683970732 0x20740fe81f685db 0x299c7728a3109d6)) (q (w 0x10c11482ed106e 0x17b444187bf10ca 0x2072021c029112e 0x17b402181450e02) (w 0x1cac13f8625112e 0x184c30a844d118e 0x146c0d38b9f0c2e 0x4ba021c029089e))))) (q (q (q (q (w 0x146c0d38b9f0c22 0x7de0218029089e 0x299c40e8671106d 0x295a143c029050e) (w 0x10441dd82870bce 0x11ec2278b9f00da 0x1134463860109ba 0xa4312851b0e56)) (q (w 0x1c0a021c043034e 0x1c240bb817b018e 0xd9c1b482c30506 0xe641cf81fd040a) (w 0x38ec41b42879462 0x13140d9828714ce 0x231c0fb88650086 0x220c2268b9f0e56))) (q (q (w 0x9fc28d81a70f7e 0x142c0148625089e 0x23ac0fbc6850087 0x165c533883706ca) (w 0x148428d8b9f0bae 0x165c4b442878052 0x175c021828710ca 0xa4290851b173e)) (q (w 0xa1c28e8430850f 0x148428d8b9f0bae 0x54c1aa42878052 0xa402184ed0b3e) (w 0x19c423a881c82a7 0x37dc14b42ed918e 0xbb41a4807d103a 0xc5c2fe803907ae)))) (q (q (q (w 0xa415982b708ee 0x11fc04f82bb0d0a 0x261c02181cf074e 0x13dc2ac854085db) (w 0xc2e021801b0d12 0xc2c176805d106d 0x73c4c383a70052 0x116415d838e80bb)) (q (w 0x73c021801b0d12 0x131a0a3c147130e 0x161c026869b0906 0x1a1417586b90b2e) (w 0x27c22082bb109e 0x13b40a3856908fe 0x73c16d83a70086 0xa44638009106e))) (q (q (w 0x68c0cf8946828f 0x73c16d83a7028e 0x37c183881c828f 0x213c0ab834905d6) (w 0x51c02e819f02a6 0xb6c1d3804309da 0x231c0048837039e 0x16da02ec4df0052)) (q (w 0x67c0ab84a712e2 0x31c422082bb071e 0x17f423f857312d2 0x241d3805d0026) (w 0x1760e7804305b6 0x20da0a3c00b1d29 0x54e1ab83650412 0x6940d981070fc5)))))) (q (q (q (q (q (w 0xaee1068e6082af 0x25d451886310045 0xbb61af884e8047 0xd1a0abc1570732) (w 0xc4409f813903b2 0x6cc3f1434781be 0xca4427438f8732 0x99a194c45701ee)) (q (w 0x26a4115860d04f2 0x213c6ab853b1776 0x1c2438c872f0e6a 0xca441b83750306) (w 0x1efc1cc80ab071e 0x60e0ab8897118e 0x54c1c9841b1c9d 0x231c0c1836506be))) (q (q (w 0xe5a0a9c157112e 0x23920a9c15305da 0x55e01482f511f6 0x75a0c1c7411231) (w 0x327c36b82678606 0x41c0368b190956 0x131413cc4e101f6 0x55c0c1c3910306)) (q (w 0x60c01441578052 0x35c4230418382a6 0x1c642d0831103c6 0xafc16186010576) (w 0x212c3ca883d073e 0x23e41b3836906be 0xd3c1f286670382 0x54c01481570306)))) (q (q (q (w 0x212c064802882af 0xd3c17a88e51082 0x54c410835f06ae 0x55e1af836502ae) (w 0x54e0ab865102a5 0xfc2998b75000d 0x212a0abce3701ee 0x55c40c818382da)) (q (w 0x44419415782a6 0x21ec3db80f705db 0xd9e41688068653 0x55c33380210382) (w 0x9320abc02902a6 0x2ac14d424d89a2 0xe5c0bf892d13ea 0xb9435c835f105a))) (q (q (w 0x213c0b6881c8157 0x2c2a0abc15302ae 0x29dc4274085810a 0xe9a0b6c0090fc6) (w 0x4d42c0417f8702 0x213c1ac88648537 0x8440a437590be 0x59c608438f90ba)) (q (w 0x88c2c08819026a 0x24dc3fd86050852 0x203c40a81b315da 0x1a8435284dd09a2) (w 0xd5c00e878d1016 0x244c1af8b8106b6 0x22c4473843f0c4a 0x201c35986cf0a16))))) (q (q (q (q (w 0x2a6c3538021103a 0x76010881d100e 0x27ac0538c5d0a85 0x34ec3af87690ec6) (w 0x1e3458e41678f2e 0x88c68588048447 0x8440e801d100e 0xd7e1ee8a86803b)) (q (w 0x8fa1c9c3911771 0x147c5b783a58a8e 0x4c429883eb0a4e 0x192401088070722) (w 0x139200ec01d0726 0x184411f80290aa2 0xe4e35085890b02 0x15445ac816910d5))) (q (q (w 0xa431c84e5047e 0x54c1c986a70d42 0x353c35086c90db2 0xf4c1e686a71162) (w 0x1ef41c8831110f2 0x4c400e82f705f2 0x18bc2f68c4e8727 0x20ca1d4c8411096)) (q (w 0xea454787b70a6e 0x70426888b88753 0x20dc1ac8399148a 0xbd417083a9109e) (w 0xeec35388b11a9e 0x1ef41888879079a 0x7409882f705f2 0x189414b43a98726)))) (q (q (q (w 0x9f42cb86cd07ce 0x1acc01882d30e46 0x353c1e6803705ea 0x21e45de81310f7a) (w 0xea417c82f70622 0x2c7441943b5803a 0x29c70888468773 0xd84442859709a2)) (q (w 0xe6449f872311b2 0x6cc01883bb073e 0x21042f688210f2a 0x353c4258879079a) (w 0x1a9c45882f50622 0x4c417b82f90f7a 0xc61d483b5003a 0xc44278a8d106d))) (q (q (w 0x7417a83930366 0xe4e1dc88c68063 0xf5411285fd0b75 0xacc2c043a98d4a) (w 0xbdc350826d04de 0x9be766884e84db 0x148400785470b01 0x212c41e81670a36)) (q (w 0x1ac45fa86b3127e 0xa7c5d9826f0d9e 0x244c1ab8741073e 0x142c17a86a105c2) (w 0x4c417b82f90f7a 0xd3c01881b3003a 0x244441b4167803a 0x193c28d88d9109e))))))) (q (q (q (q (q (q (w 0x1a940b383d50356 0xbe43de803105ea 0x59e00e813105ee 0xbdc17c83a90f79) (w 0x16020d5c01d0262 0x1a8430882e19b96 0xed613686228753 0x54c00783a90a8e)) (q (w 0x1a9436485270a3e 0xbdc17c87bd0d42 0xc40d9801d0262 0x188a007c1ab02ce) (w 0x9bc48941538a8e 0x59c0d5800f0eca 0x7417a80310a16 0x762a78986801f))) (q (q (w 0xdac1b68c5b0ba1 0x306435e83408063 0x11ac03a41679156 0x6ae17c8b4880eb) (w 0x6ec1cf89eb1109 0x20dc1b18ac30a56 0xd8e45c87bf01ee 0x102c19b8ef70049)) (q (w 0x8a4543865704de 0xd5c1b18cf707b6 0x134064859f02ae 0x179c2c382a907d2) (w 0x11843a88310804b 0x20741b1c21504de 0x32401287e30042 0xeec527402586ae)))) (q (q (q (w 0x231c028809f12ea 0x3c94092812303f2 0x8e4188882708c2 0xba419883330ea2) (w 0x3c010881d04de 0x48e44b83570fc6 0x4963528b5f0355 0x4d422080d50535)) (q (w 0xf545658db686d7 0xe042c043a98936 0x1444eb81608773 0x1dec06d43bd8966) (w 0x14e457b870d0c5a 0x275c01440db8a7a 0xfae04e896887bb 0x156c169860b1bc5))) (q (q (w 0x17f41f588090a1a 0x15f21f5c78d1016 0x20240e7841195b2 0x36c05284df0732) (w 0x14f41f588190b0e 0x195c32c865b0a56 0xf6c6af84730dca 0x202c1de880f0bd6)) (q (w 0x2961ee881d0f1a 0x15c1f984691969 0x12f21dec5eb0f92 0xf7640287c90216) (w 0xe9c1ab84730881 0xa440e865708fe 0xd5c082880487d7 0x2a1c239810b1032))))) (q (q (q (q (w 0x20742f583db183a 0xfaa218c80f0052 0x2f742fb857f0cfa 0x1f2421885dd0bae) (w 0x205432b84dd09be 0x2f742fb857c87d7 0x2072227c5dd0bae 0x10c2208c0290822)) (q (w 0x19943e485f70926 0x113c2088bdd039e 0x252440a865707d6 0x195c014881d0d5a) (w 0x1e6442c883a87d7 0x165c05f441190a6 0x104443280290c72 0x113e2eb842510c2))) (q (q (w 0x20f40088a671041 0x3ca43ca40ab8156 0xca4055c0ab0f3a 0x113c0ab8021098a) (w 0x208a194c7930966 0x2194014800114ce 0x2184194841110ba 0x21ec53382ec8653)) (q (w 0xca40ab80ab0f6e 0xd14277874a8157 0x239c359825f087e 0x212c31189a105ca) (w 0x2542eb86030c76 0x2424425425f90f6 0x370c16b809e85db 0x16ac08b81790a9e)))) (q (q (q (w 0x843ef87ad04be 0xbb441941798306 0xe5a0bcc7b702f2 0x231a0c1c993053a) (w 0x33c405b425f869e 0xbd42308311046a 0x40409b40b7842a 0x2fbc1298053066a)) (q (w 0xc443ef82350366 0xbd423080df01f6 0x1b243db884b0726 0xcc209bc21504be) (w 0x8343c0425f870e 0x296c2c0429d8436 0xa7430c811912de 0x2c6417a84610d52))) (q (q (w 0x149c6e180fb0ba6 0x244441942ed8a3e 0x231c0ab884b05da 0xbb4364835285db) (w 0xb82176c1370722 0x174c0f586a90c32 0x6ec546884a85c3 0x370c17083299066)) (q (w 0x231c0ab851f0a4e 0xbb43ef800f11b2 0x153c34a42e18376 0x370c02185470b56) (w 0xb8429080690a36 0xb8429188c71576 0x49c59640698a16 0x244c1b4842885c3)))))) (q (q (q (q (q (w 0x24dc55d85190a22 0x55c09b887b0f6e 0x2c6415584aa85db 0x1a417687df01f6) (w 0x296c19942ab82ae 0xa74211811904e6 0xbd4174846107ae 0x138426f832901f6)) (q (w 0x3ec58c84af0956 0x28fc264411980d2 0x109a139c48b0366 0x174c3548599009a) (w 0x134426988d9118e 0x3c06f831104e6 0x122c08c87df0366 0x174c26142738556))) (q (q (w 0x9cc0f788d9118e 0x4643ef81b300d2 0x3b5c36c42738556 0x2364463829d8ba6) (w 0x1a413984590aa2 0x9ce08c87df0556 0x1aa42c08547012d 0xca6014835285db)) (q (w 0x3464354842f012d 0x231c20285d3053a 0x12bc19488d909ca 0x7ac6038311165e) (w 0xaac03481370722 0x9cc08c87df001e 0x20cc6c9884a80d3 0x22d408c87df00d2)))) (q (q (q (w 0x2a6c425406984e6 0x46616d817e812f 0xe046e6823917ba 0x4de04b806910c2) (w 0x8bc60e86df04c5 0x22d46ca83db1c4e 0xa644c88ad30202 0x8241d3832d03a2)) (q (w 0x218416d883305ea 0x32f4551422f80d2 0x224c11783570746 0x18ac16d86610e66) (w 0x2aec28889ff0c4a 0x2184425834910f6 0x1562117c83300d2 0x10c3b9857f049a))) (q (q (w 0x1b2419582f308fe 0xdfc55183a30692 0x9362f2806910c2 0xaec0f581a1165d) (w 0x39ec16d866109ba 0x8bc2f2824d0412 0x4dc04b806910c2 0x108425841379066)) (q (w 0x1dcc6e183f109ba 0x180427686110086 0x218416d86c9025e 0x2ad40dc422f80d2) (w 0x1822126c4d10916 0x12f460e82738a56 0x29141ed829d86ae 0x93445a81410216))))) (q (q (q (q (w 0xc5c4498e7b009a 0x1102126c84b05d6 0x95415c832d009e 0x18444e6820d00d6) (w 0x4bc30084ed045e 0x4dc04b8349049a 0x8be034886105b6 0xc5c42583190281)) (q (w 0x353423f836a8283 0x504126c1350d16 0x218416d822f0b2e 0x4de09b809700d2) (w 0x1a220a0c10b0645 0x15fa117c57f034e 0xc2c2c142ab8a82 0x25c07885c28617))) (q (q (w 0x1a443081370fbe 0x137c58c8b4681e3 0x2407880fb020e 0x4dc3ef8097039e) (w 0x2182078c06910c2 0x3c446380690696 0x3c63618d2e80d3 0xf4c00484cb1065)) (q (w 0x37c1828a8303f2 0xa408a83070fbe 0x1a74298887b0f6e 0x1b642e986ab0d3e) (w 0xb940788dc30a4e 0x4de03488191096 0xb6c00483df113d 0xfca191c5e51cf6)))) (q (q (q (w 0xf6c05086ff1166 0x240c449848101ca 0x7ec344873908d2 0xc142a381f90402) (w 0x206443d87b70002 0xca60988069084a 0x180460a806d0e29 0x27c24084f8868b)) (q (w 0x7141e78c7f04a6 0xc140fc890301be 0x22d426a848b068a 0xf416d83230652) (w 0x340421280091066 0xb9409b86c108ce 0x4de03488191096 0x4dc172c4350fbd))) (q (q (w 0x2d5209bc0691032 0x11ac08643238456 0xf6c13e83ef0452 0x22d410083bb07ae) (w 0x39ec26a83051506 0x12341a288930792 0xf416d86471dae 0x20cc76d84670dae)) (q (w 0x4dc40c87b70012 0x2064172802900d2 0xd74442410d80d2 0xe641cf80a106b6) (w 0x1a1434486010902 0x149c6e1854705a6 0x212c5c980f10db2 0x1b240ab85d30f6e)))))))) (q (q (q (q (q (q (q (w 0x43443080290376 0x43608680691772 0x4de16d85970499 0x21ec3db801110c1) (w 0x5e213ec0691032 0x231c0348819026a 0x48431a4179821a 0x231c58e884a8243)) (q (w 0x34a2194c7b7021a 0x63c03681a70b9a 0xd6e0d38578868b 0x137c1d38c7f0881) (w 0x37c07487df12d6 0x240c43080691032 0x2184034881905b6 0xdca194c8330652))) (q (q (w 0x5e405883db083e 0x3dc4498aed10f6 0x231c40c80210fbe 0x2c61948069021a) (w 0x1d9448d816f0501 0x1a440c80b11096 0x2062058c10d118e 0x243ef8069086a)) (q (w 0xca4058886102df 0x4d433487808163 0x5846948051079a 0x1b427184b31946) (w 0x206401087df01ee 0x2c6058832900d2 0xbf415784590255 0x8e44c883310816)))) (q (q (q (w 0xe0400481c917ba 0x5fc1aa82d482f3 0xca4058886102f2 0x15f2058c10d00d2) (w 0x137c1c8896b1346 0x9f442589a10a16 0x20cc08688c70162 0x9f473587de84fb)) (q (w 0x9f641980691032 0x1d2c23986070c99 0x1dc2140c2d31512 0xa0463a874f1a0e) (w 0x324c28c851113fe 0x843ef80f71576 0x1a440c887b0f6e 0x9f4058810d118e))) (q (q (w 0x2417240b19126 0x1a440c80b110c2 0x47419a40b184fa 0xf3411e8855193a) (w 0x36c40b08d2900a2 0x8426e87df00da 0x9f4034881910c2 0x1a613e816f0162)) (q (w 0xdaa058c43908e1 0x2ee20e80bb1a9a 0xc1413881df0da5 0x1a4c35780ed08d6) (w 0x324c3678ab70aca 0x4760dd851718ae 0x434463809700d1 0x25e292811680d3))))) (q (q (q (q (w 0x17ba00fc01f0fc5 0x4362a3854f0ad2 0x8fa0b7c64b047d 0x61a0efc5ef05ae) (w 0x1ea13ec51d0a8e 0x8fc292851b0336 0x122c26889e504fa 0x115203dc4590c6a)) (q (w 0x151c11f8be30c96 0x74c25280b303be 0x2ce520847b0332 0x15e20cdc389013d) (w 0x74e13f872b094a 0x1cac00b811f0421 0x61c34f85250992 0x5e13e84d908b2))) (q (q (w 0x3afa08fc521076d 0x1e543b441878a32 0x183432f41df907a 0x129401d80b28423) (w 0x279424885788077 0xee26e847b0076 0x9fe292851d0f8d 0xd743138aed0ed1)) (q (w 0x1acc0c383990d9a 0x22ac20a8e708503 0x7fc1038aed0f2e 0x1dda172c1871022) (w 0x8f431f4329826a 0x15ec7978a0286bb 0x97a1b9c3570452 0xb94404425f8472)))) (q (q (q (w 0xe46034879910a6 0x3a0408f827d1a41 0x36a418a8b1917fe 0xe4e26f80fb08ae) (w 0xbac52283730281 0x21742ef810b0fce 0x1fc21b9c3e907c6 0xba42308c0701ea)) (q (w 0x69c0598578876f 0x215c26e847b031e 0x1ec1db882306e6 0x85403483930f9e) (w 0x2c4a0d3c1e70722 0xd4c0d343738712 0x74c33041a78052 0x74e16984e308f6))) (q (q (w 0xd6e23d835b0cc1 0xd721c9c1350dcd 0x2b2031c3e300c6 0x18ec0c7435d8ce2) (w 0x3534763418f8076 0x45c09a859712ee 0x21cc3d78972879f 0x14144fb818287a7)) (q (w 0xeb41d5886916f2 0x179c022802705ca 0xf3a013c2e3062e 0x111c0aa80d50d4a) (w 0xca409a85970726 0xb4c1f183d3004e 0x60e26f8344804f 0x279402680970b4d)))))) (q (q (q (q (q (w 0x9c22c81b904fa 0x69c26f80690306 0x1e3458e8806804f 0x9e0d38027012f) (w 0x304432f82111695 0x8a431f8587045a 0x1df4427826f14d2 0x81c18380e50e16)) (q (w 0x22e41f18a6f03fe 0x1efc44182e3062e 0x13409a4211912e 0x74c10881b9002e) (w 0x69c0348027103a 0x5e18b806906ba 0x15ac28e85530b55 0x12ac0ae811f1a5a))) (q (q (w 0x137c07d8b191d02 0xeac1cd8868804f 0xb941d68003000a 0xe2f385870092) (w 0x35411e811716c5 0xe4c31f84470c76 0xc19481350b2e 0xb92002c2d307c6)) (q (w 0x4841ce81178f22 0x1a40c180050966 0x304407281f4800b 0x81c1fe891b1c0a) (w 0x1c01981f903fe 0x74c44b83e301a6 0x20dc07b812105a6 0x178403480051106)))) (q (q (q (w 0x22c0d38027002e 0x1a401380170bc2 0xb940344005834e 0x9e3c287d1002f) (w 0x143f187850741 0x1f441724033834e 0x2e400d411f8f0a 0x39bc3a6806b029a)) (q (w 0x301c678845909a2 0x97c18882351336 0x1f2410a82f508c2 0x69c0348353023e) (w 0x1401987cb0fc6 0x1ec02b8b2a800b 0xd841ac8841110a 0x244c49f839f170e))) (q (q (w 0x2ca00dc1310366 0xb4c1ad803b021a 0x6e098801b09ba 0x21a44ee8c11079d) (w 0x16bc0f286ab0d1e 0x2e1c63a86cd06ae 0xb041618913127e 0x3c1f1839f057e)) (q (w 0x153c2bc40338366 0x4d431085f10086 0x1cc2ea403b88f6 0xfa426e803b0bce) (w 0x6c317807b0066 0x69c002813100d2 0x4c403d83748037 0x6b200dc0050036))))) (q (q (q (q (w 0x201c34e86051822 0xf8c2ef80d30b02 0x63c40a880b101e 0xe7c1ab829f00f6) (w 0x8409888051226 0x30e419440338366 0xa043128057015e 0x20a441085ed11ce)) (q (w 0xa7c5c38825105e 0x1ae0d9839f1226 0x1ac059c81b08c1 0x1ec0c78131042a) (w 0x387a019c1310066 0x1b3440a837b0d22 0xb0c03d8913151e 0x4c43c689370582))) (q (q (w 0x1ae019862f0042 0xf3c25c841b111d 0x1aac3488191031a 0x244c5c386cd06f6) (w 0x239c15f82c10586 0x6cc00783e3073e 0x2cc412410d8c5e 0x179c5c185d503f2)) (q (w 0x4341f484dd0076 0x6c019807b00d6 0x140988069034e 0x11845d286348067) (w 0xd4c09882150166 0xcc40e88370366 0x69c00280210036 0x148428340058052)))) (q (q (q (w 0xb5c2f78b628037 0xce23f84a50a82 0xee2f285e70499 0x3722035c6710f95) (w 0x1a2416b85ef052a 0xe144c3844108fe 0x47e26f8076821b 0x43600283490219)) (q (w 0x17bc6c88d5d169d 0x43423f803305ae 0xe141c083570692 0x11042a084a508b2) (w 0x74408f4033800a 0x2fd45228846821b 0x1fa08fc6930d66 0x261c56384e908a6))) (q (q (w 0x90459487d28243 0x81419f88aa8307 0x166c6e48433123a 0x121c0c182f70d52) (w 0xd4467784b70906 0x1acc17583db1a56 0x1f2c3e687db0faa 0x161c31787d10f0a)) (q (w 0x60c08f86cc8307 0x1a24090812d12be 0x4dc01d847f025e 0x5ac019862f06aa) (w 0x116425285410a96 0xe041ab80690a56 0x7441c289870706 0x20fa019c0050882))))))) (q (q (q (q (q (q (w 0x151c1a4851b0a42 0x11fc117857f0a6a 0x7441c289870702 0x47e01980050882) (w 0x18bc23f87210afd 0x11040e88033023e 0x1602019c069000a 0x16a41dd84a90d3e)) (q (w 0x1a2431280690b0e 0x4a42bd856f0ae2 0xec19683a70a92 0x1403482db026e) (w 0x39ac3f140338066 0x3574086801e8077 0x91a086c8371172 0x1f8a08fc4d910ea))) (q (q (w 0x2074086811f086a 0xcc2208357106e 0x484344410d800a 0x11040e885410ada) (w 0x47e1a48385130e 0x15fc274845100fd 0x47c23f81d10292 0x22e4522801f00ee)) (q (w 0x213c17581d106ae 0x11041a48385106e 0xc840808634823f 0x213c175810d023e) (w 0x14019883706ae 0x47e0e78d50821b 0x12e409c8483186d 0xe9c0d2856b0ade)))) (q (q (q (w 0x486295854f130e 0x15ec6a8854917b9 0x48608581210253 0x48445c84590251) (w 0x20dc086811f0fc6 0x462019c0050066 0x14019810d82f2 0x33ac19b40058052)) (q (w 0x740bf40338662 0xe2465d401d855e 0x32c42a385810b56 0x3ac4a241198db2) (w 0x1f22075c6391732 0x27345de411f88ca 0x4a63cc82e48243 0x145c581412d90a6))) (q (q (w 0x5ae00288650293 0xa7c0bfc191114d 0x23e44988cfb18ae 0x18b428b81bb14be) (w 0xb120c1caa10c4e 0x1d4c172873f0102 0x20413488688103 0x315c4f4830503f2)) (q (w 0xe7c47c829f0a2e 0x38c445340818376 0xa7c28b8bf318ae 0x6360dd839f11f2) (w 0x3ec3aa84611051 0x2040c685e1042a 0x60c550862d0c4e 0x1f2c05b87c88103))))) (q (q (q (q (w 0x1f54300818d05ca 0x18b404087d10f0a 0x1a40c18aa10c4e 0x209a040c16b000a) (w 0x2444427406180c2 0x15404d88268307 0x12cc09a81e1047a 0x6bc442418d81ee)) (q (w 0xe641cb82a10386 0x161c3df80251822 0x10040fc8268804b 0x6342f38025112e) (w 0x20dc07b8813103a 0x2043df87e30306 0x960b5800500d2 0x5ac01288d90009))) (q (q (w 0x28e45b888368103 0x84040881d042a 0x96002816b004a 0x8f404d82170bf1) (w 0x26e2728be68103 0x1a2424088f70b01 0x149c658854703da 0x25f42e983170db2)) (q (w 0x12cc08c416b8c92 0x174c0b588230d96 0x10d43e741198c92 0x141a788090232) (w 0x21c4354119804a 0x14026809b0aa2 0x28d443c8ec6810f 0xe7c024845e8137)))) (q (q (q (w 0x1b64758850b0732 0xca42c381bb0bce 0x174c08c834f0c92 0x960028069004a) (w 0x213a01fc03f0159 0x12cc07b4119920a 0x2012031c82900c6 0x12b20b5c7cb0042)) (q (w 0x122c269867b0146 0x144c2668ad68147 0x1b4c10286b10d5e 0x179c3178b830d9a) (w 0x63609183988307 0x63e14d838910a9 0xbb20d3cbb90049 0x6be2e9820d061e))) (q (q (w 0x1cc0c480c7097d 0xa0c0bb817b0092 0xe6451881fd040a 0x1ce2f385870376) (w 0x1c5c06f818902e5 0x191c31c87450136 0x16a436c83c50776 0x1cc28585150092)) (q (w 0x81414182c10586 0x179c518839f0732 0x1552039c1bb0b0e 0x28c2f8834301ae) (w 0xb7418881a3013e 0x4d414d89570b56 0xe92051c5d30c02 0x3c436c86850a4e)))))) (q (q (q (q (q (w 0x1cc1cf8625057e 0x6ec2e982790146 0x3302051c60107d2 0x11f45728773030a) (w 0x75c294825b0122 0x327c4d38a911432 0x3ec08383e509c2 0x69c051806d0c02)) (q (w 0x31e0348005004a 0x60c06bc3e90319 0x9ba0bdc3e90376 0x60e47c83570412) (w 0x5ee0bd81899542 0x5ec31780d70305 0x940dd80a3018e 0x28e0028069034e))) (q (q (w 0x3244208a8d00c5 0x19c0c788f680c7 0x28641c98d4d0902 0x4d414d85ab0346) (w 0x174c03180c78b2e 0x35e3178aa080c7 0x60e064817b912e 0x18c47c8aa104dd)) (q (w 0x1401281bb0146 0xe24122418d80d2 0xbd468c88e504be 0x1f64234846c831f) (w 0x20dc1cf82bf0d0e 0x18bc31487bf1106 0x63c0c686250c62 0x18c0c18597026a)))) (q (q (q (w 0x1a40d380250376 0x1ca031c0a3000a 0xd5c32840738192 0x2f6a0c1c5d30536) (w 0x1b64011850b0e8e 0xe7c1cc8625050a 0x32403987a50faa 0x940dd85d30306)) (q (w 0x18c051800500d2 0x225c46c87d480e7 0x62606481888307 0x158c23681910ed1) (w 0xb0c34388f908d2 0x220c52f82bf0582 0x18c431786290f7e 0x165c09a81890c4a))) (q (q (w 0x18c03981830192 0x69c01281bb00d2 0x99a031c0a3000a 0x138460b8c9f1732) (w 0x1ce03680fb020e 0x28e0d3800500c6 0x28c064c0d710c9 0x18c012800500d2)) (q (w 0x2d62f380b48147 0x3334181894d1aa5 0x2864596809f0576 0x174c300806306e6) (w 0x2862083c2f504be 0x16042d586850346 0x1aa465886d70c32 0x174c300848b1526))))) (q (q (q (q (w 0xa2c31880828307 0x157c279833b0486 0x6d43cc806902ee 0x14541e282428107) (w 0x2a43a280830a1e 0x17d45548071014e 0x4f415480e70456 0x3a9c68e81410ff6)) (q (w 0x6d442987990216 0x179c5d082eb0b0e 0x404284408380d2 0x14c50c813d0a9a) (w 0x29e300825904aa 0x29c1b8830f0305 0x122c2698c650452 0x208c175808310ba))) (q (q (w 0x10ec2f38587036a 0x1f3c00280b51012 0x943cc83e90146 0x66a041c06300d2) (w 0x3ac12f81af0606 0xbd408381eb076e 0x2d440485d30106 0x943cc83e90146)) (q (w 0x94064806300d2 0x20e031800500d2 0x20ec3d582eb0bf5 0x27c1c382b71046) (w 0xb742d583570346 0x32409a85d30536 0x1405187cf0106 0x20e0348063004a)))) (q (q (q (w 0x54a051c2f70765 0x1a941368cb10dae 0x174c62a82d9014f 0xc5405384ae8153) (w 0x28c42d481f90776 0x17b4053c5d30b0e 0xed205ac0fb1632 0x23dc2bd40e78d4a)) (q (w 0x23c05e88430a02 0x93c12886890902 0x349c18a83d7199a 0x32c42a380bf01ce) (w 0x2d431286d90a4e 0x2ee407d8b190152 0x215c03480250ba6 0x31c00280630106))) (q (q (w 0x9406b88650ba6 0x14031808300d2 0x2d618d87ce8153 0x15c34082a91139) (w 0x29c06f813f0272 0x10ec015885305d6 0x161c51881fd0916 0x13045cc40a78bda)) (q (w 0x32c40b486d91852 0x2bcc2cd80f51336 0xbd41b98a1d08c2 0x7e41dd80a71046) (w 0x161c2f68a310b52 0x20243e7848b0ba6 0x14b43fb40a7816a 0x16a40fe882b0fae))))))))) (q (q (q (q (q (q (q (q (w 0x217454087991462 0x32c430185ed0b0e 0xf240688b990db2 0x6d4053885d09ca) (w 0x174c3e7843b0056 0x202400280d710ca 0x20c42b80a9016a 0x29e0318069004a)) (q (w 0xba42308ef51571 0x33cc579848111ee 0x16ac35481a30b36 0x2fc073848b0b02) (w 0x1b642938cb10a8e 0x2a405a88090ba6 0x35c43280a70c4a 0x1a400280250106))) (q (q (w 0x125c45540bd80c6 0x1fc441181d90216 0x105c1b880fd076e 0x13941ed80d109b6) (w 0x151c07380bd10ba 0x18c431486d91962 0x174c21d80a70c4a 0x1e6401580d710ca)) (q (w 0x20243e7800510a6 0x20c42b80a9016a 0x29e0318069004a 0x2e40488d190715) (w 0x28641c98d4d0902 0x174c14d85ab0346 0x29c06481350b2e 0x9405480b51012)))) (q (q (q (w 0x14031808300d2 0x152472c8684804b 0x180439c818503f2 0x94036800905b6) (w 0x173c2c0406380d2 0x20e2e9893b1466 0x54113824104a5 0xe8c033887d0016)) (q (w 0x20c1c284410706 0x2e01282db0012 0x1aa200acd6700d1 0x1274216859b1b8a) (w 0x2c053c0f301f2 0x3c436c8b630a8e 0x2423c80150c4a 0x1a401286710ba6))) (q (q (w 0x1b5c0538b4e802b 0x20c00583c90a82 0x13426a8ac314e2 0x942e9847900c6) (w 0x6142518a36814f 0xe8c03380770182 0x242e984410706 0x3e403f808305b6)) (q (w 0x2c01285d308f2 0x20da005c015014e 0x56004867101ae 0x5403bc0d71039) (w 0x9400280690016 0x2c1a580248017 0x11d42248528802b 0x135416c8ac30aa2))))) (q (q (q (q (w 0x36a40304083800a 0x28c411481f904a6 0x1a406b85871c0a 0x78c1168e1480c3) (w 0x161c02c8e05150e 0x18402cc62907b6 0x3ec65780831172 0x220c41b884f05d6)) (q (w 0x1416d817b01ae 0x540058063009a 0x2e012800900d2 0x563ea8e6b1051) (w 0x1aa030c547169d 0x182031c31b069a 0x2052030c68501e2 0x7cc06f84d31a3a))) (q (q (w 0x1b5c31c84850136 0x1ae2e9860100c2 0x59c0bb80710061 0x142c30181751832) (w 0x1e3407886d9169e 0x21a018c2eb1016 0xc436b8485091a 0x6d4035880f00ea)) (q (w 0x201423c83bb05b6 0x16a451881fd040a 0x18c3e485e70b0e 0x174c03480050016) (w 0x2c0318807004a 0x7f4191406b80d2 0x1804407802b0062 0x6d42e9847900c2)))) (q (q (q (w 0x201c318862505b6 0x18c3e4880500d6 0x140058069004a 0x154423c8b4e8063) (w 0x151c0cc85b10066 0xee415783a70cae 0x174c2f380310702 0x1a4005806305b6)) (q (w 0xc6c3f14031804a 0x1a4018807717b2 0xd2c018c00b000a 0x30cc09f4033804a) (w 0x61402984070806 0x1804342868d0a92 0xfb418e813c80c7 0xcf42e585c902ce))) (q (q (w 0x1ae2f482eb0b0e 0x1c6175836d1139 0x1c2041ca530af5 0x35c3f140878e06) (w 0x4fc0d588f28137 0x180412e805300ca 0x11bc2208082814f 0x1c0c32b80710142)) (q (w 0x1ae0da817500d6 0xb6c4918b950ac1 0x37c68e88b880e3 0x21a041c4b11852) (w 0x4e409f810300ae 0x139424584af01be 0x1d4035850b0106 0x8141dd80a7112e)))))) (q (q (q (q (q (w 0x28c42d481f903fa 0x220c3df81b50b0e 0x20e2f382db01ae 0x29c031848f1cad) (w 0x25d4191806a80c7 0x18c40da8a590056 0x20aa035c02b0c52 0x4e4413810303b2)) (q (w 0x12bc06f80f501fa 0x5ca043c7bf0776 0xa240e68c1901c2 0x143c043897503fa) (w 0x22e4245806b0a16 0x18c44b80590056 0x20c31286310c52 0x1efc0da831705d6))) (q (q (w 0x26c06b82db1106 0x18e6b88b2c80b3 0x209c20b876d09c9 0x1894031406b85d2) (w 0x65404f806b0606 0x1d44199825f074e 0xb6c06b838105ea 0x20dc02c884e80c7)) (q (w 0x9400280d700c6 0x1a401980310016 0x2c01e80248017 0x1e9443480e28063) (w 0x2ec3ea88971052 0xa6c1dc8385130e 0x145c53c4033826a 0x80c08c82030c5e)))) (q (q (q (w 0x166018800500d2 0x14034803100ed 0xb2c042405980b2 0x18e20e82311616) (w 0x5744c380c51615 0x13540778e81038a 0x86c6a9842c80d7 0x25dc04a825d07c6)) (q (w 0x19541b580d50172 0x2ec3428d4d0d16 0x333c09a859705b6 0xc402c80250016) (w 0x2c23380248017 0xc408c881c8063 0x110c58284b080b3 0xaf414786890902))) (q (q (w 0xe9c58581510a92 0xb5412980670882 0x8a4124811280cf 0x39437f872500ce) (w 0x9a444b890301be 0x20dc17188830f7e 0x7fc10381f90012 0xdaa033c81d0fc6)) (q (w 0x165c6a6823b011e 0x1f8c16a8067026a 0x1a40028059103a 0x10d4012800b0062) (w 0x92018c031103a 0x2c01880258692 0x1662a486848063 0x1a40028a9b1d61))))) (q (q (q (q (w 0x1600580250062 0x2e29285510b11 0x9631789ff0009 0x214c3cc81150989) (w 0x220c08a87e28063 0x22c03440678f7e 0x20e64b800480ef 0x227c407882b1331)) (q (w 0x183411485c702c6 0x2eec4ad834104c6 0x14ec1518d57124a 0x201c35c836f05d6) (w 0xf42f3880b0f1a 0x1a40ab8809103a 0x2012042c077000a 0x55c40480850012))) (q (q (w 0x2822042c077000a 0x28c425a80230c62 0x207401e85e71016 0x1a400281571012) (w 0xbac0818c508047 0x81475886b913da 0x161c405878d03fa 0x2143e481b50b42)) (q (w 0x55c404881d007a 0x14000806900ee 0xdbc1758308810f 0x8c31880cf1d62) (w 0x1e340438a31096a 0x6d42d085871016 0xf42f380850f92 0x140ab8809103a)))) (q (q (q (w 0x30a043c06900ee 0x2a8c3d383a705fa 0x343c5968065046a 0x18040fc825d04aa) (w 0x202416d880f0046 0x4e2011c00502ae 0x1a6c38f80cb019a 0x161c3a787070222)) (q (w 0x22e32c833c80cb 0x8c03a8e2900ca 0x202c3c68eb10d72 0xf40da85a10b0e) (w 0x140ab8809103a 0x1f24043880500d2 0x308a011c077010a 0x1224065876902c6))) (q (q (w 0x1c1c088869b0546 0x1435c80690e9e 0x1de71480750116 0x1403489a50045) (w 0x21601483548047 0x38a436540238046 0x161c06785db1046 0x1403a879910a6)) (q (w 0xa8c59f408780d2 0xbac29d8bbb0a5e 0x52c5f6408b924a 0x22c41184571a32) (w 0x1cc42b8075010e 0x214c43284c50876 0x140ab802300d2 0x1ce40268d0280e7))))))) (q (q (q (q (q (q (w 0x46c27b8e571c7e 0x3a0422481590a52 0x22e416c84d5095a 0x3ec41b8b190002) (w 0xb6c00287e30012 0x403588b8810f 0x3ec41b80631632 0xd2c3f180870012)) (q (w 0x18e011800500e6 0x90c3a783c30e09 0x40c13284890e3e 0x27b429d869b04c6) (w 0x10ec35c82eb06de 0x161c3cc8853000a 0x1ae41bb406b80d2 0x1684000806a80e7))) (q (q (w 0x10ea035c005036a 0xf8442b80750116 0x1a4000885d00d6 0x214c03181b50046) (w 0x1ae002815710ca 0x2cb43a8819f1335 0xba407a83130fe2 0x7e41dd899e810f)) (q (w 0x134c0438315095a 0x205a043c1eb05ea 0x11a4341862501a2 0x2f442b184370cae) (w 0x1804043885d0a66 0x1ae43cc81b507d2 0x1403485e70b0e 0x21c03b8856810f)))) (q (q (q (w 0x1a42c38abd0b42 0x1e6442981b5000a 0xdc41fc806e810f 0xe341fe8a030122) (w 0x33c46588a191816 0x82411e8a671a32 0xba40f5843b010e 0x2194035882305ea)) (q (w 0x4c4011800502ae 0x1d4032406b80c6 0x29c12a88970b2e 0x9940af895f1cae) (w 0x14ec1a081010452 0xbac1b789ed1aae 0xd2c441884f0d72 0x1a40008b870b42))) (q (q (w 0x19616d81b5000a 0x22e44ba8c451295 0xcac18a8f0103f2 0x180415d882701ea) (w 0xbd4002806905b6 0x225a03ac1eb05d2 0x213c55e807500ee 0x16841a58883106e)) (q (w 0x1a42c385e70092 0x1d603281b5000a 0x209c07a82c9028d 0x20dc1748ab117da) (w 0x19403a800d199e 0x4c4011800500d6 0x3a02006c08300c6 0x574031c0fb1632))))) (q (q (q (q (w 0x7c0e784df01f6 0x140ab81e70046 0x163c2ac4065801a 0x29042bc8be30392) (w 0x68426e87730c22 0x1423d812f09da 0x1ae00680290046 0xd0427a81030eb5)) (q (w 0x291403989ed04c6 0x1ce35c82eb06de 0x6c11a82c7173d 0x15140e88e57104e) (w 0x134421e8ad3082e 0x7ac17482f50052 0x1dcc0278cf280eb 0x118203bc005085e))) (q (q (w 0x128c179807f1382 0x15642bf81450a42 0xdf423f830b00ee 0x141d38aa306fe) (w 0xba400682db0052 0x5f466840778046 0x94c20b81f90aea 0x8e44c8806f0256)) (q (w 0x1dc0e48bdd03a2 0x1cc41b82e900ea 0x1a42c3804d0056 0x213c09888830f7e) (w 0x1ac44b806505b6 0x140ab81e70046 0x2cba015c00d0052 0x291445c84d10916)))) (q (q (q (w 0x194175836f050e 0xac6678029109e 0x34002815703ce 0xc4c14640658046) (w 0xff441382f300b6 0xba40f588e514ce 0x333c032883705ea 0x8c16d802b0b2e)) (q (w 0xa4002815703ce 0x360348025001a 0x8e614844314e1 0x96600831910b9) (w 0x1b82015c03f1011 0x195c2f38229180a 0x14cc0f6804b04b6 0x1b2c324806d0c02))) (q (q (w 0x3443288571046 0x20da02dc00500d2 0x3402d800908ce 0x1961a7880880b7) (w 0x34233406b90ca 0x1d61a4881c80e7 0x1de7808d4b19f9 0x207203fc2e307f5)) (q (w 0xa40068349086a 0xa5a043c0290fc6 0x209c10582550cfe 0x1f41eb84b101e6) (w 0x27c15b82b30072 0x160c2d681a308fe 0x17400d857d074e 0x21c26f81cf0012)))))) (q (q (q (q (q (w 0x140ab81e705aa 0xbca01cc029001a 0x165c1df83fd0526 0x15c41d3405d85a6) (w 0x10d4013407d99e6 0xc6440340278072 0x30044034087800a 0x21e0028087102a)) (q (w 0x22e25e86df18bd 0x341a480871009 0x195c1ab807c810f 0x49c29586e10dca) (w 0x14268848b098e 0xef457b407d809a 0x10c47138657054e 0x1f440a83db19ee))) (q (q (w 0x61c36687970c4a 0xb4c356808700ba 0xd24407880b0f1a 0x1f240028069001a) (w 0xe400680270692 0x4bc568835a804f 0xe4356802709ba 0x9e00682d3000a)) (q (w 0x1b940b181650e35 0x17634d818b0682 0x1b3c2858b9d0af9 0xe9c1ab84df0d5a) (w 0x3400282d3039e 0x5ba013c039004e 0x1b8432b86890bde 0x131c29585710a8a)))) (q (q (q (w 0x14268848b024e 0xc443f8407d801a 0x3d4785832f010f 0x23e10a82e908c2) (w 0x131204ac3671011 0xe3204dc005086a 0x11840cb814d029e 0x26c04a8215011e)) (q (w 0x1f40d28005001a 0x13400682d30d5a 0x15a4011407d800a 0x1b8411f86570bde) (w 0x49c263852b0a8a 0x34268848b0036 0x1e5c06d4023800a 0x202c0de8ccb16ea))) (q (q (w 0xe3c40380951012 0x179c2c380050d5a 0xbec3f8408f80d2 0x118407a82e9000a) (w 0x2102050c00d042a 0xda40ef813f00ae 0x332c0d98b6f1226 0x2bb43cb85190142)) (q (w 0x85423080df0d9e 0x1ab4006809b011e 0x142c384c50092 0x1f401180690bce) (w 0x8e00286ad009a 0x131403480210259 0x1ea40d28095000a 0x9c0028023001a))))) (q (q (q (q (w 0x146c13a40578072 0x6e268801b047e 0x202403ecf29100d 0x23c0108128811f) (w 0xd5c19c81011e12 0x280c352865708e6 0x6c1f1838f035a 0x1ea4533823d00ae)) (q (w 0xe400680690046 0x6e0028027098a 0x201c40282231011 0x208c012883a8047) (w 0x15e3a08912804b 0x42c0454025804a 0x217441183db1822 0x39ac411408b90ae))) (q (q (w 0x131400d8024812b 0xd7a00dc005004e 0x1d3c34387490cae 0x2bb43cb81870c4a) (w 0x202c002806913fe 0x3416983910042 0x11ec1f48005098a 0x26e04484b30c02)) (q (w 0x122c04d821505c1 0xa9204dc4dd001a 0x1b840ed853904c2 0x1a1c32b84730b96) (w 0x16a431286270c5a 0x14420483bb12ea 0x1ab403485870bce 0x5c40440a1800a)))) (q (q (q (w 0x1e6442e80a10f52 0x11ec00682d310a6 0x26c18b860109ba 0x5e01c80270036) (w 0x84405807d0009 0x2dc40a880b0142 0xc5c04d80170042 0x131400682d30072)) (q (w 0x137423d8005004e 0x1fa00bc01b0c02 0x179c00285870092 0x1f6411885300d2) (w 0x1ab41b782eb00b9 0x161c25988231076 0x15c00280690112 0x20ea02ec005098a))) (q (q (w 0x1442e88231802 0x6c00b805d00ae 0xe40028027098a 0x27dc1dd84ac802f) (w 0x1724552865901b6 0x137c35683db1c4e 0x1a42f6879910a6 0x177415a401b800a)) (q (w 0xa6411c801b0b2e 0x137c42b86430b8a 0x3dc25983e301a6 0xc034401b80d2) (w 0xac2001c3170262 0x1ee443f83350286 0x165c025823d00aa 0xf8c00d85e10006)))))))) (q (q (q (q (w 0x137c01382d30072 0x12cc0068813062e 0x34a2001c01701ee 0x1b41348ca30242) (w 0x3416980030c02 0x2022001c01709be 0x14034801b80fe 0x2b3a025c79910a6)) (q (w 0x11d40318d030ad6 0xe40258a5105b2 0xc411801709be 0xb8c45e404b804e) (w 0x3ec0318d2080ab 0x196402a8809082e 0xf6c67b85c90456 0x161c026804b10ba))) (q (q (w 0x5c26f80390d5a 0x17b400188230f32 0x1a4002802710ae 0x214c00d80048097) (w 0x6e03488230f32 0x6c10a806304b9 0xb4c01c804b0b2e 0x5c26f8027001a)) (q (w 0x13f4264401b8006 0x2012025c48b09be 0x2aac1b2882505ca 0x12456c804b0a56) (w 0x1403485870bce 0x17844058b768097 0x209408b4055800a 0xd94192405780d2)))) (w 0x1ab4025805500ae 0x292025c00509be 0x1762f0881506ca 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,69825498636343),(1,15302320224),(2,1867902),(3,6778470453),(4,12953510041),(5,120410953203838),(6,1867821),(7,12013019161),(8,4685770268035451887622),(9,129757741711553),(10,900819991233364021),(11,15302066272),(12,1067474621144481888),(13,125357748125760),(14,9224241332198910705760),(15,83571205996568),(16,4362510361),(17,864791196093882420),(18,864791192536875033),(19,15302402144),(20,2072672),(21,9298023803244383731757),(23,1044961019644944517),(24,7084234341273326583861),(25,41875752947516561908416978299298160685),(26,15369429155),(27,125357748953229),(28,15301836896),(29,1134990677303025717),(30,16980123750),(31,76169410996177992403025965),(32,15638241382),(33,15906611296),(34,12214247431),(35,127558718603469),(36,57181517660167),(37,4624921764302479976484522884333633),(38,13423403111),(39,1076488965479981159),(40,14362927207),(42,68915413235019867706892340),(43,1026920778987651125),(44,1062977067220852862),(45,564553856295458635277750763574),(46,529892744121301126754607833140),(47,1044961020584534149),(48,626468995061967765713338744884),(49,1026939474444230793),(50,1139516263136395308),(51,9297843630120284987445),(52,1867876),(53,864759302471450668),(55,900803498022609028),(56,4706014262400287840361930310828129),(57,16980410561),(58,1135013217291370540),(59,7932991765036506538109),(60,83571273113624),(61,968379483202502752),(62,68915856087482025996976181),(64,60755606809602271790759980),(65,15301845089),(66,12080381997),(67,7084364964907464147076),(69,4340930889232326151193486189658137),(70,15369789542),(71,58035080741394614822912052),(73,1031434826525966380),(74,864791188308664345),(75,810716656765952052),(78,15905841277),(79,11678236816),(81,887308644407984260),(85,8670996640920169660469),(86,9298023804345707298861),(88,32947139699610772952334352),(89,7896030721796306305089),(91,1044935731011133484),(95,8781713156154846675041),(106,9261337509270549151846),(108,15369576611),(110,8338914727845833400467),(120,16980476123),(130,8449509611800073003104),(132,17614360265098335764491118244803059728),(134,106115154034784),(135,8560320693276310183980),(142,309515236545832583814845997062),(143,76473782273393650248810520),(145,76167935004423029185323071),(146,76170886956406666973044860),(153,1058471819668267052),(154,16040050790),(155,106111328632928),(157,3837251568588969656337),(164,105561505669184),(166,109961968525449),(170,1071984269831225446),(171,125352849408065),(173,1062977068361703526),(176,110514207400032),(181,819754098429009974),(182,1135013221251383349),(184,125906229338259),(188,869295344202006624),(191,2150170653798176417372717399244816),(192,1031434828539945062),(201,1031443076018184288),(206,64987142371189699713089587),(213,1135006623913246844),(216,125908779868256),(220,118210788573280),(223,1071984269830963302),(226,7969961819875954598036),(227,70125077059526878655873173),(229,15905824865),(231,106113677860960),(234,725166411626971233),(238,15369576601),(244,1139536612691542071),(247,120960708673632),(248,314456719431473759023406612486),(251,1071984269495500896),(261,11074297900),(265,1044961021121700003),(266,12148056108),(268,15369281580),(272,125906229436460),(281,1058443780712333475),(283,11208515686),(286,12282290278),(287,1053962173263904920),(288,819750800901554279),(293,109959485063240),(294,8560158541694794252384),(303,100617260753022),(309,125908578377876),(312,2535541388027346317029143402823684),(313,104462061264991),(315,8560307157736134328365),(317,38388006922701498422321205),(319,1130515666857607233),(328,9298122883533953269857),(331,8707655929794820931628),(334,38085000704546745663086614),(341,72241435226220261983371360),(342,869294795788353590),(343,1126021965586817150),(349,1044935731012042915),(359,579426063204399117739475394656),(360,16980418779),(361,1450028),(362,12953460780),(364,120960708944025),(370,563005483188133894),(375,8818588599115484266632),(376,8560226109437798056039),(377,8707908144020149690464),(392,99516675170369),(399,15369633836),(403,968382783817932896),(406,869299193499730016),(407,104465886896278),(419,3671485066457990861005299957104665),(420,12953493548),(423,16980025388),(425,16913006637),(426,16912908333),(433,76169337213689354273677356),(437,8560208090637752320102),(440,105564190449728),(444,311980235037580650697946431494),(448,106115691372670),(450,106115691176062),(455,963875885453852697),(458,1031423830738903143),(468,9224403482680109867191),(473,108312768168068),(475,64684615723365213932814400),(480,120406792110176),(494,55012766304930989133578292),(497,14362935495),(499,100067035111527),(501,591800023836902029828777836596),(507,9224403476630446973030),(511,139103590187110),(518,15772459189),(519,972892981723308165),(521,122610245107908),(522,262470491963644313353643532294),(524,124259512238235),(532,2535524052635556007099489067450374),(533,120407396073604),(536,33234614845373203191244281526606004249),(542,122060220711008),(544,106115691053182),(549,99516675170328),(550,130307497607292),(557,16980599013),(558,15369576544),(561,69825498456119),(563,16980123692),(569,69827377872958),(570,8412688185095385161881),(572,16980590797),(575,14026940512),(576,941364485729419361),(586,70126147164367076053106852),(588,8560320695475669074068),(592,137454322901094),(594,122610244370528),(605,130857253314662),(610,105563317854232),(616,14564384864),(619,574467352129663713993913327713),(622,14564270176),(623,14563876960),(632,125907504652390),(639,130857253134438),(641,17282053276050488806794379043757146116),(642,4538362960727824130103),(644,122060220735638),(646,309504959495724688157089972230),(653,14832853088),(654,16846250110),(657,16980353120),(658,16846119038),(660,1135028616763637857),(671,38388006895668355785924614),(674,122610245099616),(675,16040943742),(676,16040452222),(679,122606217838688),(680,122610245099646),(683,1004422574275289185),(685,15369535532),(686,4848075321335953630440586065682535),(688,71939646457140629971198049),(702,999920078052130912),(704,137454926938238),(708,137453853196414),(709,1044943972651024423),(710,125908511432852),(712,129757741654118),(715,1908838),(723,128657491853511),(725,137454927200382),(727,37781367125939106739388422),(729,139103590482022),(736,72241213793185400758018112),(738,7969817694242115584096),(752,810732049928732724),(753,125907571605606),(761,1031434278112796774),(773,15906676780),(775,1126015366772056166),(783,120411019968608),(798,139103993372873),(801,864791744037953600),(802,8707908091236946681888),(804,16980484140),(805,15906480172),(814,108862792130662),(869,864775246866546742),(893,64985408079997100309798965),(894,2535605766651786799972926737137668),(895,14499438098204019703812),(905,20771013039190474367446163870107975686),(913,127555496640556),(915,15369044012),(918,70126147164337937719640196),(920,15368765484),(923,1044961021389996076),(935,1783483732595408962),(938,110513066549292),(939,15369576492),(942,1058473471150161964),(948,262470491963644309505084358662),(949,139103590694956),(956,8560081973354974461996),(961,125907235553324),(965,129757741351014),(977,1031415585207107686),(979,810737003167514676),(986,139103590490214),(990,729666712316706881),(994,1044961022464073892),(1001,729666712316706840),(1012,15772459172),(1016,864780198695960640),(1020,1044961021390094432),(1033,100617461899308),(1048,139098489774176),(1050,309514329593181923465471664134),(1055,9224425999028039631028),(1058,1126025815018348707),(1060,1967557159286619224573112345477124),(1078,130307496837164),(1094,125908847091913),(1106,125907571744870),(1112,120960776290437),(1132,68725986828313),(1135,125907370434662),(1140,314474552489315164001224826886),(1148,6510092350),(1153,3691421716),(1158,129757741351057),(1159,129757741490321),(1161,4362584089),(1163,125906229543060),(1172,35737819275309),(1173,1135006070667485236),(1176,68725987065888),(1179,4362469401),(1180,75318694191126),(1184,120960775823507),(1199,99516138307731),(1204,130857723297985),(1210,56631627382820),(1214,11878793260),(1219,12953460894),(1246,125909316288644),(1263,32439150084116),(1265,1062977070777671843),(1273,91817744228407),(1279,8523849836),(1286,563003283963379743),(1291,129208187396292),(1296,8080646800015084748953),(1300,127558718603397),(1302,120960977109061),(1313,752158319288533062),(1314,391847256133091353),(1319,110514207752337),(1327,6510092336),(1328,1044961022799724708),(1335,3691421732),(1339,3959857177),(1356,8389607521),(1357,8389402683),(1360,8389492833),(1371,68725651185684),(1373,8523849820),(1375,68725651185700),(1385,968380035039117456),(1388,14832099453),(1390,999917878961709203),(1398,1024091),(1401,1125999424591642773),(1403,2576128491667288936085706539925510),(1413,106114550341785),(1419,869295345074593936),(1420,14161453204),(1431,990910679371653282),(1433,9297888680411887976572),(1435,120960708714644),(1446,1053962173263904832),(1447,1053962173263806516),(1463,69823350923289),(1471,1044961019913699491),(1474,1031443075414007986),(1475,2147688455),(1478,68725986730009),(1483,1139541009933041716),(1491,76473007690321732706795683),(1496,16980418780),(1500,12886376493),(1507,1031423828994007142),(1510,1126024166354886803),(1514,124809066872980),(1518,106114550341728),(1525,534855084482157975776111304724),(1535,120960776036500),(1540,137454121836722),(1544,495452590436966473),(1545,14161297540),(1550,4058752127208035762198),(1551,4058752127208505663558),(1559,819742003801809045),(1560,65289927305006456155340949),(1577,1044931881579372553),(1579,8389402715),(1580,1031449121452834983),(1583,391851654649405465),(1585,3800421132487614578713),(1594,8389484589),(1599,972883632652976273),(1600,563003834994483255),(1604,572010483352526873),(1609,434195),(1611,8523849825),(1618,69823350890521),(1622,1062975420973605028),(1623,12148039828),(1624,1139539363417817152),(1628,114905475432540),(1631,864791745782644800),(1635,125907571703941),(1637,572024229798092847),(1640,120959433629843),(1647,68725986951193),(1648,125909249630372),(1666,8560190061397178253444),(1684,972888033585070176),(1688,139104060399742),(1708,3557064729),(1717,125907034874022),(1722,571992890495377446),(1733,128105185050676),(1734,128658230165701),(1755,9224403481030305554610),(1764,1053962173263577112),(1779,1139539363417489432),(1781,79792941346134117385961476),(1785,314473646127153998485709750338),(1787,11073413173),(1792,138546988474418),(1794,463924643527991334),(1800,3837386685926861209608),(1803,864780199165861952),(1812,6752080344761731047497),(1814,119988322805685195720671236),(1817,139103590326435),(1818,1135007170179113014),(1819,100064081748033),(1824,864791194013007925),(1828,999917878961954963),(1832,38387232159450402956763158),(1845,3691421721),(1859,1031445275443667077),(1863,51133398310982),(1875,391847256401567769),(1891,1126028564334477490),(1898,1135007169977425940),(1905,125906229526664),(1913,70125851980432551536304304),(1920,118210252169363),(1938,125906363785364),(1942,572011034249224245),(1951,3556974611)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2470950 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x15c13d88730021 0x161c2f3804900ba 0x4600286ad00d2 0xd946ba858b08e5) (w 0x442cb805500ae 0x46002804b07c6 0x10c14b83e70b2d 0x12ac01b872304a6)) (q (w 0x85423a80631632 0xe400d801101f6 0x5c26f800d05a6 0x187c5a640118006) (w 0x1f43bc80ab1c2e 0x1d5400282d31012 0x34a41e38601001a 0x95a00dc4df00da))) (q (q (w 0x179c4ba81f91486 0x25c2f040378b0e 0x9c001801b0eaa 0x5c008800d0072) (w 0x2ac30f85a68007 0x1de41d980f30006 0xeec1e383cd006e 0x1b40b08d2907b2)) (q (w 0x5c26f80110c02 0x1403482d3004e 0xa440e4003801a 0x140ab88648023) (w 0xf8c32e86e0802f 0x6e04084b30a66 0x2192013c0830005 0x9e006802700ea)))) (q (q (q (w 0x19201bc00d08ce 0x9e01b8027001a 0xc00683491255 0x325c0334037800a) (w 0x1cc00280030073 0x9c00180050062 0x342338036804f 0x3455d806a806f)) (q (w 0x217416c850b000a 0xdc40488230002 0xde0138003000a 0x22e2021c6fb0009) (w 0xdbc02180031536 0x403480070d72 0x1471a80050006 0x340f840078006))) (q (q (w 0x1a021c00505c6 0xdc013800d08ce 0x208c021883a800f 0x1e01b80070f32) (w 0xde0038009004d 0x6a021c00d1025 0x20ec36586b9047a 0xc5c0018005001a)) (q (w 0x6e01b8027000e 0x5e03482e5002d 0x1b2c714897d00b5 0x202400d80170d92) (w 0xc5c01b87990086 0xc002800d000e 0x325c0ab4007804e 0x20f2001c003000a))))) (q (q (q (q (w 0xec41d780051e5a 0x3442983491016 0x167c001c003000e 0x1e3988002800b) (w 0x134410e83eb12d1 0x56c2958bdd0afa 0x31d43128df30f16 0x142c28c851113fe)) (q (w 0x11c3568c970d9e 0xc003808d0082 0x1a2c2348cde801b 0x4d41b582df049a) (w 0x2340208047001a 0x2f1c001400d8006 0x6e0068023002f 0x12345e688450765))) (q (q (w 0x1cdc3ae823f0a4a 0x2340208a290f06 0xd4c09880030442 0x3600680230036) (w 0x8dc24f84a7165d 0x178c6828315092a 0x28a410e85bb0356 0x4c4001808d0082)) (q (w 0x2d3a006c00d103a 0x1a00dc5250a3a 0xbe418a402386aa 0x341411b844b0fa6) (w 0x2340208a29043a 0x9e00188a50006 0x8740b88caf0e59 0x3ec04680411452)))) (q (q (q (w 0x3401380378006 0x604278400d8046 0x10600680278006 0x10e001813509fd) (w 0x3440e8041011e 0x12e48680028093 0xa02ac5ff0005 0x87400140578796)) (q (w 0x176320800280b7 0xa031c5fd0005 0x164c00140658c16 0x1a62ca800280cf) (w 0xa035c5bf0005 0x16e4001406d8b7a 0x1d62db800280e7 0xa03ec3d50005))) (q (q (w 0xf44001407f8b6a 0x20e11280028103 0xa044c21f0005 0x16ec001408f841e) (w 0x26e31b8002812f 0xa050c7270005 0x145cb40a59452 0x2a65d88002814f)) (q (w 0xa055ccc70005 0x113400140b58f46 0x2f66b580028177 0xa060c86d0005) (w 0x363400140c3911a 0x31e6568002818b 0xa064c9e30005 0x2e1400140cb9d0e)))))) (q (q (q (q (q (w 0x33e3ab8002819b 0xa068c55b0005 0x1d7400140d3921e 0x36e6db800281af) (w 0xa02fc05f0005 0x3b8c00140e1863e 0x39e792800281c7 0xa075c76b0005)) (q (w 0x1e2c00140ef974e 0x40e5bf800281ef 0xa046c08d0005 0xffc001410791be) (w 0x44e3e280028223 0xa08ace330005 0x285c00141178932 0x46e0028d8a8233))) (q (q (w 0xa090c1710005 0x29840014127881a 0x4ae67080028253 0xa096c1b10005) (w 0xe54001412f89fe 0x4f622d80028263 0xa09fc1e90005 0x36400141418b22)) (q (w 0xd601a800281b3 0xa0a1c4f10005 0x1cdc00141338266 0x51e25d8002828b) (w 0xa0a5c63d0005 0x9ac001414f8432 0x54e422800282a3 0xa082c1050005)))) (q (q (q (w 0x163400140938126 0x56624a800282af 0xa0adc7f90005 0x774001410f821e) (w 0x57e250800282bb 0xa0b0c9170005 0x4c00141638fd2 0x59610980028027)) (q (w 0xa0b3c5f30005 0xbc00141698f6a 0x5be22e8002805f 0xa0b8c2d10005) (w 0x11c00141738326 0x16002811c808f 0xa08ec3f70005 0x26f40014125824a))) (q (q (w 0x5de2d9800282eb 0xa0bdc3a90005 0x20c04b400398b2 0x33444af408380fa) (w 0x47420c842b09f6 0x59408c8c13047e 0x20c02382f500ae 0xdc0a1808d0b2e)) (q (w 0x21e07a80868107 0x31411f864b00d9 0x21e07e808680db 0x3402480410105) (w 0x27fc31280f6801b 0x29bc6ac87ca8083 0x126006804103f2 0x12401dc03b106d))))) (q (q (q (q (w 0xc040114049801a 0x315c41a4023801a 0x3de36480228107 0xec41d78c811079) (w 0x208a07bc0f7104a 0x44402440fd827e 0x3c01e88088223 0x23409e88151812)) (q (w 0x7e40008a6f00b6 0x46ac88048003 0x1312000c05b03f2 0x1240888001007a) (w 0x502000c0490052 0x1494019403d8182 0x1f8c01088650176 0xce1f48141007a))) (q (q (w 0x55405d855107c5 0x51c06a80bf0b56 0xcc04681350b2e 0x4dc07b800d0002) (w 0x1f8c006802110ca 0x5da000c00101ee 0x6000803382d2 0x3dc00080331105)) (q (w 0xf601384c48003 0x2192024c0dd0189 0x1241f140dd804e 0x274046814100ea) (w 0x41c0af80b50c36 0x8f409785970082 0x34000802101ba 0x57a01ec001007a)))) (q (q (q (w 0x401e8041827a 0x220c00b880a807b 0x9c4294017807a 0x1f4400080170042) (w 0x5e0008041007a 0x600b80430001 0xdc40582e31c01 0x5e01188250002)) (q (w 0x401b880b0019 0x40ae8166801b 0x188a00bc0170047 0x1544094883f00fe) (w 0xbfc0798add095a 0x122c604860f04ee 0x6fc06a83e309aa 0x4d42cb804702aa))) (q (q (w 0xc040ae8001011a 0x1c00b8001001a 0x3b1a000c0330046 0x1e34e86a500ce) (w 0x27a006c52502a5 0x14a200bc98700b2 0x30bc28440239de6 0x8c0058551070a)) (q (w 0x134c06182db192e 0x155a005c05502ae 0x39241bf83810826 0xb6c05540239e02) (w 0x55c02b802301fe 0x4aa005c00b09a6 0x3d40ba802380b6 0x134c245840f02ae))))))) (q (q (q (q (q (q (w 0x6d45f5400b8016 0x122c3f1881d01d2 0x9e061850b09a6 0x15409284d30199) (w 0xbc2005c00b004e 0x2014234810b1272 0x6d45c68cdf102a 0x1aa013c00100ae)) (q (w 0xc1436981f90c4a 0x9c3e587c905c6 0x2c5a013c0570a2e 0xe9c3d381d50132) (w 0x15c16d8a4f0156 0x2e3464b838101b2 0x2c5a019c00100a2 0x1f4c17e8c9704be))) (q (q (w 0xb6c52780ab0066 0x1540058051004e 0x2e00080d900ae 0x2074735816d106d) (w 0xc52005c00b0fc6 0x8c34e86a515e6 0x574005805b01b2 0x15c02a810e8017)) (q (w 0x2c0b7402389c2 0x324c38983068017 0xce15c804e804f 0x1a00ec1790039) (w 0x17423c807501e2 0x2c02a8037827a 0xe4495400b80ae 0x135c15c868a807b)))) (q (q (q (w 0x71412a8113013e 0x37c0fc8b3718fe 0xa4448184d514de 0xb6c0058c97106e) (w 0xf449580630002 0x1a3422284d6807b 0x18c02e80a905b6 0xf4020c0010016)) (q (w 0x2943528ad2807b 0x205403b87a700be 0x13440e880f1c52 0x18c16d81030016) (w 0xf400480390002 0x1a410580728073 0x5c40bd80368087 0xde09e80630152))) (q (q (w 0x201a01cc039007a 0x120201ec81d1536 0x53c070804b028a 0x11e032800b00c6) (w 0x2adc3e880ed04e1 0x2e3428b8c571926 0x11c01e80450076 0x4c2958cb88077)) (q (w 0x1b4c3558625055e 0xf40b685171532 0x157201dc0390076 0xb6c1d385610a8e) (w 0xf6000800b00c6 0xf42b085491615 0x4005806305b6 0xec004803b0072))))) (q (q (q (q (w 0xee062806a8073 0xe401b80410071 0x3b410089de806f 0x1b84295843c8073) (w 0x157201ec81d0d5a 0x195c01e404182c6 0x2c026806512d2 0xf6000802900c6)) (q (w 0xf2023c08f0251 0xdc40a802906aa 0xc1c23f819c807b 0x1f5407480e11206) (w 0x14c05040498016 0x3841dd846907ea 0x124025c5eb01a2 0x223a024c001006e))) (q (q (w 0xf400580490096 0x1041d3403d8002 0x18c0a780090d0a 0xb5401e8009839e) (w 0xf6000803700ca 0x4167809b05e5 0xf2020c00b020a 0x13a01ec037010a)) (q (w 0x1f40b1806f05de 0x1a1423f80498002 0x18c06880e1029e 0xb5403280370016) (w 0x304434b83068097 0x43e5882901d2 0xf7436f843080a3 0x1f2440283db18be)))) (q (q (q (w 0x166000800b101e 0x240c70081fb0829 0x18cc63a82e314de 0x1b8429c805113fe) (w 0x27fc31286850cae 0x2c3568059008a 0x394452240518052 0x42c2f583db05c6)) (q (w 0x207400f824b106e 0x18c16d804100a2 0x401b80290016 0x14607480268083) (w 0xf602580410079 0x416a80650011 0xdc01e8009810a 0x2c02681b8807b))) (q (q (w 0xd5c13940418002 0x42c62f83dd183a 0x2014020881507b6 0xb6c0ad801b003a) (w 0x203c3e485eb00c6 0x401b803d0016 0x162434e80728037 0x11fc22080170a9e)) (q (w 0x19403180e1029e 0xaaa00bc037007a 0x11fc009868b0032 0x2c00a40138882) (w 0xb6c0058012802b 0x37ac28d8a2c8027 0x1bfc0b187111b92 0x1f6c06f80e507b6)))))) (q (q (q (q (q (w 0x7e410081fb0fa2 0x17ac5378e6b1206 0x80428140198002 0xc1c186869705ce) (w 0x20bc79f80e907b6 0x11400c87cb104a 0x540dc80010bd6 0x5c00d800b009a)) (q (w 0xdc01e806302b6 0xdc086800105b6 0x2601b8009007a 0x56200acc1f0001) (w 0xecc07d815105ee 0x18c0988175012e 0x4004812100b6 0x1a14024806a802f))) (q (q (w 0x2c366862501a6 0xb6c004805b0d5a 0xcc000401980c6 0x6600b80188037) (w 0xd2c05e89f3109d 0x2200ec0190012 0x6600c801d055a 0x7654d800b1081)) (q (w 0x18c038868f1531 0x4004800b00b6 0x76000801d0bd6 0xc52009c3a30025) (w 0x2440a6806f005e 0x38c009832d074e 0x2c02d806305b6 0x6441bc40138012)))) (q (q (q (w 0x317c25e813b045a 0xa72017c10b18c6 0x17ac1ed8ea70216 0x7400940338002) (w 0x127c006401d8032 0x1cc04b8caf0176 0x15842a480030482 0x16c03180bd05b6)) (q (w 0x7400c80090016 0x5c00c80130002 0x1a2c05c806e8007 0x38c073801b005a) (w 0x58c05e82db00c6 0x24001800b00b6 0x5341d3400d802e 0x2c16d80e301ce))) (q (q (w 0x341c080090006 0x110c26b40038006 0x33c07080d105a6 0x23a2004c00100c6) (w 0x2b4010804510a6 0x215a005c0030d92 0x36001880f0042 0xc262800b0011)) (q (w 0x30c430f80068013 0x134032814f00e6 0x13440b9806302de 0x252005c0010916) (w 0x2c009c0ad0042 0xc26280090d92 0xeec0298e108017 0x400bc0d10142))))) (q (q (q (q (w 0x2c1c780130033 0x5bc00685eb0d92 0x400184c50012 0x207401088648013) (w 0xc07e400b8006 0x4c231816a8027 0xc26280090016 0x1314004800b0052)) (q (w 0x24402740098006 0x2040b186850902 0x3440a782d3019e 0x4031806501c2) (w 0x1e6404188088027 0x14fa00dc00310a6 0x6c010880b0f1a 0x6e00184c50026))) (q (q (w 0xe3c7088c531c09 0x1cc1d98585064e 0xb4c02183bb00fa 0x13403280d1029e) (w 0x18c0b7800d0bd6 0x4a200ec0030002 0x22c42a2837102ea 0x10f426881ef064e)) (q (w 0xc0b7804d0916 0x3a3c028402d8002 0x142c016838f07b6 0x20244ff8abb0c66) (w 0x7403188530f32 0xc000816f001a 0x1ef40ba8046805b 0x134419388b10a8a)))) (q (q (q (w 0x5bc026848b087a 0x42201bc00100c6 0xe3c49b82c315ee 0x31d43668633006e) (w 0x2b64665880b0f1a 0x2400e802d0042 0x6c0b7800d0d5a 0x260018001098a)) (q (w 0x2c01480311011 0x2600184c50012 0x240108b6f100d 0x2a2004c003098a) (w 0x3600181271962 0xc64b800910ca 0x39c64488368037 0xd5c1978836803b))) (q (q (w 0x40416088f9068e 0x59444b813914be 0x220c00e80df010e 0x38da00ec0030382) (w 0x7408a808701ce 0x6c00180630026 0xc00484c5192e 0x39c0f7808a8027)) (q (w 0x32403980870b0a 0x2aec4ff850b0c4a 0x6e000800300b6 0x7607381c7010d) (w 0x2426280630035 0x4c014886502de 0x2dc012401b8006 0x131400d80130012)))))))) (q (q (q (q (q (q (w 0x10a2012c00300c6 0x2e1c1b28369104a 0x39c0d98913073e 0x324062808709ce) (w 0x27fc312863300d6 0x16c00d84c5004a 0xc004812700c6 0x13146528836804b)) (q (w 0x18c012801d0006 0x5bc014800900b6 0x26001801b0026 0x1a12009c0030291) (w 0x219400981b90b82 0x215c11f858502e2 0x51406b8073009a 0x18c0328009019e))) (q (q (w 0xc00082d3029e 0x21940068bb88037 0x6c001800d8026 0x1e64019802e8037) (w 0xc00083db0bd6 0xc53b883a803b 0xc02d83b6804b 0x7441180251012)) (q (w 0x13442b81b910ba 0x1f3c004801b02de 0x1b200dc0010006 0x24c099808717aa) (w 0x85402b812d09ba 0x2c3f1401d8006 0x42f580188017 0x1406787d48033)))) (q (q (q (w 0x23643c287d10f92 0x15403540258036 0x34406380da805b 0x240548d31029e) (w 0x4f408f800f0c92 0x15c016402f8036 0x94017800a805b 0x1ec00c8814804b)) (q (w 0x94004816f101e 0xbe001801b0042 0x17ac00bc0170fb5 0x240b787d500f6) (w 0xc000802f004a 0x1abc16180b0804b 0x315c1cf85651542 0x1e143e480051532))) (q (q (w 0x6ec28b88d90fa2 0x182002c01b004a 0x29c03180a90a4e 0x240108937057e) (w 0x52c05f402f8036 0x2a42938de70a8e 0xbc004806300ba 0x42002c0050016)) (q (w 0x1400d801f0042 0x195c29580148017 0x9fc2c0858907b6 0x56c1ab85eb102a) (w 0x5bc489880f00f6 0x8449b82bf00c6 0x400d80050012 0x3b437e40058006))))) (q (q (q (q (w 0x324c3678ab70da6 0x1d3c0768e2c8023 0x31d40088519004e 0x1e143e48c9315da) (w 0x9400580050fa2 0xe641ab8362800b 0x141a788d90376 0x48c47c400b8036)) (q (w 0xb418881170dae 0x1402d80d900aa 0x41f4801b11b2 0x16c00783148023) (w 0x20da007c01b000a 0x3c18883470576 0x225c52f82bf0582 0x18c00881bb1106))) (q (q (w 0x6c005800511b2 0x174698803a8017 0x16c03181270016 0x1f8a005c0050012) (w 0x2c002834f00f2 0x16c0e5802c801f 0x28343b44011800a 0x1abc16082c308d6)) (q (w 0x315c1cf856511f2 0x145c00887d51532 0x2c3c287d10376 0x2a2007c01b001e) (w 0x1f8c00281271bce 0x1622005c00b001e 0x56c13f823f094a 0xafc0028063024e)))) (q (q (q (w 0x244898357073e 0xc005801b0366 0x1340dc8016801f 0x1400e87d50012) (w 0x743ea85eb0002 0x4005800f000a 0x141428c86ce8023 0x6a40db850d0ed2)) (q (w 0x2bb463a85af1252 0x16c05940158002 0x543e580050036 0x1343ea81b90fb6) (w 0x1f44004801102de 0x3c005801f0f0a 0x5fa002c0010036 0xa7c55089310872))) (q (q (w 0xe7c2b286af015e 0x6ec62b8a9911f2 0x12004c0130a2e 0x2a82005c003007e) (w 0x297c3498305050a 0x4c004800b1532 0xac00240098d92 0x28c04b400f8006)) (q (w 0x16c031817502c2 0x400281210262 0x14004801181f6 0x22e426a8a208013) (w 0x1cc04080070032 0x225c03180d1029e 0x8c02680090182 0x600080050006)))))) (q (q (q (q (w 0x3ac0408171000d 0x34000c00101a2 0xe442440078006 0x1efc4418c93109e) (w 0x40038009103a 0x18c322839e8003 0x174054850b0376 0x1400880070002)) (q (w 0x53c0b180c48003 0x1400084df021e 0x4a40628bd4800f 0x41e084df02c6) (w 0x2aec12f4009800a 0x37dc4118cbf0b8a 0x2243f889410a16 0x426f8865011e))) (q (q (w 0x22006c003000a 0x2024006800980c6 0x190c720400d8006 0x140018809001a) (w 0x8cc2e280fc801b 0x3bc1e08bff018a 0x20c406587f1011e 0xc00084df0a46)) (q (w 0x190c07e4013800a 0x14001800d0026 0xb3433281f68007 0x29bc55f88370b8a) (w 0x12ac256850b018a 0x23c044800f1826 0x18c004800703f2 0x1400083c109be)))) (q (q (w 0x10a003c0010052 0x2c08d87a700ca 0x18940fc80728013 0xc1c34986cd061a) (w 0x3cc07c817501be 0x2e0028063000e 0x2c59980351da9 0x1400380f301be)) (q (w 0xc07980f90012 0x40148005000e 0x50022 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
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
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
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
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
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
  intro h14 h28 h44 h56 h58 h59 h60 h64 h84 h92 h93 h94 h106 h120 h122 h123 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470950 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4015,(R u1 Z6 1),(R u1 Z6 1)⟩,Z881,Z1855,(R u120 (R u84 Z2692 84) 120)⟩,⟨⟨(R u7 Z303 7),Z4094,(R u7 Z303 7),(R u7 Z303 7)⟩,Z1083,Z2059,(R u120 Z2901 120)⟩,⟨Z493,Z1288,(R u101 Z2316 101),Z3321⟩,⟨(R u7 Z710 7),Z1586,(R Z2486 u128 128),Z3866⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4034 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,Z908,(R u101 Z1890 101),(R u101 Z2746 101)⟩,⟨⟨Z334,Z4119,Z334,Z334⟩,(R u7 Z1139 7),(R u106 Z2154 106),(R u121 Z2941 121)⟩,⟨Z529,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u106 Z2366 106),Z3390⟩,⟨(R u71 Z749 71),(R u94 Z1634 94),Z2542,Z3913⟩⟩,⟨⟨⟨Z88,(R Z4053 u93 93),Z88,Z88⟩,Z969,(R Z1931 u166 166),(R u120 Z2790 120)⟩,⟨⟨Z386,Z4151,Z386,Z386⟩,Z1184,Z2203,(R u121 Z3136 121)⟩,⟨Z573,(R (R Z1470 u30 30) u157 157),Z2406,Z3610⟩,⟨Z777,Z1728,Z2594,Z3936⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4073,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1025,(R u101 (R u71 Z1988 71) 101),(R u120 Z2833 120)⟩,⟨(R u14 Z441 14),Z1235,(R u106 Z2264 106),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z602 14),Z1558,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3706⟩,⟨(R u1 Z823 1),Z1799,(R Z2645 u123 123),Z3955⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4019,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z887 u20 20),Z1865,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z316 7),Z4102,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1095,(R Z2086 u42 42),(R (R u120 Z2909 120) u128 128)⟩,⟨Z500,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2325,Z3325⟩,⟨(R u7 Z719 7),Z1598,(R u57 Z2493 57),Z3901⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4038,(R u1 Z45 1),(R u1 Z45 1)⟩,Z917,(R u101 Z1896 101),Z2760⟩,⟨⟨(R u7 Z341 7),Z4123,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1149 7),(R (R u106 Z2164 106) u122 122),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨Z540,Z1379,(R Z2379 u78 78),Z3445⟩,⟨(R u14 Z761 14),Z1659,(R (R Z2562 u58 58) u178 178),Z3918⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4058 u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u84 Z1002 84),(R u101 Z1936 101),(R u120 Z2794 120)⟩,⟨⟨(R u1 Z395 1),Z4157,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u120 Z1212 120),(R Z2219 u123 123),Z3158⟩,⟨Z579,(R u94 Z1537 94),Z2412,Z3645⟩,⟨Z794,Z1750,(R (R Z2615 u59 59) u179 179),Z3942⟩⟩,⟨⟨⟨Z185,Z4079,Z185,Z185⟩,Z1050,Z2011,(R u120 Z2839 120)⟩,⟨(R u14 Z452 14),(R u57 Z1245 57),(R u37 Z2278 37),Z3251⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),Z1563,Z2463,Z3756⟩,⟨(R u65 Z840 65),Z1818,Z2650,Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,Z897,Z1870,(R u101 Z2729 101)⟩,⟨⟨(R u71 Z321 71),Z4107,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u94 Z1116 94),(R u121 Z2102 121),(R u57 Z2924 57)⟩,⟨Z514,(R u94 Z1320 94),(R u14 Z2339 14),Z3352⟩,⟨(R u7 Z725 7),Z1606,(R u121 Z2516 121),Z3905⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4043,(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z940 u20 20),(R u101 (R Z1904 u69 69) 101),Z2772⟩,⟨⟨(R u71 Z361 71),Z4131,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u71 Z1167 71),(R (R u106 Z2169 106) u122 122),(R u57 Z3111 57)⟩,⟨Z546,(R (R Z1389 u92 92) u123 123),Z2386,Z3505⟩,⟨(R u14 Z769 14),(R u37 (R u1 Z1678 1) 37),Z2573,Z3924⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4064 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1012 84),(R u101 Z1940 101),Z2798⟩,⟨(R Z410 u137 137),(R u84 Z1220 84),(R u106 Z2250 106),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z590,(R u94 (R (R Z1547 u78 78) u93 93) 94),Z2420,Z3666⟩,⟨Z804,(R u106 Z1755 106),(R (R Z2620 u59 59) u179 179),Z3946⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4084,(R u14 Z261 14),(R u14 Z261 14)⟩,(R (R Z1073 u69 69) u93 93),(R Z2034 u56 56),Z2850⟩,⟨Z469,(R u57 Z1253 57),(R u37 Z2290 37),(R (R Z3258 u123 123) u128 128)⟩,⟨(R u14 Z665 14),Z1568,Z2470,Z3818⟩,⟨(R u65 Z853 65),(R (R Z1842 u44 44) u164 164),Z2676,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4028,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u84 Z903 84),(R u37 Z1880 37),(R u101 Z2738 101)⟩,⟨⟨(R u71 Z330 71),Z4113,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1129,(R u106 Z2145 106),(R u57 Z2928 57)⟩,⟨Z522,Z1353,(R u14 Z2349 14),Z3384⟩,⟨(R u71 Z740 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2529 121),Z3909⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4049,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u84 Z948 84),(R u37 Z1908 37),(R u120 Z2781 120)⟩,⟨⟨(R u71 Z367 71),Z4145,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1174 71),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u57 Z3118 57)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z1393 u123 123),Z2394,Z3545⟩,⟨(R u14 Z773 14),(R u101 (R u65 Z1704 65) 101),(R Z2589 u122 122),Z3928⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4068,(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R u84 Z1020 84) u92 92),(R u37 (R u7 Z1962 7) 37),Z2817⟩,⟨(R u65 Z424 65),(R u84 Z1225 84),Z2256,(R (R Z3205 u122 122) u128 128)⟩,⟨(R Z596 u92 92),Z1554,Z2434,Z3694⟩,⟨Z811,Z1765,Z2639,Z3950⟩⟩,⟨⟨⟨Z289,Z4090,Z289,Z289⟩,Z1077,(R u120 Z2053 120),(R u120 Z2889 120)⟩,⟨(R u106 Z481 106),(R u121 Z1271 121),(R u101 Z2307 101),(R Z3263 u123 123)⟩,⟨(R (R (R u14 Z677 14) u30 30) u142 142),Z1577,(R Z2482 u128 128),Z3823⟩,⟨Z864,Z1846,(R u84 Z2683 84),Z4009⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4016,(R u1 Z7 1),(R u1 Z7 1)⟩,Z882,Z1857,Z2700⟩,⟨⟨(R u7 Z304 7),Z4099,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1088,Z2064,(R (R u120 Z2906 120) u128 128)⟩,⟨Z496,Z1296,(R u101 Z2317 101),Z3322⟩,⟨(R u7 Z713 7),Z1588,(R Z2487 u128 128),Z3868⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4035,(R u1 Z39 1),(R u1 Z39 1)⟩,Z909,(R u101 Z1891 101),Z2748⟩,⟨⟨(R u7 Z337 7),Z4120,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1145 7),(R u106 Z2156 106),(R u121 Z2942 121)⟩,⟨Z531,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u106 Z2367 106),Z3420⟩,⟨(R u71 Z751 71),(R u94 Z1635 94),Z2547,Z3914⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4054 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z997 84),(R u101 Z1932 101),(R u120 Z2791 120)⟩,⟨⟨Z387,Z4152,Z387,Z387⟩,Z1196,Z2207,(R u121 Z3137 121)⟩,⟨Z574,(R (R Z1471 u30 30) u157 157),Z2408,Z3613⟩,⟨Z778,Z1731,Z2601,Z3937⟩⟩,⟨⟨⟨Z182,Z4074,Z182,Z182⟩,Z1028,(R u101 (R u71 Z1997 71) 101),(R u120 Z2834 120)⟩,⟨Z443,(R u57 Z1239 57),Z2267,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z605 14),Z1559,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3752⟩,⟨(R u1 Z825 1),Z1813,(R Z2646 u123 123),Z3958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4020,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u84 Z891 84),Z1867,(R u37 Z2714 37)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4103,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R (R Z1100 u30 30) u150 150),(R u121 (R u106 Z2093 106) 121),(R (R u120 Z2910 120) u128 128)⟩,⟨Z503,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2329,Z3327⟩,⟨(R u7 Z720 7),(R Z1600 u93 93),(R u57 Z2497 57),Z3902⟩⟩,⟨⟨⟨(R Z61 u130 130),Z4039,(R Z61 u130 130),(R Z61 u130 130)⟩,Z932,(R u101 Z1898 101),Z2762⟩,⟨⟨(R u7 Z342 7),Z4128,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1158 71),(R (R u106 Z2166 106) u122 122),Z3105⟩,⟨Z541,Z1381,Z2382,Z3488⟩,⟨Z764,(R u37 (R u1 Z1666 1) 37),(R (R Z2563 u58 58) u178 178),Z3919⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4059 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z1003 84),(R u101 Z1937 101),(R u120 Z2795 120)⟩,⟨⟨(R u1 Z396 1),Z4160,(R u1 Z396 1),(R u1 Z396 1)⟩,(R u84 Z1213 84),(R Z2220 u123 123),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z581,(R u94 Z1539 94),Z2414,Z3661⟩,⟨Z801,(R u106 Z1752 106),(R (R Z2616 u59 59) u179 179),Z3943⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4080,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1062,Z2022,(R u120 Z2841 120)⟩,⟨Z454,(R u57 Z1248 57),(R u37 Z2281 37),Z3252⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z1564,Z2465,Z3757⟩,⟨(R u65 Z847 65),Z1819,(R u60 Z2655 60),(R Z4001 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4024,(R u65 Z26 65),(R u65 Z26 65)⟩,Z899,(R u37 Z1873 37),(R u101 Z2732 101)⟩,⟨⟨(R u71 Z322 71),Z4108,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u94 Z1120 94),(R u121 Z2106 121),(R u57 Z2925 57)⟩,⟨Z515,(R u94 Z1331 94),Z2343,Z3353⟩,⟨(R u71 Z733 71),Z1614,(R u121 Z2519 121),Z3906⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4044,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z944 84),Z1905,Z2773⟩,⟨⟨(R u71 Z362 71),Z4140,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u71 Z1169 71),Z2170,(R u57 Z3112 57)⟩,⟨Z547,(R (R Z1390 u92 92) u123 123),Z2388,Z3506⟩,⟨(R u14 Z770 14),(R u101 (R u65 Z1692 65) 101),Z2583,Z3925⟩⟩,⟨⟨⟨Z141,Z4065,Z141,Z141⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1941 101),Z2799⟩,⟨(R u65 Z415 65),(R u120 (R u84 Z1221 84) 120),(R u106 Z2251 106),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R Z593 u92 92),(R u94 (R (R Z1550 u78 78) u93 93) 94),Z2427,Z3670⟩,⟨(R Z805 u78 78),(R u106 Z1756 106),Z2627,Z3947⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4087,(R u14 Z264 14),(R u14 Z264 14)⟩,(R (R Z1074 u69 69) u93 93),(R Z2035 u56 56),Z2858⟩,⟨(R u106 Z470 106),(R u57 Z1254 57),(R u37 Z2291 37),(R (R Z3259 u123 123) u128 128)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1569,Z2472,Z3820⟩,⟨(R u65 Z854 65),(R (R Z1843 u44 44) u164 164),(R u84 Z2677 84),Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4029,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z904 84),(R u37 Z1885 37),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z331 71),Z4116,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u7 Z1132 7),(R u106 Z2148 106),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨Z523,Z1355,(R u106 Z2356 106),Z3385⟩,⟨(R u71 Z742 71),(R (R (R Z1630 u30 30) u64 64) u160 160),(R u121 Z2532 121),Z3910⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4050 u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z950 84),(R u37 Z1910 37),(R u120 Z2783 120)⟩,⟨⟨(R u71 Z368 71),Z4146,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1175 71),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u57 Z3123 57)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1461,Z2395,Z3547⟩,⟨(R u14 Z774 14),Z1712,(R Z2591 u122 122),Z3929⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4069,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R u84 Z1021 84) u92 92),(R u37 (R u7 Z1971 7) 37),Z2824⟩,⟨(R u65 Z430 65),(R u120 (R u84 Z1226 84) 120),Z2258,Z3211⟩,⟨(R Z597 u92 92),Z1555,Z2435,Z3699⟩,⟨(R u1 Z814 1),Z1773,(R Z2641 u123 123),Z3952⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z4091,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1079,(R u120 Z2054 120),(R u120 Z2892 120)⟩,⟨(R u106 Z482 106),(R u121 Z1276 121),(R u101 Z2310 101),Z3317⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1579,Z2483,Z3824⟩,⟨Z869,Z1848,(R u120 Z2685 120),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4017,(R u1 Z17 1),(R u1 Z17 1)⟩,Z883,Z1859,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z306 7),Z4100,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1089,(R u57 Z2076 57),(R (R u120 Z2907 120) u128 128)⟩,⟨Z497,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R u101 Z2320 101),Z3323⟩,⟨(R u7 Z714 7),Z1589,Z2488,Z3895⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4036,(R u1 Z43 1),(R u1 Z43 1)⟩,Z910,(R u101 Z1892 101),Z2753⟩,⟨⟨(R u7 Z339 7),Z4121,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1146 7),(R u106 Z2158 106),(R u121 Z2943 121)⟩,⟨Z535,(R (R (R Z1366 u28 28) u59 59) u155 155),Z2369,Z3424⟩,⟨Z758,(R u94 Z1646 94),Z2548,Z3915⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4055 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u84 Z999 84),(R u101 Z1933 101),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z389 1),Z4153,(R u1 Z389 1),(R u1 Z389 1)⟩,(R (R Z1205 u20 20) u56 56),Z2209,(R u121 Z3142 121)⟩,⟨Z576,(R (R Z1472 u30 30) u157 157),Z2409,Z3632⟩,⟨Z790,(R Z1734 u42 42),Z2607,Z3938⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4077,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1032,(R u101 (R u71 Z1999 71) 101),(R u120 Z2836 120)⟩,⟨(R u14 Z446 14),(R u57 Z1242 57),(R Z2274 u124 124),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨(R u14 Z609 14),Z1560,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3753⟩,⟨(R u1 Z827 1),Z1814,Z2647,Z3959⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4021,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u84 Z892 84),Z1868,(R u37 Z2716 37)⟩,⟨⟨(R u71 Z319 71),Z4104,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u94 Z1107 94),(R u121 (R u106 Z2096 106) 121),(R (R u120 Z2911 120) u128 128)⟩,⟨Z509,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2332,Z3328⟩,⟨(R u7 Z722 7),(R Z1603 u93 93),(R u57 Z2499 57),Z3903⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4040,(R u65 Z63 65),(R u65 Z63 65)⟩,Z935,(R u101 Z1899 101),Z2770⟩,⟨⟨(R u7 Z343 7),Z4129,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1163 71),(R (R u106 Z2167 106) u122 122),(R u57 Z3106 57)⟩,⟨Z544,Z1384,Z2383,Z3500⟩,⟨Z765,(R u37 (R u1 Z1672 1) 37),(R (R Z2565 u58 58) u178 178),Z3920⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4060 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1008 84),(R u101 Z1938 101),Z2796⟩,⟨⟨(R u1 Z402 1),Z4161,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u120 (R u84 Z1215 84) 120),(R Z2221 u123 123),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z583,(R u94 Z1541 94),Z2415,Z3663⟩,⟨Z802,(R u106 Z1753 106),(R (R Z2618 u59 59) u179 179),(R Z3944 u93 93)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4082,(R u84 Z187 84),(R u84 Z187 84)⟩,(R (R Z1070 u69 69) u93 93),Z2026,Z2843⟩,⟨(R u14 Z457 14),(R u57 Z1250 57),(R u37 Z2284 37),Z3253⟩,⟨(R u14 Z653 14),Z1565,Z2466,Z3810⟩,⟨(R u65 Z849 65),Z1822,(R u60 Z2661 60),Z4002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4026,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z901 84),(R u37 Z1874 37),(R u101 Z2734 101)⟩,⟨⟨(R u71 Z327 71),Z4109,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u94 Z1122 94),(R u121 Z2109 121),(R u57 Z2926 57)⟩,⟨Z519,(R (R Z1338 u92 92) u122 122),(R u14 Z2344 14),Z3357⟩,⟨(R u71 Z736 71),(R (R (R Z1627 u28 28) u30 30) u160 160),(R u121 Z2523 121),(R Z3907 u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4045,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u84 Z945 84),(R u37 Z1906 37),(R Z2776 u56 56)⟩,⟨⟨(R u71 Z365 71),Z4141,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1171 71),Z2183,(R u57 Z3116 57)⟩,⟨Z557,(R (R Z1391 u92 92) u123 123),Z2389,Z3519⟩,⟨(R u14 Z771 14),(R u101 (R u65 Z1698 65) 101),Z2586,Z3926⟩⟩,⟨⟨⟨Z156,Z4066,Z156,Z156⟩,(R (R u84 Z1018 84) u92 92),Z1957,Z2804⟩,⟨(R u65 Z418 65),(R u120 Z1223 120),(R u106 Z2253 106),(R u94 Z3193 94)⟩,⟨Z594,(R u94 (R (R Z1551 u78 78) u93 93) 94),Z2430,Z3689⟩,⟨(R Z806 u78 78),(R u106 Z1758 106),Z2630,Z3948⟩⟩,⟨⟨⟨(R u14 Z267 14),Z4088,(R u14 Z267 14),(R u14 Z267 14)⟩,(R (R Z1075 u69 69) u93 93),(R u120 Z2049 120),(R u120 Z2886 120)⟩,⟨(R u106 Z476 106),(R u121 Z1265 121),(R u37 Z2294 37),(R (R Z3260 u123 123) u128 128)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1571,Z2474,Z3821⟩,⟨(R u65 Z856 65),(R (R Z1844 u44 44) u164 164),(R u120 Z2679 120),Z4006⟩⟩⟩,⟨⟨⟨⟨Z35,Z4032,Z35,Z35⟩,(R u84 Z905 84),(R u37 (R Z1888 u5 5) 37),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z332 71),Z4117,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u7 Z1135 7),(R u106 Z2150 106),(R u121 Z2939 121)⟩,⟨Z525,Z1358,Z2358,Z3386⟩,⟨(R u71 Z745 71),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2537,Z3911⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4051 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z952 84),(R u37 Z1911 37),Z2784⟩,⟨⟨(R u71 Z369 71),Z4147,(R u71 Z369 71),(R u71 Z369 71)⟩,Z1177,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u57 Z3124 57)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R (R Z1468 u30 30) u157 157),Z2401,Z3550⟩,⟨Z775,Z1724,(R Z2592 u122 122),Z3930⟩⟩,⟨⟨⟨Z178,Z4071,Z178,Z178⟩,(R (R u84 Z1022 84) u92 92),(R u37 (R u7 Z1973 7) 37),(R Z2829 u56 56)⟩,⟨Z436,(R u120 (R u84 Z1227 84) 120),(R u106 Z2260 106),Z3226⟩,⟨(R Z598 u92 92),Z1556,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3701⟩,⟨(R u1 Z817 1),Z1787,(R Z2642 u123 123),Z3953⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4092,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1080,(R u120 Z2056 120),(R u120 Z2895 120)⟩,⟨(R u106 Z486 106),(R u121 Z1277 121),(R u101 Z2311 101),Z3318⟩,⟨Z705,Z1584,(R Z2484 u128 128),Z3825⟩,⟨Z871,Z1849,(R u120 (R u84 Z2686 84) 120),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4018 u93 93),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z884,Z1862,(R u37 Z2706 37)⟩,⟨⟨(R u7 Z315 7),Z4101,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1092,(R u57 Z2080 57),(R u120 Z2908 120)⟩,⟨Z499,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u101 Z2322 101),Z3324⟩,⟨(R u7 Z716 7),Z1597,(R u57 Z2490 57),Z3896⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4037,(R u1 Z44 1),(R u1 Z44 1)⟩,Z915,(R u101 Z1895 101),Z2758⟩,⟨⟨(R u7 Z340 7),Z4122,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1148 7),(R u106 Z2161 106),(R u121 Z2944 121)⟩,⟨Z538,Z1378,(R u106 Z2372 106),Z3427⟩,⟨(R u14 Z759 14),(R (R Z1657 u92 92) u128 128),Z2551,Z3916⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4057 u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u84 Z1000 84),(R u101 Z1934 101),(R u120 Z2793 120)⟩,⟨⟨(R u1 Z392 1),Z4156,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u84 Z1209 84),(R Z2217 u123 123),(R u121 Z3143 121)⟩,⟨Z577,(R Z1473 u157 157),Z2411,Z3635⟩,⟨Z791,(R u106 Z1749 106),Z2613,Z3941⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4078,(R u84 Z184 84),(R u84 Z184 84)⟩,(R Z1046 u5 5),(R u101 (R u71 Z2000 71) 101),(R u120 Z2837 120)⟩,⟨(R u14 Z451 14),(R u57 Z1244 57),Z2276,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨(R Z625 u5 5),Z1562,Z2462,Z3754⟩,⟨(R Z833 u145 145),Z1817,(R u60 Z2649 60),Z3999⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u84 Z894 84),Z1869,(R Z2722 u181 181)⟩,⟨⟨(R u71 Z320 71),Z4106,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u94 Z1111 94),(R u121 (R u106 Z2100 106) 121),(R u57 Z2923 57)⟩,⟨Z512,(R u94 Z1319 94),(R u14 Z2333 14),Z3351⟩,⟨(R u7 Z723 7),(R Z1605 u93 93),(R u57 Z2503 57),Z3904⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4042,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z938 u20 20),(R u101 Z1901 101),Z2771⟩,⟨⟨(R u7 Z344 7),Z4130,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u71 Z1165 71),(R (R u106 Z2168 106) u122 122),(R u57 Z3110 57)⟩,⟨Z545,(R Z1388 u92 92),Z2385,Z3501⟩,⟨Z768,(R u37 (R u1 Z1677 1) 37),(R (R Z2566 u58 58) u178 178),Z3923⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4063 u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1009 84),(R u101 Z1939 101),Z2797⟩,⟨⟨(R u1 Z405 1),Z4167,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u120 Z1217 120),(R Z2222 u123 123),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z587,(R u94 Z1544 94),Z2418,Z3665⟩,⟨Z803,Z1754,(R (R Z2619 u59 59) u179 179),Z3945⟩⟩,⟨⟨⟨Z189,Z4083,Z189,Z189⟩,(R Z1072 u69 69),Z2029,Z2847⟩,⟨(R Z464 u42 42),(R u57 Z1251 57),(R u37 Z2285 37),Z3257⟩,⟨(R u14 Z659 14),Z1566,Z2468,Z3813⟩,⟨(R u65 Z851 65),(R (R Z1839 u44 44) u164 164),(R u120 Z2674 120),Z4003⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4027,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z902 84),(R u37 Z1879 37),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z328 71),Z4112,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1125,(R u106 Z2144 106),(R u57 Z2927 57)⟩,⟨Z520,Z1341,(R u14 Z2345 14),Z3382⟩,⟨(R u71 Z739 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2525 121),(R Z3908 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4048,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u84 Z947 84),(R u37 Z1907 37),(R u120 Z2780 120)⟩,⟨⟨(R u71 Z366 71),Z4142,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1172 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u57 Z3117 57)⟩,⟨(R (R Z567 u28 28) u140 140),(R (R Z1392 u92 92) u123 123),Z2392,Z3524⟩,⟨(R u14 Z772 14),(R u101 (R u65 Z1703 65) 101),(R Z2588 u122 122),Z3927⟩⟩,⟨⟨⟨Z159,Z4067,Z159,Z159⟩,(R u84 Z1019 84),Z1958,Z2806⟩,⟨(R u65 Z421 65),(R u120 Z1224 120),Z2254,(R u94 Z3204 94)⟩,⟨(R Z595 u92 92),Z1553,Z2432,Z3690⟩,⟨(R Z808 u78 78),Z1761,Z2632,Z3949⟩⟩,⟨⟨⟨Z285,Z4089,Z285,Z285⟩,Z1076,(R u120 Z2051 120),(R u120 Z2888 120)⟩,⟨Z480,(R u121 Z1270 121),(R u101 Z2304 101),(R (R Z3262 u123 123) u128 128)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1574,Z2479,Z3822⟩,⟨Z859,Z1845,(R u120 (R u84 Z2680 84) 120),Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4033,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z906 84),(R u101 Z1889 101),(R u101 Z2745 101)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4118,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u7 Z1137 7),(R u106 Z2152 106),(R u121 Z2940 121)⟩,⟨Z526,(R (R (R Z1363 u28 28) u59 59) u155 155),(R u106 Z2361 106),Z3388⟩,⟨(R u71 Z748 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2541,Z3912⟩⟩,⟨⟨⟨Z87,(R Z4052 u93 93),Z87,Z87⟩,Z958,(R u37 Z1913 37),Z2786⟩,⟨⟨(R u71 Z370 71),Z4148,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1182,Z2201,(R u121 Z3132 121)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),(R (R Z1469 u30 30) u157 157),Z2404,Z3551⟩,⟨Z776,Z1725,(R Z2593 u122 122),Z3935⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4072,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1023,(R u37 (R u7 Z1974 7) 37),(R Z2830 u56 56)⟩,⟨Z440,(R u120 Z1228 120),(R u106 Z2262 106),Z3231⟩,⟨Z599,Z1557,(R (R Z2457 u44 44) u176 176),Z3703⟩,⟨(R u1 Z821 1),Z1788,(R Z2644 u123 123),Z3954⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4093,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1082,(R u120 Z2057 120),(R u120 Z2897 120)⟩,⟨(R Z487 u78 78),(R Z1282 u93 93),(R u101 Z2313 101),Z3319⟩,⟨(R u7 Z707 7),Z1585,(R Z2485 u128 128),Z3854⟩,⟨Z873,Z1851,(R u84 Z2689 84),Z4012⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
