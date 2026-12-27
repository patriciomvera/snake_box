import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2295883 : Store4 := (node (node (node (node (node (lf 155653) (lf 26940786663461) (lf 1744981) (lf 3211559)) (node (lf 5435957257) (lf 35737416572945) (lf 12839366271999406604316) (lf 12482723847)) (node (lf 119307280507017) (lf 12953559197) (lf 136904835915945) (lf 11274936360)) (node (lf 87045020344130017658339344) (lf 40136872591368) (lf 8255135803) (lf 109964048269376))) (node (node (lf 188423) (lf 1400875) (lf 531476438915366934) (lf 3211591)) (node (lf 1812127763) (lf 7084346957107568115856) (lf 53332690034719) (lf 15436144742)) (node (lf 119859250970779) (lf 106115691405487) (lf 1941739) (lf 13892943916)) (node (lf 2617548835) (lf 12175328519692063703106) (lf 2089209) (lf 1966147))) (node (node (lf 92919001391241) (lf 26941055082509) (lf 119311441666201) (lf 3277139)) (node (lf 29139004465157) (lf 12617949332) (lf 53332555735073) (lf 13892780056)) (node (lf 4228128799) (lf 35738289045536) (lf 69826438324271) (lf 117659824472116)) (node (lf 29140078338083) (lf 3984911095072614285324) (lf 3162371) (lf 15435874383))) (node (node (lf 647199) (lf 4228243495) (lf 6376087635) (lf 3309935)) (node (lf 10256777031044682629126) (lf 4501284809600976371738) (lf 1892455) (lf 10469629980)) (node (lf 1318945) (lf 13691846853) (lf 1007667) (lf 1966262)) (node (lf 94569275629730) (lf 1712209) (lf 3162383) (lf 16107880534)))) (node (node (node (lf 1335431) (lf 26391030841380) (lf 50583239802948) (lf 3326247)) (node (lf 2951695242168969035784) (lf 106114751783085) (lf 121510733455517) (lf 1105987)) (node (lf 972861642219094152) (lf 12684992669) (lf 132506789159081) (lf 123156577386536)) (node (lf 106113677910169) (lf 128106595147913) (lf 2089087) (lf 117660629778496))) (node (node (lf 1237127) (lf 58827831861283) (lf 122060287959238) (lf 3162443)) (node (lf 15944596496403) (lf 3959840803) (lf 69825364451415) (lf 17046683655)) (node (lf 51129505521685) (lf 105015911309487) (lf 1941613) (lf 126455380754476)) (node (lf 3422904355) (lf 1925327) (lf 17114800353) (lf 117661166649416))) (node (node (lf 900803498022609030) (lf 486415151055323172) (lf 136903762026697) (lf 3244381)) (node (lf 83418980732527781374738436) (lf 104465886920854) (lf 53332488618016) (lf 126454038577176)) (node (lf 4228112407) (lf 869299194305052832) (lf 140203907735783) (lf 136351522422836)) (node (lf 3020234789) (lf 13758931085) (lf 3252619) (lf 16643981391))) (node (node (lf 1695889) (lf 12819243183) (lf 14967087323) (lf 10200743943)) (node (lf 963857191877664902) (lf 106115557187757) (lf 64878098825254) (lf 123155772080156)) (node (lf 53328528793625) (lf 98530627489893313900199942) (lf 8121147495) (lf 12482797626)) (node (lf 56628003282983) (lf 12396644407632502259728) (lf 3293455) (lf 16107962464)))) (node (node (node (lf 2483101701) (lf 128104447402121) (lf 120960776315076) (lf 3244337)) (node (lf 11879587985) (lf 106114751766697) (lf 15101304989) (lf 1695879)) (node (lf 32437673631771) (lf 69823350956091) (lf 1080992019110232232) (lf 139649252048936)) (node (lf 123705863938201) (lf 8560262138234951729288) (lf 572024230805094494) (lf 136352327729216))) (node (node (lf 22541666164741) (lf 102816082665643) (lf 122060220711062) (lf 3293515)) (node (lf 46731190509587) (lf 3557179428) (lf 140202833862871) (lf 94568200896536)) (node (lf 414348759850450956) (lf 140200551833759) (lf 16175177963) (lf 12215287860)) (node (lf 1351843) (lf 6241787981) (lf 2040001) (lf 136352864600136))) (node (node (lf 42334217805837) (lf 8707709974640019669132) (lf 136903761928345) (lf 3318163)) (node (lf 117110136348821) (lf 104465886920854) (lf 1892515) (lf 92369446043676)) (node (lf 12819112095) (lf 1613893) (lf 16175177905) (lf 1491011)) (node (lf 29140078338053) (lf 663631) (lf 3326211) (lf 117661971955796))) (node (node (lf 927837191354318982) (lf 16040452263) (lf 1810525) (lf 11274616839)) (node (lf 17593863946260) (lf 103916399599773) (lf 15638257831) (lf 139648446742556)) (node (lf 53328528777241) (lf 1035941177416278150) (lf 7986798679) (lf 116560715481146)) (node (lf 100616656707747) (lf 132506252353681) (lf 3227927) (lf 136354877866086)))) (node (node (node (lf 2483200005) (lf 8560081976655523119240) (lf 120960574849172) (lf 3350935)) (node (lf 1543675923) (lf 132503030833297) (lf 14832738461) (lf 14362402902)) (node (lf 10404369013426501148690) (lf 69823216705567) (lf 8255283307) (lf 105564659515436)) (node (lf 8265006124671624773784) (lf 745549) (lf 572022031244836926) (lf 14227767363))) (node (node (lf 40134926016521) (lf 129205167055019) (lf 119311441764505) (lf 3244369)) (node (lf 46731190542357) (lf 3557064724) (lf 9371950412022486253726) (lf 105563317338136)) (node (lf 8117414157133615939732) (lf 35738289045536) (lf 15906480301) (lf 109963242962996)) (node (lf 1351717) (lf 7315497029) (lf 16712081633) (lf 14362001487))) (node (node (lf 112711552966797) (lf 4228259887) (lf 6376104027) (lf 3309933)) (node (lf 1237015) (lf 549473243359494186) (lf 884772) (lf 102265050841116)) (node (lf 14966579355) (lf 5704884293) (lf 1007735) (lf 14228570196)) (node (lf 95119098552483) (lf 1712335) (lf 3227913) (lf 136353669906516))) (node (node (lf 3288473613) (lf 35737416622121) (lf 53332555767885) (lf 12080021511)) (node (lf 88520954929301) (lf 106115557138589) (lf 136905372803303) (lf 102265856147496)) (node (lf 35736342700049) (lf 40136939708425) (lf 8523833451) (lf 16107651130)) (node (lf 127005875298467) (lf 6107619411) (lf 3244315) (lf 139654620758136))))) (node (node (node (node (lf 286739) (lf 26940786663433) (lf 51132995625029) (lf 3227943)) (node (lf 3288604689) (lf 11215841098488869093392) (lf 12839352759550854397980) (lf 12483354682)) (node (lf 720660063086346376) (lf 103915996946589) (lf 128108608430249) (lf 13892911144)) (node (lf 87046200935750735069642768) (lf 43985364631560) (lf 1941693) (lf 12885549120))) (node (node (lf 319495) (lf 32438613270563) (lf 531472590289027094) (lf 3227975)) (node (lf 3422740499) (lf 3959857203) (lf 69825498701911) (lf 1966087)) (node (lf 1286173) (lf 106115691405471) (lf 15906726059) (lf 116559775957036)) (node (lf 2885984291) (lf 1695949) (lf 2089201) (lf 17046683715))) (node (node (lf 110511187435657) (lf 59926672416805) (lf 136903762043033) (lf 3293523)) (node (lf 46731190509573) (lf 12148048020) (lf 53332622934096) (lf 116558433779736)) (node (lf 6375612447) (lf 4362469408) (lf 69826438291503) (lf 123157382692916)) (node (lf 3020202019) (lf 14027432133) (lf 3187075) (lf 15436734566))) (node (node (lf 9961593105864873607174) (lf 7449468967) (lf 8255168603) (lf 3252619)) (node (lf 100615985504407) (lf 104466222637226) (lf 61029808136231) (lf 13892812828)) (node (lf 35736342749213) (lf 14228750533) (lf 679987) (lf 16644489336)) (node (lf 98967590576290) (lf 53331750395977) (lf 3211535) (lf 136353804124246)))) (node (node (node (lf 1327238) (lf 22542538801160) (lf 50583239802900) (lf 3195179)) (node (lf 9731940489) (lf 132503030849709) (lf 14832853149) (lf 13422362631)) (node (lf 972865490711134344) (lf 1564735) (lf 136904835670185) (lf 126455112319016)) (node (lf 123705863954585) (lf 128107668906121) (lf 69827243663455) (lf 123158187999296))) (node (node (lf 1368199) (lf 10994736874783114616866) (lf 999917878962077846) (lf 3195211)) (node (lf 29138736029715) (lf 3959840787) (lf 69825364418591) (lf 17046757502)) (node (lf 144131132739452940) (lf 105015911309471) (lf 7315742765) (lf 16107536428)) (node (lf 225203073663139875) (lf 1925339) (lf 17114734785) (lf 123158724870216))) (node (node (lf 900812294115631238) (lf 486413501586505740) (lf 119311307448473) (lf 3277149)) (node (lf 99516339658901) (lf 12752183462) (lf 15101321437) (lf 16107372568)) (node (lf 6375596055) (lf 565315) (lf 9372026984762365821102) (lf 139650057355316)) (node (lf 29139809902597) (lf 15906611405) (lf 3260675) (lf 16644694136))) (node (node (lf 1433759) (lf 16040468655) (lf 14832853147) (lf 10201653272)) (node (lf 1253401) (lf 12953559227) (lf 531485236082032678) (lf 126454307012636)) (node (lf 53330676293663) (lf 98531217785703672605851654) (lf 8121147479) (lf 109963645616186)) (node (lf 10846892702916925472774) (lf 132506252353737) (lf 3326223) (lf 136354475212896)))) (node (node (node (lf 4630585349) (lf 128104447385737) (lf 990910679573102740) (lf 3309873)) (node (lf 14027071633) (lf 97318390276241) (lf 14832804045) (lf 14227767303)) (node (lf 32437539397651) (lf 69823350956079) (lf 1117020816129196200) (lf 98967589650476)) (node (lf 106113677893777) (lf 8560262142083443769480) (lf 572024230805094462) (lf 139650862661696))) (node (node (lf 40134925950981) (lf 102815948431523) (lf 123709622509781) (lf 3342667)) (node (lf 46732801122323) (lf 3557179412) (lf 140202699612375) (lf 98966247473176)) (node (lf 88521223397525) (lf 9371810785588751483038) (lf 15906726061) (lf 102266661453876)) (node (lf 11476983971) (lf 7315529805) (lf 1974497) (lf 139651399532616))) (node (node (lf 9887797112474236461060) (lf 1433647) (lf 9150593986187843240136) (lf 3342687)) (node (lf 98966516727957) (lf 104465886920854) (lf 1925283) (lf 94568469331996)) (node (lf 14966595743) (lf 5167980613) (lf 16175145169) (lf 13423263816)) (node (lf 3557138469) (lf 647239) (lf 3350935) (lf 123159530176596))) (node (node (lf 1187857) (lf 16040583343) (lf 53332555817045) (lf 11275395112)) (node (lf 13745371906056) (lf 12685107373) (lf 128108608413863) (lf 94569274638376)) (node (lf 35736342732817) (lf 1035945575865442438) (lf 2039929) (lf 117660227125306)) (node (lf 100617059377319) (lf 5839167571) (lf 3277079) (lf 139653412798566)))) (node (node (node (lf 4630683653) (lf 1044928033423917192) (lf 1761367) (lf 3178821)) (node (lf 1812111379) (lf 106114751733905) (lf 1826911) (lf 15033171975)) (node (lf 102815008792731) (lf 11732417495893935505438) (lf 7315742763) (lf 11543273516)) (node (lf 8265006124671624773776) (lf 876621) (lf 17114718399) (lf 14362001475))) (node (node (lf 40134926082057) (lf 129205167022243) (lf 136904298930391) (lf 3342673)) (node (lf 29138736029701) (lf 103915996881045) (lf 1843297) (lf 10201096216)) (node (lf 8117414157133615890572) (lf 4362584112) (lf 1080994218401956012) (lf 12080242740)) (node (lf 24741763391523) (lf 7315628109) (lf 16712081601) (lf 14362992726))) (node (node (lf 112161730035853) (lf 7449485359) (lf 6241869907) (lf 3211631)) (node (lf 17044108140563) (lf 549473243359494170) (lf 557092) (lf 105563585773596)) (node (lf 12819095703) (lf 5704818693) (lf 974931) (lf 14362787926)) (node (lf 99517145063587) (lf 1695943) (lf 3326217) (lf 139652204838996))) (node (node (lf 5435957261) (lf 35737416605737) (lf 53332555767837) (lf 12080701492)) (node (lf 84122774184073) (lf 12953559221) (lf 132506789404873) (lf 105564391079976)) (node (lf 53328528744465) (lf 44535120453641) (lf 8523833435) (lf 136351925076026)) (node (lf 127005875364007) (lf 5839151123) (lf 3277083) (lf 127005875364007))))) (node (node (node (node (lf 548899) (lf 26940786647049) (lf 46734814781461) (lf 3260711)) (node (lf 5436088337) (lf 11215908654132681342992) (lf 15101305051) (lf 12885426183)) (node (lf 7969714099905612644488) (lf 12685058221) (lf 136905372803273) (lf 116559507521576)) (node (lf 88521357631641) (lf 43985364615176) (lf 1810621) (lf 13893107776))) (node (node (lf 581639) (lf 58826892337187) (lf 531476438915268630) (lf 3260743)) (node (lf 5570224147) (lf 3557187619) (lf 53332690001951) (lf 1966215)) (node (lf 18143888236565) (lf 106115691372719) (lf 16040943787) (lf 117659287601196)) (node (lf 2886000675) (lf 1794253) (lf 2089185) (lf 13893173320))) (node (node (lf 110512261177481) (lf 59926403915789) (lf 123709622493385) (lf 3178845)) (node (lf 46732801187861) (lf 103366241058964) (lf 53332622934048) (lf 117657945423896)) (node (lf 2080595991) (lf 12953575613) (lf 13503516619794991923246) (lf 126455917625396)) (node (lf 3557072931) (lf 14832738501) (lf 3195139) (lf 1966159))) (node (node (lf 1302673) (lf 7449600047) (lf 6376087579) (lf 3187075)) (node (lf 118209782161559) (lf 104466222637210) (lf 64878568857670) (lf 116558702215196)) (node (lf 53328528793629) (lf 1630279) (lf 67078128812082) (lf 17047142526)) (node (lf 1368103) (lf 53331750363153) (lf 3244303) (lf 139652339056726)))) (node (node (node (lf 872488965) (lf 26391030824968) (lf 46734747664404) (lf 3309867)) (node (lf 10805715081) (lf 106114751783081) (lf 15101305045) (lf 13422878792)) (node (lf 972865490711117960) (lf 35738356244527) (lf 1117024664621465800) (lf 16107503656)) (node (lf 88521223381137) (lf 7969930299079227113608) (lf 69827243663423) (lf 126456722931776))) (node (node (lf 1630343) (lf 10994736881380318609451) (lf 122060287959190) (lf 3244363)) (node (lf 46730922074131) (lf 1482805) (lf 105784551419033653416149022) (lf 85772107743256)) (node (lf 414348759850500116) (lf 140200551866551) (lf 7315497005) (lf 136350985551916)) (node (lf 11208532131) (lf 128657491869900) (lf 2040049) (lf 126457259802696))) (node (node (lf 1155085) (lf 486415151055273996) (lf 136903762026649) (lf 3211615)) (node (lf 117108525703317) (lf 12752183446) (lf 8302034753247350751392) (lf 136349643374616)) (node (lf 6375858207) (lf 581699) (lf 16175194289) (lf 12483739706)) (node (lf 3557105701) (lf 14832738445) (lf 3285391) (lf 17046683727))) (node (node (lf 1695903) (lf 11745452199) (lf 14967070875) (lf 10469212167)) (node (lf 18143619751945) (lf 103916399665309) (lf 531485236082032678) (lf 16107405340)) (node (lf 18143888220177) (lf 127008023060679) (lf 8523800679) (lf 12482895930)) (node (lf 10847144907794660253702) (lf 123709085524113) (lf 3178773) (lf 139653010145376)))) (node (node (node (lf 1409392645) (lf 792726454291169416) (lf 120960776315028) (lf 3244351)) (node (lf 14027202705) (lf 132503030833321) (lf 121510330736797) (lf 14228185172)) (node (lf 50031738724379) (lf 69823350956063) (lf 1925227) (lf 12215222316)) (node (lf 106113677861009) (lf 8560262142083443753096) (lf 572024230804963390) (lf 13422362691))) (node (node (lf 22541666230281) (lf 129204227498147) (lf 119311441764553) (lf 3178833)) (node (lf 15944596496389) (lf 29140413874196) (lf 9371954918371161129118) (lf 12215058456)) (node (lf 121506572181645) (lf 1581121) (lf 16175177933) (lf 105565196386356)) (node (lf 1368227) (lf 5436448781) (lf 1974465) (lf 14227767375))) (node (node (lf 9887797121270329483268) (lf 3288719403) (lf 9150593986187843141784) (lf 3178861)) (node (lf 116558702772373) (lf 1531963) (lf 15705358498) (lf 98966515908636)) (node (lf 10671579287) (lf 5704851525) (lf 16175145137) (lf 1491023)) (node (lf 3020201989) (lf 778319) (lf 3178761) (lf 126458065109076))) (node (node (lf 1140957193) (lf 1450033) (lf 53332555816989) (lf 11543085063)) (node (lf 17593863946248) (lf 12685107357) (lf 15503777959) (lf 98967321215016)) (node (lf 53328528777233) (lf 1646665) (lf 16712016089) (lf 123157785346106)) (node (lf 127005875314855) (lf 6107603027) (lf 3326231) (lf 16644964472)))) (node (node (node (lf 4630814725) (lf 1044931881915957384) (lf 52232641470487) (lf 3227973)) (node (lf 3422724115) (lf 132504104607913) (lf 53332690034775) (lf 15033491552)) (node (lf 120409073885339) (lf 11732696719070832476190) (lf 8255299691) (lf 109962706092076)) (node (lf 8265006124671490523280) (lf 745539) (lf 17114587327) (lf 15033172035))) (node (node (lf 79791760533807327459983364) (lf 1053937981860438178) (lf 123709622509721) (lf 3195219)) (node (lf 46730922074117) (lf 103366241058964) (lf 53332690051153) (lf 109961363914776)) (node (lf 2214846491) (lf 4362584096) (lf 1957999) (lf 13893009460)) (node (lf 29139809902627) (lf 6241755149) (lf 16711950529) (lf 15033172047))) (node (node (lf 253969) (lf 4228243499) (lf 8255152219) (lf 3244399)) (node (lf 47830433718291) (lf 549473243359428634) (lf 7248314404) (lf 10469531676)) (node (lf 14966579351) (lf 97926090784102505085681668) (lf 974899) (lf 15033876576)) (node (lf 99517413499043) (lf 1827023) (lf 3178765) (lf 123159664394326))) (node (node (lf 2214731785) (lf 26941055115281) (lf 53332555702301) (lf 1490951)) (node (lf 119307280507029) (lf 106115557073053) (lf 132506789404841) (lf 11274838056)) (node (lf 53330676293657) (lf 44535120437257) (lf 8523833403) (lf 139650460008506)) (node (lf 8486285992611741450374) (lf 6107586579) (lf 3178785) (lf 8486285992611741450374))))) (node (node (node (node (lf 9518817198302440767492) (lf 216195324652584968) (lf 51132995510293) (lf 3309863)) (node (lf 5436219409) (lf 97318524526761) (lf 14832853205) (lf 12886007872)) (node (lf 972865490711134356) (lf 12685058205) (lf 136905372803241) (lf 117659019165736)) (node (lf 106113677910173) (lf 110514274869385) (lf 15839494332) (lf 116561118134336))) (node (node (lf 1122439) (lf 58827831877675) (lf 119311441649815) (lf 3342663)) (node (lf 1220629) (lf 3557187603) (lf 69825498701855) (lf 16644104312)) (node (lf 18143888187405) (lf 106115691372703) (lf 1925291) (lf 123156845821996)) (node (lf 3422871587) (lf 1794255) (lf 2089153) (lf 116561655005256))) (node (node (lf 110512261243017) (lf 216197523944275980) (lf 123709622493337) (lf 3195229)) (node (lf 46732801122309) (lf 105015642742935) (lf 53332622835744) (lf 123155503644696)) (node (lf 4228112411) (lf 12953575601) (lf 13503584176538449985582) (lf 16107601972)) (node (lf 29140078370853) (lf 15906480325) (lf 3227907) (lf 1966287))) (node (node (lf 1433745) (lf 11879702699) (lf 4501428942933745877018) (lf 3219847)) (node (lf 118209782210711) (lf 103366643761306) (lf 64878568857638) (lf 117658213859356)) (node (lf 35736342749209) (lf 56630687899719) (lf 8523817079) (lf 105565599039546)) (node (lf 56627600613411) (lf 12396576851988690042896) (lf 3260687) (lf 126458870415456)))) (node (node (node (lf 1409359877) (lf 92919941079177) (lf 50583239688212) (lf 3178801)) (node (lf 14026940553) (lf 132503030849705) (lf 15101305037) (lf 1695751)) (node (lf 1269787) (lf 35738356244511) (lf 1117024664621465768) (lf 136350717116456)) (node (lf 106113677893785) (lf 8560226109437932765320) (lf 69826438225983) (lf 16107700288))) (node (node (lf 1122313) (lf 10994736881380318601250) (lf 118761685827734) (lf 3260747)) (node (lf 29139004465171) (lf 29140480991253) (lf 105785658223678075989245982) (lf 92369177608216)) (node (lf 414348759850500108) (lf 140200551833775) (lf 1639370194860736556) (lf 139649520484396)) (node (lf 11476967587) (lf 5436448837) (lf 2040033) (lf 16107765832))) (node (node (lf 24740957888517) (lf 8707709976289488486564) (lf 123709622395033) (lf 3277151)) (node (lf 117110136316053) (lf 12282282134) (lf 1925351) (lf 139648178307096)) (node (lf 10805829783) (lf 680003) (lf 16175177961) (lf 12886392896)) (node (lf 2751766533) (lf 1695823) (lf 3293443) (lf 17047347326))) (node (node (lf 1695919) (lf 12819226791) (lf 122060556427418) (lf 10470088732)) (node (lf 144128933447761928) (lf 12685107381) (lf 15638257863) (lf 136349911810076)) (node (lf 35736342732825) (lf 963883583378350214) (lf 8523800663) (lf 13893058618)) (node (lf 10847144907794593103878) (lf 132505178546321) (lf 3211543) (lf 16108011622)))) (node (node (node (lf 4630618117) (lf 1044931881915957412) (lf 118761551593620) (lf 3277119)) (node (lf 7674638256168252833928) (lf 106114751766673) (lf 14832803997) (lf 14362001415)) (node (lf 10404368998033204142098) (lf 69823216705583) (lf 7449976939) (lf 102266124582956)) (node (lf 123705863905425) (lf 630851) (lf 572024230268092478) (lf 1695811))) (node (node (lf 40133852274697) (lf 129205167038635) (lf 136903762043093) (lf 3211601)) (node (lf 29139004497941) (lf 29140413874196) (lf 9371954918370892693662) (lf 102264782405656)) (node (lf 6936696433977169445004) (lf 35738356162593) (lf 16175177901) (lf 12080144436)) (node (lf 1400995) (lf 6241755205) (lf 1843393) (lf 14228774996))) (node (node (lf 95118293082253) (lf 3288719399) (lf 1794139) (lf 3244397)) (node (lf 116560313417877) (lf 67624193450011) (lf 884804) (lf 12215091228)) (node (lf 12819095707) (lf 4899512325) (lf 8892402629997261095088) (lf 1695926)) (node (lf 3557072901) (lf 909391) (lf 3211529) (lf 16107864148))) (node (node (lf 2214731789) (lf 35737416622125) (lf 51133398294557) (lf 11543830572)) (node (lf 17593863929864) (lf 106115557138605) (lf 1071984270166769830) (lf 12215189544)) (node (lf 53330676293661) (lf 44535120453701) (lf 16712007896) (lf 126456320278586)) (node (lf 100617059360931) (lf 5704933395) (lf 3195163) (lf 17047617662)))) (node (node (node (lf 73735) (lf 1044931881915941000) (lf 531476438915366982) (lf 3342661)) (node (lf 5570207763) (lf 132503030800529) (lf 69825498701915) (lf 15435874311)) (node (lf 119857371906203) (lf 106115691405495) (lf 7449960491) (lf 11543371820)) (node (lf 1335331) (lf 876635) (lf 140203706269886) (lf 15435874371))) (node (node (lf 79791760605864921497911300) (lf 1417261) (lf 136903762043081) (lf 3227987)) (node (lf 46732801155093) (lf 12617949348) (lf 53332690051105) (lf 10201194520)) (node (lf 2214846487) (lf 35738289045536) (lf 69826438324327) (lf 116560312827956)) (node (lf 2751766563) (lf 7315496973) (lf 1144050660901912768) (lf 15034081376))) (node (node (lf 385055) (lf 7449468971) (lf 6241869851) (lf 3285391)) (node (lf 10256524826167014998022) (lf 549471593488007194) (lf 7248314404) (lf 109961632350236)) (node (lf 14966841503) (lf 117111747322053) (lf 1007699) (lf 15436529766)) (node (lf 99517413531813) (lf 1958095) (lf 3195149) (lf 126458199326806))) (node (node (lf 3288473609) (lf 35737416605713) (lf 51132995575837) (lf 1491079)) (node (lf 119307817394327) (lf 12953559213) (lf 136904835915977) (lf 109962437656616)) (node (lf 53330676293649) (lf 43985364631620) (lf 8255266875) (lf 12885450816)) (node (lf 1384489) (lf 102157552558725185994768402) (lf 3244321) (lf 1384489))))))
set_option maxRecDepth 524288 in
private def p2295883 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd761a5835c807f007c01f403d803e00f21b5c02506d50da6012836887d30f441f440e1804203822cfc32d0b3d012e013804a8093009c02440e9805203a20fec02b03f912d61ee84b48a970f7c2a544b987ba12e225bc3dd096d05661ee81588bcf179c03148d7800e235c2f745ed8bda0c6a4d4c0bf102117162e2800690ef0d541c04091812221da4d3c8110ecd0a2e14c828b00e1269634381b100150fbe02183ee8b8f045c00385c70bf1268e1f684cc8c570e842a2862b0cce196a4d0c49b085110ae072842a933f01c44cec02900560b224cdc1cd0d5d266605f82b2932f07e400545498a9213da4cac0bf1251231e17888c6932706e426c4991895612a4421498f880a10224c4c98900c526362618377083d262e03181811313178433285fc930f00bc08245ed8bda018a2f3c65f0bcd26162b38764903b1dd43be84a30ee50fbe1f7881c9307073426c4981805e0e4a4bfc2f112fb08dc1714405880a136a4bac6a100150f361e6897491f3159c47c497b81b21082193c0d905a10c96193832500e125e6015802d09ed21b614d886c92ef21f41654331865e0cc403849758082025a4b9c33112c925c60e984d892df0d944b6c3f3084525ae16689698052002a4b3c2cb03e601c44b2c0e30599258e0fa82d092c303944afc1f5059d25762ae82b292b703644acc49b0859255e14f8045043925561fc849d083d254e02b818d0275170633285c1000d1876331861c92a3011c10e494f81b2108a2ecc6630bb125360628927924e0aca4a5c497083118ce31983a0929307941694947839a08324a2c4351145250e40c877c9283245c13d872e927f121c237493d87ca0e0a43ac2cf059a09bc43a493b8a4a155a49cc6ab111124de05380f6926b0c2c1694933816e03da498c0bf01ed24be1aa840c925b157c205492b86aa135a494c2b5124f158c2054925893610c2491c1f110810a5e1b384e885130a5c14480708bc7178c031492184f60d0a48fc0cf0581247606882c092370f9c03186350cca178248cc1f50595245e0bb8342922b0fcc2054913817223f2316c62d074124460b7833c921f00ec106490d87e61022485c0e5085d24260be80f0920f0314482c47b1201240e1aa886892030d5420748ff86160b2a47ec17111f700ec07b48f98ad21fca47bc0e5059923d605f840c8c5f07c416545cd8742173431748f3859e23c606c80f091df0bcc11b825091db0a8c40f482583162092475c0e5059d23a6243841891cf02fc15c48e5863e0b92471c46b023d185e031831d0bdb179c32f86168193001c06485c10cca17b2470c16106790a3e147807091bf19bc46ec4d10015236e29888d98a6a0eb2314c0e50859170e2e186290741235e33385c4833b0dcc281836e83330664032819c82b3056423684b491ab0fcc21045998566158c20645978b3215642cb48d38afa0b62468c55d0ac21652467c1cd0e9123363eb85b30fa509c6138826b0439203e40782c4919708cc17148c98a7e1642463c8bd00e2231608d832b05c922f611888bc918711c420c48c18a52161a45fc62b074122f619482e2856f0a8c15b48bb882a1cfa45cc23305cd22de06688a2911b0cac166432388962232190c321064522d625185949167032c160451b83e6093619482c8845f091c126851b045d22c603f8342906319ac41848af86160b32456c509115708740d6821e91530c7c16648a785ea0b92452c32d0599228e24b84149143134c1d6489f889e0644085489d86160b9244dc30503ba0b1244cc1dd10b9225e0da800a912b0a5410f489386620b32448c1f50435223e0ef885c911b113c22087d310d21f72312c5f30cbe1892445c4d10a19222640282c2910f0db4217488588f604c2441c21d108a087a440c4490aed21fe0f8821490fb07c40054323864601c243dc02b001521be0f9886e90f307c4164487784d221d60a8807090e7002c438c1f1059d21be19282c890db0a3403841e3843e08740d681e290d7076c15f43c38a1615da1c8c39307220f0c1b1486987e610322fbc6670bed1a96352800a90cf1a1c40248658d4e002a148c86505220a543c748658e320a7439548638cf6002a33bc6770015218623d840e8c17199c305485f85ee0afa42ec305057d216e1f5839290b3114422587d890af1a543db807090ab1a1c00548538d1a2012428c6830015213e2d2878a909b114422087e28c0b197c302484b801606c416243c5878a0d82424c00b108f06c415f4845835a002a421c0630742178c333862a90830b2c167815b01d120fe1a88416907b123420a483b889a15da41cc0cf106f0bec160483588f605dc26248338b0a0b02418c805057d13c618584f1059520be08e846e905b128c262482b84f620a60b78342904f125c2c34825832e01c21e6c3cd00b5208e031803f0bc219942ea482183ca139a2f5c6270ba7018c2e985ea903f071c158481d80ae025a40dc1d3056120661518817839a0ac240ac3f30ac9204e0be833c90230a8c159480f83ba002a089c177067904462b182d8809f04c4096804f02260444406c00700c6171433385e28b93001c2e3c5c90b8d202e15182b09013001c1d085c70cc618b22e8c0070ba61742403c06305061784332860e900b076c005480389fa07d410e480186aa10223ffc1af00151ff6245849907591fee23a849d0989) (q (ReplayFast.packedGroup 6 0x15922a0ca6f02fa15042fbc279061a0d022a0c17d0a8a03dc01888fb121228842a0454587a20f54263454182fa28dc53b85e10bc6179c2e786350c9e17cc2a28a4d0a8215fc31f454587e60fdc0704541946e29dc52683e7098e12bc2b280dd0552172218cc7cd0b4e1e0a079c5670afa294c510831914ee03cc18885950b2629b44888a63102a19142a18541149612b432685f70c7e29342b183f70a89293620583b70819292e53b83f310d2102c1db89eb8b9a192c240464594c617842f386450c9e12b41f9886908160edc2404815862229b418c8a2114c103ce07989d3022d03ce079811782221e2c2d9878e822316dc2da87e881e7159c53b8319144215f45298a3701e603c407b803102220c5c2c989f704be150408b82e10ac60aa4155840b0ba227aa08bca3714ee028407085ef0bee18fc08b847910c20a161d784c8822329dc2be8a530bc629e452985e70be6292c40a40f38ace15f407983170b2a164c25f825f0222102a079c56714ee0c64510857d14a6178c5268567063215f45298a210bce17cc2f185f70bc2183c0b88a3714ee15941f983f7022e038407980310b8a295c16f8223034a0a141044a7985520aac2e24815902a038253bc34f0696103252dca5b14f202fc53b4a79902229de3a58a758b461d1a539c167061e0cf2538c279061a0cea537ca6714d31e4c2d1878e94cf169c2da87f694b7296c53380bf0e61151608b8544863315f452a831901e1299e408873094b726e42b3857d14b60c4448889b50b2a26a433c87370daa1c4c1848a6d14d2029c05680bd027604e402b8a6f0b8a29c42538a6694e31cf433c867b0afa294c2f1825300e2055c0aa82cc94df067c4314a698ace0c44536857d0b2a29ac5344a6d850205e41a04a6b82ce052c0784a698ace26a433c8a6114cf1d0c532c5b30e8d298e1fa845908152986188857d14a605f45078909068209e42f385f301c2297e1558a4a94bb128c0704a5b93521cd452cc5b50e8d119e1fa8473093e119a52bc2a903460b7a46bc8d701c10c662be814b063129560a081430b29294e1eb83d50b2129462be84a70631293e2028564949b158c15482ab081a0d6c2e24a4b87ee15924dcc9b9149329143874a478e060eb2522c5ad0e19290e0dc89d894831bcc44c865e947f0c442ca4a3d83ae136a51dc311102528b60f282ca937326e43bd8a2d147528e651c83e694771b343ec89a90e9128de1fa847308150c6618c8594945b28b43c882fb057e06c44324a2d8ef61b343fa8a370e5a09ec5164a398bea18ea51bc305146b14dc2c34a338ade1f8a518c4d110c928be01780f6945b26d41a1831102fa1fe42d287ea937326e450e4a2b86222442514c0b7102128762d687d6937328744dc4a2781b20b3a50eca1d13cd109e21382ce944b1e141d64a238a52260a510c021003e03ca50fc1cd0571287605f85ad10221de250dc3090b0d039e073842e864f0794193495b92b603c250cc6990569285e0e382b8942b0c4c18a85ce94270f9c2e18634942306b40f04a0f8afa0c444f04a0d8a5226c2505c73d0759282616582cf02b603a2503c17d02de1ba2502c7570759280e0be8340937316c42d085ad0ef21e3c3fb83111371270616080a711f526e64e089b8940306b40fe49ff91821362073c0e7096a10a24fec0b913f711ec20549f984de07f24fbc57d13c127d618582cb03ca08224f9c17d068527c64f0875a93df0d4426d49ed88e627ae23c863293d30c4419d49e78b5a1b2a4f2c3e507c627524f1c1b910ba072435849e18ade22d24efc43f09fe15da4eec5cf0c460daa4edc1cd13b30d5426d49d7839a0ad24eac49f094e210a4e9c03502f603da4e8c2230355273e2d687e891b31c8446c872a939b071c10649cb87ee102a2a2c57d0b260b8412f851f00c619842a249c983ba0afa4e3c9590b29271636489c389a219aa4e0c747137f226435249bd8e86226434449bb913219ba115c0070c1a08aa4dcc9b50e5526de2688642936b09ec19d49b3913219924adc95b098926c60e484d8935f14a426c49ad839208324d5c79d0f7a1a6c40649658ba6194a45fc293050e267a174c1d903e20b3c16580e3065201c4020829304290a2618f82e9069225941444699854a0a9c2e443cb87960f1c20c46958ace23e40fc86628d1b07343684231846208cc30c80708d131a74005466b8cd6002a339c67f001519be34a800a8ccf1a6400546658cde002a331c6ab0015197e339800a8ca31a34005419d87b60672323c6910759190e016800a8c831a24005437387b60dca1b7c3db06dd0dc61ed83708c331a44005436b87a60daa1b4c3d306d10dae1a6836a86d30d341b446098c3218222fac6190be9176e30c85da87ff19441ff43a18ca20e82031c65100c5001e32880068b97197c2e546318cc618c2301c6630c0517c633185f08c47198c31145e58cce179231fc667117d171633385c48c7b199c32345df8cce177a2f0c6650bc10ffe32183fe8c6318fc1ff45e98c820ffa2f2c63d07fd0e8631883a080c717a403145e18bc2018a2e7c5e500c5001e2e780068b97172c003462b87ae18aa411c01f1045255e284895691df14cc47741ef804607ba0f5c02303d5037e01080de83db008c0f643ff869e0ffa2a3c3d70a8d0f9e1e883e68a8b0f5c2a244af87aa12ba256c3d50959) (ReplayFast.packedGroup 6 0x74c38b81cd0df2075c0e281b9070a0dd457d877b0d021da43b6856902d21dd445f86830d6e02dc0b782b306860a9c34c82570b8a17e42eb845f007e2c8c0a480ee917f2d3c19d4683808e11143b7868306161d3457f8215050e22fc4128b5096af05cc5ab4169969a073437c81d7038a06e41c286810ed21db40bb833d068605a435b804702ee2d5e1a182750ef2142410f416984b205dc05b816901ee01fc5914b5580fe185a5a8c0e30215053e086814f02112d2e0fa821d021a04240a7828e81231dbc3418b4b0e9a07d410e809102192d361c283750d021da415882b9054a0a9c06085c10c36100426d84d913df0ee41ae48c393de10421c2cb51070a1a043b482b10572136c15282a7014e031405b80c106a217243b886b70d021db45a6877502ee0cf44618b5384b213242628087029a173a5a8c385122e1dd415c84db014e031405b83510ee21adc5a6c447091a104a1c2c76b0d0607340e28b4d09c20dc45a48771070a2bec3bd89170eea15a4340876d06860cec0b1816f02e61adc223874d12161dcc1b384e509d209940f586030b9d0e1657d877b16921dc42b481d7038a1a043b48b51014e02bc05b80070d6e184c5a9808700fe0e141c1835106ce1dcc21c841696a72bec3bd856904ae2d025a8c25703ae0acc15386990bf218445a0845f80ba05cc03c812b0262117c08c4b4f8ad20cf40b1817304ae173c2e486991689095e12d825709cd2d360e686f903721ddc5a682750ef213f43a681f5042d2d360e686f906760c2c5a5c9190e992d2606283550b312d1e0e281d70d3217145a2c0af05652d060e68b40968707142e44b4183a60a0a0c9c4990a6a161a0c3c193030e01c2214c43508512cfe040807d098d2cf621b8576967709d410e4b39886e105259bc62d0342172256dcadb057d2cd629f884296670d9c2124b3182f603d2597c0ad017a1712596c0a90b912cae280857696530a0457b4b27894a12744214b2585720ac405d86989647178c2e785c50d3202ac1594b2186262c7e18a8842963b0d4420c4b1b86ce15c427448818a16220258ccaff059d2c5e28084f689d707942754b1587c6210a589c69914292c4621f83c2961f026406f4b0d885a0b3c137815f066513e627c857696170e942348aca9613029c20a451d8a3a1592583c0cf05852c161a884d6960707e41694b018a72161a57fc1f110a1014e2f085dd00a52bd62bc8af495fb0fcc20f4afb8b5a1de257cc0a301bd2bde0bf834295eb15ec4214a819502210a579c48708292bc613d833895df10842af89e095db128c2614aeb816e0ae2574c9db0ed52b9e0e982b895cb0f1c1b04ae38a660eb2570c5210a752b7e0be88fa95bb05c40784adb83b621421e2c3c508292b660b5833c95af042c084818d01ad2b56053816102192b4e21b842895a309b40d9823c851f0a7c147436986d2188e311862c959f073426d45eb89ce13940f485eb06d12b36066841495970d8420840b5806202d407b4ac98a5626c2563c56f09461642562c1dd10a92b0e0ee86a4822b0454233413f827e052c262413d861e04f419e46318c621592560c26304b6082209ec13d05b52afe12d862a94af295c26d4abd84f627ca55dc27906260cea55cc9c90cd5073e1ad81cf09b52ade0de85c4956b0e8432c4ab38d461e844214ab185022abe0bc8342955b1cbc18186f095570f441ea84c295530d3c1a58408954b264c162406180c22a9437c4aa786220cf2552c6af0e1a16d42d985a30df61c2451d8710954705e42e74aa18abe15fc2c08a4d0c652a6e0f484e680c30184361877115361f6c3eb88cd0b6a28ec3c34a9f8a522a1c26c4a9d8f6e0eb254dc5a30fad2a660e688e684fb09f41064a97944a14d43c7416d806a05b407b4a958a6e14e4549c7c707592a462b588d4951f00d41064a6381b20b32030c06114c62a32511ca230b0d2a363b38a8b8b6a1de2544c1bf09b12a1e0dc82be82d305a4541c14901e1298e35b876d0ed21a045318a830e6602fc52587790b661dd40be80f700622a1c50a869913ad2a1e07b803114960d0413c8205056a1a644688a6b0b9d2a0e35b8a83060a0c1c38b882b0db125261858948950b172450a4a838ef2161c294853713621c5a540c57b0b29292e01a8a4a94c71df42d1877880c301845318a7f8d7216d43654a7d835a0b2a531c0f306221b2c2d986c714f21ac429b811314361ab252dc2a305b527ae531840b137329344f540f38d9e168c365406194b6018405c80f30bee29ec11489b914f30c444da40f381e628ec53c4a7b814e0b0253cc0a7017229e2105c03b041529e64dc82c094db11cc2624a618042007c07a40f381e629ba52bc1b9058926e617d83070db503ce05380b902fa0d0c13d8229058a06e44ff4061937203cc030803513a616dc31b8a4b82f203da427c2810685018603085f68b6f169c2db87ec8c6f213c3c945f78a821fdc2d987ec8a83169418cc5a30fd10b861d883af081d08a618283070da5018617080610aba1564114816901e205240a282da85c30c640be8544845301842ad8a4d0ad628dc53782290d52168c351422982fa23ec2fb85e10bce18d432783e7095e131a030ca3714ee28842a0806102d223ec07880f70292052c06d81450062131c262847907ce18e431b85c90c7e0aa42bf822905c1205631985d10552))) (q (ReplayFast.packedGroup 6 0x158c158468f898606e43e38bf117de10842c384970f6e24a44868b0f075e263451c406d87520e9c1d187c717e21efc2d187cf079e2f0c2aa82f317de01b22ecc08710850f3e3cb868f079e0a8c528880b10220c442be82db00320cec19e809b04a90af65fe885c83df1efc5fd87cb0f8e2fc43908bff0e7a17640be86c107460e9c1d481770dc6032c18382bd037207ba2ecc7210f8e0e9c03783a907460d0c19e827b06161c0c2d187cf06222f0c17782e310d608f20f7cbfb0f961f1c5f88721074e0ea41d180eb0bb21e940f7827704fe168c3e784db09b20ee41aa852b0f6e033c3e1833d06222f0c540c2ef05811f0e347879713aa0f3c19b816b150107be1d383a907460cec1a1891702fe05ac371830703de2e4438141ef86161c8434783cf074e01bc1d483a303fe0824289826109c2168c03187cf0c0e29e40f78bc3033e08f417145d98d1e0f3c1ba84fb0a121f0c38184db04f60824106834303d2004c03e816b007a17642e74bff8f7e1e5c34783cf074e0ea41ee83a307be1d5c0e982b10572202c2b084d91786136c296852b0b3e006c3e786990c5a127c2ca8af7942a1a4613f8af6806700cc106423182fe174a036c69100da01a4118824e969b03445a64bfd83ba18625fdc7850b6a1f1a5fcc0cb16992fc62b38bf097ef06d40fe4bf58622044a5f7cbef074e18da5f9c6c101ca10c25f8c5a30f9d2fbe39085830a5213640dc81d3057e1cf25f6c27b038e09225f5c48b105d2fa65cb8ba700e1248e29f892297cf07343a24be58bfe060a5f1c1f9059522e62b787408a970c2c465426b84d6152a450caa901661712178c0bf0d9901660d882f1117208cc02c88a104a12b8e38681cd0e8d016645c8058914314e4571405980b222824f8c9f10eb912561af849508212f86221845106dd16a63a585a90e8524f601c893c97bf0d0c19e82b905620a0450a89cb81821a6245cc2f1023a22e2056c0ad13952f761b484e497b7074434c4bd98b2a09942c8466180c619825ebc2a310352f560db867297a706bc3394bd1823a0b92291c52305c52f3e04c80f4979b14c45024bcb81a210625e4c5e70be603825e3cb8b11b90bb606582ec94ef072c0de85c8931326240c149eb94ee27aa1b4c34d06d10ba600482e8902b0d2c40a464587aa19124f5c3d513d52d4e2a28b52969713f45a54b9b86962e6a4f2c3d513c92e662b78b98964f0f54593499187aa26424eac3d513a92ace2b884e486d30f541b440ef869603ba491c7c5156521d65c588748b03002449141158b0204524e8c2a913a1119e2bd846691b318dc46c46958d2a261254ac0cb0cd518de2998a948b6f16dc31b4bc58e420eb25e1c76f07592f063e583ac833b00b40ce4373805a0dca1b8c02d06e11dee57d877a977f06cc0fe4bbd814e0422007c00f01912ade15982b101822ada5ddc1dd0cc528f61ab8a3c97731f3c1d64bb790d6198a5daca310fe12ece0f8886486d3128c24f83689763121c24984cf148d2ebe014802d085d2eb62388586975707d4504436f805a0dba5d4c31f05952e9e0f9832905952e9617a858697472cf421b850106e22c2e5698b0b01cd15360fa84f70a9a085a5d0cb8b00152e7e1f2817f09912e761f284c697370d4c1ab88089733128c4f0855f083d2e5e167815b05952e560af8430972703644b64b9190d618625c7c1d306121c625c6c87d059d0f161e28416971700a401582ce97130c2c3174b8783e60cbc1654b8583720b0a5c1c62f10c52e0640682ce96ff0b2c43ec02b10f92df60e085c896f715b418985430b252de623d84c496ef029c1614b7583b619aa5b9c867057d2dc6435868896df21041654b6d857e2dae0ed866696d3076c33b42ed85da0b025b3c1db0cc52d9617782e496c71b5c1838b61857e2d7e0ed867296bb076c3524b5b8afa28fa5acc1db0d112d5e2d087f686c70e3c1e38362969f16843974b4d85f20b022dec5b10b5a1e3a2dcc5b90b7a1e3a58ec0270056087258bc4a70b292bfe1d784dc92f316ec3eb484183e2199a406c1f110c509560bf833705b2068c12a880c8b370bbc17d877b06221e420aac15501d1109e0fc82ce84e307d413882cb0a0215dc213827384e607d4280859b15fe153410e442783ea140458b897906de114442042718a0215dc21381f515fe0874138854d03ea166e26782cb0b36152a213c1f5084e2c5a57fc02711b91b8e37183ac951b0d9c2b784e491e310cc2468aca91b71f2c46d48bf8a060db427b46478c8e002a41fc475093e1312341c1b909ce079410a445f960a1042168cb1d09b50a6e0538b1c851b0a6c146832500e2038c168438581ca10e4217409181222a3210cc83f09b503be2e0861b06b9024657d877b01de1dc4048877702d21dd4062838506ea1a043b4876d05720acc0dc81cd038a075c15386990df222fc2e285d704321adc0b780f7068601fc01f42198d021db40238b57142a16943be409181de1dc40628091143e1be2048c0ef0ee2031404886b702de0cf43a6830b03ea23c416940d786da11044854091870a011c28180ef0ee2048c15681690eea113c06b809082d311ec4a640ef870a2d340dc81cd0df205a43bb850301de1adc02388910e9903be5a681cd0df205a43bb816f067a0d0c13a830b016e0e1428181b90e9a07d4169821901b200bc0774169969a) (q (ReplayFast.packedGroup 6 0x1c2437c89b718721c12448c9c30ab203943cb89631606197a2acc9c30f2e11ac1f7856b0ab215743c486970f721e6c3ee870718760c2c1968773112230dc3d44891808e140c44881b9101530ee1f7856b0f2e24643834c398ab2157415980c701660cec19e8255056130de15982db06760cf41588a3d186b026c12a49b7936e0e12619c42d093630c620a8471098930be02c8666985b0634082469581ca1a54167446b87de159c2354c2b91562192090c057024130a639687cf0ddd0656072842f09ea0b3a0c4c195031201c2613c56f0fc122a607288a889971fb42b787dc87df132c1f78762984b10e445b49c381ce270a518c18d00e10fbe07384cb0d9a0fbc51880e518372ecc1674803851e200a1f7c4cb18350a6614c818d07dd28c65188c0c98472e2c198896692c3019c0cd40438086258212ac16b04a93056021807092c3063408644cb8b4225842658c118eca15b43af499b8eca15bc3ad496181ce266c60887f90d9a15b42b787f112c21f8a608c0e7182a30442218c2181ca10bc60fc577183b140428583709823039c1388c10982b2f0428081f5182a2cac5f0827389ee09cc165499b9336306e38782ad0aba233c1584c198f1a134442a4c1786e2242a609cc1316793056367856f0d89266e2d6899b0fde15b43fb499b933613cc2ae8c15102e1c4260ac55d0ade205c383499b81ce15744cd82b089e7110c072857709e610ba609c38509e713cc4754bc1978215b42b787de98231b3c2b686c891f3016433545398a7212642c3454989fa15221d1c8f90ff1039e2ae899901ce168c1d187d6981f122c24c8a04981b30342b4856b0fbd30363f185710fe10e8e07385a30745302e24983ac8747157415980a7016e0ac41d184970dd90e8e20c83510dda074c26b83a30e55302608e83ac980f20bc31b47c383e601c2073c0e70f861fe423588f8892b10d424a4c058b0e300e24984871771300626788f897ff0f9c2614bfd8fbe13443334bfb80b22e8254ec49909162a725f9c70b09a2197a5f3cbe705612a5e3c78531152d2fc62d187f497df1fb424886f097832f043f94be986160cf25e1c25916452f062b887e48f8716843e14bb18b421f6a54ec4cf15392e8e2948ba2944b124c5124bab82fa03d25d1c53709b22e460e981cd0de52d2e32984ae967701643394a39899211642574a358612125c2c384110a720d823fec0590cc501a603487fc940301a45f4486d80d221b202cc06900b10a36034828c939701a45a5418780d2061a147c069051d0ba603482e8875b01a41d6428980d20a22192c06906490cc6034833092cf01a44b3499f80d2267a145c069051521d60348874904b01a441248c780d2231a190c069064101c6034807092bb01a402c800a8f87039c39ec5ad0fed156e3f9846b89a2198a090c137027611ac09044ff89ba0d4420944ef817e2422073c0e70f8510ee24384931781039e21d80e70ade1d6c21b8759087e13bc3a9443b8ada10ec073856f0fbe10dc4ae87d48877039c3cb856f01d613fc21d8bab0e0d13fe07384ff0b6203ac0fa855b12ba14040fa87870fa605f439e455b886e282227fc0e70f2e15bc2ad8707086e10fc4e5870481cf15b427f80e70faa1e5c385856f0fbe156c588868f0f59272e34786fe811f023c04a821c89ff15b42b787971402277c0738b2b0e0a1bfc277c55b0d1d132e268867281cf039c3cb86f70ada15bc500875f0a022cf2073c4ef0ada15bc3cb8a010b1213fc1ba89cb06e22b4c23484cb01cd272e59584ef0f2e2ec2277c56d0ade1e5c500841109fe13bc1ba8b39014e159c408877b06c20f1c4e5858703a60bcc38a44ef8b5e16242b687970ade280427f837509de1c2c1b8842f00522e8a277c56d0ade1e5c50084110b1213fc1ba8361074a039c277857689ff13fc38588810f5913fe2bb850109fe1bfa500c70716561f7a4f4c56d1769272e2ae8b39014e0ad24aec0bf12b91efe3df87ae931b16d43fa47cf80d2016443241f983f221923e5c4d10d491f1e26886888f8715b42b38bb48f7f276c3eb4797839a1e5a3ddc5ad0dd91ede3ac84970dad1e963ec84970ddd0ec626283b1098d1e5e2ae82b08f0b17c4070476f892e1a4a371c497090e124c37147578e5a28d43fa473d859e0b2c06c830b01ea0d040178b3a8e43134421a8969110d1a3e1aa88f48c331fc428387ee87bf140441d43dd85e6161a1edc30b11c10f661ac84d6879f0d4426f43a9894623521d3c9cb05710e8e2948a1a857b128c41a42a189fe280211ec307116501a603485ad0f8d07be1f984a300df0d9c20f406d81b21092034c06d17de1f1c1ec83df0aae16d42d187cf0f0a09d403489e90edd01a603687c707be0f645f785a30b6a1e142d9855703de09d419d830b05c60af43ab806f00d20ea4150862f047907be3df87cf0f0a09d41d383a9074627a45e182f5122e1b8a036c06d0b661f1a036c7cb17f607bc0368756857b232c30c406d8f8e2fc43df8bef07b60e9c1d483dd0746168c3e782bd0e7a0f3c5e182f300da06e4347858717e611c41d383a9074626543db849715d61b8a347c06d07520e9c1d187c717e21efc2d187cf079e2f0c17987bb09461c84262817d0d1d1c861798bef17591c0e46882b50d83101c26d468f8f7e1eec25181b907520e9c1d184c502fe05dc0b586e30d1e) (ReplayFast.packedGroup 6 0x332e3748c7f968a31e455d8c7e80fb09ec4da81c712422aec18a820d00fa2622538c57d05462a9c538813d13120c44041833a99930bd4663ccb119292f8613d88ed136a071c490820902d605fc0f48616836706cc64a40338ae603ac5f084010896125c5f6803297c315cc2298cb306ea32dc1888c5d0ee61a043b8830917c23272662c4a31982330c18a80eb198a05dc5a289170a8a0a0450a8c830be20d3406f8424998b128c66080eb0dd61b7436f83670396107a661c4a318d227845cc85970af215ec65c8177197f1bac1b386de97bf1d0434b87b90f362f7c3734c7d98f231f265ecc8b062a32ec2518cc1197e32f2660c021004a109265fccbf04f6071c40f89170572083415282a70dba003a65fc4a30e361b4c38e871f173a320a65dc6e7187a1c9265ac3d3069a0fcc25189e10b2e15e42bd8543196a32e2627cc4f1946128c6338afd15220f4c65d8cbd8e2630f436a4cbb82d21bac65486d299471d0437381690fa1302622584010ae62f140194bed86123162019cc5d006629e43994bc5892e033417a85870a5216fc29b81930a62302418588a705c604741108bc517da282a604c2f518d2328c25189e11732165c2bc857b19720584604813899730f4c1a083b1194a09e41b3862a98b7316c37c4cb798d2263c2518a0f13c2165c3bb876d0d021dc42af85790af6150c5488ca5196b05ac0bf8cac931f1d0434b87b90fa21f7c3b9857d1016294455388110b2a2dec4c74cb394f21ccc3bb876d103a1dcc340877119522a42657ccaf002932c617a81b2995f319c6348ca313c22e6425183f30af215ec1e98a91194a05ac0bf8abb195b2bd42f38a4d0be62c3a00ac2f5002a1cfa654cad918da17cc2f88af7195132ae13f834299532b642cb833d0a8605fc2f34ca786520b2413682e2994b0d041d884c70502284a60ac0271829328e4da87249943215c14c87d6802b00543914c9f838e09ec490881f17da0ae4123817f0ac2031c1df8a5300a5327655583150946245454884c5161e05fc2f88a1497ef0b3c5e382cd04de2fda64dcb95066506ce16981b305c5318664d811306221ccc630877099371b5463086e499331b5437289db0dbd325e2458138992b0b4c171826d03f9324e5c5888899130b0418282ef19121c9a648c305191f24843974c8d89462a42645c33b067a09ec0bb86d2991329e43ba497b8f12128c0fa897a990f134443148ff91fe0cf24bdcc870abe25ec1674a278946289c5484c8783ea23fc4f04c8583ea011c281821d04ea23fc19d4c83968a31e455b8bd90b9d2e760ba8b9c956f2d142b0855f05662adc21085ef161d072e2b183fb05660ac40e581bd019132064ed878098ff31ec1a1833d18fb0a0450a4c7b82c605cc2e74c7994ee0e9a5a2c2a7168931de19d80831311288e17a8a2298eb1c9c638877498e71c9c638c0590d1131be26283b108e618fa57cc57913c20c5457c8564923705dc1a183b1098e0a0448d462595b205a431286e6840f23b413d81c7103e0cec15c82a5054e185c06385c104c2175401e82068c4b128c57e8a9106d618946364ad9862a2b62636cb0f01be028c1594afd89462bf24eec3d313b931ae589872298d30d345cc879a98cf0084012896d0d2d188e25189e11732243426185790af60dac1d7862298cb0a9c06f494192821bc21d3c3a70561318e3738a0f0db131860b486f10da21b7433686e118ae1b620dfcc5f08f6241448080b1018606fc2e44c5f8b9e285413c834097bf05dc0e68bde97c311c462c4a47948e1c12589c0590cdd00ce5f08a4708723174476827b038e1dac0198b1298bb1c94507871698b7283c3834a23892e288a523c7b50f321a4c3b882a30afa0c44553880b10220b6c19d81cb18691dbe3828439092e12dc2c385bf0a6214d4523811d127d00560918abb04f6071c40f834306760ae42b0816102d605fc18580a714a60b8c1108bed048e01341df801502761dbc0294c598b0e14dc2df4a9d90ae1c8c54e895298af0a8c2be8311154e095640588110676072c12a4be18e5e23b43be4b138ed21a043b6871704f6248440f833b02fe2c4a574c9db0f65263e0bf84bf039606f445085e290a3218c4088850902f205c1518ae892030d544c78900932f05ac26244f7971613da280c2ef186d07e607281f9059d012e03281510096040a27bc997059d09ae27b84cf04d509ce0fa8be10a0209ca62ac6db18a70fcc06289fa98a3031450f4c4f8dca313661e872298971ea415e86de98931c1c3828c47857a1b42622ca0f0fc103fe07f8a32988709ec251833b06160b34620c0d911a92eee5dd8748987f1cb419e830b12fa10ec3ab4c3d82ee248261dc8350fb130e624b85bf118a161c25b882f11b530de507877a950b027415280c7150930365dd86ef018a20443bd82f317cf285c3964bbb86120bd439688ed0ef509560598254849b07ec462807083f707ec1264a33831a21d24e1c1b9041a09ec4dbcbbb0e5d22e60ed88648abb21ac43245598fb615bc3e8446b94661fe21f7c0e711721d2a073c3ef0ad211ac2b98c0d01ce1b243af855901ca21c44ba455987de15a423582ad0aba2f9c385446b88d616942ac846b0f2f168c3b0455988d6169c4e1855901ca257c3cb496383a61c9a448c64307091e5e2358891065a0c2c2ac89c30f2e1bec38086fd0ce2)))) (q (q (ReplayFast.packedGroup 6 0x317664687de98a731742518c5298bb2a44629c7e1008e142414788ab0ccd313e5c68032981b142460684a30fc11f0e4ce87c30591303628485950afa1de2604c55f18112e562c98b7b0a7e27524a0c94100652ab63a281690dd525062008453127b03945c641ef96b61dda07fc0e517160b3416780ff04de040c0208b9500e105d6053840a806705d438887930fda00cc0f787db019e0b04381c23d060a25020f7c1750e221e4c3f6803303de119e3f283f3047a1bc40bb847b081607f60538c91058107be5e381750e221e4c3f6803301ca3034166830b067a0cec0bb827b155905d65e381fd0f161e340ba81ef0f2105d65e381fd0f1a1e2c37d803302ea1e1c21c844b019e1e243c082c108ce0bbc3b34467951a150c25183670d0a1e0c0758a51083e109449e83fb0e0505d65e381fd0f1600cc342877f0f0603ac11e86db08f6313c3c484a307e62a4426284c30816102409f8b0f02ea04941d785ef0be6119c31f85e70af22f62627c0e508820a6416782cd06e209bc64d4c4d859e231e0f2829683fb07f43848033191203f434488990e4e09ec53c833b0eea0c2c1778bbb059107f6463803303fa1c1421c80cf14931c1c1608a0f12a70bbc37c41fd918e00cc11e86d102ee11ec0fe882d0e0d07f64638033047a1b440bb86710dfa1c045e3870b01ca11046068299059e0b3437f83050df209bc379857d03fa0ccc0cf804b014e2922463c033118e15cc14c877b141e15cc14c877b062208f422186e702ee254c1828af10e49254e22182c1057e03f461c8666918f00cc5e388c712a6106c6218c4b05820c14177891704f63172625c0cf0cde22646264c43847a1b946318c3f819e2a0261cc1ad059d254e11e829912a608f421c8c0d0dca0c146264c0d81ca0b3c166826f03fa2eee0d682be918f00cc5e3823d118e1bbc15e823d0dde05dc3f180e5059e0b34137830b03fa2264578872c94932dec5cf804e918f08f4463841b09462bf46338a91126a0c1417789f998ba30f4631493581b2128c11e80eb057e20d43758665196a06b449a48c7847a0a6446389538dce2fd43b948c781ca0b3c166826f03fa0c2c0d6833d06760afc0bb827b04510a6617782c1057e03f416781ad174100ce5e3803305321e443c9878b0f1a07be2218451089a1e243c081ef0f0d0a660198299139e1faa14cc033178e0a643a4874b0e8a110c228844d0e821ce40f7873e90b30b3c4fc82cc853300cc14c84998e7a1fe214cc033149200cc5e3829909322164463844d1439231e0bb87d908721f8c61e8c370e5a0bcc61f48598dde113437244998932110c2288c4b10b2128c41a81ef0dd521660b486e68f9f0bcc5df449982d21bba14cc033178e1f3c14c8499186e216417a8bbb118e254a5ddc2f51872114a24cc7e3089a1f4214cc7cf00662f1c24c8451109a2eec61b8bc708a20a6439688c7936a0c2c5df42998d4e231c14c85be89331004229849911df2bec50785ad0fc1126624c87df188623ba24cc2f5177e0c2c4da8498977f0b8c136c2cb04da2efa24cc2f509311f3e0198bc7088610e43ec8c0d0f9e1dec188857d08820dc40728c09924a16523e7c44301ca1f3c3968cc7061626d23e7c4430f9d254e2268c6a91df2fec3944499893223bc2518059117a07f462082ce91df07bc38e449997161ea43928059117a231c0fe8057059e03f44a98471091612641d688ef037224025fbc073118d2f862f88c6c962b0d341a7879b0946107a2ffc5ef18d906065cf84c5098616542cb816b07c6150c57a4033978e03ac01987350f061a143c9878b0f1a060436d85ff0f12128c629878708961e041b38a8d173a109420f85430abe0fec4f081490e07179c2f980de8bff1b6c3c5843902d21e1a0c0c0330f161e4c37d8735178e1e34342877f0f0603ac5f08789094606043c3844b019a125c3c08367151a10944aa841f127a14fc2a1855f083227841a88149162a0dfa0c0c78b0f26128c09186fb07e62a4406c81810bfe1c643818767143315f415185648e070c2437d8059192a0c2c0e687028bff1e2c23984790d0a1dfc3c181c71592136c316835b080e28620c0c915098a130c09f8b0f010a17c42ff818097c31bec39a8439088232043c3494386e210c2019c0330e861fb43de879d0d361c2466587090d361ef4075812314e201f463a403397ee039406c8bc70066250c3a586a90f461f3438887f30fca1bc40b48b45122e1f6c140827908961ecc63c83670b9e1294212494380662fdc07280d9178e250c38587071892128c2258b330dfd250e5fb80e501b22f1c6048bc717ee0394019894301c600a406c80eb189e328c63084a305e622f4660807100e62f82627c401089633145ef4be19946128c2128a91069a0f4c3728ad91905250e0758c4f0802112c65e4033978e00cc3a586a90f9a1c443f98be10ffb1cbc3fe894280672fdc07180e501b215cc019870718b6128c17a8a910edd00ce5fb80e501b22f1c0198c098e8a1d04251842515220d9c39f844b0e7100ce5fb80e301ca03646048c9f17ee03942b98bc7178a00ca64fc573178e03ac2298375193e32dc1888773103a2a443b84c9f861222f461784a315223282604c573178e03ac604845306ea32bc00a8c67193d32be6598c5c993f048c17a8015195e0c2c18a831305c6088464f8c8d0e49) (q (ReplayFast.packedGroup 6 0x136c26c826306a614ac31f865b0a8d040607f87930fda2f1c0198b330fca1fcc3e187db08961ecc0808821019a1bc4331817717d221e2080c7f30fb6112c3d9836701b2038c08084230ac613a40f288c90d56085410d828f0a1920861b388210de205dc4a4833c90430d9c3ed86ab0f461aa4075812302062084017877d0702202c408801d166a0fec04c8422966b03240d084e88f8703fc0198b3308021f0c22948ad8a121fda149c1d9042a0a1c14980708f871e4c02386630c5e0c2c19d87f704ea22b2081cc61020605840c28be90f852cce07283a990e2198a07fc0ff075200cc5e387e70302110c3ee84510f560d9c2268b930fa52c7628387e8875303fc01983a901fa250e4388b1c8aeb141c3eb854f894620d437643a992860404071802901fe1134019857507521f5c283854e963b16b435243a981b20ea22bac10101c6110c2ba8b6f146700a4163821d051e1f824a1c03310e2215401980ff10e21134221894312c3199c33782bd0cc90cce0a889610665250e07f803312862bec4388443141e199a4d5c1f30429250e630851b059a0c8e1958b8b00e103fe01980ff064626ac07e8942843f0a3c10f49ab81fe0604019494396b20b0a191c0ff0f161fac34d879d0f7a2f1c3f380330e86060406c80e501c604043ee894308961f4c54884a9095628cc37480c5168a204415982b906461584152801d16f617244d585f918f604641a18079025528ce3c5869b0f7a03ac091899f0eea15f41888aa716f631da4cfc1230f161a6c3de80eb0d120ba43938b89067a0cec04182771311250e3ee87430d3a1eac1b384230ac613a43f481e5051e0854464c1b90561222628d869d03e221e4195807112ae1fa2433cc61133d13ae185858f09d60b22400cb4505720ac40608561054a2dec27481e38b8a18040f5418190e21a2207fc03303c6060407f80fd10ce0b0a07fc181178e1e340f1803301fe1e24251880108961e1c1f98889014e032c4fd86da9113112c3c380470946040c0b0888916f21b6a444c047119120063c4878106ce28c207fcbc7006610e422082cd0f0e0dc43c0830b01fe1b6c23d8c09100106060f18033030200a407e8888918f0a6464682c306c7076c337429996d60b0a0c0c1e3053200cc023844b178e06041b988c709461f44492881d0622303446486e702ee11ec188857d0b260cfc26487e10a7a09d41f083630aad24961778b6c918f112c46348c9819628cc08148c7919208f44638c63141e20d43b848c985da0bbc4358665106a19ba463c7d1106a1b9a14cc1e3030200cc5e38453019e0b0416181db118e0a642518666918f1f7c50782ef0eed0a660f1818105323244185831105921dcc463876a8533078c0c08c3f08a506060198bc708721104166837101fe249418581810b2a15f414c8770830306042ca857d05321dda0c0c5950b2e15f41eb82990db21dac340876908f6060207fc0cb01fd078e5e381e31192126c251878901ca11044a148c983c62f1c3c688c901b203943c48b1d0f0e112c5998780963b1e2454887909463107c2af85951293252427448c983c623224cfc18500e1232601988af90e2215242bc367109b128c2124821819a318428d82cd065601c2341c17709460d9c2128955083e2e642af83fb062a2b1c06f853f0bde0ec431f46138a7e2b1a0f1c84d00662f1c41080d900520394071810103c6112c3eb85090a9f0a3c455866e83c707fc229854f03c60fe41ea84a30fbe1d0434b86e702ee245c13a833d0616163c2ec8a1500e609fc4cf872505e622f22ecc79b0d2e1a0c1d343f987f21d1434f879f0f821eb43ef86eb02ee2d141a1842115b20cf45ce85630626285403182b30562184c0608b7d05050fe658a855119821084212855f07f20f4c65f85950b222dec0bb83150a7e0d0c26383b10bb115463d486e702ee2e7456c833d062632022a7c54f103a0f5425187410d2e1e6c58f454f83de153c2ca83110ed62ccc3b9454f8abe15f4210877283c7125c17a85870b7e14dc2a8854f03c5208642680331042110422587d1141e215c3b8488d8626021c57a88c91085215e28d888d10ae19bc0f889570fad20864268bc7115e2c742518a310fbe1b9c0bb833d0616163c41082c8963b22bc25183d509362f1c1b880330862114c3a086970f362c7440e8b1f85460acc158801905460c442be82db154e30d419d48af909a00cc5e38b1f0faa07bc58e86eb02ee22bc19e4b1d819a318458e4b1f909a00cc6278a31162a2c7c631811315b205dc41f83110626151426383b10ed61dcc34083e5166a2a3258fcb1f18ea029c64a830b10f20b2432888c70ccd325646882b299030ec42a286970dce2bd42e9883f0b2214fc3194b1f8cf21cdc39d87390daa1d041b38177151a14fc2a18b9912aa2e741d88b1e98eb22bc63a88e1020531d628d8027008201c419588790ca232043334a3188721b940bb8a310679313e4268033189e114c0668c61163a31d2648c5950afa1dac640877298eb03346308c75020605840c28aa70f861dac3b9830b19030d9c5cc4c75804e21ca58ec4970a360bd444685870b7e01c42a8854f16393186020818d0205313e21c88710cdd28c618588f692830614518484d9282313c06c8c6107522132615c0470a120a3c6154c6180662504627802901c61104629c0d918a5) (ReplayFast.packedGroup 6 0x58418583b107520d044f085970af22afa10cc41b178a128c66080eb002a2bf446a83d315b22aec63685f31652179a09fc7450faa317406c813f0e5201644ba413f8066261a03ec00f006601f437586e701be04de06b8c9881bf10042678b7908290236643874480fb003c0198bfd005b0bd446280e5128e10bc0fd802d00e20634082808b026e0564216400f81d6003c3de879d0d361c243c5807d0eea037c3a1868914f22264393407d8066003c3c5808d014e1c2403e8743019e1a243e9813f122a11c417788990b0e2834393413f89c207dc3ee408d8e121a6c3ce87bd01d602343ba80df19121d0a06fcc7f14e10236384807d15021d0a03ec69b0f3a1ef40758c7f0dd201f4639401f968a31e2007c00f0df60234053884f0f12037c39a801f134d037e05380cb019e1b6c3c3847b1229007e16a86850efe1e0c075873501be1e1c066801e81bf2db462a408d801e1e4437d877f0f0600cc046876714461e2406f8787027e080616181538372086209fc76710321cd206fc4a30afa03ac5288a91158e036429f8a5f020e037c0b08c6f0bdd0236540800f0f221bec0198a230f121cd4251808d0f0e0b54342877f0f0603ac09f408d94461e2454880d91435003e007808d0066054c05380cf019a0e1c631854b18b6080459a454b8ee620443a0438781ca2c341664153801e023420084e10066054c1c3823d05820c144fc8c5a870f0e1c0e5cb350e81003e046800f019e0334053884f0a961a0c38086fd0ce2072a341c00f014e023406780cd109e152c2008b150d0605dc1008921067a218c389830b05e6232a341c4a3198203ac36a86830d19152e38387410dce199c0bb8a170e4a0bcc2a5833c909f03941678b8b112d1a0e06c8b7c801f00cc511808d001e1c0437e867111461c1c0e5c88d0da1003e54080331446023420080eb178a2f7c58a84a319822aec56c800f0e761b54341891a801f2a045118bdf0946330458a800f02ee1514446400f9502288c5ef84a319822c54075800f0396213c21082f3117a03645118b6f0599023604688b50ef6216450787e290b3023445a80e510b2219245acab7129203ac4ac88b5047a24d45c4c30513f125662708c5b12b2184c59aca0f0e652ade01980e5085e03943218859836a0b3a046c08d09c200cc0fb88590fc61f642518ab7047a20d43774ab789461c3c3a48c3b166a1bba42cc03309c207dc04688590e0a2adc39f8c4b18852ade3828ab717121b9242cc03309c207dc42c823d05de24d46238706926b08f42708c6715ae128c46a893515f92b5e373866702ee2264490872490b300cc27081f7011a03ac63388590e821bd425188d515fa20d406c8cb50daa0c2c658886290b3319c07588590e02312438384a311aa197c65480590de5216605380eb0c262f7c3338059142e1c920fbc0e5085e2e2c42c82cf059a0dc40fb81ad065601c460a8ad716270bbc15f49498fa2283c3b8408d806625240468033162608f451182c1060a27e445ac6f90e0e15f418888b4962700cc3998a0f14461d02046ca810e7e288c3a084a311aa20d406c86d50212041c17a8027030a02324a4c03312922c4c3bd8a0f14461f8a589ca47055a138401980eb1446316c3098958929300cc5118949156f048c156816919461ed434987991119252615689490e0a273658986e4929300cc51189490d4e1bbc3f182f5118a128c620808d8212041c653808d00e1252651189490da21c1c17a88c509462bf4548836701b21bfc0848ca71829252651182ad01d6184c6518949021a00bc617872504f62732511c0e514370424083808d10e90c6e0538a1e82cb125c50d413f9446007e36d84a3168a31e430a813f17b22784563831b0a7e059441f801e827f128c2af85790af62adc210862d08fa04fa234c3b901dd054e0728152870f291c45b8c6302ee2a9c3b686810ed222343b94153885e0dc42168415082e11a41c384b502a60412446c17709460d0c56c833d098e0ec43fd888c94ef021c263468d89c22e2405382b9038e1a340bb833d06160404159871f06861c6c33a82a718f908060bb833d05720acc2b082a714a6245c140820109d200941a68a7714292e260758123019a1e643378059001e1c8a5bec1cb0841007e1d8862c801f09ec0e3881f041a0ae415282a7003e003a5bcc6e30dc92dbe25184e106160cac66189e11732165c60a85790af632e40b08104909f32ec3698c8b0cea1c7c38d84a302ee0c544278c82930f09ec0e38921041a05844c34947982e10bc664802d128d2c4e589801496db029c42a8059142e1c6259ac0a710ca01645f349d7938e15844eb4b33938e15845c882b494db157c4e349fb82ee2fa212ac2a304aa0cf24c7c57d138d251e195832900e23054616461395fa0f4c2518a911982106c58a83f3196a0c541898c9d131e11e42398947167e32b43098842931f0c541408be1142925664c783110ee525260b08921154e1c94617877291931b543e1c9591069114e55387328753127c536410185e606ca07fcaa70ef500ce5e3803301fe1fcc59987e5020211443d98367089a1f6c5c983a8820303fc5e3803316661f943f987ed02021d2c229844b0fb60fcc3e180a7019627ec37847c3806603fc08089390e95114e3f287ed0f9a1e8c3d9845306ce033c16181b903be1cbc4aa829709ca))) (q (ReplayFast.packedGroup 6 0xae423f84770ac2158c1528b7b081a00742e880070c66181c29f81eb09cd0fe601988b70066003c100802d0fba1f9c3a187d307f212ac27b804709e2038c34e8511014e1a2415c81f10526258a288c78b008e04344cf8161154e1dd227bc033001e00b43c587430fa60fe425583f3024603ac3d583670846036427584f1005e0e0c19e8c6d010a17c45f244f18d3a042408580a70d1206340c2881110f201c4194877487f30ccc46a87ab01b20e260238109014e1a2440888890ee900b60078033005a0e241edc20112f50e26007878d127a1e2425183330f021a1c45780e3049a1e3a016cbc700590936023838884330a3c10e41ef884a0d9c3d340df8a121d1a016c033001e07bc01680df171608643758177067a0c2c4bb4219808e2c5412684a3039633041e9888d04321bb407183898a120a3c441424d962a1b9c56c8177122e0cf412b830b0596259c0f2807309ce163c640421982160f6c16640df801e00b40728033059e0794438889112160d9427480de805b003c0f78b8b0066080445b802d0e921d0439f880d144d00b601687e3186e0bd44628c2b0fe900b61b9802d0946283c10c87711522036458c4219808e2e9c17a88c500e20634085839101b2142454887d6805b011c3e8802d174e0bd44628071031a314c08541ef801e2e2c0198371121607bc126821883df003c019837112162e2c45b81ef0e8a1ce43a0831b86ce128c0e541ef863600b42518a0f03de1dac199c36703950c6e5d382f5118a01c4020818d021603645fd800b0c5e0c2c18d84a315dd0c6e3d487d10e4a0d5412ac1d309b509360ff84a307f20364166830b1732044c65f42198e821f7c3dc86970f361b9c48b817704ea0cf42a8830b0b1e259c03980410bb22852100c0e5121607ee4388642805b1ee434b879b163e1dca007c02d139e003a0fbc0cf078900b6007802d0b7906560678200805b003c019802d0b5a08f40fb8afb0afa0c440ca81fb0aee039448582cd07120ccc0854195801e00cc01681f715f60c442be85ad043206540fd4219862215f41b8890b03f727843f041f797420bbc42341cb80da28c209fc90b0f1100b601685bd001d00b60168a45001d010e2678a0a805b003c016883b0066213c02185ad116e1bb40bb84f1067904de2d6874680fb0bcc38940438b5a04dc03e85ad00861bb40bb833d06162efc179810592421caa021cb8b019a0bd44628043177e0ca4038407d8b5a144441d402d801e2914019800f178e00b42d68137020a1d1c2d6813f0a9e01f209fc6e70fa2031450b89fb0f9e1c9209bcc4515f5041617a8bbf061616b44da8bfb0e5500b62d681f714462bec053801590221d1a007c00f002a2f1c3f3402b890e289200ac015001e306200ac015001e2ed200ac015001e2fca00ac015001e00cc01580cb019e00b4082819515ae13dc2518a0f01b223543b841058dd6022e5fa8776805b2f1c37587d503ee20d425187de805700ac0458015014e03ac0e5881104aa1db43408769019a31fc631402b811600540078033005a0334082802b0daa218c0bb8be917c500ae06681050056128c6608b15026e05dc2a28c7e826f033446f402b80561b9a082c69f0f3e1f043a28c7f0dd500b60458015014e003c01681050e7e01f603e86e4820b328c2518835143e1b5206fcaad0fa900b6016831b190d00b63ea8c5d12ea016406c802d061632c2045c015001e00cc20d80e501160334217864309a21d1401586ea8117039400a80a7001e00cc045821910a2037c581830b13ae263c39940df81be1d12045c41b001e00cc045873f00562732045c0e5001e00cc0458aad1192106c019802b026d022e0728015014e003c019842f0c860164658830b005a035c599873914da24ba016c9b50e5100560198015005a288c524402d802a00b438384a30066022c45186d102ee30c2045c015005a1c1c62d86f509461bf4380800f0e1600cc075870518922bf41f988d505ea036446281fb01161bfc1b58c150c42189c08285f502c20e1a045c4a311aa19c437e835510d202cc06384db038a171456c85fe805b005437a800f0e1619c437e8701163e1be4019802d0da205dc19e830b0115005600a8033027e288c11e8b89058104fe00a813f02ee044c1a18ad915760c44140876d0d021da4399801f0b9d04fe00a824d002a04fc0e5803301d622dc12ac21918ce2c5456c8abb1652152c2be831114a609522a5cc670eda20743b985e711aa13d62f98c6c870f2be4637413f806622dc09f424d8daa1b6436e866d0dc22c7a09fc015027e0866523873e827f00540728033027e1ccc2be8311138d04fe00a803301ca003c06f8887102d037e34f879f0f82315c3bb40159502003c00a81770066037c20d84a3098a330441a8b150a8a11c463f88ba81bf05dc015874101ca1f0c619873e805705dc19e830b0056022c3dc86970f3631fa045c0e505a613d4217407d8f6a1a4c3cc8c7e80571a7c3cf87c118fd0056007803301d601f400a86d50dd6106c06f86e519320dd4312401580fa106c2518cc1001e00cc07582f5178a04fc01580150432235438980d904f619ec126818d020a0cec045813b08e23272015c00f08362f1409f82f5118a2c542518033047e22f401580d915222a72015c2f5117a08fc462802b05ea2a72015c4a312ba009c015810505a6) (q (ReplayFast.packedGroup 6 0x23a209fc02d0eba04fc1b5c02d04210bb649082b1057205fc54242118b5a1d8209fc13f005a1bda09fc13f005a1d3a09fc02d027e024c10882ed0e61084601687630eb21d543a8867d06260c54075836b06ea11043ad84a307e6184c57e8211152104fe11e802d0e9e00b409f83850eb21104103c37509c200b4103875a827f00b4075838506ea110409f838702ea1f521e2c17f0ba62bd44f684c3075e10221c3c7310ec61d6c309875e870b00b41c1c73106d71d644ed875286c700b43ae431b86b224341dd84de852f047464b4253810629da126c719158a0b1210fc1c909b508461b589dd0c42189c0bf85f5070d081e20d8c6915fa27841e9836b0af215ec311862108f218fa100cb3b0e2907de0ee8864831b0d6c26d418186aa1c720bac4a3198227845cc855f084232d43ac413f8ea611043ad409386221d32019c35514ad00b6003802d0f261fb409f86f102ee00cc0fa88fe8067001c3c98033001e00b4014874b027e1bc43f6817702ea011c23b8373068609d404980a70572198c0dc887e8127011c086814f0336024c456839282eb1fcc014874b02ee1ecc1b883850fca0d9c19e830b02ea029c15986630ac6253c43c417580521d2c0bb833d06ce2d1448b84010f461aa441080d90846158c20a82b3056213a423880c1034217245a9402d801e001c3c98711005a033c16087030fd900b6003802d0e9504fe0078033116d00b600387110f2604fc01686f0827f1fb43e687a30d5205dc1a18b2904f209ec3fb872f067a007c5a985cf08e20c3c3be853707b900b6003800f08021aa4016837502070734064c2b10572136c26c82a5054e006c234402d800e003c09184010f461aa407587b3039a0ac415c8a3d054a0a9c064400f800e003c3ed402786ce25b2007c007004e003c01987ed005a1bc423d82010fca0fcc0ba8007004e1d2c49c800e805b1d2c0658938804f003c0038033004e080401680470f660dbc1aa87f709b613f40dc854c805b001c019800f004e08043f28793005a029c4818c850f6500b601980070d56272c3fb4027800e1fb40b486f1001e1aac3e686a9006603ac3f982010fca0fcc013802f008e1ecc1b3841f12da0e0c25280d9097a0f9420580a7161e041c2f9886704a6179a013c0070066003c3c987ed02d21bc410087e507e61fcc01380a71022198c3be82e915ce1cba013c6ab020604340a780d902c20634211807106ce07cc3d988ad043a09d41a1400f800e1e4c019800f0e961fb4388823d0de220d424d862908cd003e00387930fda1c443e687a30d5203ac5748375001e2484594816b040d003e0b487fd0de1001e019800f000e00a401383c3165615dc1b8850712161e3c11e8b1d0a0e1f8437682bd143900a60fb8028804f009c3c5800f00660f6c013878b001e00cc3c6802d008e1e041b8831b027d00b6019800f004e1e343c5820106e61e2425183330f02087c3c74027800e003c019802d004e07dc46e818083ef011c0fb41818066003c016804706e2242c017800703021f9c3e987ab04221f720c0c0470082009c1268181186e21940f88a008303128c0c087d506661e9a0c0c967061606044ba81f1140227dc3bb418189460ccc328818110e20364463424d8cce21c407d8298805b001c007803300522f1c01641ef814e240a014c0cf02120b0c0148804805b00b4019800f04020dcc10f87e903de1f5c25187f5152203645c6421f8a120e420f7c373072214243f04181819620d436f402d86e200cc007890b005a1f9c3e987ab0fba0d9c4b680d9030100b6019800f06e2242c5c5800703de00b43f7831b0f5d0866147829f01c621d45a841ef83de1fc43ef87d50f5a128c1aa8a9110d203645de41ef805a128c0f782190dbe20d43d34219989a038c147829703ca08540dc89d906c507be065814f021a04240c680d900e22e9c4638c36805b1f443d4835509b606e401686e716ee2412016c0cb0531001e0078033000e2cac016878d0e6a08643c381ef005e011c1b88781121608443c442199076141c3c741ef87861e1c3c7878113b206e40e981ef0e3108461b38876805b00cc0078007165600b458e857683df141c44a402d800e003c016821903de084210cc83b0a0e1d1a108c02d001e001c5c5803307861cfc39c874713b2141c43981b901c6087a016c00f000e00cc1268047005a20ec10882cf01f60f12016c033000e003c126804706e2242c020802d17160fe4071896100e218bc5d3830b15f627dc10c43f990e22582126c00f000e15cc126883b110211dc283838901b21f8430c88570f5d0e2643886a4849b003c003803318420dcc126850b072109360078007006600b461085770aea086637387d1120e1ea2016c00f005a07be0208033001e08040038b8b1286038c0388ba711dd00b601988b70066003c00383c30066003c0038b8b040221cc07180d9005a07bc4ba81f104321fba0f7c4a303dd0866283821883df23540f7402d81c6199c3178a330a0e1f82003c02d0f8e00b43a183f90dd21f9c3c5869d0d361e743de800f03fe00cc00387d308ee1f7427587ab0712038c12685be89d72d141b38333100212a4275802f07020e0c1d7801d09ca13a429f8b3689d70ccc1b384eb01b2108c55985630b1e0acc56a833c89d713ac470810a88ef03944388890800f2d14062894d0566) (ReplayFast.packedGroup 6 0x13bc23d86db05ea074c20f426184c2139a25fc53d0aad0b86016804f0d72239c3c34081809e00b43c586130f0e1ae405f86850efe020415988d1097e07342884081805a13bc35c403f881e132407b808105c20df41f3803f0bb618ea288c0f10a2203da309c04f005a1ae43c586130f0d18661ad86988c2702fc342877f132a0ad42b08563054a0a9c46889e111ea129c25f893101e2004c46b45ff8d3218c22fdcbd1075900c601880f68bbb1dd418885dc8beb074c57545ef8a4e0b8a2f3c99917b6239a2eeca07067917662998237049d15d663886e88aa315442d6872a8aa314e402c897f114e0474323454f86b2103a2a6c47b025914d608986ac88d3064c23444ef817e249a027c02d009e1b1c3de879d0d361f4c05f89a90eea0acc15c89270ac61d7452688f5003a1a642778a07067a0d0c07b807f142913be324869d0d361ef4091848108b223440e98a1517ee1c9a25ec55f0af227aa027c02d009e10bc56c84bd0d861ed40be8813163e0d0c189877109de14d437280b7056603dc152854b80fe0044591453583a631aa277c17d05620ae459282a5054e02ec50a85c500fe094c2f78a5d01e912f6016816909de12f435644ef82fa24c44cc88e709de0d0c1028510897b00b435f8b1f0d6e12f40e98534897b00b435f8b1f0d6e0ac415c82a5054e031c2e484bd0a6b23e435844bd95ee12f2288c563054a0a9c34788f506b617142eb85ef007e017452e8b3e89eb15ec24f8594885f0d3c1a5879911ea1aea027c0210d2613bc334402d805a013c3b243638a6a11a2027c363005a013c3a7429785e63162027c297009e00cc2178028852f00b414b8730885f0a5c0278033005a10e4398875b09d6283c3a64297805a084414b415d983e2c44569842f02ba12d41d28487159505d63d28174852f013c016829709ea22dc36b81770eaa1d4433e833d06860c54189809305e61c5413f850689eb00b40278297116e13d436b45078bc6173c5a383a689eb05dc3aa87510cfa2d1419e8343163e0c54189883f076a11c420a8c59014e2b9c38a43b589922d4c04383a70bce17842fd85dd023204b409780c1076a090402a4297805a1d543a8867d009e03ac21c844b0eb61d4c58f84a30e9a2b6427a83130a0e0a5c26284710b0e316429489710e290a5e016804f08961d4c21c875b09461d443aa867d163e1d3456c80eb09ea0c4c283816102ee0a5c06686d68a0f1d543a8867d05ea0bcc36b8715168a2e742f185cf074e07440e085c4852f1d443aa867d163e1d3456c84a30b7e10043aa87510cfa0a5c0bb8b9d068617842e7860f16820e9a14bc6d70f6e0a5c0c98bcd0b0d13d656c875b09461d5433e89f10b2e0cec2af825b04a610842f384f489ef0d6429683c089bb230426e44f1894e265a26fc86b0cdd0f561eb83d50b2d0a5e17a8296809f00b43a787590066137c398804f111e1c52027c4eb01262d8c0bb874d06822d7c23d81770eaa1d4433e827704fe19cc161819f014e013a26fc02d0e9e1d543a8867d02d2137c36b8715163e2cec3a644eb85de2d8226fc74f0eaa1d4433e8ad9097a0c4c0e982b105720a9415380c70b8a1a442f144bd95b20cec19e827704fe173c2f184bd08f212fc57a8594897b249c06388a108ef1a640e082b0806700b4019875c88d314c41d644678e4e226c3444033805a00cc3a7441f883e1c621c3c2e3070e0b9a20bc3c70a7504e60678833167100ce01686f7005a00cc2338139116e1cc436b80cf02ee105c1a889210e2a0c1452b436987660da2233c02d0dee00b40198139116e19f43a8875518fe1b5a20fc8cb10a90f6e4dd8722878b26fc395438782ae047a1b5c9b30da50bb6395823180b21a920f4c30706121c4a019c36b005a1d3c01686f7006600b40bb875902d21cc4089830b01260bbc49081e88403127c26d835506b208042c98b950a7e0f140bf820784fe0d02100c5790b162f720bacc590e5900ce01680eb0dee1b5c019841b141e1d3417a820101960b140ba830b05d905d63ac8a0f0e9a0bd4251817507b5080610080eb005a1d6437b8387040e08c2019c02d0dae00cc185809305ea080406582c505db2f4c1714201805a024c17a830b0eb21bdc3aa87510cfa1cc40e682ed03d31c544658672806700b43ad87590dee04e410080cb060e00cc0f4875f06da26841edc7510b2a165c2bc857b058a295c0dc8359158218aa0f4c375019600b43aa87510cfa07a41c143c589b2136c1ac8369956a14ba0f4c49f060e1d543a8867d058a06e426c84db0a520d642c38c0f0a2a0da431985c309d219540f4852f030a2bc2019c307005a1d643a980cb0065080601686f70eaa1d4433e8731163e26d4100874c870716542cb855f0af215ec2a18ca502d60f12118c3830ded04e601681390eb904fe2438c0a827300b43a7802d0dee00b409c813f0872113436b81770cfa1d443aa875b0946283c3a68c7f098a1cc423882ef18b2248438a41bf9132002a09fc363005a1d3c016813f0ded06160b58230827f04e4016867d0ea21d543ac86d702ee11ec41a84a709461d6c2208753173e06fa09cc02d0eba00b43a7813f019a10e42268401092e0f6c62d82f50ede061408d813887f30c1c48e43db805a04fc2268439019a125c3ad8a0f0e9a0bd42c38c590b7e14a429a85310e2a28140e48385879e))))) (q (q (q (ReplayFast.packedGroup 6 0x1a618480688013002414944bd861214e2256c2f30bb112ae17d886a87930f241b0447f8082085203ec2ef00f9119e059841f854e0aca08fc04705e622f4172882516a2047c03888e308da268a128c3a704a20aca203c55f149a2bd2201c99d12cd08962bc857b0abe0892193c32701e90efe49b82c4873716bc006437b82de02e407843418da22e44575414382862622176c16715450b8611886ec84a3007434c424b95861caa124c1f1042d08d62c08864845b0d9c1f98565046a13a45bd82a50be618140f541cb845a072a11ac3f3039615944b684ab18c907ee0e4824883d303940fd820283bf13840068373047a223c11a844f008e077c0f483f318ce0f542c98b7b0b2a14fc25484ab0f422d7439582c3014e29343768207108507a627081e8846b1e5434587a90dbe1c741f9859316f6165429f8207132211fc1ac8408840f05cc1034203887a242a100c203040108b62c584e48407290c0f782c28403319c1ea89250f3608f4447877306aa136c49586e70e4a15f452f81d50386090c5bd85c918f60cfa0f4c3730fc2077e284885a83570d34272417991721c3a09ac13503be2da209ac1790de503b60fb872c801b04d40068589066a10040278743005a03b4363400d866a162409a8401009e1d0c543800c826b0cd42c4802d0802013c0d586b3001a204c35981350e620c2c5c186f4826b0c44399817d026a0bcc4908712826b072418583110e661c4c465886280d304d424580690c6e08d412841ab835607a419a8589005a204c35784ef0a6907a60f481ab102507a619a8589005a278c00641ab801a162419a802d062206e40f48b130d6e1be40be888f05860afc38b80a7060e0d0c0d58241110907a618881b903d21adc0be885d12421c5a0f4c1b9162500362c48335080200320d7c021179105e60ee865e817b0bb4376403187662bfa00bc0bd0061003600689cf002d056657d804385de05641714017801a010c100801701db0c1c17785dc802f00341008043002e05bc076872712422dc438440ed81721a6c3de8c5908e202b4205892d122a0fd4076888f0e1103b60b780f102da03b418a8785142903b61a0859504f229ac4b284ac802f0034100804303d21a6c3de8b710e1203b413d8a7906160c54189877505c608840bc8a4b0492091c29483bf0b0e014c2388017081d05e605382c5035e1a22076c69b0f3a1ef4384827b068205e40b3822d049603b425e82030b25092e1068708845b16542af85790af608340768225937224b20f4c00d0e4e15d43ba8311001a010c39385750eea15f4447870904021a6c2c9859503d20d040bc81670407083456080ed0c8907a62be85950e4e223c384869b050209e423380a714d61912006c043001a07a410041ed972e0a3c10a41e9860e0bbc0d580b902fa044c185809314c603c20d5c17d154e1b62070c0e11481003600682010086204c185831115f60b8c5ea8159857e2e2c3ff40e190d6223c33b400d83d208040be804314c20564070847908f611c4189831506220c2c0be854513e609fc13d8a7b01ee00340d582e30b0e0884294824a83572b6c37c400d801a014a070c159040207a40be8a61195605f4262858f094613242a280ad15520c4c18a8a150bc617c430180e1121203d405e8b2f13e609ec411837d13ca0dec204822509ca158c0f681aa82b307a41018471040205f45308313062a15140ac822d073601fc17080f6873727cc100422d900e0d0a0acc20102b20a045474159840205f410181e914c20c5418985450686174c0ac8a150be211e411680f101ee101c26384a309b6038420180a30ac908b63608203840205f453081e902fa132410180870685080e0be84c5094613242a280ad15520c4c18a8311142a018c2f185f10c1a038448480f506862cbc403840704060e6c1d7822d0812158c0d544078ba618ec403803b07cd0e0e0c983ac85c3101c26e42bd84f626b20f4c81304010566238857918b21c6c4f6404380860804027874302fa056419e83110e660bd40f44159809e1d1c02787430402010c0be815903d31b5405c847b10c203dc009803e82b3013c3a1820100861bd40be89d90e720cf418583110e621ccc17188a702b20af423881e90a62161a15ec67b118a0a3c28484c907c207a4298893a83d32fac0c98a0a80870804027874302fa0af436a8043124207a215ec17d0e7619e405c847b02da0af407880ad09e21e1462f4043809e1d0c10087470daa07fc409830b06221cc439982e503262efc08e8042840300b402786b30d8e0e0c35782e104020c4435b82ef10610806357841f040211c44ff4201814e19a435d86bf0816157c1f985950b261b1448082010a7a1af436488bf03ea1ad2170c02d0d66184c01686c70d66107c35786b316ea0b821c1c02d009e1acc1c1830b06221adc17782e3036e19aa1c1c5db005a1b1c02786b30cd21aec35f862108f61ab454a89d907061442310c0a7146e19a435d86bf081e102c2af859312020e0c1ac84d91582145c31545db805a013c35985db0c270c2c18886b705de0b1417181af0cd5176e01686c70cd21aec35f89d9138a0e0e100838289df0c1c27782c08a23134436444ef860e21ac54a441f860e14d2170c2c50d6502062e989d50c762ffa027c02d009e1e1c35c80bf134e013c3c58787005a0b84040830b0d72) (q (ReplayFast.packedGroup 6 0x1f429a82e482ab16bc2d6807d02aa001c40987e882ab001c075830b06221dec1728155036501ae2d6800701d601b40ae807d08921d8415f8577141201ac150415d80da105c2d689df143a0e6c2b687ee82b714fc2c9415989a6002a074caeb000d01ae504806b04de03a4166407d80da01f421f83c302ba16b40ad800702b228ec3bd4159800e0bcc17a874702b20d020aec15d05de1dec1888813000d05762d7806d00fa10fc2bb85050fd101f6036807d078616b4224821080fb001c0ad807d0b5a05743838a0f0ef60bcc17a834082bb001c0ae817d05e62e44575892107a10576622877a82b30bcc17a872b02ba1bb203ec15902b6001c0be86f50e82283c3bd892100f9056e2d789ce82b301b40ac84490b5e0bbc2bb877b0a0a06520acc5af02b2013e2c4833507de013c0ba41598b5e056c2c482ef02b21dec4cd8a0f07361f420bac589039505662d7815b000e0564409415b8b121132036c00700da056c3bd831107960a2a0adc235080205d403681f70e92056c3d880070b120cd41e384f90e5a31643d281f90b1201b419a800702b607dc0ba8235078e13e43968c59087614cc2df874908021e9411b870f052a11ac12744f980da08fc003815b02ea08d41e387eb02fa1d8c5f482d385c606dc2938ad105a508d603681f70e92039c2c4833509e6013a0bac06d03ee1d240ba82350ef505d603681f70e9205d400341f780da07dc27c855c83ef01b427c83cb0f62001c387803b0fd605f447d80a7058a06e40fb820d04f61cb21e3c433091a104447883c70b0d13e603683070dde166c488800688d706e4575428b90261faa11ac00700da28a4377830917ae1cb20bac2f305ea1cb42fa86ee82b7056c036800701d608d43b1415b80da001c2c4846b0e1e056c20083cb0fd605f40ba8749119e2bac55386ef0f4a1dec17a89210ead05d6003806d07961fac2c4846b02b610043d8870f00761f8c19a850105161dec5fa82bd02e90a2e036870f07961fac003817d0fc614043d8858908d6056c3fa803b057a1cb43ab85370876133c25187b10d4e1fc42898a8d0ec6131c29e83e10aae25f4195828a879701b4279436187960d820adc06d09f21f62036c06d0aa216042d7858902b5160603680070b5a1d8407581388aa301b42d687d707361d842b682710fdd105e2d6821080db29142d6800700da16bc20b84378aa21dea20bc5dd0b0210dc20b45dd85de1ebc3f4817d138116063df8746832b1fa45fa83f90dd901b60368007032a1dec2d685af0aa328ec3f444cb81a20c1c162444d89960e6c3e94211984e0e6c3eb41958b5a11340ca85af0b121c343a38551136a1d8424b82f5118a1cac2c384b7180d065617780eb032a0842226c589066a11341f7839b0b0111360758589089a15664cd839b0eb111361778195857e2e2c4228a0880db001c188806d0ef5057605b8a1680db16240ae844d00da06542d7815a80db01b42d687ae80db0574226858907de16bc2d687e1139e1d84138806d0fdd05760ae844d032a10dc2d68417882e154409b4417975e125c51a82f50016161c20b84108aa316b45718aeb0dd90b4e4b482d2882f134c20b41958b120cd409b80e70ab10576185844d0aa204dc0ae8a45032a1eea2a8c5510dee24840be85af0eb91546075830b047e11342c483ef0bba15442f8817d0be6074c4908aeb0da117ce49086f48be303ac185823f089a16241f785dd0aa216bc3848a071241154624b82f5114e161c17181550a4615422eec39b0b120cd42c0c73f0ab316bc027444d82b208421efcb7b100d0f3e20c81b9079d0f261e4841880db0d9c251830b00da0b3209ccb8b027107e601d81f8845b039c02741f982de24ca0e5c73f07de0e6a0cac1cd15d504e62c0800a801f10dc58540078b120cd4003800f0e921b34073855880670d9c07381cb0459003e00389e7001e00cc09c41458f961fba09cc589066a17c42c4856d07de1d146098730801f279c007803381ce162419a85f0801f001c0a2873e800f001c3b1800f000e162419a8195006616bc0168c1107be1bda019c00f032a001c2c4833503fe16bc0198139133506560a280070eb1003e35a8007828a162419a81f90bba003c3ec870f005210e4223846b000d003e2ee81f9028a0cd40ca85890e0a09cc2d787d50ada003a0fcc1450b120cd40ff85dd089a1f6406785f30fe218140fc846b107a00b2302c5890872111c23580328be7162419a856d0ab300b4279c5b30fe911362ee81ff028a162419a85f30b5e00cc2798195889a0652279c7d509e615622f9c589066a15b42f8c5af005917764f386cc8a23072413d89f51369077e2b3800d03d208040ef4025804a008c27441458b1217742b681450d9a144423541458bba15bc2b68589028a16b436587e109e61fba2eec39b09f31fd42d9800c828b1ad43b18c1113361d8422184f88143051405081ae8bb70c4436c830715b517660538a808b17149c0db84d48aeb0bbc2b1c86b12d5154656882c88a730c1c2c3415986160c440ac453582aa2c0c43d82d28a231fc40fc876284e709cc59544ef84660e1a275c4eb0e611376377823d0e910f4617a82f30da5050e19e833b0106050a1dac8f90d590da612c83b481032aac0404251869609420f6cb8b03d90a4e1e8836882bb0bd42a8415b886e0572025c15b0095) (ReplayFast.packedGroup 6 0x16bc0ad82cb00c2161402a82be80c3010c20080eb0b0e0c1c0cc80c500c101d608280170f9a0c2c0ba817d01421bc405c847b0a9a043c5b2877d061a01d2050c335020a05d425d85bf02fa056c00b87f906160c1c0c985630b0e1c442458bb903fa005c082830b060e17bc3be8c01014105d60ad8105002e0c2c0ba8a6306f505d63788bef0a71059e00b81050f9a1aa40b3417385ea1bc20b3c17d026505763fb812d8a6e323a050c30f061a05f408280170f461f343548343121203dc03f85d3035e2a8452f4075817203dc05c816f06f604b409880750141056e00b81050ec9050603f827b104504162d2810502fa0c62082c141020a29842a2813282b315fc2b241418b4a1ef434d8105026702fc00b82b306860a8c12c80e916aa24c2082c10514ea04cc1f985a30a8227f43764133860e169418587970b461fa45318a7b1211041608285a30fc104160828a75026605f42a0413386160c343cb8b7f133a169416a8401066a03ac099819900c211c43cb8b7f0b461f14376870d0172292c09680a106f504ce18385a30282122c259806108de04cc42541418e1a0d0c183827b0e5618dc2c3872b0016092c034889a825316845f8411f8376079c4e84105861616943cb85a30e8e1de4177856316ca043c3f4817d020a1bb405c854c820b0bbc17181050bf608ec35241058e1a12f408240ff97a22ee2074c1411505031631786628107232c4b5867280ab06b4331404d80ba0c7200bc0070ace00340268055000e159c0268017018a176c19d800d067a059c25d85b30105034e154822311a5020e041856707aa1e8435187790dda15f4183859304b629ec07440c5809a05bc1bd833d01b20c2c1668092809b001c2b3800d009a031406983d506760cf404181670b661e8435187470e56179c13b85ce81a7031402680070ace00342d983130f421a8c3e287470e56179c063ca1505da32aa062c04d002e07fc0038567001a12ec20080eb047e031453280bf085e16cc4738999124e1664510801d0d320edc324848108ae18dc06340c582de02e419e834314c203dc18a831300fe0a0c4038611018a1cea026c017000e159c00684bb111e01342d986ed0f421a8c3e2872b092201b4069833b067a09dc04181670bb203a62b382250c8a1652069c2ef06160b8c291876115a20b2a026c017000e159c006816f067a0c2c2ba80e8802f001c2b3800d0802005c026405594ca26a4069404d81d6034c1888a2b067a058403084910b661bb200bc017000e159c0068a651532013200bc0070ace003400b80550b660bbc395870d0dda09ec248833b00da0c2c29482e3044207ea02ac017000e159c006816f0b661cac490870c802f001c2b3800d047e16cc35187c504621c343768ab1157605bc05c833d002e0c2c18a8b650bc6043c2ef812b025a0ef402a40c78dda12441ee40c5818a09442cc40bd818e074415c4033806601ac25d88cc80fb0c1c26f405f875e135a026c5b30e1900ce01980e900d500ce03585b3009a01ac03e83d509761e84351811f0e8e02f438680ff00661fbc2338c850f5e0d5419d833d09b6020c0e281d703a617042fe860f0306017c141403380d61bb40c8870d0f42001c1ea84bb0ace00cc2278047113e043406c80e5014e1f841f98a91044a056c4f5403389c201ac3d783710066080c3f040ff8e1a1d1c35183d5018a0cec19e80ff05720acc0b98163190a074c2b083df0fdd02f635187a1103231fc4da80bd0ef1047e25d823d0dda0f144da82070e1a0cec19e81e904ea09dc08f87ef03ea324c4af80fb16ba085208fc1630d46178431a80070f42159c10081df07d2101c57a8127025213da026c06b09762334035804d01d316cc3b0404d862201ac069806b06160c4403e80e902b2047c53285b306161bb43d086a30f8a064424882f505c602f411081d305620ae423382a5014e031c2e4813b142a013413f8246823f0c2c0ae80c50b66048c22787a10d461f1463f82b90e1a074c395899d023d0576185831101d229920acc30b00d6299403585b30f5e0d54567870d11ee24643f080330fdd03fe3d78b490e8d03a602180d38b661de203ec06b0b661b2a035c0070ace162419a802d001a1b0a027c6fd06962b3a003c04f0ec6013c03e87eb000e05f4035840101a61e943778589066a03a4553877b0b0e16fc46d8be917a103a602787eb000e05f417a80fe81a7013c035800700fa034c3a480b710221dec07481590e5a1d5c21d897d061624420acc0e9009e01f40698749000e02dc408877b047e244418582d281d3013c03e80d30e92001c05b88110ef60bcc39681d301d1034e027806b0d4e162419a80d30e5a0c1462c81590875034e027800702de034c027859b0679034e2ae89210e1d01f602784f280db0bbc2c3406b809e1f643fa85b313d20032027c06b009e2c44036404f80da013c440806a809f16242ac806b04e201b4035888100fa16245e0839b0b5e137c027406b82ba01ac0368721000e16bc036806b0b5a0574224807d01d605d421b8baf01a6125c24a85870016148402c853a81a7065426a81b701a62bcc1c341958756149c1c3417580fa0574035806d08922ebc4244155836225d2035c15d000e01ac0aa86f7080201f439881cd15d61edc4ff415582ea001c40981550b5e1f1a0bac00702aa03ac18583110ef6))) (q (ReplayFast.packedGroup 6 0x1f6c24b80ff17da1cba07fc00d002e00143ed84970f4604840be854514c205d43fb833d0efa0c2c17a8587032614c407f4005824200340be854514c22a9c002812315b2204c1a1830b04b2031c03587690f420bd40c982d30bf5048e11684970ae6072a002c22d092e048400681230ae600140e5cbed0242003400b81ca800b05f4073854514c2005c4908ad910260d0c12c827f018e178c301863d00d60d340028397073a07ac24184ed0177163c262406b82fa0d0c13f854514c2052405d84771645003609080e7005a15cc35d86690d7e1b3c0358b1f0d6e0034356849705ea0a5c2c3825b0d610036073802d02421aec33486bf0d9e2c7c35b800d138a15cc0bb883f168a044c48b8ad906d20964238847d052e1ac413f88430b9e2bd429f83a7158e0744111436f85ee0b021a3c44b005105ce0b98331008e0dba10cc2650a8d04861a382190e4e04844de421984321c24288875c876f033c16181b100150866090874316b204843a183bd01d60edc3c582c3019e1a2403587ed0eba308c4388235008203f410c87e8877b0edc3c586c702421d0c344886b05de0c1c3ba86e90a8228ac3f643b782421d0c2558688861f06d41654121868e048418787e917461c2434d879d0f7a0ef42fb8c7f076d0ef639385f7038e0cd40738589005a23b4363877515d607e4374430f866a048407387e9077a1c9c1e186e90a821fb401686c704b60c3c41343c3866a039c1e185a300590f0e1de87270bea1b1a1dec537052a0ef41ee813f095a076434443bd877a1ba43ba8541066a039c0168a290d8d0ef629b8164876f0594374430f8d361e743de822502ea1ba417a877482c70c3c0b1833c86e70974123412182420d1e088878a811707d404541218fa6039c00685f680cb2e1c611837300ca0482101c0731845003e3b085a1167a30742b987f7001e001c2dc41b786ce15c44b64059846601641c340458ef21e3c54f85b10a521a940d881b5036e0c5c17184d904060d1c5718217042a0114145426d81061caa115c22b04d906461158190837f08ac0df4373845625020fbc22b03ed08661158218868308ac1b9418984560622198c22b06810c96115886c851b08ac14641878456061a147c22b051d0c861158324861b08ac198420384560c82038c22b00e1070611587fe82eb05d413f8aae82eb0a8c15881c1056629cc101830d02e9008601088d687571d3c2da87608747129c52a84c4870702dc56e400b8456002a1bdc567000d05562708154842313842c5408b8422022a0b9c173011509ce139808a84d709ac045410189c204021b9c8dd01150dc6213808a86db246404543419006022a19cc4e107450c76443808a86330db4045431789a2022a0fac1f501150bb627e808a85bf140c04542d989f6022a169c4cf01150aa6270837285431384287428b89c21432144c4e106e10a0e1e4813a84e3136400e84d684572e2c33f408b811608aa00cc311003109b617f8289117a0622045c08b0fdd00662be801884bf10d4216425b8a5225c212bc31f05c5094608d88a68117022c2da878c849f10e420a424b85460b7a111c0e70bfd022e0458745066a12ec073824b0b1200b436482231025092e2d187f282930acc15282b902fa03c407b833d0686052403f801117850556171857504d9022e0aa82fb011508de00b80328117022c115c7e70b661fba045c08b0e161e341258589097608dc3f88567005a1b2400687d5049e1bac0688307092e08ac394827b14f2280c3bb830b17a201b429183830b7d093e11b87f10496159c3c684bb0b12022c385800d0faa00b4364817d0246248451587290eee0c1414b848709de25d2045c78d046e1fc412584bb0ace00343ea83f90dd625d40ed8b130115092e3f985a30fdd08de11b815582aa0afa11bc57305f61e3400385a10fe508d60f8847f184508ae18186a1101d08960b780b712220acc1a1831506260a9415c854b01ed088e34f879f0f820c5418982230dd61fbc18887770616005c3ea88a705ea125c08e84690b0d088e05b816f0a0e22c407b40d78f12035c3c6417b82f600d426480870419088634287830efe029c51b8855033e2022055c0ab083d084602385030435081e2de87908347039c50c401983d2006446982db0b26147c0d1809b0455080e00c8b2284030ac415c82a3016e1d9c17a86da806f00dc59841fd845a1e4a0fdc2b9014e13fa0fcc497174907de1658957066107a618b82d904be164a0efc5910b2e096457a400983e200220e5c723092e048c0be85670e3e1c6c33a8b1f0e2e0bd42c3805508ae0474417849b098a0ec4241864b0b9a15e444e85948377001c39685b10e3106ce38c81c90df506665c5800b01a206c4161419584f61c320c8c197031200b20c1c3d70cc2151a0bac277067505ce0fa854882cf2c14474415d83ae2d0a0a0c2770281015631b88d90a621caa00bc01700aa17da0adc72f1132198a099c257067101560be8054820b11e42a7405580aa0cf2062c32d0595028643586a480eb0c1c5db4055802e041402a841b0d5603ac3b288971411018623d85f680ab041400b80550e96005c0b385f680ab041400b80550b060c2c3b285630e2205740be85f680ab041400b80550e9602fc00b81050f9a1aa41598927054611c4099877d0b0e05bc0b94055820a005c185833500ea) (q (ReplayFast.packedGroup 6 0x74c5eb8779003e1bb402ac9af03f1007e026876110360a9c1528ae703a602f43d086a302ee245c089801f018202dc49082590616174436580230c3e23dc1b6825509b21f8458d89ee809b0134395805502260c2c02e877905e609b202ec04d00aa044c48b82590ec21e843518a290856058c40c86cb0fee10bc101870c80ab1d8405e87d7066a1e8435185730dda0174215881910161fdc38681d7038a02f43eb8573066a1d84376805d1022029c3958309104e015422b82a305aa039c3d086a300ca1b2c0be80ab0aca04f41a185cb0bd201fc129841d01e9017639583090ef207e402a847f070901362b080bd0fae1e84351881b05620acc395804d0a5214640b286ed02ee245c08980af04b205742fc86110cae2d04297805d00f20e6423e812f05ae0462026c56110360acc05382b1038a075c05e87d70f421a8c0b386ed122e044c05781c704b205742e8847508fa184430a83d7168215e42bf804c82cf1cac184882702ce01520e3c7a10d4605dc48b8113015e05745a94127832e062c038401f8f421a8c3868195136a24840e38a17003e049c1b98428817b005c36584790fee17dc0b486ed017a1cac1848761046212043bc40bd88f217dc0b486ed0fee08fc5eb87610ef20cb417a82e3017a2b4406240bd88f217dc3b081690dda2f5c3bc82f5118a206c3fb832d05c602f435187a10d3218e423382a50ba2074c4ec85150a4a08e420f82550b3e01c41ac849b00e62ffa240c2ad05aa204440580a700ca2b8a23fc32d17a111e62008236855f2044573877905e61caa0c9c193055e2a4a23bc5c90851104e0a4841288df033c0194085810a1312234c4830989103e17782fb0ecd01ee023844b021901de03b807b098d021604284c2870f128c12942df88e22e7c0a442bb83b6199211dc1f5175104b6002874b00ea1c44096823d0d9d0676002838480eb24e43b2823b033a1b3c00581f1176e0aec05380750de205bc1a18275145e085211dc4690f2507f611d8386833b11dc3d98047081e0d4423c819d0fee14240fe839484bb102c0cf83f70875067612e87db08ee1ecc23c80750de211ec2078351008e11bc234879302ee13241f08395071a0b7c1b2819d09d20794475876488f311dc3d9825d0fb608b422087e500ea1bc423d8915014e24e2207c4770f6601d4378804704ba1f6c23c8409081e0fcc05387e508820424072876488d714b4295846a88f3097403087da88ef09743ed87a30d520d545db8305060e1cbc378892b0a5a14ac3fb80c308f6048a237c73d0ff215a42b5898503ea23ac3f243f584c6060a061c409081e0fd41fb80c3080a11ae0e1843a88d30bec5db425d96ce2c1a00ec01d00360ae2125c1fd071904f615180e7027a159404f85c70b8a092c16d825d07a511562ba8758889f10f4264444d894607a2224c3710cc5111e2b587e50d2a2612096c4450e9610fc3ed87f7060e29bc091817d025a209a222c0050fed10fe00b8a6e80430d7430e83ca802300840084225804208920efc02103bd10f60108a12828300840a0443b8042202221bc0211641050e010814288670084283442f8042201a0d7c021035d06160108184885b00844c5442b80422c7a214c02118f5109e0108b9a883f00844f640538042014a20bc0210bd5101e0108a1487e3008442143ed804220521d0c02107410fae01085c287d300842e643df804218fa1ebc0210c650f5601085d287a700842f140638042018a1e8c0210bc10f2e010862c879300842e743c78042185a1e1c02110450bc617887d886070bec15f41dd922a21a423d8351045a08041c6406981960ef41e1885503ba0c0c03485870a6e1e3a1e1c0cb077a0c0c00b8ab8877b1ac400b871880d70c64214402180d60d042b4802080d71f242d087cd000e01aa199c1750665072e0e5842a873b033c199c149082907a62b6833283c715f40f440238046078a0c8c56f109900b6284802c80cf019c0c840058b6a00121cdc37b07350ce62b68338833712ec0cd4397897611521c2c4bb0b7d0e0e25d84b486d312ec25b4121899a04820cbc1970241062e0c58120855f1214090429d8866048214bc43d024108b6227812084470fc4090420187da04820fec3eb0241072e25881208327123c0904175888e04820a4c48d0241048e2d9812081ff111409040058b4616cc00240c78b4216c42d7800480d716c43c1402d853a2542010c3d307ae1392002c0050042001c24c4021840e0016073802d0242001435c87930efe1a143c180110db600841588b8f01ce00b409080050d721e4c01082b103fa1e0c342877f00221b6c24b857303a6316438c40218042029c00281fd0242039c01687830d721e4c342877f00221b6c1578201104e14a41c28a96804300140fe812101ce00b43c186b90f261a143bf80110db6125c2b982b305720a8c3b3829703a61c62008c0ab01ce0e0c51480b702e20acc07b82b90ac20a94008800d0042128c4f08b3f17b217b2006c0e9162d0016090800d02fa29842a2800500d61bc43d180b7029101ae0028121001a05f4073854515b2204c1a180ab04b201ac36e8b15070602dc20d80f700fe06ba035c121001a204c185822d02fa29842a28005154e15cc11286d900d61b4c1e8829712fa1b8a035c17d0686204c12c8ad90a8a298403580c6800b003400b8573000a) (ReplayFast.packedGroup 6 0x1c4c1de80270e3a010439281ef058101064758bbb0ced009e389804108021c6411b872f004e1c6420082370e5e0ef416180690cee1b4c03c872501ca23dc1b8830b0512044c0b140798586029c1f98181081901061de8719011a15cc0ff84790e5e308c02081350cee01fc05e888a807b1c8c38c8915014e0b0c03c803d0e5d023e24f857b07522f6404283a30859023639681bb169d01e611b872280cf1c3c5d980670e9200143fa406782f2019c1658345057d019e3c8800717e21fe202dc27b078900f6160802784522844165830b0226150200ec01d076e1f6a00ec711003a009c185803d0675009e01e8a2d04120724013404b858e09bc0388c15021900f613d802790ba1cba00ec73d0ff21c443d186a901d606e452187b3003a08b422087e50ad60c6c2ad84d9039e012c06c8a911386129424e8b29007a175c2ea83df07a2145c54d401d8e221cf452187b303721fe4200801d088e012c06c80e50fca25b44e18365005e0e4401384db05420d44125404b9872198a00ec04b08921cf4388801d066a0ce402d802f1385016e084810b01960136033819a80971c4439e87f914861ecc0dc840101b203944e187e5005e15ac4b683650722009c26d82a106a2154c1c640278f660b643fb401d81c60b3400e80eb08de054400e80e301d6012c083844b0065007607182cd12e61c4418589b502b50026075800900661d2c00e854080130074062841b004e0334431804d011e038c07c800901be02340b981250c5e15cc03c817502ce025c1e6805b02420e942ce84b880f3080403c4173800e16a43a4412581be013443181f10311037e00e804d10c6023c0718071029207c40ba840304d208540dc88c2811f013400e8175024a21d4085404d804e218c0cf8737018a106c0ff802f008e010407d873918460dc41f7874b06ce07a425484e909ca0e042a1853f06a607ac30483d6804f0ccc00ec0c51702038c06c804d0e96023c0388041004e00740fa8331043a09ac1b28190804f0314026874b0946009c3a4856b17020364210855f0b2a0c2c06f408f818a01343a58b8101c6023c50787330652037e1b6844d01be1ce2047c0c5011e011c39c8863089a0c5a047c1f3043a0a3c3a3404d984601340628b8101c6106c00e81730e8d007602080c5003a106c154808f0e722c6c0f28189843a059e14f8746811f0104225839310c607c4047404d81be031401387490ad616245c080e301b219e420d87390e8e05cc1478b1b06ce07945598425094a308c0398041009a085428b8992804f15cc00385a10e9500765c08863003a1cfc1cd874b1846010406280d90836059c39c84510a160e441548316803b2e045c182c710c603ac5c0873f018a1d24019874b0ad603643a381f7062e009c00e4167818a06dc13941658e7e08dc3a540c5927a0312092c041021b065c08540c58fc22104333810d017a03140dc8b6b0ee6202c3a0410d821a1b9c02e87890fca03ac01981250e821e6c34b813d0ee630bc392814383a6015209ec2a3062215f41bd842b0b2a078c0a14125821a08f4373410d80ba1e243f280eb021a1d0401980cf0531043602e87890fca05940038573021a06740ba410d80ba1e241a087e5027a038c33381190ee61e6c34b82e90e4a04341a1833d04fe09dc18a8432821b067c0b0810d014e0acc15c8561054e07445bd8476821b04345d3804100e104665538119024a204209ec66710f20c2c19e81610216041c02080a7102204f43b94165846e1f420b1c297039504f628d8322823315f41888a5a81d30a1c4d5401d803a001439c40bd846a0a7c611401d90a6007405e865103e207b205ec05d0f0203ac0208213184603a200ec05d0f0203ac00e8739017a01043288c2303b603a63d98b07006502f6328807f83e2076c10d401d80ba1e0405e801d027a0a3c071818b021605d403f88930f65007602e878102c6046407d865103e2007438e829501d102f605e816380820a7c09ec8ab0ca1046602e878101d602f408c80e30316041c0ba803318461eca08cc0bd00ba1e04075828f00e207cc10b81b918461ecc01984db02ea0d4420940bd817a0a3c03881f3042e06e44058ba70ed502f602e878101c602f400e871d0ca207c4074c1d9042d007634581d315ce2f5c12a82b109b21dac00e82a5013a0ee445280ef08f21eca05ec275052a245c38e86df17ae0cec3b5830b04a101fe11b87a680bb002c0d8805c80f3088c145404d89d20fd4559402d8b62017402687b110ca06b401687f4809b0134072886f017a21c40c4807902150136026807f01c60c941ba8341022203a42d88865051622aa074c5ab0b760d0403f80d90fc61fe41b3819080ff01fc60d40bd80ba083c0208321059101fe2dd838880f3110c432405d90fa0a3410a804d80820c842014019809a2f5c00c404d803e02f43eb804d02922c2400f80bd0fae013402e8149055e161a026c779009a1bb400c801f017a1f5c3d086a302ea1b2c05b82251052244413b827f01d20f1a02ec529003202f43eb801f0292074c0fd404d817a1f5c17a88270a5225c400cc04d0d96006402e877880cb05242c3405d8e56007c3d086a30bee0894170404d803e02f43eb87610e56052415680190ef20f7429484d90d4a0ba45714019803e039c3d086a30546202c40880190bed007e05e87d7009a)))) (q (q (ReplayFast.packedGroup 6 0x9c1778082813b0274177803300da07e4243813f03fa19aa04ec08d05de00cc04e80d10d5a05dc089892106161abc2ba86b4813b14a45524097823204f2046c1230d95022644c8026810b1b3c0bb86690d760d0c56c833d06260c4435b82ef05e61acc013827f086502064d282be80fb1fdc03dc0070b7901e65ec808507a501de0428bd9010101261c5804880df0bfc013405394520242025c257042208ea01cc2ef02a9008e295852d07bd000e001811300de09dc00181770ad2248403d835706a60d2c01c805315b205340a384c706ee13a4272802309b214ac1ef865b0431008e0e1824103d6008c0958601013a027c28e83de807315a403e804b0071014e2b4802500f60d2c037827704fe0f24301800302ee248403b835300a60fc203bc569004a01bc13f827707aa194c0018177124201ec2748b1b09ce0ddc04484c70b1e12ba037c9170005018e37b84eb0e9900e61bb84e4800715a400182770119000e03d835306aa0d2c2b4802500721394273837706f20af4001860100ee132403e84830c960fa4029c52b09b2070c0f540038ad201ec01c84e506f20af41bb84e700c60d5c1a983550696009402980030c0e180c30480790aca069c2e282a7014601bc1eb807d02d605fc1e4407d812e1322037c52b00dd01e603c83ff07be027c052852b15ce01be26c81b9175601f2001c569004a01ec1a5835506a6018c01c84e506ee014c1bc82bd09ce01bc2b280790bca000c0f540538c7a014c1ef857909061324261816b030a2d2a03cc46108b6130a037c1a703d5014e231845d098500e603d835706a60d2c2b4802500de0724564827b041226b427181e700720df403c84c702d601dc0c180530c1629e4117406f8ad201ec1a9806306ae0d54012806f073e02240b5817f02fa01dc0c180530c16127c2bd8595066e0c4405d81b903a601f205dc22f048e06a40d2856509d2116c1bb84c2811301ec19e804b8ad202ec1cf80250186180c04481830b1e163426284c708b60ddc2b284e9034e012a044c5690942022426284c708ba116c1bb8565034e13a2061c65d080e151a05dcb9f07ca025e22c84c68113053404484c680ef05ac0bf83d280df15a403d834b06a60d54012806f0a5615a4012807b06960d541a9806f0a7e018c26c81c300ee18f424180bb02d6025c26240bb973e009429f83d50792194c30184af098602261bb804a80ef15a401286010c9a02ec25783d300ee09fc0bf83e5167e022205dc56902d6012c1bb84c7012f053419e406f87be0fa404b865b0c9609fc2a3848309e20fc2031c56916360d9c272826312aa01ec1a98355069600940378ac900c501be1ef83e907ae196c32581850a8e120c05d8b9880c715a458d836709ca098c4aa807b06ae0d4c1aa834b004a030c13f80630342136429583e907ae2c9c325818508d1018e2b4836709ca098c012804b0046181c1fd80630846052c03740c38ad22c6c1b384e504c6255403d835706a60d541a58025012e14ac26c81c300460fec28e80a30845025e1ef83e907ae196c32581850a8e120c19f8b9f086d01ee2b4802509b6135c0dc81c903a607540e182430a5614b403d808b02ee05f406183df0b8a0ff404b807d06ce255204bc473081101f606f80970d6a1b5c070807d0e7d0386612875a81bf1c1c35786d1184a1c1204bc0c5012d030e0bf816b0ad200941e9808d811a0cea04bc6c30d66132c356408d84ca0982045c4d700ff136c121834280f714a41a6834b0f42136c1bf81c903a6090c37e873700f611c426085a300da0cfc03a83110ed101ee1a584db03a61cdc0dc807b15521b74265879880f715a45cf852b004a05dc26484c500f60d341a581ab09d2136c1318243067e05342c7818280f714b42958569004a01e41bb84db03aa0914097813108ca026c2354079804a13a4272826313aa151c0c1865b09420f7a017c52d0a560d5455480c2802b16140308735002a2e141684015802a018439a86db014e033c4d288550f1e29bc091874f0d7205c441f81710efe009c07b802f00f21bec0d989b1159223f405a84db0a5a008203cc1f100fe155410a4061800a1e3a00ac02700c2010400a87810b6a1eba00ac07b011a1cd40028079002a022a046c01500f216d4045cae1104d01ee48e8078802b01e4013835f002a022c03d87348117125c5e5407b84b6209a00ac35f0b6a252c05380d1002a1de402281f88083010403cc78700d316d43eb4041804e0104030c301060e1cd417a8bd70ecd010602080610b6a2d343a340618082009c0a18bd71515015603387628083009c020873503a62f5c02a87668083125c068841906ea2b94413401b8b3a0482009c35d0036004c07b403d819e01ea013c71500d200f43898027068a010415f404b89ca13a413181ea804f009c01ec0050e55009e38c80270e4600f438987230d620fe436980410586029c005816f036a23ca020c1b10ced00f61db8712804f1c4c38c8401077a009c02082370e5e25cc034830b045200f4089822d009500f638c8401008208dc39783bd11d61c94114897300d20cbc60a830d00f2018401e407991d61c940ff81350586022c05382a903b901a616581b50ced01061de8719002e100415f80e103fe00cc397808d11660b0436980a703c206b453e88eb059e0c3439280d901f607742b5896e804f) (q (ReplayFast.packedGroup 6 0x1a4c19a827b04f20a0407788cd00b605f42c38471105a13c426483d10c6a0444018809907cd04460dc8205077d026601d88fb01ea02640d7410f8e7e001c00cc005003102de18888cd102600ca035c43505b201ac18c831d0936036426380f507c22602020c0b7017e010400940a5814a0f9a077c00d01c10376244801281a715f422b80d30b2a126c49f810f05b60b7415584d7044e109a06ac6850efe136c26b81d508d503461ac835b07d9033629584d8817b04dc3a4407581a2004a039c07512a601cc05dc1230231025e2d1801a80e7025c00d807f00e6027a04bcbf500ff0c1c009407585f61bea039c5a3032a245a02fc5a10035017602e8758809b2b340094049819a004a014c0490025006e00d84450e95007605380d111f605bc009401b803a1e4c17d80290036247c3ed401b8eca10040268013003a006c3c98075060620dc08880a708f601cc06a81ad11d624543f2404d825a1fda00dc01b0f25007600e80298d9e017c3fb401d80ea00743b2401790320242009c6ed0b6a02f436d87bb0dde03bc37880bb0682005c36e866d00060134356817d0052004c26c8271038601fc13b827f15b20f4c1e185c5179e03da03fc6db009a27cc35640138db60134356817d0f761bbc05d83410006005c2968097002601fa04bc0bb0a5614b433687bb0dde005c36d834101de1bc402686ad00521b4404b86d50ad21b7430d83eb0af6127c27a8a3f06161b5c2ba86d8805305f400181c9136209ec10f8a03005214b4009861d080d01361a087bb0dde1b6c05d866d002e000c36f80970daa1b9407786f10ad2033c02686d114f22a0436c404d819e112c01e8047029e013205ec1230dd902ee00b86e5001602ec26986e2817702ec114858700b61bb205dc0dd0da9005e36b80bb0db6100411b86f101ba005c3568121024a002c05e86ec824b0aec36a41218dae037436a86d106d602ec28886da81df168c37640dd800a1bb206dc1bd054a0ac205dc5b50dd902a629783a10cb10226044885480bf017c09686f102e205bc2db405f8f46048c07780bb01520e6409686f108fa1324149805e81870ecc02f40bb800a1d2c077843f0fb6145404f805b180902a63d180050e96048c07780c3074219641f4864f00ea1c44354852f025a1bc405a8a89087602a406e89d311f603c421e80db0175030e0778123000a1d2c03a8711025a10fc37887db08ea1fec3f28121014e030a090c8fb12b610d43d940ef800a1d2c09080050e9601d43888125025a1bc405a843f0fb614b40e486a90f66198c0cf80ef0fca10d426d83510822134c60140ef81ba03bc26d40dd81ba02a40784125800a1d2c03a89b10e21048603a8711007623ec15e80a7106e1e4a00dc9b700350466007870c81630fdc058840a821b15cc0038bb08217027c12641098202002a061c0e3001502ae055800a80fb100400687f516ae100400687f50b1201f2013c0c3004d005611f8014808308fc02041079602009a082c36f004d016602c80268203272401340fd8456009a07dc1bf004d03e61ee802681e7223c01340e98202009a071c89b004d02ae119802681430c240134073847e078202dc537004d015e179802680930bf4013402d85ee009a006c00f0e1a003436587d7005a073c024878f001e1c343d086a317f220dc37683c5014e1a9423d8ac9146e041412e4049805a003c386800d0d9608f4376805b122d00b63eb81110bee08dc3c7400d8fae0514007870d0ad2005c3c782fb0d460c0c41b85a70372029c3fb84d909b6276429483b90b0e0444238817b146e2454496800d082e2b044914029806a09f200dc85f004d003e00d800f00921e3a007c01b001e1fd400c874705de028200dc761003600a4071874680531de400d805d0d9600b451486ec80371e3c00d8761005a1bb40bb80568037003c3fa878f00321d1c01487d7002e08dc36587f70ec22e1c0938c2316ba002c161823510e218bc07e80950036134c0c940298f1e00b437680290d9605bc3b080578d4a2fa41874029801e1fd43c780190e8e05d4014402d801e1fd4079802d01f21d1a016c111005a1de4024c04b0ec100b63b08335005a1b2c00787f501f61fdc5eb8291004e159c52882a30f421a8c15980ab1352078c15880a70fae06e40ae84970792015c0398187082a07cc0748049042d015e19a802705220bf41a4813b00ae0c8207dc00f0fea169c079c78f003203cc3a340f985f20282079c02d0d96005c3eb81990ec103863a380190f1d00b600787f5005a032c0708746805b00b400787f500321d1c5ae82c281c30064016c78f00ba1d8200fc01f0e8d003e007878f0ae6001c5ab400f805a15cc00780eb01c1003e4bc800f0ec2017409c40e389561a92007cb11001d00b62b986cb005a1d82070c7f50d96005c2de40df8e9e031437d40c3819e226c00540bb9472131a052c3d50c7500be1aa802f09ad028e04186b8813f0c14013409d813a29fa025c2eb0095027604180f2812f000c046c1d30191021629485371362009a041c6690d7600cc04680830d6e0c4404b86b3010a0274356849701a227dc19e86c502c22514141409d81061adc18881130119021635d866901061adc04b86b3011a162418380850d59020e04680070ae6162419a8083033a1aca041c08d013a009c041830b067a05dc1da4083813a) (ReplayFast.packedGroup 6 0x42da87348073006c0008035007a045c1a0801b0ace2b2400081d31306136c012852d0696012402185b50d9600e4026804105710136012808c8093074c00d84db06a223b40ff80010ae6010c09283ab0b6a0a843bc811b11520c7c12b88e50fc20d24087844d04ce01c43d78c15012a0072021c01b0002018201ec005023100e605f806c806b00d401bc07b003500d600d8007131a081a019c0750209009e02e87048037299c00d402382d2032200ec39502560e3a007c07f001d006e00d80970231006e2fb801d00362af4537401f839202e426d835908f6244c0b8816d146e0334227401b803617dc53480fb003d0076537801d004630f42fb4023804601fc01380f7012e03ba013c023055a017c26e86cc803b00740578023004e0272011c02314dd007e04b801e804717dc04b801f0035007607d8a6f080200cc00d40198156095a007c0cb0581002e1d18076801305c4416400387c60142000c0070002159c0188009003a19e439c800b000614a402d836300461ccc18880d28007048c39c800f0e82128c50787330006048401b4003800e048c2b386790e6e05dc41f8b9d098e0ec401a83e11242000c48b8ad90dea09d40ef82ed097d003e39c81230cf21cdc0078177107e006401a8bf50e6500d600381230ace15cc19a803900ae0264238848705be131426483ad07c6145416989d5086e04ca00cc739000e04dc091400f824204a40418813062200dc399400b800e0cd40704009800e000419a8139006200040048083003205f42298007003219e439b817d06ea10042b983350016003c02b8099007211c4243812109920eb441f85150526135c13883af0041003e0be800f08e2124c243812109920eb441f89170226026c28a80870a5a10da007c43508220d44045400b803219e40be80070ae60cd43a084a3105a131c1d884710e6200e4052811d0b0e04341b18111127e028417240098062001c0008573066a112c005800f02ee007401a874109461cc400486f5098a24842388039827e03e201ac031000e007419a85730896003c0bb841b068200d406280e50dea097c490821100ae03a41738157018500d6398801d866a001c00280e0801f048402480dd023a00742c3400b800200c42008375001600d4188844b0226003a01ac7330d02040c37c400b8896002c0628009094600d4048800f82420132005c00b0896013404981128017024c09d40018002002c007401d86c60432007c03100ea01fc090841906c2161a005c00f000200c40058039007a00740898123029210540ba808314561de201ec11302461eba005c00f001600e608980ba8017003c4da800105de00c400580e300b2121c2c3805b003a1eba007c00100620c2c007803d0ea61bdc04982ef05c6007401c403d8616010c01e831100621dac37c801d0582027c490817702461de200ec0cf003a020a031c03b064e082a01ec03100fe03da01cc1c10589003e0ff831100020ab403183110616001c079836d00721dac0018064800300c40008065007a0d1c041817d0686003c13a8509025e002a01ec00100ca00f401840ff8242050a01ec1ff055a00f41888062807b0cd419e881302c200f405140f780ea0b02032c123001d00060008031027a0194294814901fe117a000c007027a04d40418375006215cc19a817d14c20004251882d098e0ec42388587021a14a402d80a500ea0f3c16240a5922e044c1c38277062a0292000c135010628ec09e813500620004041817d0e0e1dcc3f0800b1242016402d848701f10006041817d06ea10d409880a700ea03dc0788145122e044c13f8277062a06bc0008140828b020c0be80070ae60cd44ad84710287161c09fc05b021904f609a8083013e01fc4158072826b04d409e813f00fe30f4039413f923e00c209ec03108960e7209dc113024104d601380308263054c162412f83b6092204dc4d9067a0d0c0e181d506260c5413f8241079204bc098809b0b910146296847d00a20d4c1e0402f88f600ba011c48708ae0e9400385730e722b2c398813b004604d209dc3350273048c0704135872e002437a827b1362245c09a4037823a161a011c7370cf20a7421c86b302fa204c185831506260b3406c80f1006e029c1e9841900462c1209bc003068104d608e88c0825b03cc39a412b88820aa2094c049049d037606e8414824f008426b40c388da041a050c32b0185004e0508012824b063c0094121892e004a08ec2f50025046e18080128197032c0094111823a004a087c11b002504362c48384820f16241c140c38b120da203cc3a300f1004600c8010802b100400a40218696008201ac035000d02de0078ae2806308dc01840af80621e1a00cc019000e006e094801a8133124c0834085818202bc21d406d946e0ad426d8619079500ce0198335000a03ba01ac56716b500ce0b283350b4603ba018c033066a03bc0188096806704343ec4031800e0cd4018812301dd00c600385730b120cd4018819d0e7d00c605b877100660bd401884df0e0900ce01980130f321a4c112873f022602dc3b880310e0a0c2c22a4031919a00c405b8771021e0bbc2c480070ae600cc349833502fa0e145018313062a01b4061803480db1324238808500d900d601a81b9058a029c56f8a4b014900d6487820d006a0292018c0b70ee2043c17780070066))) (q (q (ReplayFast.packedGroup 5 0x29c08540098006016c00d803f013e00340b8878100d61e245d680088027000c037810914b1003e01f800d02e2006c41f800301520a4c1dd84c8801b006c006800700160034057803f0006006c2b9801301fd00360058069000600a419a8121006616d40068747016e0a8c26d829b0569003602280f90ef1002e001801b080200c4006800b01de02240028734801b002c2008015001e3144006400f8036002c2b3800f004a0d02007c0230016100400a800f153200362da800c801f008401785b5003615f40058567007e1004018800d016e0a8c00782b50d821014047840902b20342017c0030b6a1b2c07e87788047006c2008031075500862da807c801f0a9c05982b48017003c00d84010015003e001800f01f602f2007c03f0042008c00780b908f607344944023804210040078003003600c4103802f01d602f417888cf1852008a017c0ed0605008e15b877a8043100400786cd003600c41038763000603ec05e80fd0ef60a8c2be80e7119e0082006c00d0e8d008652782b4803f000c044401d819e0412003c007040d005608c801b006200f400a8003023216d409640158b6a1bea007c00300aa03ec06380bc801700c42d88206800700fc0018035001600342008119003600043c780150d9600740b8800f0ec220dc05386a501e203641b8401d801a01d441b40158016006c000878f000600d441c800c801f07240b8801b0ace009441f80b509b60d2c56489b109b614b41e58021041623f40f38b2c801716d4001800b0036000405780150101002e2da801b080200c43bf800f0016007400f86fa803b003c00581ff017221841ad80228017000c00d84010062003c23d80a300162dcc37d80430162073c56482210581002e00d8401006200d42b3800f0efe1a14017878108f6000c207857d003a01cc0218ac9001600e4251811f01ae1d3a00ec01b080200c4342802f0f0207fc28480470682006c2be84010062159c342802f0f0211ec08a8a5f01aa0d4400e83e115da037a007c5b5000601fc543800f015e04844ff400f80360004007800300fe2a1c16084d90a5a01fc0538855146e067c342877f019a063426c843b0a522eb4056400f8b6a006c001800f0145000e001803f8036000408b4039803611ec08a81cf016210ea001c0030081008e0b8847b017200fa008c77f0d0a00440514003800616d402640038072074c01a801b0ace046435187a10046000c40f8b4501b6158415c80cd01820124042404d8036000401c81d3006a159c3bf86850046000c5a282b105720e9c0668561054a03041e580498b8a127c23a8078807300e402040438a5a0f62020c7470036) (ReplayFast.packedGroup 3 0xb408440058ae6003c00f80050e69003e0078009001a000c00880fd002e00f2008c003003a2962002c03f000a006a007c00f0e9e002441c873080130024006803f0036004c00a8010800b00140864015813a000c037800d0032014a009c009001f00143b040098016000c00483db0e7d00261d580130e6a00fc00d80a3001a05c400180f30df620fc05a809f0ae61e3c004800f06ea23f401d8289014e03d4162813101b206e41cb89ff0862121c031815f020d003e001878f00b600fc0068171002a0084007847d050a135a010c00b000602a409340158a2a00ac2c340098006006c01f80f30df6028c006800911fa)) (q (ReplayFast.packedGroup 2 0x4003806f003200140048001000603ec05e80170019002600d8001000e16c40334005800200dc3b1400180020014001877f0012002c39b834f0036068c3b4804b009d002e01681010c810026000875100090006000801a800b00340058003001200140578759004e003c07e8016801f002c05780030e7e) (ReplayFast.packedGroup 0 0x280030036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2295883 : (runProg 6 (evenMask 217) (s2295883,get4 s2295883 0) p2295883).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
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
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h30 h44 h50 h52 h56 h58 h62 h64 h66 h73 h92 h113 h126 h128 h188
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2295883 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z971,Z2117,Z3500⟩,⟨(R u7 Z341 7),Z1199,(R Z2353 u62 62),Z3907⟩,⟨Z581,(R u126 Z1542 126),Z2682,Z3988⟩,⟨Z779,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u57 Z3124 57),Z4067⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1023,(R (R Z2193 u44 44) u171 171),Z3644⟩,⟨(R u1 Z398 1),Z1229,Z2386,Z3930⟩,⟨(R (R Z651 u69 69) u73 73),Z1581,(R u113 (R u101 Z2732 101) 113),Z4007⟩,⟨(R u1 Z814 1),(R u37 (R Z1888 u5 5) 37),(R u128 (R u126 Z3291 126) 128),(R Z4095 u56 56)⟩⟩,⟨⟨Z184,Z1088,Z2258,Z3703⟩,⟨Z457,(R (R (R Z1337 u89 89) u92 92) u122 122),Z2450,Z3950⟩,⟨(R u7 Z713 7),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2821,Z4026⟩,⟨Z869,(R Z1931 u166 166),Z3317,Z4122⟩⟩,⟨⟨(R u7 Z315 7),(R u7 Z1146 7),(R u37 Z2287 37),Z3824⟩,⟨(R Z519 u27 27),(R Z1473 u157 157),Z2594,Z3969⟩,⟨Z758,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u57 Z2925 57),(R (R Z4046 u27 27) u56 56)⟩,⟨(R (R Z913 u66 66) u114 114),Z2011,Z3382,(R Z4143 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z992 u28 28) u52 52) u148 148),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3506⟩,⟨(R Z360 u136 136),Z1210,Z2362,Z3913⟩,⟨(R Z596 u92 92),(R u126 Z1546 126),Z2692,Z3992⟩,⟨Z790,Z1854,Z3211,Z4071⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1041,(R (R Z2217 u105 105) u123 123),Z3661⟩,⟨Z441,(R u57 Z1253 57),Z2394,Z3937⟩,⟨Z665,Z1590,Z2753,Z4012⟩,⟨(R u1 Z828 1),(R u101 Z1896 101),(R u128 Z3296 128),Z4106⟩⟩,⟨⟨(R Z189 u66 66),(R (R Z1098 u30 30) u150 150),Z2263,Z3745⟩,⟨Z462,(R (R Z1388 u89 89) u92 92),(R (R (R Z2461 u44 44) u64 64) u176 176),Z3955⟩,⟨(R u7 Z722 7),(R Z1653 u92 92),Z2837,Z4031⟩,⟨(R u50 Z877 50),(R u101 Z1938 101),Z3322,Z4126⟩⟩,⟨⟨(R u71 Z322 71),(R u71 Z1163 71),(R u101 Z2304 101),Z3895⟩,⟨(R Z541 u73 73),Z1528,(R (R (R Z2618 u49 49) u52 52) u179 179),Z3973⟩,⟨Z765,Z1787,(R u57 Z3001 57),Z4051⟩,⟨Z924,(R Z2036 u56 56),Z3388,(R Z4149 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1006,(R (R Z2164 u105 105) u122 122),Z3547⟩,⟨(R u71 Z368 71),Z1219,(R u126 Z2371 126),Z3920⟩,⟨Z602,Z1557,(R Z2696 u114 114),Z3998⟩,⟨Z797,Z1868,(R (R Z3232 u64 64) u191 191),Z4076⟩⟩,⟨⟨Z155,Z1051,(R (R Z2222 u105 105) u123 123),Z3668⟩,⟨Z447,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2414,Z3941⟩,⟨(R (R Z678 u30 30) u142 142),Z1598,(R u126 Z2781 126),(R Z4017 u27 27)⟩,⟨(R u113 (R u65 Z847 65) 113),(R u37 Z1907 37),(R u128 (R u126 Z3303 126) 128),Z4111⟩⟩,⟨⟨Z267,Z1127,Z2269,Z3756⟩,⟨Z485,(R (R Z1392 u92 92) u123 123),(R u121 (R u113 Z2529 113) 121),Z3960⟩,⟨(R u71 Z739 71),Z1712,(R u128 Z2900 128),(R Z4036 u27 27)⟩,⟨Z881,(R u37 (R u7 Z1962 7) 37),Z3327,Z4132⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u71 Z1174 71),Z2329,Z3899⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1534,(R u113 Z2624 113),Z3979⟩,⟨Z771,(R Z1814 u97 97),(R u57 Z3013 57),Z4056⟩,⟨Z945,Z2057,Z3425,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1019,(R (R Z2168 u105 105) u122 122),Z3613⟩,⟨(R u1 Z389 1),Z1224,(R u126 Z2375 126),Z3924⟩,⟨(R Z625 u5 5),Z1569,(R u37 Z2708 37),Z4002⟩,⟨Z807,(R u37 Z1875 37),(R (R Z3236 u64 64) u191 191),Z4085⟩⟩,⟨⟨Z160,Z1064,Z2253,Z3691⟩,⟨Z453,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2434,Z3945⟩,⟨Z701,(R (R (R Z1627 u28 28) u30 30) u160 160),(R u126 Z2799 126),Z4022⟩,⟨Z864,(R u37 Z1911 37),(R u128 Z3307 128),Z4116⟩⟩,⟨⟨Z293,(R u7 Z1137 7),(R u37 Z2278 37),Z3816⟩,⟨Z493,(R (R Z1469 u30 30) u157 157),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3964⟩,⟨(R u71 Z746 71),(R u50 Z1729 50),(R u57 Z2919 57),(R Z4041 u27 27)⟩,⟨Z891,(R u101 (R u71 Z1988 71) 101),Z3353,Z4137⟩⟩,⟨⟨(R u7 Z337 7),Z1187,Z2340,Z3903⟩,⟨Z573,Z1538,Z2678,Z3983⟩,⟨Z775,Z1822,(R u57 Z3116 57),(R Z4061 u56 56)⟩,⟨Z958,(R u57 Z2076 57),Z3445,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z976,Z2122,Z3501⟩,⟨(R u7 Z342 7),(R Z1205 u56 56),(R Z2354 u62 62),Z3908⟩,⟨(R Z593 u92 92),Z1543,Z2683,Z3989⟩,⟨Z780,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u128 (R u126 Z3199 126) 128),Z4068⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1028,(R (R Z2194 u44 44) u171 171),Z3645⟩,⟨(R u1 Z401 1),(R u57 Z1242 57),Z2388,(R Z3931 u56 56)⟩,⟨Z652,Z1582,(R u101 Z2736 101),Z4008⟩,⟨(R u1 Z817 1),(R u101 Z1889 101),(R u128 (R u126 Z3292 126) 128),Z4101⟩⟩,⟨⟨Z185,Z1089,Z2259,Z3704⟩,⟨Z458,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3951⟩,⟨(R u7 Z714 7),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2824,Z4027⟩,⟨(R u50 Z871 50),(R u101 Z1932 101),Z3318,Z4123⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u7 Z1148 7),(R u37 Z2290 37),Z3854⟩,⟨Z525,(R (R Z1495 u89 89) u125 125),Z2613,Z3970⟩,⟨Z761,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u57 Z2928 57),(R Z4047 u27 27)⟩,⟨(R (R Z915 u66 66) u114 114),Z2022,Z3384,Z4144⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R Z994 u28 28) u52 52) u148 148),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3519⟩,⟨(R u71 Z361 71),Z1212,(R u126 Z2365 126),Z3915⟩,⟨(R Z597 u92 92),Z1553,Z2693,Z3994⟩,⟨Z791,Z1864,Z3225,Z4072⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z1046 u5 5),(R Z2218 u105 105),Z3663⟩,⟨Z443,(R u57 Z1254 57),Z2401,Z3938⟩,⟨(R (R Z673 u30 30) u142 142),Z1591,(R u50 Z2760 50),(R Z4013 u56 56)⟩,⟨(R (R Z833 u49 49) u145 145),(R u101 Z1901 101),(R u128 Z3299 128),Z4107⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1101 u30 30) u150 150),Z2264,Z3746⟩,⟨Z478,(R (R (R Z1389 u89 89) u92 92) u123 123),(R u128 Z2464 128),(R Z3956 u56 56)⟩,⟨(R u7 Z723 7),(R u37 (R u1 Z1666 1) 37),Z2856,Z4033⟩,⟨Z878,(R u101 Z1939 101),Z3323,Z4127⟩⟩,⟨⟨(R u71 Z330 71),(R u71 Z1165 71),(R u101 Z2311 101),Z3896⟩,⟨Z546,(R u126 Z1530 126),(R (R Z2619 u52 52) u179 179),Z3975⟩,⟨Z768,Z1788,(R u57 Z3002 57),Z4053⟩,⟨(R Z938 u27 27),Z2054,Z3390,Z4150⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1012,(R Z2165 u105 105),Z3550⟩,⟨(R u71 Z369 71),Z1220,(R u126 Z2372 126),Z3921⟩,⟨Z605,Z1562,(R Z2697 u114 114),Z3999⟩,⟨Z798,Z1869,(R (R Z3233 u64 64) u191 191),Z4078⟩⟩,⟨⟨Z157,Z1054,Z2250,Z3670⟩,⟨Z450,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2420,Z3942⟩,⟨Z679,Z1603,(R u126 Z2788 126),Z4018⟩,⟨(R u65 Z849 65),(R u37 Z1908 37),(R u128 (R u126 Z3304 126) 128),Z4113⟩⟩,⟨⟨(R Z269 u5 5),Z1129,Z2270,Z3757⟩,⟨(R (R Z487 u66 66) u73 73),(R (R Z1393 u89 89) u123 123),(R u121 (R u113 Z2532 113) 121),Z3961⟩,⟨(R u71 Z740 71),(R u50 Z1724 50),(R u128 Z2902 128),(R Z4038 u27 27)⟩,⟨(R u50 Z882 50),(R u37 (R u7 Z1971 7) 37),Z3328,Z4133⟩⟩,⟨⟨Z334,(R u71 Z1175 71),Z2330,Z3900⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R u126 Z1535 126),Z2630,Z3980⟩,⟨Z772,(R Z1817 u97 97),Z3052,Z4057⟩,⟨Z948,(R u57 Z2067 57),Z3427,Z4161⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z1020 u92 92),Z2170,Z3632⟩,⟨(R u1 Z392 1),Z1225,Z2382,Z3925⟩,⟨Z628,(R Z1574 u27 27),(R u37 Z2710 37),Z4003⟩,⟨Z808,(R u37 Z1876 37),(R u128 Z3246 128),Z4087⟩⟩,⟨⟨Z161,Z1067,Z2255,Z3696⟩,⟨Z454,Z1331,Z2435,Z3946⟩,⟨Z704,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2802 u114 114),Z4023⟩,⟨Z865,(R u37 Z1913 37),(R u128 Z3308 128),Z4117⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R u7 Z1139 7),(R u37 Z2281 37),Z3820⟩,⟨Z494,(R (R Z1470 u30 30) u157 157),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3965⟩,⟨(R u71 Z748 71),(R u50 Z1732 50),(R u57 Z2921 57),(R Z4042 u27 27)⟩,⟨Z892,(R u101 (R u71 Z1997 71) 101),Z3359,Z4139⟩⟩,⟨⟨(R u7 Z338 7),Z1193,Z2342,Z3904⟩,⟨Z574,(R u126 Z1539 126),Z2679,Z3984⟩,⟨Z776,Z1825,(R u57 Z3117 57),Z4062⟩,⟨Z961,(R u57 Z2080 57),Z3446,Z961⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z982,Z2126,Z3503⟩,⟨(R u7 Z343 7),(R Z1206 u56 56),(R u126 Z2358 126),Z3909⟩,⟨Z594,(R u126 Z1544 126),Z2690,Z3990⟩,⟨Z785,(R (R (R Z1844 u44 44) u52 52) u164 164),(R u128 (R u126 Z3200 126) 128),Z4069⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1030,(R (R Z2195 u44 44) u171 171),Z3647⟩,⟨(R u1 Z402 1),(R u57 Z1244 57),Z2389,(R Z3932 u56 56)⟩,⟨Z653,Z1584,(R u101 Z2742 101),Z4009⟩,⟨(R u1 Z823 1),(R u101 Z1891 101),(R u128 (R u126 Z3293 126) 128),Z4104⟩⟩,⟨⟨Z186,Z1095,Z2260,Z3742⟩,⟨Z459,(R (R Z1339 u89 89) u122 122),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3952⟩,⟨(R u7 Z716 7),(R u128 Z1636 128),(R Z2829 u56 56),Z4029⟩,⟨(R u50 Z873 50),(R u101 Z1936 101),Z3319,(R Z4124 u56 56)⟩⟩,⟨⟨(R u71 Z320 71),(R u7 Z1149 7),(R u37 Z2291 37),Z3866⟩,⟨Z529,(R (R Z1496 u89 89) u125 125),(R (R (R Z2615 u49 49) u52 52) u179 179),Z3971⟩,⟨Z762,Z1765,(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u185 185),(R Z4049 u27 27)⟩,⟨Z917,Z2029,Z3385,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z996 u28 28) u52 52) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3524⟩,⟨(R u71 Z365 71),Z1213,(R u126 Z2367 126),Z3916⟩,⟨(R Z598 u92 92),Z1555,(R Z2694 u114 114),(R Z3995 u56 56)⟩,⟨Z795,Z1866,Z3226,Z4074⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R Z1047 u5 5),(R (R Z2219 u105 105) u123 123),Z3665⟩,⟨Z444,Z1288,Z2404,Z3939⟩,⟨(R (R Z675 u30 30) u142 142),Z1592,(R u50 Z2772 50),Z4014⟩,⟨(R u65 Z840 65),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u128 (R u126 Z3301 126) 128),Z4109⟩⟩,⟨⟨Z247,(R (R Z1102 u30 30) u150 150),Z2265,Z3752⟩,⟨Z479,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2483,Z3957⟩,⟨(R u7 Z725 7),(R u37 (R u1 Z1672 1) 37),(R u128 Z2894 128),(R Z4034 u27 27)⟩,⟨(R u50 Z879 50),(R u101 Z1940 101),Z3324,Z4130⟩⟩,⟨⟨(R u71 Z331 71),(R u71 Z1167 71),(R u101 Z2317 101),Z3897⟩,⟨Z557,Z1532,(R (R Z2620 u49 49) u179 179),(R Z3976 u56 56)⟩,⟨Z769,Z1799,(R u57 Z3010 57),Z4054⟩,⟨(R Z942 u27 27),Z2055,Z3412,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z1017 u92 92),(R (R Z2166 u105 105) u122 122),Z3609⟩,⟨(R u71 Z370 71),Z1221,Z2373,Z3922⟩,⟨Z609,Z1563,Z2700,(R Z4000 u27 27)⟩,⟨Z801,Z1870,(R (R Z3234 u64 64) u191 191),Z4079⟩⟩,⟨⟨Z158,Z1056,Z2251,Z3689⟩,⟨Z451,(R (R (R Z1312 u28 28) u58 58) u154 154),Z2432,(R Z3943 u27 27)⟩,⟨Z696,Z1606,(R u126 Z2793 126),Z4019⟩,⟨(R u113 (R u65 Z853 65) 113),(R u37 Z1909 37),(R u128 (R u126 Z3305 126) 128),Z4114⟩⟩,⟨⟨(R Z270 u5 5),(R u7 Z1132 7),Z2274,Z3810⟩,⟨(R (R Z488 u66 66) u73 73),Z1447,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3962⟩,⟨(R u71 Z742 71),(R u50 Z1726 50),(R u128 Z2903 128),(R Z4039 u27 27)⟩,⟨(R u50 Z883 50),(R u37 (R u7 Z1973 7) 37),Z3351,Z4135⟩⟩,⟨⟨(R u7 Z335 7),Z1182,Z2333,Z3901⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),(R u126 Z1536 126),(R u113 Z2636 113),Z3981⟩,⟨Z773,Z1818,(R u128 Z3095 128),Z4058⟩,⟨Z952,(R u57 Z2070 57),Z3430,(R Z4162 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z1021 u92 92),Z2183,Z3635⟩,⟨(R u1 Z395 1),Z1226,Z2383,Z3926⟩,⟨Z635,(R Z1579 u27 27),(R u37 Z2714 37),Z4005⟩,⟨Z810,(R u37 Z1882 37),(R u128 Z3247 128),Z4089⟩⟩,⟨⟨Z163,(R Z1072 u69 69),Z2256,Z3699⟩,⟨Z455,(R (R Z1335 u89 89) u92 92),Z2437,Z3948⟩,⟨(R u7 Z707 7),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2806,Z4024⟩,⟨Z866,(R u37 Z1914 37),(R u128 Z3309 128),Z4118⟩⟩,⟨⟨(R u7 Z304 7),(R u7 Z1143 7),(R u37 Z2284 37),Z3821⟩,⟨Z497,(R (R Z1471 u30 30) u157 157),(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3966⟩,⟨(R u71 Z749 71),Z1734,(R u57 Z2922 57),(R Z4043 u27 27)⟩,⟨Z895,(R u101 (R u71 Z1999 71) 101),Z3372,Z4140⟩⟩,⟨⟨(R u7 Z339 7),Z1194,Z2344,(R Z3905 u27 27)⟩,⟨Z576,Z1540,Z2680,Z3985⟩,⟨Z777,Z1831,(R u57 Z3118 57),Z4064⟩,⟨Z966,(R u57 Z2083 57),Z3469,Z966⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z991 u28 28) u148 148),Z2135,Z3505⟩,⟨(R u7 Z344 7),Z1209,(R u126 Z2361 126),Z3910⟩,⟨(R Z595 u92 92),(R u126 Z1545 126),Z2691,Z3991⟩,⟨Z787,Z1848,(R u126 (R (R Z3209 u122 122) u125 125) 126),Z4070⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1032,Z2205,Z3651⟩,⟨Z440,(R u57 Z1245 57),Z2392,Z3934⟩,⟨Z663,Z1585,(R u113 (R u101 Z2745 101) 113),Z4010⟩,⟨(R u1 Z825 1),(R u101 Z1895 101),(R u128 (R u126 Z3294 126) 128),Z4105⟩⟩,⟨⟨Z187,(R (R Z1097 u30 30) u150 150),Z2262,Z3743⟩,⟨Z460,Z1384,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3953⟩,⟨(R u7 Z719 7),(R u128 Z1641 128),(R Z2830 u56 56),(R Z4030 u56 56)⟩,⟨Z875,(R u101 Z1937 101),Z3321,(R Z4125 u56 56)⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1158 71),(R Z2299 u173 173),Z3868⟩,⟨Z538,(R (R Z1498 u89 89) u125 125),(R (R (R Z2616 u49 49) u52 52) u179 179),Z3972⟩,⟨Z764,Z1773,(R u57 Z3000 57),Z4050⟩,⟨Z921,(R Z2034 u56 56),Z3386,Z4148⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z999,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3545⟩,⟨(R u71 Z367 71),Z1215,(R u126 Z2369 126),Z3918⟩,⟨Z599,Z1556,(R Z2695 u114 114),Z3996⟩,⟨Z796,Z1867,Z3231,(R Z4075 u56 56)⟩⟩,⟨⟨Z141,(R Z1049 u5 5),(R (R Z2220 u105 105) u123 123),Z3666⟩,⟨Z446,Z1296,Z2408,Z3940⟩,⟨(R (R Z676 u30 30) u142 142),Z1597,(R (R Z2777 u56 56) u62 62),Z4016⟩,⟨(R u65 Z843 65),(R u37 Z1906 37),(R u128 (R u126 Z3302 126) 128),(R Z4110 u56 56)⟩⟩,⟨⟨Z264,Z1124,Z2267,Z3754⟩,⟨Z482,(R (R (R Z1391 u89 89) u92 92) u123 123),(R u121 (R u113 Z2525 113) 121),Z3959⟩,⟨(R u71 Z736 71),(R u37 (R u1 Z1677 1) 37),(R u128 Z2896 128),(R Z4035 u27 27)⟩,⟨(R u50 Z880 50),Z1958,Z3325,Z4131⟩⟩,⟨⟨(R u71 Z332 71),(R u71 Z1172 71),(R (R Z2325 u105 105) u125 125),Z3898⟩,⟨(R (R Z567 u28 28) u140 140),(R u126 Z1533 126),(R u113 Z2623 113),Z3977⟩,⟨Z770,(R Z1813 u97 97),(R u57 Z3011 57),Z4055⟩,⟨(R Z943 u27 27),Z2056,Z3424,(R Z4158 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z1018 u92 92),(R (R Z2167 u105 105) u122 122),Z3610⟩,⟨Z386,Z1222,(R u126 Z2374 126),Z3923⟩,⟨(R Z621 u5 5),Z1568,(R u37 Z2703 37),Z4001⟩,⟨Z802,(R u37 Z1874 37),(R (R Z3235 u64 64) u191 191),Z4082⟩⟩,⟨⟨Z159,Z1058,Z2252,Z3690⟩,⟨Z452,(R (R (R Z1313 u30 30) u58 58) u154 154),Z2433,Z3944⟩,⟨Z699,Z1614,(R u126 Z2794 126),Z4020⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z1910 37),(R u128 (R u126 Z3306 126) 128),Z4115⟩⟩,⟨⟨Z287,(R u7 Z1135 7),Z2276,Z3813⟩,⟨(R (R Z491 u66 66) u73 73),Z1463,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),(R Z3963 u27 27)⟩,⟨(R u71 Z745 71),(R u50 Z1728 50),Z2908,(R Z4040 u27 27)⟩,⟨(R u50 Z884 50),(R u37 (R u7 Z1974 7) 37),Z3352,(R Z4136 u56 56)⟩⟩,⟨⟨(R u7 Z336 7),Z1184,Z2336,Z3902⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1537,(R Z2645 u123 123),(R Z3982 u27 27)⟩,⟨Z774,Z1819,(R (R (R Z3102 u92 92) u122 122) u123 123),Z4060⟩,⟨Z954,(R u57 Z2074 57),Z3443,(R Z4164 u56 56)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1022 u92 92),(R (R Z2191 u44 44) u171 171),Z3641⟩,⟨(R u1 Z396 1),Z1227,Z2385,Z3929⟩,⟨(R (R Z647 u69 69) u73 73),Z1580,(R u37 Z2716 37),Z4006⟩,⟨Z811,(R u37 Z1885 37),(R (R Z3263 u123 123) u125 125),Z4093⟩⟩,⟨⟨Z164,Z1076,Z2257,Z3701⟩,⟨Z456,(R (R (R Z1336 u89 89) u92 92) u122 122),Z2439,Z3949⟩,⟨(R u7 Z710 7),(R (R (R Z1630 u30 30) u64 64) u160 160),Z2817,Z4025⟩,⟨(R u50 Z868 50),(R u37 Z1915 37),(R u128 Z3315 128),Z4119⟩⟩,⟨⟨(R u7 Z314 7),(R u7 Z1145 7),(R u37 Z2285 37),Z3823⟩,⟨(R Z514 u27 27),(R (R Z1472 u30 30) u157 157),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3968⟩,⟨(R u71 Z751 71),Z1749,(R u57 Z2924 57),(R Z4045 u27 27)⟩,⟨Z901,(R u101 (R u71 Z2000 71) 101),Z3373,Z4142⟩⟩,⟨⟨(R u7 Z340 7),Z1196,Z2347,(R Z3906 u27 27)⟩,⟨Z579,(R u126 Z1541 126),Z2681,Z3987⟩,⟨Z778,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u57 Z3123 57),Z4065⟩,⟨Z970,Z2086,Z3471,Z970⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2295883 ok2295883)
