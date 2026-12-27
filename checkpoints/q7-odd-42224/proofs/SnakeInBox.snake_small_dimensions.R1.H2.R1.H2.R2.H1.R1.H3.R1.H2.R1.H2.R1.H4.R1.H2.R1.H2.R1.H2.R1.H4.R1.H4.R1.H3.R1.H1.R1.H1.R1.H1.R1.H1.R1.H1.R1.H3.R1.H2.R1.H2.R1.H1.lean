import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 106114751783081) (lf 9224444023324234498218) (lf 125359358771296)) (node (lf 46731190542357) (lf 1564735) (lf 16980598971) (lf 46731190542357)) (node (lf 10805829787) (lf 14832738445) (lf 3408183) (lf 10805829787)) (node (lf 100616656707747) (lf 6510338079) (lf 3375485) (lf 100616656707747))) (node (node (lf 7231862348606289805445) (lf 12282388627) (lf 909415) (lf 7231862348606289805445)) (node (lf 30238650343447) (lf 105015911309487) (lf 17249050849) (lf 30238650343447)) (node (lf 87045020344130017658339344) (lf 51132995624981) (lf 3342663) (lf 87045020344130017658339344)) (node (lf 89464347826477860678565896) (lf 6778806307) (lf 100065759117336) (lf 89464347826477860678565896))) (node (node (lf 10537279629) (lf 105015642841255) (lf 974931) (lf 10537279629)) (node (lf 84122774184073) (lf 5704884293) (lf 3211535) (lf 84122774184073)) (node (lf 2617548835) (lf 6510288921) (lf 3375457) (lf 2617548835)) (node (lf 11879669901) (lf 130307766132901) (lf 105564391079976) (lf 11879669901))) (node (node (lf 5436219409) (lf 35737953443865) (lf 974951) (lf 5436219409)) (node (lf 1286173) (lf 12101532535098593296452) (lf 3211559) (lf 1286173)) (node (lf 125905424130211) (lf 68725987057693) (lf 3359083) (lf 125905424130211)) (node (lf 11745452199) (lf 57731273498665) (lf 138550948364346) (lf 11745452199)))) (node (node (node (lf 10872832132) (lf 106114751733905) (lf 8389501029) (lf 10872832132)) (node (lf 5704425477) (lf 4362592287) (lf 1711436586065690716) (lf 5704425477)) (node (lf 10671579287) (lf 6510223437) (lf 3522871) (lf 10671579287)) (node (lf 127005338427555) (lf 53332690051153) (lf 3473789) (lf 127005338427555))) (node (node (lf 2751537157) (lf 466981) (lf 7449960495) (lf 2751537157)) (node (lf 100615985504407) (lf 860289795624386718) (lf 141304157438144) (lf 100615985504407)) (node (lf 88521223381137) (lf 12544182333624451366932) (lf 3539273) (lf 88521223381137)) (node (lf 128104447385737) (lf 15772459235) (lf 123155503644696) (lf 128104447385737))) (node (node (lf 148437157003280) (lf 104465887019174) (lf 1007667) (lf 148437157003280)) (node (lf 119307280507017) (lf 6778560517) (lf 3211543) (lf 119307280507017)) (node (lf 12013854883) (lf 123159866671256) (lf 3490145) (lf 12013854883)) (node (lf 129754184630436) (lf 1062975421309026468) (lf 125355600674856) (lf 129754184630436))) (node (node (lf 11879587985) (lf 855786745484361882) (lf 17181769944) (lf 11879587985)) (node (lf 121506572230805) (lf 1925325) (lf 3457321) (lf 121506572230805)) (node (lf 125905424130181) (lf 121510733455517) (lf 3408241) (lf 125905424130181)) (node (lf 16040452263) (lf 860261) (lf 125357211287616) (lf 16040452263)))) (node (node (node (lf 4630683653) (lf 483379) (lf 15906726117) (lf 4630683653)) (node (lf 86321931657349) (lf 4228309039) (lf 140754468831452) (lf 86321931657349)) (node (lf 1318945) (lf 15034097868) (lf 3375425) (lf 1318945)) (node (lf 1035923583082487970) (lf 12986944728738600517712) (lf 3383707) (lf 1035923583082487970))) (node (node (lf 2751668233) (lf 1499191) (lf 7449747505) (lf 2751668233)) (node (lf 18143619768341) (lf 141300197744817) (lf 3252619) (lf 18143619768341)) (node (lf 123708011454621) (lf 990910679573217476) (lf 3227987) (lf 123708011454621)) (node (lf 1044928033423917192) (lf 15772442787) (lf 100066027552796) (lf 1044928033423917192))) (node (node (lf 11678236816) (lf 4362543159) (lf 13651140118577370775602) (lf 11678236816)) (node (lf 972861642219094152) (lf 125907840311429) (lf 3408153) (lf 972861642219094152)) (node (lf 55528088969251) (lf 53332555817045) (lf 3424613) (lf 55528088969251)) (node (lf 1433647) (lf 130857454854370) (lf 116560447045686) (lf 1433647))) (node (node (lf 10134659219) (lf 1126002723126591642) (lf 2056315) (lf 10134659219)) (node (lf 990879889489084556) (lf 7315529805) (lf 3244331) (lf 990879889489084556)) (node (lf 30239321546787) (lf 139103322218701) (lf 3506545) (lf 30239321546787)) (node (lf 3288719401) (lf 15638257893) (lf 123159530176596) (lf 3288719401)))) (node (node (node (lf 13221568645) (lf 3691405347) (lf 15906676941) (lf 13221568645)) (node (lf 954848892909928580) (lf 106115691405487) (lf 1720442135784570942) (lf 954848892909928580)) (node (lf 53330676293661) (lf 1522266157712302098) (lf 3506497) (lf 53330676293661)) (node (lf 57727112224777) (lf 8302034753247350751392) (lf 3506559) (lf 57727112224777))) (node (node (lf 92919001391241) (lf 93696104730989123407855654) (lf 1657385142991847472) (lf 92919001391241)) (node (lf 84628054252196339615170568) (lf 140750441922720) (lf 3490053) (lf 84628054252196339615170568)) (node (lf 8264866511433774596240) (lf 1777753) (lf 3424597) (lf 8264866511433774596240)) (node (lf 1342104577880973346) (lf 13134568226422340206660) (lf 125354795368476) (lf 1342104577880973346))) (node (node (lf 3288473609) (lf 31339772715033) (lf 1859795) (lf 3288473609)) (node (lf 102815008792731) (lf 125358017388676) (lf 3522841) (lf 102815008792731)) (node (lf 55528088969221) (lf 68725987057749) (lf 3359079) (lf 55528088969221)) (node (lf 7449600047) (lf 130857387704486) (lf 138550679928886) (lf 7449600047))) (node (node (lf 1220629) (lf 532509) (lf 1007707) (lf 1220629)) (node (lf 6375612447) (lf 14832738501) (lf 3473717) (lf 6375612447)) (node (lf 56628540203047) (lf 139103053717661) (lf 3252619) (lf 56628540203047)) (node (lf 4362477585) (lf 128108541542568) (lf 1835104) (lf 4362477585))))) (node (node (node (node (lf 1204357) (lf 12953460905) (lf 1941613) (lf 138553498501216)) (node (lf 1677893637) (lf 4362592315) (lf 16846250171) (lf 1677893637)) (node (lf 10805829783) (lf 15906480269) (lf 3424567) (lf 10805829783)) (node (lf 127004935774371) (lf 14967062686) (lf 3391869) (lf 127004935774371))) (node (node (lf 1122313) (lf 12550824099) (lf 7449927727) (lf 1122313)) (node (lf 1252017190694215698) (lf 105015911309471) (lf 17249050817) (lf 1252017190694215698)) (node (lf 88521357631641) (lf 46734814781461) (lf 3408201) (lf 88521357631641)) (node (lf 92919941079177) (lf 7181492323) (lf 105563317338136) (lf 92919941079177))) (node (node (lf 10537246853) (lf 100617327796375) (lf 974899) (lf 10537246853)) (node (lf 119307280507029) (lf 6778626117) (lf 3244303) (lf 119307280507029)) (node (lf 11208532131) (lf 15101272277) (lf 3408225) (lf 11208532131)) (node (lf 15906250917) (lf 1062977070778040516) (lf 116559507521576) (lf 15906250917))) (node (node (lf 9731940489) (lf 1531963) (lf 974903) (lf 9731940489)) (node (lf 88521223397525) (lf 12101532535098593296392) (lf 3375401) (lf 88521223397525)) (node (lf 15369281699) (lf 139103322218715) (lf 3391851) (lf 15369281699)) (node (lf 12819226795) (lf 860263) (lf 116561118134336) (lf 12819226795)))) (node (node (node (lf 1089541) (lf 864788446912512144) (lf 7315693645) (lf 1089541)) (node (lf 86321931657363) (lf 4228341815) (lf 140754468946156) (lf 86321931657363)) (node (lf 12819095707) (lf 794705) (lf 3195197) (lf 12819095707)) (node (lf 127005875298467) (lf 53332690051105) (lf 3506557) (lf 127005875298467))) (node (node (lf 22541666230281) (lf 466965) (lf 16040935654) (lf 22541666230281)) (node (lf 86871620378770) (lf 1581121) (lf 3162371) (lf 86871620378770)) (node (lf 106113677893785) (lf 12544200349672429617172) (lf 3195211) (lf 106113677893785)) (node (lf 792726454291169416) (lf 15369789603) (lf 125354526933016) (lf 792726454291169416))) (node (node (lf 1302673) (lf 104465887019158) (lf 811091) (lf 1302673)) (node (lf 119307817394313) (lf 55531042086981) (lf 3227927) (lf 119307817394313)) (node (lf 8338730055520019054755) (lf 6376104027) (lf 3514795) (lf 8338730055520019054755)) (node (lf 129754184630412) (lf 1062977070777794724) (lf 126455112319016) (lf 129754184630412))) (node (node (lf 14027202705) (lf 1126004372998078634) (lf 2097384) (lf 14027202705)) (node (lf 121506840682637) (lf 1925339) (lf 3506473) (lf 121506840682637)) (node (lf 15369281669) (lf 139103053766813) (lf 3441009) (lf 15369281669)) (node (lf 16040583343) (lf 7047258153) (lf 126456722931776) (lf 16040583343)))) (node (node (node (lf 4630814725) (lf 417827) (lf 16980484331) (lf 4630814725)) (node (lf 117108525703317) (lf 4228309023) (lf 7986733119) (lf 117108525703317)) (node (lf 53328528793625) (lf 1728595) (lf 3408193) (lf 53328528793625)) (node (lf 1035927981531652258) (lf 12986944728738600517664) (lf 3408255) (lf 1035927981531652258))) (node (node (lf 84122371432581) (lf 34638441930791) (lf 1657385143260479568) (lf 84122371432581)) (node (lf 13745439023113) (lf 141300197744801) (lf 3326211) (lf 13745439023113)) (node (lf 106113677861009) (lf 990910679573217428) (lf 3277139) (lf 106113677861009)) (node (lf 1044931881915957384) (lf 1053968771944571042) (lf 102265050841116) (lf 1044931881915957384))) (node (node (lf 1187857) (lf 3825655849) (lf 2056419) (lf 1187857)) (node (lf 972865490711134344) (lf 125908377182341) (lf 3424537) (lf 972865490711134344)) (node (lf 6778298403) (lf 68725987057755) (lf 3457381) (lf 6778298403)) (node (lf 3288719399) (lf 1071984270166999206) (lf 1490998) (lf 3288719399))) (node (node (lf 10403111059) (lf 532539) (lf 1024123) (lf 10403111059)) (node (lf 990879889489035404) (lf 6241755205) (lf 3178801) (lf 990879889489035404)) (node (lf 56627600613411) (lf 123709890863261) (lf 3539313) (lf 56627600613411)) (node (lf 4362477615) (lf 128108608659625) (lf 125358553464916) (lf 4362477615)))) (node (node (node (lf 13221601413) (lf 3691405331) (lf 16980484301) (lf 13221601413)) (node (lf 1237015) (lf 106115691405471) (lf 1720442135784439870) (lf 1237015)) (node (lf 53328528744465) (lf 14698586323) (lf 3522881) (lf 53328528744465)) (node (lf 89464347826477860678582308) (lf 1859683) (lf 3539327) (lf 89464347826477860678582308))) (node (node (lf 83572548509828) (lf 93696104730989123407855638) (lf 1657384043480219696) (lf 83572548509828)) (node (lf 84628054252200188107210760) (lf 1153027620231053472) (lf 3514795) (lf 84628054252200188107210760)) (node (lf 8265006124671624773776) (lf 6510288981) (lf 3473749) (lf 8265006124671624773776)) (node (lf 12550791339) (lf 13134568226422340206628) (lf 126454307012636) (lf 12550791339))) (node (node (lf 5435957257) (lf 4362543145) (lf 1859763) (lf 5435957257)) (node (lf 102814874558611) (lf 125358554259588) (lf 3178785) (lf 102814874558611)) (node (lf 6778298373) (lf 53332555767837) (lf 3408231) (lf 6778298373)) (node (lf 11879702695) (lf 1908841) (lf 105565599039546) (lf 11879702695))) (node (node (lf 1677893651) (lf 1024065) (lf 1007675) (lf 1677893651)) (node (lf 4228112407) (lf 15906480325) (lf 3506485) (lf 4228112407)) (node (lf 10847144907794660253730) (lf 139103053652125) (lf 3449251) (lf 10847144907794660253730)) (node (lf 11215908654132681310224) (lf 109412288176133265261609002) (lf 1867876) (lf 11215908654132681310224))))) (node (node (node (node (lf 1335429) (lf 11879653521) (lf 7315742821) (lf 126459138850916)) (node (lf 5704458261) (lf 4362592311) (lf 16846119099) (lf 5704458261)) (node (lf 12819112095) (lf 8707854109071898083468) (lf 3473719) (lf 12819112095)) (node (lf 100617059377319) (lf 1843297) (lf 3416479) (lf 100617059377319))) (node (node (lf 1140924421) (lf 12550824083) (lf 909359) (lf 1140924421)) (node (lf 1252030385236402194) (lf 864796144299262110) (lf 141304224555201) (lf 1252030385236402194)) (node (lf 106113677910173) (lf 12544200349672429731908) (lf 3424585) (lf 106113677910173)) (node (lf 128104447402149) (lf 6913024035) (lf 116558433779736) (lf 128104447402149))) (node (node (lf 13758603405) (lf 105015642742935) (lf 1007715) (lf 13758603405)) (node (lf 88520954929289) (lf 6778691653) (lf 3260687) (lf 88520954929289)) (node (lf 15235063971) (lf 14564368537) (lf 3440993) (lf 15235063971)) (node (lf 15906152589) (lf 1062977070778040484) (lf 1376296) (lf 15906152589))) (node (node (lf 10805715085) (lf 105015911211163) (lf 7986798647) (lf 10805715085)) (node (lf 88521223397517) (lf 12101532535098593280008) (lf 3408169) (lf 88521223397517)) (node (lf 11342749829) (lf 123709890977949) (lf 3285391) (lf 11342749829)) (node (lf 16040452267) (lf 7047274537) (lf 1572928) (lf 16040452267)))) (node (node (node (lf 2483101701) (lf 1466419) (lf 8389501005) (lf 2483101701)) (node (lf 117108257235091) (lf 4228341807) (lf 140754468946140) (lf 117108257235091)) (node (lf 12819095703) (lf 6510223377) (lf 3277119) (lf 12819095703)) (node (lf 127005875364007) (lf 53332690018385) (lf 3539325) (lf 127005875364007))) (node (node (lf 1677860873) (lf 303125) (lf 16040935598) (lf 1677860873)) (node (lf 100066162565266) (lf 4362592305) (lf 3195139) (lf 100066162565266)) (node (lf 123705863938201) (lf 121510599237843) (lf 3244363) (lf 123705863938201)) (node (lf 1044931881915957412) (lf 15772475619) (lf 138548666662936) (lf 1044931881915957412))) (node (node (lf 1433745) (lf 100617260679318) (lf 811059) (lf 1433745)) (node (lf 720660063086346376) (lf 55531042021381) (lf 3277079) (lf 720660063086346376)) (node (lf 1351717) (lf 9224371956933029675162) (lf 3375461) (lf 1351717)) (node (lf 129753781928076) (lf 1892455) (lf 138549740404776) (lf 129753781928076))) (node (node (lf 7674638256168252833928) (lf 1126004372998078618) (lf 2097368) (lf 7674638256168252833928)) (node (lf 720662262378037388) (lf 15705260236) (lf 3522857) (lf 720662262378037388)) (node (lf 1026913085091496068) (lf 139103322218709) (lf 3457393) (lf 1026913085091496068)) (node (lf 8781505959783715651750) (lf 7047258153) (lf 138551351017536) (lf 8781505959783715651750)))) (node (node (node (lf 78582687194285503361908741) (lf 417811) (lf 139104127590605) (lf 78582687194285503361908741)) (node (lf 117108257235077) (lf 96111964126363120197550110) (lf 7449862207) (lf 117108257235077)) (node (lf 53330676293663) (lf 6107603027) (lf 3440961) (lf 53330676293663)) (node (lf 1384489) (lf 12986944728738332016672) (lf 3441023) (lf 1384489))) (node (node (lf 92918464454789) (lf 34638441930775) (lf 1657385143260479536) (lf 92918464454789)) (node (lf 48929945329673) (lf 106115624206496) (lf 3350935) (lf 48929945329673)) (node (lf 123708011454617) (lf 972894631594852500) (lf 3375445) (lf 123708011454617)) (node (lf 1044931881915941000) (lf 57731139018789) (lf 105563585773596) (lf 1044931881915941000))) (node (node (lf 2214731789) (lf 3825655833) (lf 2056403) (lf 2214731789)) (node (lf 972865490711117960) (lf 125358554316997) (lf 3473689) (lf 972865490711117960)) (node (lf 2751766533) (lf 53332555816989) (lf 3506533) (lf 2751766533)) (node (lf 4228259887) (lf 127558852821158) (lf 125356540198966) (lf 4228259887))) (node (node (lf 14161207443) (lf 483357) (lf 8389615707) (lf 14161207443)) (node (lf 2214846487) (lf 7315497029) (lf 3375413) (lf 2214846487)) (node (lf 30239724216359) (lf 139103053717709) (lf 3359091) (lf 30239724216359)) (node (lf 4362477609) (lf 15638257833) (lf 126458065109076) (lf 4362477609)))) (node (node (node (lf 11074183301) (lf 12550856883) (lf 1957999) (lf 11074183301)) (node (lf 17044108140563) (lf 106115691372719) (lf 1720442135247568958) (lf 17044108140563)) (node (lf 53330676293657) (lf 119860996235410) (lf 3547567) (lf 53330676293657)) (node (lf 89464347826474012186542088) (lf 6913040483) (lf 85772107743256) (lf 89464347826474012186542088))) (node (node (lf 92368641532036) (lf 93696104703966975552176150) (lf 1007735) (lf 92368641532036)) (node (lf 84628054252200188107194376) (lf 140750441808032) (lf 3547567) (lf 84628054252200188107194376)) (node (lf 8265006124671624741008) (lf 53332287332377) (lf 3490133) (lf 8265006124671624741008)) (node (lf 12550758563) (lf 13134550210374361710628) (lf 138548935098396) (lf 12550758563))) (node (node (lf 3288604689) (lf 4362543129) (lf 1728691) (lf 3288604689)) (node (lf 120409073885339) (lf 21878325319) (lf 3211553) (lf 120409073885339)) (node (lf 10773348921001831055364) (lf 68725987057741) (lf 3457383) (lf 10773348921001831055364)) (node (lf 12819243183) (lf 7047274597) (lf 116560715481146) (lf 12819243183))) (node (node (lf 46730922074131) (lf 1024029) (lf 16980599019) (lf 46730922074131)) (node (lf 6375596055) (lf 13758931085) (lf 3522869) (lf 6375596055)) (node (lf 10847144912193109418018) (lf 1826911) (lf 3187075) (lf 10847144912193109418018)) (node (lf 11879702697) (lf 16040960235) (lf 1884262) (lf 11879702697))))) (node (node (node (node (lf 1335443) (lf 12953460881) (lf 8389501035) (lf 138553766936676)) (node (lf 5704491029) (lf 4362592303) (lf 2072701) (lf 5704491029)) (node (lf 14966595743) (lf 1712209) (lf 3506487) (lf 14966595743)) (node (lf 127005875314855) (lf 53332690051161) (lf 3441021) (lf 127005875314855))) (node (node (lf 22541666164741) (lf 417829) (lf 7449960551) (lf 22541666164741)) (node (lf 100615582834835) (lf 864796144030826654) (lf 17248821441) (lf 100615582834835)) (node (lf 106113677910169) (lf 12544200349672429731860) (lf 3457353) (lf 106113677910169)) (node (lf 128104447402121) (lf 15504023779) (lf 1245208) (lf 128104447402121))) (node (node (lf 385041) (lf 855784546461073558) (lf 1007699) (lf 385041)) (node (lf 119307817394327) (lf 5704818693) (lf 3326223) (lf 119307817394327)) (node (lf 11476983971) (lf 15101272217) (lf 3473761) (lf 11476983971)) (node (lf 96768433094796) (lf 1044961022799544484) (lf 123156577386536) (lf 96768433094796))) (node (node (lf 11879456905) (lf 138001528610971) (lf 17248887001) (lf 11879456905)) (node (lf 121506840682651) (lf 181426532859980) (lf 3424553) (lf 121506840682651)) (node (lf 15369314469) (lf 139103053766869) (lf 3375473) (lf 15369314469)) (node (lf 12819226791) (lf 7047274537) (lf 123158187999296) (lf 12819226791)))) (node (node (node (lf 4630585349) (lf 450611) (lf 139104127639781) (lf 4630585349)) (node (lf 117108525670547) (lf 4228341791) (lf 139105000063196) (lf 117108525670547)) (node (lf 8191210140627843104918) (lf 6510223377) (lf 3350935) (lf 8191210140627843104918)) (node (lf 819750800968704162) (lf 53332555800657) (lf 3359103) (lf 819750800968704162))) (node (node (lf 2751602697) (lf 1387139474911428628) (lf 16040902830) (lf 2751602697)) (node (lf 1253401) (lf 11806208975238511067168) (lf 3227907) (lf 1253401)) (node (lf 106113677893777) (lf 119311307530437) (lf 3342667) (lf 106113677893777)) (node (lf 8560081976655523119240) (lf 15504007331) (lf 92369446043676) (lf 8560081976655523119240))) (node (node (lf 1433759) (lf 104465886920854) (lf 679987) (lf 1433759)) (node (lf 972865490711134356) (lf 125908377247941) (lf 3375385) (lf 972865490711134356)) (node (lf 2751766563) (lf 1810525) (lf 3391845) (lf 2751766563)) (node (lf 129754184581260) (lf 108203214782563847118798886) (lf 105565330604086) (lf 129754184581260))) (node (node (lf 1543675923) (lf 1126004372998013082) (lf 1900760) (lf 1543675923)) (node (lf 990879889489084564) (lf 1679437) (lf 3195179) (lf 990879889489084564)) (node (lf 1368103) (lf 123709890928797) (lf 3482023) (lf 1368103)) (node (lf 1450033) (lf 860201) (lf 1736788) (lf 1450033)))) (node (node (node (lf 10000343173) (lf 3959873587) (lf 16980484325) (lf 10000343173)) (node (lf 117108525670533) (lf 106115691405495) (lf 1720442135784570974) (lf 117108525670533)) (node (lf 53328528777241) (lf 5704933395) (lf 3473729) (lf 53328528777241)) (node (lf 26940786663433) (lf 12986944727638820388896) (lf 3473791) (lf 26940786663433))) (node (node (lf 92919001325701) (lf 34638307581975) (lf 1657385143260282928) (lf 92919001325701)) (node (lf 84628054252200188107210772) (lf 140750441922736) (lf 3482023) (lf 84628054252200188107210772)) (node (lf 123708011454609) (lf 990909030104334484) (lf 3391829) (lf 123708011454609)) (node (lf 1400875) (lf 59930162274341) (lf 1277980) (lf 1400875))) (node (node (lf 2214731785) (lf 35737953558569) (lf 2056371) (lf 2214731785)) (node (lf 87421711769747) (lf 116561924366468) (lf 3490073) (lf 87421711769747)) (node (lf 6778331173) (lf 53332555767885) (lf 3539301) (lf 6778331173)) (node (lf 4228243495) (lf 130857454854310) (lf 126456051843126) (lf 4228243495))) (node (node (lf 7748434236364146507923) (lf 1024059) (lf 1007723) (lf 7748434236364146507923)) (node (lf 4228128799) (lf 15906513101) (lf 3391797) (lf 4228128799)) (node (lf 56628540153895) (lf 121510330736797) (lf 3391859) (lf 56628540153895)) (node (lf 3288670225) (lf 15638241449) (lf 138552693194836) (lf 3288670225)))) (node (node (node (lf 13221798021) (lf 12282388643) (lf 909419) (lf 13221798021)) (node (lf 30238247673875) (lf 106115691372703) (lf 1720439936224313406) (lf 30238247673875)) (node (lf 53330676293649) (lf 1744981) (lf 3211591) (lf 53330676293649)) (node (lf 89464347826477860678582280) (lf 7181475939) (lf 92369177608216) (lf 89464347826477860678582280))) (node (node (lf 92369178402948) (lf 93696104730989123407757334) (lf 974947) (lf 92369178402948)) (node (lf 88520954929301) (lf 1613893) (lf 3162383) (lf 88520954929301)) (node (lf 1335331) (lf 5973385241) (lf 3539285) (lf 1335331)) (node (lf 15772115115) (lf 13134568226422339960868) (lf 100066832859176) (lf 15772115115))) (node (node (lf 5436088337) (lf 3825541145) (lf 137454121795762) (lf 5436088337)) (node (lf 981871590655615122) (lf 5436383241) (lf 3178789) (lf 981871590655615122)) (node (lf 11342749859) (lf 53332555702301) (lf 3506535) (lf 11342749859)) (node (lf 16040468655) (lf 7047274597) (lf 1523770) (lf 16040468655))) (node (node (lf 5704425491) (lf 1423205656265441308) (lf 16980599003) (lf 5704425491)) (node (lf 6375858207) (lf 15906611405) (lf 3359031) (lf 6375858207)) (node (lf 96218610196643) (lf 6510338139) (lf 3219847) (lf 96218610196643)) (node (lf 12953460911) (lf 16846282987) (lf 2064508) (lf 12953460911))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x153c1dd47218e4210e2396c3a707e20f12395c47b0e391ca61e883d503d210b2393c07f01121822392c2c507791c8e1a8835705cd18ae2a785690c551c862b88549072d1c7e20f851c8e3b118421084988e3705bc0ce469f87da0b1434f47198a4a165238bc37f0702190238ac02b023602f2389c03107de0682013c02703391c4623f82ec8e1f0c5c193470d8842131a385c41b0e13104c17644c3898602f2383c46302ea109411c87058c521262359c03103ea0fbc35944c389861352381c40308751a3601883410d191c06246849108fa11fc20d82ec8dff05d40b886c2898f131c16e46fd87e20e9c37dc3c7078a0bec16b46f988c608e237bc041038d1bd622a83328de708740af8181049a092405482a100a200e410281aa8de30a5c15a84f301521bba370c203056916460de86e105d91616242834c84cb099415881ca8aff0ea422f452b844a14aa2bdc213042a12ba2bcc5790602072c17e83368af30bfc17d83368aef036415182688adf07fc103856d8536014406c82688ac7088c138456188aa0cd22aec45d066d152e107823a8a67083c11c452b84460022287c1eb0d4900062878000863315e418c44cb8af2132a28ec57f0a5512b62bf84ac8a1715fc28544ed8a3a13b2292c57b0a4911462c284508973161425c40158a960052298c56f0ad9149e2b7855c898715bc29343fb8b220fea228c57708a10fee2b083fa8973158c1fd43198a620c62259c533063101262618048802b12e400a400189660002352c3fd085908ae11586a48577012c15d4673843a19ca181c37b06051bbe10e824a88471194211468f88261a3a336c21d0cd9091e10e82468a7b078429e46ed873a0f3a22bc457009119f6000867d0991131624c843503e2125c21a80ff03ee0a562628294895b12b400046eb806a06aa374c17703391b9e219843b083e07dc320464f80d2193a372c44d045d15d62c885748dc706f413546e1890609aa180c2ff0602072a352c079045a1a9406a46df843a120c0df826a8293052422f457d84fa09dc2d944db84060af2191c323064912fe0248121097e15f426d456582ce0f2a286c04d00960aa2262c50d0091115e2b284c484df100c0e7426984de115c13446dd841e1a2a25bc22f096e066a191c44b06460ef236dc24b049202a433146d9853e0a7402846d78412192a36ac43f07751b4e0af81bd038d1b460de814a8d9f010409480f2895715f4255800083a7074c11c452f84060ada173c52f05cd1b36107823c861b0de419942e3861a0b8a326c24d0496079c32646cb803200ea364c3a3074a1822363c359064d1b1622383268d87028404f84b08d83055c35fc20f045d1aa616286a889d308bc2278326896f12dc27446bd82de067a279c20703fe01420fdc1fb09e601222a9c3b9035f06bc2a944d389a615ec2a286bb86821aba26cc57b09a512f625e84d88983130402446b9808a0732348c41b0d211ade0c382488d6b128c23544e78af6139a307c1a1055e183c27346b38616047417282af0d63183c29246af86160e5a296c52d05cd14de29b869c8d5b0efc355c54f09c91aa61ce83b88d4f0b141f483be8d4b008c0d046a3867a047405b46a1810e0d6c34e469f877a112c194469d86760b14195469b8946124234cc08506511a5e14081ef05690c0e0958491060603ca062c0c503551a560c082488d270b3c1e44691808a073a26bc54b09ad1a3e0df81cc8d1b0fbc18582e28d1711940bb82388577013410382a905751a2610e829704d9143626285650a191a1e1fb816903611a1603480508d0702a4028468187fe117a33fc39d077519f62bf84ac8cf707e4187843a83cb0ff421681eb03ca09aa24fc44f0651127624f843d093919e62218449093519de095812d0bcd19d62c385398af614e2339c66d00a219c606c82a304d919b60dd866c8cdf1084219452b8a560b9a336c2a104d5043e06c810e8cd706f41384669843a0a8c125429b85320a6a32ec1050cb9199e0fe8050848f061415082468c870d641cb45598c861562332c2970495198e0c280508cc31884194465f84f616b232ec1e300a1196e21083ce8cb30e9c1e141af8ade16220bfc15f03fa05fc0d746578302087c126465589fa08ba14dc29b00a1194e2a9856f0a7519460c2829d049d193e0ee864d820a014225bc4b709f1192e10080508c6715a42a7c5850a9d14de1cb86330a6d192620b848a89df15fc27745518af61542323c3f108d1191624b858f0a81190e2c8856689ff02dc27f8591099d190602482e7098215fc295463f8492093408680aa8c7b116419783c68c7712041bc848c8c730fc423546378a3215262a585488c6b0d1423745838b0618ce2c285428c6318642b4462f8b1e159a284c4bd0a11163e2c8858e8c5b0984157462b884210d2314c5950a0715ec28146278636117a312c4030915188e0bb83ce89fb12f427e4621897613ea2bac57508a1187e23283cf089a08f230ec041039d131e29084b5809212d4263461b8082014229ec147032512ee25d853c8c3316142c14617868a11b230ac5910ab1184e28886118b2213fa307c57b0a2912c60008049095a15fc26044af800212c4257460d8ade154a28dc4bd0a35182e2c285368c13000417384af0af214b227bc58509ed13ce25f857d09e5108e0bc8423079d0d7e184835f072d) (q (ReplayFast.packedGroup 6 0x8a612f82290b890b4e1f882d30f891e161f4830b068211cc20484890b06161c2c4858b07021494298854908660e5c20f842502361e821dbc153076d08a63ef80af0f561e1412e87df0bca1fcc1fb85fd061602bc2fd82290bfe192c2db87fd100b09d42ef47fd852e12043fe4229881219bc2b482290a9e1fa23f9c6b50bfe09dc2ef87f30f7b09f42db47ab87ea01d60c383d507ae116c03a863e8f0b097c3ef83e307d21e142e483ad0c091e163ef83db08de0f8c12f8385015e1e1416985ca86930e9c1e8872905d20ff43d542d3874e0d241e8872907fe0ff41e182d30f791e161ed87df100a061c3c2480587c617f2401c21d030a0a8412448018902123a3ffc5490f5d1ff610e86890ff701cc125464b8946192a3fcc2770bbd1fde12a825f0b7d1fd62e482530ba91c961ef839d0e490b2616182c90c111686126810d04910e3e1c785a10b451a5618e845e86670cd419982f905b100d6102803502ca06d2055c21f0d2901ce03980aa8fe7087414b8249030a080c3f8463188120d6421a8631091110de201843689ab11cc20484d48fe31d0415a47ef856a07b43a047ed8bc6128c2fb47eb852e0ada3f4c4090fc51f9e231875509821f961c0849a8fc70e741ee83ba8b4309442d047bf881211cc3df47e184ba17b23dfc48908c21efa1c7c25d071e173a3efc2550ba51efe21085810c2a1a061ce83dd079d0e3e12a85a2821304741308756815704240554387870e0e3c3ba438d8b1214c42c0858f07ba1084337838d092d180601e80d2802f033c00b80d28be317c42e0825d0b3d17c612d825f0b45171e2e385c104a216fa2e3c25b04a6173a2d4c5a90be2171c300833f867e0fb43df43ad830e0fd41d6824908b60f521d6c3f50d02061c0f583ad07a91a060c387b48ccb09f43324075844209240f5824d00ea0eb4340842c8d0b0fd4237410182021a123abc031068202f21a6c313088e1d5c1a647dd83c6079c0a547db82ae085403d822e8fb30ca422583b8876f0edc3ac831506511f5e18583908ecb0e7c3b247d58412080436c80510fa702a4127435586aa0dfc1c846e586620ccc15f80790dca0ef2081c0d5020603423e8c153095d1dee0ab83be8e8304bc092805080b7016402d843a80af016c02b839489ab0f743e744b18a6213520bac17502e212c2314c4650ef508fe0bb871d0c5208fa11ec7410931086610c823c8f9f1c7421087408e0b118c1ea83d102de107438285328f9b163c38e47cb87ee11ba3e4c12b0126033a3e3c473091218c433747c587e211ba33fc40902ae19fa3d8c12f024a1b643d847c387ee11aa3e0c44509111efe162811683370fac0ab819a8f7b0cbc3bb845e8f77109420f8640875b0eb421647b987ee059c0d647b786160f8c33747b587ea0f5a365c3f70406059c0da87670d960f2a160c2c105c1160e244858307211ece1c284a88f6313cc15b47af86160e523d6c09101d913fe27f854a8c5f127431787968343139c26c80bd045a06823d5c72d05af0b5c1e147a9855e1e0c21b476d850e10940f9876d09391e8e23b87a28f4f0a1c0f982ae8f4b108438e849d08ee1c5a3d1c4790c811e8638b84c705860b823cfc02303de06aa3cec3ad08bd1e6e23c84968e6b055c39a472786a20d5c39342d7803e0b5a3ccc3f508d518de31b82ae8f2f0c2c1f784388f230c2c3c8479588fe0d9c246479186760e5a316c11d0c591dae248848b06d60dec3c8464b8f2a1dac36c81250c960ada3cac12f04120af23c9c36b05d9045e04281168f2311f4176478f868611b23c6c34104c204740fa803106160fbc05e84d509b214c428a854508720abc24a83948ef70f940bb8421047a1dec1e7478b8c521c723c4c36d09421232359c3410d651e1e13081f50e251e161d383d48f0714c428b478184ee176a329c2c507da1a7432983be8eff056c11746e384461b8a3bec22501b609b239fc20f050a08ea332c2790bd9198610e8664822f097c0ab8117089a112c330822e8a6f185432d411782ae1cfa040c35b022e0cf404085368ef7149c28245618ac20be437a47798db20924125818d0d051dde10f821b8442002210cc219043612b23bac4970ee718bc21947718c6210ca3b7c33b06560c1c160864083d30f541e8818f83d2063a3b6c62f0871191632283908ed30cf41ac876909111dae36c82b88d8f0cf4363468b842e0a2c34586290e551da62c3853906551d9e103861c8ecb14b41d084ae8e9b14743aa874d0c811d8e20f84988ec310342444151874205423afc02d01791bfe11c86ff04751d760d08141033d1d6e0be819e8eb3102c20283b705ce000418b807d06511d5e1be849a8eab0a4c14884c082a305441dd475388fa1c4238fc43b0e3e0c3c260475186a20e4a179c32705e60ca23a7c417091d19f618b867d014903e607b80f909350a3e23d8381051d1c7e21d843506121c7a146c47b051a1d3621284988e970a0c3954537861614da3a4c2730bd91d1e2108461092d10c61ca843109391d16202839f07751d0e04d80b6860f0c541a88326860b107c2028434851f0a3c24d420b860e0c12027c04f0096082a3a0c62f08691cfe1de85570aaa13f425d822f089e1a6239ec113016d1cee15e82b9040e1b6239cc38101491cde143828900911cd61ce83e107751cce29d860d07791cc603880aa8e5f) (ReplayFast.packedGroup 6 0x1bc1c18409009e00ec2f181830b8e0ebc1118145029605bc355819a828b050c09f814480df04fc0c182f70705013e0de806f04460ebc0c5814b0386001429581c500da04fc0c1838305ee013c1e4406f838a06f41d7818b0416072a008c20f04a60fac03c80f3069e071c0a681cb0806122418885870a02164c2a8856d02c6004421f83c1047601bc24d80fd02e904fe09f81bd038a15bc0e58147075e0ad428783d883a30c2c219413f800a14ac0de856f03060714036803b028e0e0c131813f022204c4095874103a20a640f686e30b22107423882ef0b52071c0a681cb080608f42e1859f0452077a11ec1c7029a072c201823d0b5616941f583590c6212242c085870b1e15443a28163103a10fc24b423d84be077c2f9825f07d608f41a982a1010601ec00084af05ce13c43a2839f03720fea150c30b0eae12c4219423d879a1e120efc08506b20cf4244858d0b0e13f429c84e8828b071401d8383029a0514027820b0806077c13d85e30b9e11cc35385570aa213f42c386c1091201e41a783590cee03ca105c22304920a8435283d883bf09ec1c785e2809f07141c1804f037a05340a281cb03de0e641f5840909061b7c2008281083a10d42398569047a153c36a4189837a07140e580050a5606242c8404f837a07140e5856f02be013c0f7803b000a14ac0368145029a0e0c0c486e30b2211cc24181df07a60b6c1ed840904f6178c35385510b0e15ac244843b069e082a2bcc3eb0c561cd21c1c0050a560e0c38585fe87f30bfc07843c1889a10fc11c4383870617fa1ccc3d903bf077c216438f867e168a1c1c1bd038a12040e68223028a00ec002852b000e1a52188c4f70c321b042448079069e03ca0e2c0050a5601140e285908307060c36842f784f61702159c6d304cf081433341638396071c201814d077503a6239871d0f9e164c0fa854f0fd217a2035c6050d82175a033c5c909aa172a01dc1bd044600ec1a180e908b211541358271038a042c033815f0da608143ee805080cf001429581bd044600ec1a180e908aa09ac0e2806d08b20dbc035806680db058c03681cc80d7088c0de826b04e2042c1c182670c9e07741cc806b00a1099e0de82230396071c0a182b280cf0d0c133403f8b1e11cc38e403b844606f4002852b0076024c1a280e908b211541358271038a042c01f80670396071c0368143068a0acc133c3f908dd019e085864f03ba014403380d4807f07140de86d30de6062201dc0050a5600ec2c886e3037a09a422a80d9007e0c442b0417f82c61064349404b84f617fa01fc4f30af2038c15a403b838a06f401f81cd028600ec327817f021607742b78223000e18fc153403f80760714327817f02160774028820504ce06f42b78311000a14ac036803f0952012c1fc846a8097088c1d7818b056500fe002852b00da100c01d81c50c9e05fc08581dd00a208140de856f03de0a0418885e500960e3c01f85170a620c2c0f5843a807f00fc15741eb87de0fa42e4417f837a001429580f10ac60ddc176406d8822181a025c60304f6179a01fc11d0cbd00ee0e28223037a0014295803b02fe00fc0e581c70782050c0a283f903d60bb41bb82fb0c360bdc026804b00da1d04159822308aa0cdc15387310499186e14d82b304ce03c4082813c856707941ec41eb87fa0f620e2c1bd000a14ac111804500820bb414d83b10ac6120c0858673054e1f740f581c5080105fe0de80050a56088c0af86d30dee011417683b10ac61f7430d403b837a001429582b302be1b4c37b804500760bb40bf85630c37042c02845618ac217fa159c2b306230014295848106f21c2c24742b388d6001401f81bd09520acc14d804100da072c17b83108c0f106417645f18b8209ec2e6456184f617921e4c27b0bd106260ee818885f30be41f583e50c090be62e483dd0b9506262b782a681d306f4002852b04460624074816307561f7417c82cf05da10442b181cd0216186a17cc3ab02c60cc41e4837708220bb2074c189037a0014295833305f20cc41bb80e90ac60bb217cc1bd0446001416c82fb05f20bf435c81cb028a193c078826708bd06260de80050a561b8c2c88269090215841bb804501b2024c19882bf05f60b3c35c81cb029a057c0f784f3031209ec2e685ad0c0e0fbc3f0878709ca13dc2a786e48adb10241df41898b4617b42f485c10be20fb420486ad0e25051e0a1814703121bdc2b6482589160bfc2464823805e0b8a410c28b0df119ae1b3837505d914ae06e84850a5619aa1dbc0850efe0edc117481f810a0c9a03ec07d0e1d20760fb81f10e2d05f625684e102f9206e14c82689033126c0ec8496902f046c01580ba902b182c27445638906158a409c1bb038d204614285d4901f12a423641e38b4209240a581e305491e3e253878e901b05540a784ae8d571aac35346d184460ebc0af86d08e7f118c39f458581ba1612405c45907851d36231874c871b11841c646b384c21aca37fc2590dfd068612f81a0869b11041a644ff84aa13fa33fc3e50cfd164611185908fb7097c3ed46c184a61b02375c2050dd51aa61ef86a88f0309ec3c04809828e0642343c3890649076e01b8687036a076c0c94807837e09c23f9c41309151f7e209849087f70fec2a647ab810a0b1419447a1852e087412447738ee61272375c1650dd5))) (q (ReplayFast.packedGroup 6 0xc0e1b38375065a0c0a1d0c2c50a9e182c0ab83bd06461a7c1cf83a10e4d0c8e162854f0c160c8c34e43f9822a0e4a019c2a300a200cc03183f9001110fe240848a887b14e42a286ae885710ac05d85e4885710ac2f2442f883e1c8a215c1d1068a09ec20c85fe8653031c19444198902087401f86730802010409486cf01da0dac1bd80db063a0c0e18182ec8803022c048800887f70c6c2c243f981b603b21a4c0f300420dec16a432982521932181c47d0f390b6e20d81ce84b7061c3ea4251830e1f540d9422b8266049c0284075845609441a480750b4e185c12d846d068e18e42ff82db0bf1096e03a85a70c2e18e435a846d0f320f6c19c83470bf2110421f85ef0bf617141628157077a155425d825b0d420ca41a785b700f21f7c24683030e210946128834885b717bc16d85fa84a308ac25185ff00ea169c12882770bbe08743bc81330de10f6629882d285ef0bdc2d743d38afe0be216dc33b05b50f2619d85ee85a707d43cb422b8456094212dc441058a0cec192422b84560eb41a4422b8bca012c115807503860d1c2d3422b8ac20b4c1e483cb088210fc22185ef0b8a17942fd825b04f209cc0ab83eb0b6e177c2408673025208ac19c82c5077a155c2aa84fd097608bc1928079069e1b3a115c3eb02ae17940fa825b087e110c16283bd0aae13f4276822b045d0f2e2f2827904e616dc2ef809306f21b3c240867285a70b4c1a4c4610bf90b4e1f882d306910f2603a85a685a71f141a282d28783120410e826d0dbe0374176841b06f62002190c32104f209cc2d943bf8ff217fa1d8c5f704ee17721ccc36b071f0dec17643218bb609d42da431188b6061c1ea430184ea16f217cc2cf05d9051e1ac814685ef0dac38442ef874e059c1e3419b83360b7216dc441087a0d640a542d18bbe1e043a442b3883205ac16883ca847b19942de827b0b6908ce246882509160d8c384407580ea0942052c60d077101d623085fd014a0fd40578074814b02942e24147828e1b1a105c6850bf9029612f80a5041608cc2f284630ba617ec1f5803104790a863c785f8846702bc11984630ba617fc25187fd0bbe09d414cc5b70f621cea105c0a50bca082c23080af04a21e3c16985fc84a3118c2e9420b88c2082c2fe423d82ae10fc20483bb04ee155c2ef84ed0e361e82119c0a50bc9085e310822e839b0fac1dd40a584f617fc23085fd014a085c05285f90942191c13c85fb0b6e0cfc2f782730399085e2fc8343041717bc19f85fb03db0fc41a441d184e6177a084c4810e9d02ee13c85b6814b0d04052822d0f1902963c380bb00f604740fa825f09d6139c26b85490a2a0abc2498395061e029205dc25f088608bc27d84d702110296144811d08c61cdc26580a5006202ea0e6c63b0bbd072e3548633086505160a282ae838b128c24541c3894211b20cdc0010a41065618583e306b21f1a0c5c12b056901b63c5806c83132034296414b858a102419281478cea12220a2c783087104fe20582e681f7047c25a40e9842e2082037c15704a60672036c2530db901ae128820f050a1be2033c5a110060142027c6a707d215442b581d0807f01bc008403b81f602da008c383037a00ec0e280110aee0ba4215803f00ce0014295806d056607bc24385f104f6013a033c1bd038a00ec03382810446071c0a1824880cf07140de803b0aee0acc00882e907060014295806d085600fc033806b0806072c0f7827b0bd213542f54067829a071c033827b033501ae17c84870be209ec074403f852e051a01dc01105d20e0c01d80050a5606f40e2806d027e15bc36981cb038e0c04201814d0856051c140829b025e03cc03c803f0316175201fc14505f201ac3fa8605041e08bc01f84f480d7094c36084f509f2184430686dd00d5051e0de81c50ade071c0a187ee828b0be42e485c30b9616fc2398461073a10843f1820f0a9a155c2a886150b1e15d427e8587079e1264244823306421afa09fc011070606f40e2813f028a051c327814b02be0acc0e680d907f1052e1c1813f05ed051e36982f6828b04fc1c18487037a071413480d9056617c209fc383000a14ac0de81c500da051c002852b037a07140368383027e072c201827b032a0be42f485eb0b9e1f8c1ce817708ca14dc2a6413f800a14ac0de81c500da0e0c0f78145009f17a42f584090af10046002852b037a071417685910762120c00881cb080207742178011037a001429582ed0ac603640278188802307140de80050a560bb42b180d905661644140838300da051400885c90b8215bc09f81c70b9605340a54011838a06f4002852b05da158c06c82b3028a070c036819b0021070e002852b037a071403682f907d604fc2f4419b829a071c2b781570bd100460a28403000a14ac2c88281070606f40e2806d002201bc074c0e90bd50046002852b05da100c0e281bd0ac60364159859105020e0c01d806d0ade04fc14b829b00221fd4129818b8bae052e3f484730f9a1532008c0110baa181436e84730f150046097805300221f8c035c3bf058a17d2008c55709fa153401f85d700d611cc008406783de019a0a2c27b070501be09f8383000a14ac0de81c500da01bc0a2814782ae0f220a2c38304f601bc09f80050a5606f40e2806d0bd2051c0f78145038d051e002852b037a0714036813f0bd2) (q (ReplayFast.packedGroup 6 0x3b63dd810b037e03b20e9c4210f4a12740dfc1f307121ea20d8c7a7055e042c1c08430801f047419e808504ba13dc305822f035e166c2cc84bd0a921a8c00780bc823f047c33e8326835f0c1c11784e9089219e41ab849907021eea0d3c001085d063e1d483c482f71e8c32087bb073e12e20b5c37b0836123a0a1c357021504ee00885a6825313dc40a4103810a0cac16f8396818f11dc308858f04721264213817a815711dc14284290932166c28d850903a60aba046c11d067a02343ff8598811b0cf41a687aa811702f43cf82ae80d30504361400f889e084c10a8699001e12b426482df0e720e52010c47906fe126a002c00507ee076a008c5e5009600441a280aa8023179413d85ff0bca09e40468011004216dc0e8808d002200fc045800902ca040a010c1d10b6e121c1c1808b0042100400480c70192059408a80688043121c1c1808b0802002408a802082470ea420783c4823f0e041fc402182ca00dc021802100d2124c16a81fd0d21040e3e580370122010c08180d5004204a402881fd05b60b5206bc1fd1025023604685f8814710241f58489035e1dea046c5e501ae028c04680ab815602ea06fc26b01be09c2055c1b101560c6c38540a381461792019c4210065046626382c082171eec3d1849881db127424d84790f75028e05185c480ff01fc38740a384f2028a06fc10b01bd028e2db80a301af023440740c186760e82051c5ef014607441c0801103ea00fc0458009022a17ec19d81228147046419d80a281171204045822501b61df413881bf0376030407680ef008a1e4a051c0af0145034611280db100e0bb2051c257050a035c1f7830b0eda07d4317841f01460344391411589021d3c1b5837b008605ac34782ec8147095c14281f507de035c18587d70c5e045408f876d0a82150c20f84570c22182c266873f0ede01fc051412387d60e84162830b0a4615a4172843905c200bc212870c823300442e940fb82ee1bb206bc1f50c6e1eba068c11501f502361a2808c8037006c16c408d8bf21794008808d0b8a095c2e9408d8b8a00442f2804b0ba617bc046848103a10236142833907de07d418580d10bfa07b404685fb08ce0e8424585690e05034614286dd08420f6428240c1820a0a9a052c3d507a2050c0c740958a761114052408d8ba617ec1f683a10a0215a4299816f07ae1074169406980860d22033c333003e0cd201ac1bb101100ce30a858f079e11143a340118bca004401986850bf200cc00887cb00d200dc01c80350c6a069c0d48067014e02a406080510666200c22c845d03c60022033c6570436093201ac011006600d43e583c900cd01a601a8033002203441e4808d014e02a43e586350bf60f6c2fe811908420e7404a816501aa04ec03480650dd600840b782bf0d02156c2a7826f0771034601a803300221f2c06b863507b6023405380a90bf616dc2fe80d10233091400440d1861610841ce8119012a059406a813b00a60194375802102de0afc340855b0abe18542a785490ace0ee43d7835f06aa10e4202838103e61902046c0d10cae023404a800881af00cc00887cb006a019e2fd85b70bde046406b40358066004401a8023006e00e403383c90245019e01c80370f9618d404981e10666069c0d480a708b21174004806703c5048e00880330f96048c05480511006177c23785fb07b617f42f782c506161d2c38c82e48247195c20080cf0436193201ac0110066090c0548123006a0144094826701a900d60c2803503fa110a133c0a9080209160c080348487034432b840083c3024c06880cf064600dc3bb864c8363024c1864123814e022c06840338bca00cc30b84a9079600ca055c093015500ce02580110066074420c80ba8067074405d80330122022c01f800880670874240803f0ce219b40f08051025200cc06a40c381b21102055c3790dea123a03bc37f0ea100d60af8267035500462fc8011006a030c32b85e5080202ea01ac5e500ee004421580350bfa032405480a7067206442db811906b6048c12280ab001205940da81ef07c60c2c2108720824716dc08c82a2806b10ac2fe80770022032405480a70322048c12280ab001200d41218165036100d601a86da848b09140d981dd040a0142091c3db08ce0fdc2fd830b0842072c20184090ed617fa03bc5e5002210ac091807701750a8e1fb85fb067206442db80d786b610f435040778442092c140824d030a000c1a283230926014406682a301ae008c0d181a700ee116418986fb0bfa177c108847b067206442fd839d07be0b1422885750a46164c29a82e50d0e126a091c0110cae10ac00480370bfa074400880cd0246195c10e824b0c9a193c0328009068a0a9401081b507ee0b5417d81ce854b05340b481910b6e17ec1ef82c50d420e7439941238022195c0918247806e0022091c0110cae091c19180cd0652048c18e82a504820774221c1ab02ca0022123c323048e110c151805089270c8c091805088870c8c334831c864700e409480cc863b198c12740118bca17e402585c5002202ea0f0c21d04d609240f08808802300440c8c3450bdd004621585fd085609cc2ef821d063e120419c83e7002219b433981910082093405380c30d9e0d3c1b5837b063a0bb422f868f075205342fd83230ad210841694441824603b2196c4730bfd) (ReplayFast.packedGroup 6 0x1242084c44d039903f630a861108420f940bb861e8177125c24e81d50f4502ae07e80aa80e70cbc405406b8822063a034c15b0fa101663e083ba8097122422281cc807703dc01d401385ae0f12007c0730026012c02c81d100d2059c08482cf001e062202cc073002602ec025813b00b207440a1814502ba0fd4240825d0bf617e42e9811d04f216dc1bc848f080601ac1fe81e508b61ca2035c30b07d20fd43da83d102de0e6c03585010a0a141c308854f0a62152428883b9086619ec3d787a70586107c38b415d890208740c386850d6e0c0c3da850f091d05162fd83e9090217e42fe830b084209e42db816b06f2123c20184130ee60bb41be83fa802702ec025813b02ba1714009807306860db43c4813d88aa11f423f813c802707d41f7803104c217e408e830b02f61acc3c6860f028a004c03d814f0842066a0aec0bb009604ec0e88073035e050c2e281eb04ba057401881f5055e068428a41af89021e220c4c36705d902ee02582830bbe0a1414080bb0782174a01ac21d006a092a0bfc48505f1000603a800082f707d434686b10c59057608e85f882870d042fc41418b36142404e413f803e002209ec2f9066104ee13d85a700ea0aac0088123038617fa039c07500e617ba091c34700ea004208fc37706d2022a08ac0db001103d607a80f9089208ea002c169000903b623280ec81830fb4060410b88c208fa083c3e30395040e14887068067118401940fb80ea13fa076c3e101f5037617f82f681a30fcc17740c7875605fa055c0750a95027603a853280ef12040e2401b85fa006a039c07700b3012c1398059094208ca01ac073043a092401a8268811b1d743ad408b81a2120c176407d8072035203bc2ab063e0002034c3f7082e159202cc4810bbd015e19e8085060e01f40c4404783ae0f3a012c57b098a107c296400f87ee048a006c3990641000600085e4801715ec18c85748003012c2f785f900020ab413c8285050204ec08e82730bbe0cf4042825d001613442a185690d4602f404d800d0dde16c2006c28109021df419e811d001e01dc1438289007e0f040048115001a2042007c30f00ae003c1cb400d896a0fa438f8305027d002e0008279050a0a04008800b001a16c2007c34f092a10dc247400d84e6177c240821d0ff609b2005c13b04e6177c000828109021df4008833d010a09740068053007e05ac004800b0086003c0a6868f07320bb406e826d01e2117409e81070b09003e305830709ee1204094822f069e0d5c1068449089a15ec247826b0a5a100c0db841f0971003613985df050212043be833d010a182c18382870512097401f800d0782002400581151022054c305828705120cf439b84c109de1d640dc84af02f60d5c03e400d8c160c1c27b8481025208bc1a78357041a1124226848f0f7609ac20181b709721902000c13b023a0cf4042825d04f20164000859b0b26165c28d84fd097a142429387a7055e1a8c05e81f9001e0534113800d004a01a42d84025855e07d42d780bd004607bc1d6808b036a16ec0b783f708421a042dc4001823a0cf412e80010a26150c157807703f206c2000c11d04e6177c19e808504ba13dc3058307013a16c410784ff013e1afc000804703f20c3c15785110a2a146430884d90a9208e405e8715072e05040128357095e12b429684e1018d0006042833d023a13fc050809f041e0c1c12e81d301da144428a861109b208e405e8141001a12bc00086c3095602ac26f852d0e4602340ae409d823a0cf4042825d020608c419e80850c160c1c27b811d04e6177c12e81af013a16bc1d685bb08421c7424e844708ee0e04179864106160f8c0f98144811b0b2c19540598276047419e808504ba047c046859b0b26146c27e84bd0a121e9c15786a3017a01640078227001a174c034c0690471003e042825d0d7e003a046c13b010a0cf408e811f04e6177c240816b04ba0234081c1f9055e145426c875e811b047419e825d037e047419e808504ba13dc30581af044e023427f809f014203b428885150a32184426c8549047202f40a0800d00021b0c05587230f2103b619e8085060e047412e87a70286076a046c33d010a0c1c240811d04ba023428a851909b2152405e8103069e0d5c3a7880101da1752046c33d010a0c1c240811d04ba1e9c0ed834f06ae1d3c400810b0baa104c04641db823a09743d3833d010a0c9c22384990936107c1c0876e83a707d40aa809d0c5a184c37f411f8276047413985df090200fc19e808504ba08c410e81d3023e166c2c985990a3612f43058549055e02f40f781f5001e0534081834f0e9e200420985c503320ecc22f83130f5617ea081c11d067a040a0e9c0530ce5047e08e833d04ba047c0dfc5130a8601dc0d8c1b1034f0d5c1848396823f13dc305833d010a047413985df043a08c401f848104ba06bc0a6809d023e19cc02082050c3a1a3c201841703320ecc22f8313103e1a6417981d3058a18120ccc3f5030e06b208fc33d010a0c1c240816b023a097408f834f06ae1d3c40085c901db100c20980ed011b0bb41c080dd0119047e193832b0626111c22f871d0932126c2e58425083e0e9c38b82cb0b91027619e8085060e047412e81f502aa053c31685150a2e146426c85310a921a8c05e811f03320d3c1ab8801080603b421a809d034d)))) (q (q (ReplayFast.packedGroup 6 0x2a2098c42108e615042a3858f0a621c7434b8438823f024c07fc48701be0efa049c5ff00720c7c000846c807317bc00785e5012617fc1a2803881270644243800f0126047c2f180ff047204b408a40ff890e08f2030c0ff00c1047e04985ef044e185a049c0930c2e17ba049c0930bdd038e279807c815b04ac3de4093890e1ecc243827d0b6e1f2404983bf007e038c378811f015a0024061c0430185016e08d805b0179042e006874e81fb04c42db40bb8e7608ac14e81ff056d02a6210847300ea094c107817701fa02a4314810b09c6159c2c0850307460a4c0ae87970332165440e80ba806b0a5c01a414f829e1b0a05cc2030171052e2ac87b681d306e40f0814b028603440e940bf8682134c05e407182ae02fa010c02106fe206414a40658d521c94201814d00c900f628080e88007000c01e8070827f11f43f9413b8946062a087c00f0bca128c0af817a815703fc05540678b9e019c2e040d388ee1d8a038c0d300e2035207bc1bb021d039e3cb815d103a12fc0d340cf8616208c0fb80cf0875038e01f80e7025e1d0409d80e30376036c0728165027e157419b845501ed033e16e84c70a3e00bc067851c811704b41688115007e091411f808b001106961cc859c83170034324401985560c7c13e859d0b4a168c0d2818b032a0062087c10f00a1069604a85aa834708cc00b419986ba1d82064c3a50191062e20186ca830b04f43cb40d187fa06fa00cc3f7040603440b381b5003207c20adc40302b506061ac848882eb118c149875502ea0862013c237023a009c361417f880610fa086c2b9057a143408681dd00a105ce24687f30cd50406251810082d305a41cb416b86fe1e6a0b4c34b0729011e0ec804682c3072c10a415f839e06c209bc02d0d85018621a80610865033e17a82f105c9018603081fa819b05bc3768186819305cc32d40bf88120fbc27b854f0c321f6c0a8877b0e8a062416440a982ee04da053c1cd03c902662c485310f6d01f613b82b5052e177a033c01d041900e6251846c803b00e4053807d003a05a40b08008803b007401c80a90dae08cc03e814d033206442fd82c5073a0f7c1de855509761a842db818b0c960efa00ec03900fa026400e813503fa02fc3e5846d00ce128c2f785fb012a17fa04cc07d035211ba00ec07d01aa11bc0d287a1003a057c200401d8bbe01f400e8039014e026430b84a302d50316113846c8073031403e81a300721b6412740c58ca208ac06686610bbe195c20082750b6d01f603e817f039e031203ec0c9035605bc0c0818500fa066420084a3044e1f2c2db85ff0bf60d843df407d845601f434180ce835706f40d580390db2075c36d40c981921b64158803903e503260ef80a901921b5c0f9c4670369077e12581d783ae080c0d580c504820ad20ebc221043e091a0ccc1f90332077c01c81a903ea075a0efc1cb03e50126406804880bf017c25f8392839f0804115405f8726017c1c841c9830e1e820d6c15501061afa0adc20307ee059c0e481ad038a074a05cc2270171056619e8359010a077c22482170d89009e0ac8026826f01d4366411d8056056a07bc29b04d501960e781c900ca197205cc19b056e04dc14d400d817204740008417092211f4240800c817312042ef84170d3611fc23e8275071e16da000c4a30001017627684bd005602e405e809b00ba1af4126404b8812012a07ac0f701e900c61f38030824f0d04093415d87de05720b5c26302d504e61c28138826f04dc2fc424586ca17e2121c3630bf104d609a85f8847f0dcc2fc423b86e217e211cc36f0bf104b609685f884670d1c2fc4227894e17e2098c1310bf1089625085f8843712942fc42158d6a0832109c4a30f85083600785e4841310842a685510b1e15ac262403b80761f920b2c56f038d03161158185018a1942099c1650011047e06d811e80fb04cc03e420583a2189c003410189021fac14b86890572080408041fd88ba08ac099829d0db506f615887d30dad049e01682e281bf066c0bd812709e5001e00381bd007e037a0f4c1b9039a0f1a07cc38101f20e4a0a1c46703d102561ac83e9058a102404a84470896050a01ac3cd006906660cc85fc800b0f3400240a5814a17f20f6c1ed0bf907e612d85fc83eb0c442fe40d181a217f20f9c2510bf9060e0c185fc83e31bf42fe41ef8e0a17f20f4c7290bf9079632c85fc83c71e642fe41e18f8a17f20edc1e90bf9075e3bc85fc83a71cb42fe418d831a17f20e8c3af0bf9061e0c385fc839b0fc42fe41cb87ea17f20e2c3cd0a79064e1e6819283870f542fe41bf87a217f20dcc3a70bf9052e31c85fc812b0b1419d835902960254192403180621ba20dbc0830efd06c60bd82b904120a6a0d7c30f03ee10ea025c58b0aaa012a0d0c2ed0ea61fca073c0e7027505960b280d6833f012432080690e89038e071813a83370af415c82070535063e24084a3091900460088700823f047c077418b852e062a005c0750015062623a8353091105fe15e82b9053e1b5a008c4a300210456168803f080200fc07980ef008604520bdc2bd056e04cc14d4017802e18020b5c57d06010576017815b83ee067a0a2c48302fd050e2a98488827b07dc0f8864082771d040dd881a8003128400040118942004208ec45308fa11fc17c82ed06ea105409e83c308ce) (q (ReplayFast.packedGroup 6 0x89c13b85df04fa036a01ec001001e1794113805b01b600f203bc4730bf61024244858d0b0e13f42a88109045d00962fd83eb077615442b5854d00ea163c012857480d3022c279403d8ff2169c00785e500b603f42fd822709b60cfc01e85cc80b709f42fd85a7100a0cfc00785e500b602e42e6870b0486032202dc00f0bca02e403b85cc808b17ec30484ad01a60c140fb875480830a84106400788aa0c6c003402f80820a6a005c5fb0002008c239800b0b86167c2048181067a08a40428075005d002e01184870002003c2f280450016174402d81c90761016e2fd83e900ea102424384210f6e159c1d88615019a1e82005c001001e179401180450b4a08a42fd840908e60fa4185804d0f0a0d4c1ae805b010601ec3b28061083e14b403483bb00161532030c409086615a4116872e80b717ec3c2835d06a60d041f4805b084a107c173851d0a3e0b740308755096a044c05080fa80c30d04016811b0986049a02dc341061617ec1f4820f00ea1024239877508660e2c2b385730b1e13f425e8499036e1afc05b80bd0522054c09b404d86820c2c2fd83e9041e01d42048473073a10843db80610eea159c2b98569091206241c086150aea12f42a7838b08461fa411680e6808b01d42fd840908e600640c0833d04520214017c5810b1a161c2c481590ed2051c2c784bd0aa214c41da82cb062a0c5c01d805b0f76067c01784988047000400785e50bf6008c2e685c30b3e128c040803d827e037423f870b01960bb2011c001001e17942fd8203008a072c0b085f70b5a034419e8229010a02ec162830b0102013417282e100460b740da81b30a3e05340b781870a1603142ec803d04fd0136042852901de148a022c0010bfe003c2f284a30a5e136c1408111008a1694380834f0d7615042a3858f0a621c743db84710c4900160488004808b003c2f284a30a5e136c08284210bf60114060804d01560aa40bf830b020d02ae0808804808b128c26d852f050217ec1ee839d040603ac05185df0cba1cac2c9854f02c602ac0228753091903be27e860b0a9e0edc3ec40ed80a206ec13440eb857a0adc051829a81d3200c07040e7817a02dc016809f08ae12ca072c0710ad1016630c854f00b1038605680d481bb122c06e848c81770fa42fd408b811602ea06dc0fd033503663208609013e205a049c093008a004206ac0a300a1001600282ec81a3084410785e103921762067c1d10291032e04884908193063c2f240c589ee182c24f822e8083010400840bb8176070413440a7839a03440534061884216042c486150b1e14c4211874700c21c72061c3ff0859015e042860b00ae04a2060c0e1027102ee07885b6815f03bc2db40ad824a16da020c0410b6d02ae07585b68087010c2db4097812e16da051c12f0b6d02761bc85b6811f023c2db4045808a16da049c3770b6d02461bd85b6811703642db406781ca16da032c0db0b6d009e11a802680bf088c1024053839a03a2027c4610191011e2328622807f097c0d6403184b200c2003c223000d00e600787ec802303cc2db400586d616da001c3690b6d000601c831f000a00041068039000600140088047007e02ec00b85d2808f078c2e2403f8466089423640378e0208ec12181a0802300440028037044a083409a80bb057a0aec086820303450046002803708c20894008843f04861c2a01bc00300720c7c002803708f6177c000817f007e055c08785c4807f108402740378842003c01b85930b2e153c293831f0002179405d85d301da1714297820300ca0af201bc42108c212641408497070205ac007831f000200dc202840b02fe177c145803f02ae1c942a8856b030900fe033852f0b8900de35485510ad61eda017c1d508690076023830f03f5001600280030bfe025401c40178182148c1f5833b058a0c2c172802f05c2164c2a1850104a6005c21284c700ea02ac07a87ae802f094c060852307d60cec162830b05ca164c2b4850102ae01d4027879702d610142058197027a0a4c04e4005801e08cc00280c50bd90016002822701fd001601c800308e608cc007823d025a022c08a8091069e035401b82c501461702001c003000a17ec09d8122800b001401c800302460c7c2fd81ed065a08cc2ff835908420ce400780af002e166c2c985990b2e13b430c85490a6209dc13e81810bbe16dc203812b0de2174c129817700da0a4414980e700bd005e3a3871d06fa17fc1df8281015a09f437882b50b6e174c103856f0152026c07b4005800617ec01c8123063e07b42e2831f003a00141fb820302ce1ee437d81b50756032c0c981e70569000e001800f018a1792001c093090e000c3d9846c8007047c01c8093063e02bc00b81ed041607ac2e48053084a107c0678403015a09dc13e85df0b6e00fc001804d0ece010410387f102da09943d64003807e0a6c00182b5001213cc04880c2819f0cec185835908e612242c185870b120e041bf85250a621b9c067811880a70c2c1ac847300a61dc4244405386760c2c1ac8473001e103420380750c8a0e041bf881d0a3a10e428f84dd0ad615c416e85250a92208c13e81210c85005e01c8093063e0f24230835908e610840ca830b07c6103420386450bf60e041bf851d09ba02b40988643090e003c057827d077e048437880530ba6056c00b85c50136) (ReplayFast.packedGroup 5 0x17ba002c005100a00442ff820d094612040b9401184fa0012003c64101b205c408e4005841a001c00280110e16128c3ca4011800e001404e869a800f17fc2fd8011002e0f842308473000e08c415584090cfe09dc10440178036004401b84730bf6001c1188021055601d412f815704ee10241f5804b00ee122402c854900f6020c2c384e50ad2164c2a884c502a21094256817d002e067405a80f88037001c1a782770bbe0a5c3d0818d003602b4034807c803703540714011806e11cc2fd82ab00ea102400884890b0216242c586150b1e14c42a4801b073a0f74210838d0e3a19bc21a80f90039006e01b80210f0a17ea008c5fb000e102401b807508e6008400883dd08420e1c21085fb07ba0e7401b840900ea11cc00d830b0ee9006e01b82290bf610241c4838b086601842b982770035004600880068037177c25e87430cc1004613b85df03921712005c29701d21b82003c5ff0ba6008400882ab000e095401b800f0099001e010800b00221fe400380ad01460a6c02881bb04d2019c03285c5030604ca003c007012e023c2e281830011001e2fd8021006e001c1a78784802317fc01085d3006e00942fd4007815e004403280430036002400383368017003c01b85fb0ba217dc005802588c60964239840902ae0fac10780e5020606bc012835306ba009c038803f0d821f6c28084e50b26011437f817502e202cc0374027806e17ec27a84f90b1e18343f387450a39009612c8473041e040c2fd83eb02ae102423180770912016403d80830b0e140427285510dfe05d40a88026800b121c00780390e0204fc0024023805e0ad2010c0010b4d005e27084c1005607dc046400f80b6005c402831f001e179402084a3002e021c01b835b0bf600f4011815702fe194a00bc037063e00f401185fb07d6055c03a808b067a021412f81170596005c108822f09ea13ec27c858f09ae12ec3068080802f17ec01b808b067a0c7c01e802307d6045c16682cb04be021400785e5002e08c40ab85df0f4219840b7809b004200ec1cf8477080a1d140128557089e195201dc25f0a5a15ec11784b709f604f426b873c8043005c2ef821d006e0c7c01e80230116097c042833d001e08c42fd83eb02ae01d423c8351060e04a429f84d10b26017401d80208117003c2f280170532128c0204017806e0c7c01e80230bf60cfc00b4081851a0a3c38a83070e8a190202dc5fb006e0c7c01e833f0045005e2e9831f001e1794020805b006e00f401185fb04a61a2c00b405b894604fc2ef870101be0692020c03d000216b201ec5fb012a00de020800f0bca00f4113805b006e17da02dc00f0bca))) (q (q (ReplayFast.packedGroup 4 0x3c1d18046802700142398199081a0262007c005006601d4008881d02aa12da004c005001e080c021801300820ad40da81c5009a0a6a001c005001a17fc1df83e308e610842e9807500f2020c03d822d0006171401884e309ca18542c78619008e05ac0cc86c88007003c101804300260024011801d00060bb2003c09f00ea020c0588011099e138c2a08169000d004600284210c2a163c027816b0c11002600b80110126023c00440138086038400d806701ad00160178005006e11ac23781bf02860ba41fe8012803f086c01e401b814602b414d80ec800b0004002400d813a00ea002c20d003e00340178037007200142518469014a076c0e1801b019d007e00280270b4d0016017803708d611bc02281bf0286012c17583fd000a008400f87770049009e017803700a201640298027014a00aa02cc5df08f601443fb802f006e1fe42ec828b03dd014e028802f006e017c0ed405180860112026c063038d012e01b81c3037e06340614005814e0012022c0530009010e0b3800480831ee4002403d8316001201dc10b0009003600680048073084c002403783720012017c1cd000900ae0f48004804f0514002402587a60012010c0730009007603580048027004c002401b8c7a001200bc2b3000900460638004801f0fdc002c005001e) (ReplayFast.packedGroup 3 0xd04210881d00ae15a43cb4007800a004c003847306820f8c2e880a9041e040c04f800f099e138c27a8715006200fc0a74007800a11cc1a083e30616108404285d10152083c08180a1000e0e8c203814b008d006e002847306820c2c21080750b7e170c0428359032a1914203838106fe147400d87170e9a1d540bc81408037046c01680be801300243fc4003800600342ff827d00160efc00bc0350009002e006800b077d000e001827d0bfe0036251803c800700142e9820f001a17fc23983e30b4e0d0411483bf000600242e2806d020602a4149809f0026003c26784e30e2a0124018400f800a05dc210820f0c2a)) (q (ReplayFast.packedGroup 2 0x16b42d2847300260cec1ac819500321914203859f07020dfc40e851d0a5a1e5c26e85670ad215c4305854900fe09f43218011101a048401482c70112015400a4007801a17fc001800704fa002c13b80170bbd001e00685ff000a08a41a0830b084201d4239801304fa002400d800706b206543228407000a) (ReplayFast.packedGroup 1 0x8340008003003e17fc13e8003003e17fc001822704ee036c2ef4003800a0f8c1858421000601d4155800d000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  intro h22 h26 h30 h36 h43 h58 h60 h63 h64 h92 h100 h107 h120 h122 h123
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3923 u43 43) u107 107)
  have u67 := (R (R Z3924 u43 43) u107 107)
  have u86 := (R (R (R Z4009 u22 22) u43 43) u107 107)
  have u33 := (R (R Z4087 u43 43) u107 107)
  have u97 := (R (R Z4088 u43 43) u107 107)
  have u39 := (R (R Z4116 u43 43) u107 107)
  have u103 := (R (R Z4117 u43 43) u107 107)
  have u56 := (R (R (R Z4143 u43 43) u107 107) u120 120)
  have u124 := (R (R (R Z4144 u43 43) u60 60) u107 107)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1213,Z2748,Z4147⟩,⟨Z453,Z1553,(R u121 Z3138 121),Z453⟩,⟨(R u71 Z733 71),(R u101 Z1940 101),Z3574,(R u71 Z733 71)⟩,⟨Z945,(R u63 Z2392 63),Z3873,Z945⟩⟩,⟨⟨Z87,(R u121 Z1277 121),(R u63 (R u56 Z2811 56) 63),Z87⟩,⟨Z499,Z1590,(R u124 Z3302 124),Z499⟩,⟨Z779,Z2124,Z3651,Z779⟩,⟨Z996,(R u57 Z2497 57),Z3943,Z996⟩⟩,⟨⟨(R u86 Z287 86),Z1378,(R u57 Z2921 57),(R u86 Z287 86)⟩,⟨Z574,(R u36 Z1723 36),Z3384,Z574⟩,⟨(R u1 Z814 1),(R u36 Z2241 36),Z3758,(R u1 Z814 1)⟩,⟨(R u86 Z1105 86),Z2580,Z3984,(R u86 Z1105 86)⟩⟩,⟨⟨(R u7 Z344 7),Z1411,(R u63 (R u57 Z3010 57) 63),(R u7 Z344 7)⟩,⟨Z652,(R u36 Z1839 36),Z3500,Z652⟩,⟨Z894,Z2345,Z3801,Z894⟩,⟨(R u71 Z1167 71),Z2651,Z4063,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),Z1225,(R u56 Z2764 56),(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97)⟩,⟨(R u26 Z460 26),(R u63 Z1563 63),(R (R Z3179 u58 58) u64 64),(R u26 Z460 26)⟩,⟨(R u71 Z742 71),(R u56 Z2025 56),Z3579,(R u71 Z742 71)⟩,⟨Z956,Z2437,Z3877,Z956⟩⟩,⟨⟨(R u36 Z157 36),(R u30 (R u26 Z1299 26) 30),(R u63 Z2821 63),(R u36 Z157 36)⟩,⟨Z525,(R Z1605 u127 127),(R (R Z3314 u120 120) u127 127),Z525⟩,⟨Z795,(R Z2141 u58 58),Z3660,Z795⟩,⟨Z1012,(R u121 Z2519 121),Z3953,Z1012⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R (R Z1389 u92 92) u123 123),(R u57 Z2925 57),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z581,(R u36 Z1728 36),Z3424,Z581⟩,⟨(R u65 Z851 65),(R (R Z2271 u100 100) u107 107),Z3762,(R u65 Z851 65)⟩,⟨(R (R u86 Z1124 86) u94 94),(R Z2592 u122 122),Z3993,(R (R u86 Z1124 86) u94 94)⟩⟩,⟨⟨(R u71 Z368 71),(R Z1494 u94 94),(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u71 Z368 71)⟩,⟨Z685,(R u101 Z1892 101),Z3512,Z685⟩,⟨Z906,Z2362,Z3827,Z906⟩,⟨(R u71 Z1174 71),(R u56 (R u36 Z2659 36) 56),Z4073,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u57 (R u26 Z1242 26) 57),(R u86 Z2786 86),(R u1 Z44 1)⟩,⟨Z477,(R u63 Z1571 63),(R (R Z3210 u94 94) u122 122),Z477⟩,⟨Z758,(R (R (R Z2058 u100 100) u103 103) u120 120),Z3614,Z758⟩,⟨(R Z966 u67 67),(R Z2456 u64 64),Z3881,(R Z966 u67 67)⟩⟩,⟨⟨(R u36 Z161 36),Z1341,(R u56 Z2869 56),(R u36 Z161 36)⟩,⟨Z547,Z1641,Z3322,Z547⟩,⟨Z800,(R Z2164 u122 122),Z3701,Z800⟩,⟨(R Z1020 u92 92),(R u121 Z2532 121),Z3963,(R Z1020 u92 92)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u26 Z1395 26),(R (R u57 Z2929 57) u58 58),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R Z596 u92 92),Z1757,Z3433,(R Z596 u92 92)⟩,⟨Z868,Z2330,Z3778,Z868⟩,⟨Z1129,(R (R Z2641 u99 99) u123 123),Z4041,Z1129⟩⟩,⟨⟨(R u65 Z415 65),(R Z1498 u94 94),Z3105,(R u65 Z415 65)⟩,⟨(R Z702 u94 94),(R u37 Z1908 37),Z3521,(R Z702 u94 94)⟩,⟨Z919,Z2369,Z3831,Z919⟩,⟨(R u56 Z1189 56),(R u124 Z2675 124),Z4133,(R u56 Z1189 56)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u57 Z1250 57),(R u86 Z2798 86),(R u65 Z65 65)⟩,⟨(R Z491 u90 90),Z1581,(R (R u63 Z3233 63) u64 64),(R Z491 u90 90)⟩,⟨Z774,(R (R Z2086 u33 33) u43 43),Z3618,Z774⟩,⟨Z986,Z2483,Z3885,Z986⟩⟩,⟨⟨Z184,Z1363,(R (R u56 Z2884 56) u64 64),Z184⟩,⟨Z570,(R (R Z1655 u92 92) u94 94),Z3336,Z570⟩,⟨Z806,Z2223,Z3710,Z806⟩,⟨(R (R Z1044 u5 5) u22 22),(R Z2562 u58 58),Z3974,(R (R Z1044 u5 5) u22 22)⟩⟩,⟨⟨(R u7 Z340 7),Z1402,(R u121 Z2942 121),(R u7 Z340 7)⟩,⟨Z628,(R (R Z1761 u97 97) u100 100),Z3439,Z628⟩,⟨Z880,Z2341,Z3784,Z880⟩,⟨(R u7 Z1149 7),(R (R Z2646 u99 99) u123 123),Z4048,(R u7 Z1149 7)⟩⟩,⟨⟨Z440,(R u30 (R u26 Z1512 26) 30),(R u63 (R u57 Z3117 57) 63),Z440⟩,⟨(R u7 Z714 7),(R u101 Z1936 101),Z3568,(R u7 Z714 7)⟩,⟨Z935,Z2374,Z3854,Z935⟩,⟨(R u56 Z1202 56),(R (R Z2696 u100 100) u120 120),(R (R Z4140 u43 43) u107 107),(R u56 Z1202 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u86 Z1219 86),Z2753,Z4151⟩,⟨(R u26 Z454 26),(R u63 Z1557 63),(R u121 Z3149 121),(R u26 Z454 26)⟩,⟨(R u71 Z736 71),(R u101 Z1941 101),Z3575,(R u71 Z736 71)⟩,⟨Z947,(R (R (R Z2434 u103 103) u107 107) u127 127),Z3874,Z947⟩⟩,⟨⟨Z141,(R u121 Z1279 121),(R u56 Z2813 56),Z141⟩,⟨(R (R Z515 u3 3) u43 43),Z1591,(R u124 Z3303 124),(R (R Z515 u3 3) u43 43)⟩,⟨Z785,Z2126,Z3653,Z785⟩,⟨Z999,(R u57 Z2499 57),Z3945,Z999⟩⟩,⟨⟨(R u86 Z290 86),Z1381,(R u57 Z2922 57),(R u86 Z290 86)⟩,⟨Z576,(R u36 Z1724 36),Z3385,Z576⟩,⟨(R u65 Z840 65),(R u124 Z2261 124),Z3759,(R u65 Z840 65)⟩,⟨(R u86 Z1115 86),(R Z2588 u122 122),Z3990,(R u86 Z1115 86)⟩⟩,⟨⟨(R u71 Z361 71),Z1447,(R u63 (R u57 Z3012 57) 63),(R u71 Z361 71)⟩,⟨Z679,(R u36 Z1843 36),Z3508,Z679⟩,⟨(R u86 Z897 86),Z2358,Z3803,(R u86 Z897 86)⟩,⟨(R u71 Z1169 71),(R u56 (R u36 Z2653 36) 56),Z4070,(R u71 Z1169 71)⟩⟩⟩,⟨⟨⟨Z35,(R Z1233 u120 120),(R u56 Z2765 56),Z35⟩,⟨Z467,(R u63 Z1566 63),(R (R Z3206 u94 94) u122 122),Z467⟩,⟨(R u71 Z745 71),(R u56 (R u36 Z2028 36) 56),Z3599,(R u71 Z745 71)⟩,⟨Z958,Z2439,Z3878,Z958⟩⟩,⟨⟨Z158,(R u30 (R u26 Z1300 26) 30),(R (R (R Z2853 u103 103) u120 120) u127 127),Z158⟩,⟨(R (R Z541 u67 67) u107 107),Z1606,Z3317,(R (R Z541 u67 67) u107 107)⟩,⟨Z796,(R Z2143 u58 58),Z3663,Z796⟩,⟨(R Z1017 u92 92),(R u121 Z2523 121),Z3954,(R Z1017 u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z1390 u92 92) u123 123),(R u57 Z2926 57),(R u71 Z320 71)⟩,⟨Z590,Z1729,Z3425,Z590⟩,⟨Z859,(R u37 Z2278 37),Z3763,Z859⟩,⟨(R (R u86 Z1126 86) u94 94),(R Z2593 u122 122),Z3994,(R (R u86 Z1126 86) u94 94)⟩⟩,⟨⟨(R u71 Z370 71),(R Z1495 u94 94),(R u124 (R (R (R Z3100 u92 92) u122 122) u123 123) 124),(R u71 Z370 71)⟩,⟨Z693,(R u101 Z1901 101),Z3514,Z693⟩,⟨(R u86 Z909 86),Z2365,Z3828,(R u86 Z909 86)⟩,⟨(R u71 Z1175 71),(R u56 Z2660 56),Z4074,(R u71 Z1175 71)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u57 (R u26 Z1244 26) 57),(R u86 Z2788 86),(R u1 Z45 1)⟩,⟨Z479,(R u63 Z1572 63),(R u63 Z3230 63),Z479⟩,⟨Z765,Z2064,Z3615,Z765⟩,⟨(R Z969 u67 67),(R Z2458 u64 64),Z3882,(R Z969 u67 67)⟩⟩,⟨⟨Z178,Z1346,(R (R u56 Z2880 56) u64 64),Z178⟩,⟨Z548,Z1642,Z3327,Z548⟩,⟨Z801,(R Z2166 u122 122),Z3703,Z801⟩,⟨(R Z1021 u92 92),(R Z2537 u97 97),Z3964,(R Z1021 u92 92)⟩⟩,⟨⟨Z334,(R u26 Z1396 26),(R u121 Z2939 121),Z334⟩,⟨(R Z597 u92 92),Z1758,Z3434,(R Z597 u92 92)⟩,⟨(R u26 Z873 26),Z2332,Z3780,(R u26 Z873 26)⟩,⟨(R u7 Z1135 7),(R Z2642 u123 123),(R (R Z4042 u43 43) u107 107),(R u7 Z1135 7)⟩⟩,⟨⟨(R u65 Z424 65),(R u30 (R u26 Z1501 26) 30),(R u63 (R u57 Z3106 57) 63),(R u65 Z424 65)⟩,⟨(R Z704 u94 94),(R u37 Z1910 37),Z3545,(R Z704 u94 94)⟩,⟨Z921,Z2370,Z3832,Z921⟩,⟨(R u56 Z1191 56),Z2677,Z4134,(R u56 Z1191 56)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u57 Z1251 57),(R u86 Z2799 86),(R u65 Z68 65)⟩,⟨Z493,Z1582,(R (R u63 Z3234 63) u64 64),Z493⟩,⟨Z776,(R u121 Z2096 121),Z3619,Z776⟩,⟨Z992,Z2488,Z3886,Z992⟩⟩,⟨⟨(R (R Z189 u67 67) u100 100),Z1364,(R (R u56 Z2885 56) u64 64),(R (R Z189 u67 67) u100 100)⟩,⟨Z571,(R Z1657 u92 92),Z3337,Z571⟩,⟨Z808,(R u36 Z2234 36),Z3712,Z808⟩,⟨(R u86 Z1051 86),(R Z2563 u58 58),Z3975,(R u86 Z1051 86)⟩⟩,⟨⟨(R u7 Z341 7),(R u26 Z1405 26),(R u121 Z2943 121),(R u7 Z341 7)⟩,⟨Z631,(R (R Z1762 u97 97) u100 100),Z3469,Z631⟩,⟨(R u26 Z884 26),Z2342,Z3786,(R u26 Z884 26)⟩,⟨(R u71 Z1161 71),Z2647,Z4050,(R u71 Z1161 71)⟩⟩,⟨⟨(R u26 Z443 26),(R u30 (R u26 Z1513 26) 30),(R u63 (R u57 Z3118 57) 63),(R u26 Z443 26)⟩,⟨(R u7 Z722 7),(R u101 Z1937 101),Z3569,(R u7 Z722 7)⟩,⟨(R Z940 u3 3),Z2375,Z3861,(R Z940 u3 3)⟩,⟨(R Z1203 u22 22),Z2722,(R (R Z4141 u43 43) u107 107),(R Z1203 u22 22)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u86 Z1220 86),(R u56 Z2754 56),Z4153⟩,⟨(R u26 Z456 26),(R u63 Z1560 63),(R u121 Z3150 121),(R u26 Z456 26)⟩,⟨(R u71 Z739 71),Z1957,Z3577,(R u71 Z739 71)⟩,⟨Z948,Z2435,Z3875,Z948⟩⟩,⟨⟨(R u36 Z154 36),(R u121 Z1280 121),(R u63 (R u56 Z2815 56) 63),(R u36 Z154 36)⟩,⟨(R (R Z519 u3 3) u43 43),(R Z1603 u127 127),Z3306,(R (R Z519 u3 3) u43 43)⟩,⟨Z787,(R Z2138 u58 58),Z3654,Z787⟩,⟨Z1000,(R u57 Z2503 57),Z3951,Z1000⟩⟩,⟨⟨(R u86 Z293 86),Z1384,(R u57 Z2923 57),(R u86 Z293 86)⟩,⟨Z577,(R u36 Z1726 36),Z3386,Z577⟩,⟨(R u65 Z847 65),(R u124 Z2265 124),Z3760,(R u65 Z847 65)⟩,⟨(R u86 Z1121 86),(R Z2589 u122 122),(R (R Z3991 u43 43) u107 107),(R u86 Z1121 86)⟩⟩,⟨⟨(R u71 Z362 71),Z1487,(R u57 Z3014 57),(R u71 Z362 71)⟩,⟨Z680,(R u36 Z1844 36),Z3509,Z680⟩,⟨(R u86 Z902 86),Z2359,Z3823,(R u86 Z902 86)⟩,⟨(R u71 Z1171 71),(R u56 Z2654 56),(R (R Z4071 u43 43) u107 107),(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1235,(R u56 Z2767 56),(R u1 Z38 1)⟩,⟨Z470,(R u63 Z1568 63),(R (R Z3207 u94 94) u122 122),Z470⟩,⟨(R u71 Z748 71),(R u36 Z2029 36),Z3610,(R u71 Z748 71)⟩,⟨Z961,Z2440,Z3879,Z961⟩⟩,⟨⟨(R u36 Z159 36),(R u30 (R u26 Z1305 26) 30),(R (R (R Z2856 u103 103) u120 120) u127 127),(R u36 Z159 36)⟩,⟨(R (R Z545 u67 67) u107 107),(R u30 Z1608 30),Z3319,(R (R Z545 u67 67) u107 107)⟩,⟨Z797,Z2144,Z3665,Z797⟩,⟨(R Z1018 u92 92),(R u121 Z2525 121),Z3958,(R Z1018 u92 92)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z1391 u92 92) u123 123),(R u57 Z2927 57),(R u71 Z321 71)⟩,⟨(R Z593 u92 92),Z1732,Z3427,(R Z593 u92 92)⟩,⟨Z864,Z2325,Z3775,Z864⟩,⟨(R (R u86 Z1127 86) u94 94),Z2594,Z3997,(R (R u86 Z1127 86) u94 94)⟩⟩,⟨⟨Z386,(R Z1496 u94 94),(R u124 (R (R (R Z3101 u92 92) u122 122) u123 123) 124),Z386⟩,⟨(R Z699 u94 94),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3515,(R Z699 u94 94)⟩,⟨(R Z914 u90 90),Z2367,Z3829,(R Z914 u90 90)⟩,⟨Z1177,(R u36 Z2663 36),Z4077,Z1177⟩⟩⟩,⟨⟨⟨Z61,(R u57 (R u26 Z1245 26) 57),Z2796,Z61⟩,⟨Z481,Z1574,(R u63 Z3231 63),Z481⟩,⟨Z768,(R u57 Z2070 57),Z3616,Z768⟩,⟨Z970,(R Z2460 u64 64),Z3883,Z970⟩⟩,⟨⟨Z179,Z1347,(R (R u56 Z2881 56) u64 64),Z179⟩,⟨Z561,(R (R Z1653 u92 92) u94 94),Z3328,Z561⟩,⟨Z803,(R Z2167 u122 122),Z3707,Z803⟩,⟨(R Z1022 u92 92),Z2557,Z3965,(R Z1022 u92 92)⟩⟩,⟨⟨(R u7 Z336 7),(R u26 Z1397 26),(R u121 Z2940 121),(R u7 Z336 7)⟩,⟨(R Z598 u92 92),(R (R Z1759 u97 97) u100 100),Z3436,(R Z598 u92 92)⟩,⟨(R u26 Z878 26),Z2333,Z3782,(R u26 Z878 26)⟩,⟨(R u7 Z1137 7),(R (R Z2644 u99 99) u123 123),Z4044,(R u7 Z1137 7)⟩⟩,⟨⟨(R u65 Z428 65),(R u30 (R u26 Z1506 26) 30),(R u57 Z3111 57),(R u65 Z428 65)⟩,⟨(R u7 Z710 7),(R u37 Z1911 37),Z3563,(R u7 Z710 7)⟩,⟨Z922,Z2372,Z3833,Z922⟩,⟨(R u56 Z1200 56),(R u124 Z2682 124),Z4135,(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u121 Z1274 121),Z2806,(R u65 Z69 65)⟩,⟨Z494,Z1584,(R (R u63 Z3235 63) u64 64),Z494⟩,⟨Z777,(R (R Z2112 u97 97) u107 107),Z3620,Z777⟩,⟨Z994,(R u57 Z2490 57),Z3939,Z994⟩⟩,⟨⟨(R (R Z190 u67 67) u100 100),Z1365,(R u57 Z2919 57),(R (R Z190 u67 67) u100 100)⟩,⟨Z572,(R (R Z1658 u92 92) u94 94),Z3339,Z572⟩,⟨Z809,Z2236,Z3713,Z809⟩,⟨(R u86 Z1054 86),(R Z2565 u58 58),Z3978,(R u86 Z1054 86)⟩⟩,⟨⟨(R u7 Z342 7),(R u26 Z1406 26),(R u121 Z2944 121),(R u7 Z342 7)⟩,⟨Z635,(R (R (R (R Z1791 u3 3) u33 33) u39 39) u43 43),Z3470,Z635⟩,⟨(R Z887 u22 22),Z2343,Z3789,(R Z887 u22 22)⟩,⟨(R u71 Z1163 71),(R u56 Z2648 56),Z4056,(R u71 Z1163 71)⟩⟩,⟨⟨Z444,(R u30 (R u26 Z1519 26) 30),(R u121 Z3136 121),Z444⟩,⟨(R u7 Z723 7),(R u101 Z1938 101),Z3570,(R u7 Z723 7)⟩,⟨(R Z943 u3 3),Z2382,Z3866,(R Z943 u3 3)⟩,⟨(R u86 Z1209 86),(R u101 Z2729 101),(R (R Z4142 u43 43) u107 107),(R u86 Z1209 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u86 Z1222 86),(R u56 Z2755 56),Z4156⟩,⟨(R u26 Z459 26),(R u63 Z1562 63),Z3158,(R u26 Z459 26)⟩,⟨(R u71 Z740 71),Z2011,Z3578,(R u71 Z740 71)⟩,⟨Z952,Z2436,Z3876,Z952⟩⟩,⟨⟨Z155,(R u30 (R u26 Z1293 26) 30),(R u63 Z2817 63),Z155⟩,⟨Z522,(R Z1604 u127 127),(R u124 Z3309 124),Z522⟩,⟨Z790,(R Z2140 u58 58),Z3656,Z790⟩,⟨Z1006,(R u121 Z2516 121),(R (R Z3952 u43 43) u107 107),Z1006⟩⟩,⟨⟨(R u7 Z305 7),(R Z1388 u92 92),(R u57 Z2924 57),(R u7 Z305 7)⟩,⟨Z579,(R u36 Z1727 36),Z3390,Z579⟩,⟨(R u65 Z849 65),(R u124 Z2268 124),Z3761,(R u65 Z849 65)⟩,⟨(R (R u86 Z1123 86) u94 94),(R Z2591 u122 122),Z3992,(R (R u86 Z1123 86) u94 94)⟩⟩,⟨⟨(R u71 Z366 71),Z1489,(R u124 Z3095 124),(R u71 Z366 71)⟩,⟨Z682,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3510,Z682⟩,⟨(R u86 Z903 86),Z2361,Z3826,(R u86 Z903 86)⟩,⟨(R u71 Z1172 71),(R u36 Z2657 36),Z4072,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u57 (R u26 Z1239 26) 57),Z2784,(R u1 Z39 1)⟩,⟨Z473,(R u63 Z1569 63),(R (R Z3209 u94 94) u122 122),Z473⟩,⟨Z754,(R u56 Z2031 56),Z3613,Z754⟩,⟨(R Z964 u67 67),Z2446,Z3880,(R Z964 u67 67)⟩⟩,⟨⟨(R u36 Z160 36),(R (R u26 Z1312 26) u58 58),(R (R (R Z2857 u103 103) u120 120) u127 127),(R u36 Z160 36)⟩,⟨Z546,(R Z1631 u64 64),Z3321,Z546⟩,⟨Z798,Z2145,Z3670,Z798⟩,⟨Z1019,(R u121 Z2529 121),Z3960,Z1019⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z1392 u92 92) u123 123),(R u57 Z2928 57),(R u71 Z330 71)⟩,⟨(R Z595 u92 92),Z1755,Z3432,(R Z595 u92 92)⟩,⟨(R u26 Z866 26),Z2329,Z3776,(R u26 Z866 26)⟩,⟨(R (R u86 Z1128 86) u94 94),Z2616,Z4035,(R (R u86 Z1128 86) u94 94)⟩⟩,⟨⟨(R u1 Z389 1),(R Z1497 u94 94),(R u124 (R (R (R Z3102 u92 92) u122 122) u123 123) 124),(R u1 Z389 1)⟩,⟨(R Z701 u94 94),Z1905,Z3519,(R Z701 u94 94)⟩,⟨Z917,Z2368,Z3830,Z917⟩,⟨Z1182,(R u56 (R u36 Z2666 36) 56),(R (R Z4132 u43 43) u107 107),Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u57 Z1248 57),(R u86 Z2797 86),(R u65 Z63 65)⟩,⟨Z484,Z1580,(R (R u63 Z3232 63) u64 64),Z484⟩,⟨Z771,(R u57 Z2074 57),Z3617,Z771⟩,⟨Z976,(R Z2461 u64 64),Z3884,Z976⟩⟩,⟨⟨Z181,Z1358,(R (R u56 Z2883 56) u64 64),Z181⟩,⟨Z569,(R (R Z1654 u92 92) u94 94),Z3335,Z569⟩,⟨Z804,(R Z2168 u122 122),Z3708,Z804⟩,⟨Z1023,Z2560,(R (R Z3972 u43 43) u107 107),Z1023⟩⟩,⟨⟨(R u7 Z339 7),Z1399,(R u121 Z2941 121),(R u7 Z339 7)⟩,⟨Z626,(R (R Z1760 u97 97) u100 100),Z3437,Z626⟩,⟨(R u26 Z879 26),Z2340,Z3783,(R u26 Z879 26)⟩,⟨(R u7 Z1146 7),(R (R Z2645 u99 99) u123 123),Z4045,(R u7 Z1146 7)⟩⟩,⟨⟨Z436,(R u30 (R u26 Z1507 26) 30),(R u63 (R u57 Z3116 57) 63),Z436⟩,⟨(R u7 Z713 7),(R u101 Z1934 101),Z3564,(R u7 Z713 7)⟩,⟨Z926,Z2373,Z3835,Z926⟩,⟨(R u56 Z1201 56),(R u124 Z2688 124),Z4138,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u121 Z1276 121),(R u63 (R u56 Z2808 56) 63),(R u65 Z71 65)⟩,⟨Z496,Z1585,(R (R u63 Z3236 63) u64 64),Z496⟩,⟨Z778,Z2117,Z3644,Z778⟩,⟨Z995,(R u57 Z2493 57),Z3940,Z995⟩⟩,⟨⟨(R (R Z191 u67 67) u100 100),Z1366,(R u57 Z2920 57),(R (R Z191 u67 67) u100 100)⟩,⟨Z573,Z1712,Z3382,Z573⟩,⟨Z811,(R u36 Z2238 36),Z3715,Z811⟩,⟨(R u86 Z1058 86),(R Z2567 u58 58),Z3982,(R u86 Z1058 86)⟩⟩,⟨⟨(R u7 Z343 7),(R u26 Z1408 26),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u7 Z343 7)⟩,⟨(R Z647 u69 69),(R u36 Z1831 36),Z3488,(R Z647 u69 69)⟩,⟨(R u86 Z891 86),Z2344,Z3791,(R u86 Z891 86)⟩,⟨(R u71 Z1165 71),(R u36 Z2650 36),(R (R Z4057 u43 43) u107 107),(R u71 Z1165 71)⟩⟩,⟨⟨(R u26 Z450 26),(R u30 (R Z1524 u22 22) 30),(R u121 Z3137 121),(R u26 Z450 26)⟩,⟨(R u7 Z725 7),(R u101 Z1939 101),Z3572,(R u7 Z725 7)⟩,⟨Z944,(R u63 Z2385 63),Z3868,Z944⟩,⟨(R u86 Z1210 86),(R u101 Z2740 101),(R (R Z4145 u43 43) u107 107),(R u86 Z1210 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
