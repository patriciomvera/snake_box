import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2456502 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 14698586323) (lf 3375433) (lf 141839281831940)) (node (lf 837756402579759250) (lf 123160269373598) (lf 1884262) (lf 837756402579759250)) (node (lf 1351139265060642858) (lf 16846282987) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 1564735) (lf 136905574121656) (lf 1564735) (lf 1564735))) (node (node (lf 1302673) (lf 1777753) (lf 3539287) (lf 1302673)) (node (lf 106113677861009) (lf 15504023779) (lf 139654620758136) (lf 106113677861009)) (node (lf 106114751766673) (lf 7449927727) (lf 106114751766673) (lf 106114751766673)) (node (lf 140200551833775) (lf 1139548161054703836) (lf 140200551833775) (lf 140200551833775))) (node (node (lf 12013723795) (lf 136904298930329) (lf 3539313) (lf 12013723795)) (node (lf 30239321546787) (lf 108203214782563847118569510) (lf 30239321546787) (lf 30239321546787)) (node (lf 105015642841255) (lf 974899) (lf 105015642841255) (lf 105015642841255)) (node (lf 14228750533) (lf 794689) (lf 14228750533) (lf 14228750533))) (node (node (lf 86871620378770) (lf 139103322218709) (lf 1277980) (lf 86871620378770)) (node (lf 1333122667527872550) (lf 8121032805) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 136901614182553) (lf 16980549861) (lf 136901614182553) (lf 136901614182553)) (node (lf 15906513101) (lf 3522841) (lf 15906513101) (lf 15906513101)))) (node (node (node (lf 1170973287317045253) (lf 12544200349672429731908) (lf 3490121) (lf 1170973287317045253)) (node (lf 14966595743) (lf 123710025179297) (lf 125356540198966) (lf 14966595743)) (node (lf 16040468655) (lf 7315693613) (lf 16040468655) (lf 16040468655)) (node (lf 69823216705591) (lf 2056315) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 1187857) (lf 6510288921) (lf 3391845) (lf 1187857)) (node (lf 10699552943005631823907) (lf 1876069) (lf 10699552943005631823907) (lf 10699552943005631823907)) (node (lf 12550856883) (lf 140203773452463) (lf 12550856883) (lf 12550856883)) (node (lf 1441187619047604256) (lf 140204511707326) (lf 1441187619047604256) (lf 1441187619047604256))) (node (node (lf 14295474329) (lf 14698569883) (lf 3408249) (lf 14295474329)) (node (lf 56628540153895) (lf 127558852821158) (lf 56628540153895) (lf 56628540153895)) (node (lf 828762948696850582) (lf 679987) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 12101532535097922191368) (lf 3391749) (lf 12101532535097922191368) (lf 12101532535097922191368))) (node (node (lf 1261056275853262856) (lf 139103053717709) (lf 116559507521576) (lf 1261056275853262856)) (node (lf 11342766217) (lf 7047258153) (lf 11342766217) (lf 11342766217)) (node (lf 12819325107) (lf 991351) (lf 12819325107) (lf 12819325107)) (node (lf 1712209) (lf 3457321) (lf 1712209) (lf 1712209)))) (node (node (node (lf 1677860873) (lf 121510599237843) (lf 3391829) (lf 1677860873)) (node (lf 35736342732825) (lf 1013431976714698912) (lf 139652204838996) (lf 35736342732825)) (node (lf 16040583343) (lf 139104127639725) (lf 16040583343) (lf 16040583343)) (node (lf 140200686117051) (lf 17114833147) (lf 140200686117051) (lf 140200686117051))) (node (node (lf 14027071633) (lf 6510288981) (lf 3408231) (lf 14027071633)) (node (lf 15235080355) (lf 1603340847951945796) (lf 15235080355) (lf 15235080355)) (node (lf 1499191) (lf 7449976913) (lf 1499191) (lf 1499191)) (node (lf 12953526433) (lf 1040505) (lf 12953526433) (lf 12953526433))) (node (node (lf 1677910035) (lf 68725718605909) (lf 3219847) (lf 1677910035)) (node (lf 100617059377319) (lf 7047274597) (lf 100617059377319) (lf 100617059377319)) (node (lf 106115288719513) (lf 2007219) (lf 106115288719513) (lf 106115288719513)) (node (lf 1794253) (lf 3383707) (lf 1794253) (lf 1794253))) (node (node (lf 10268893321) (lf 6510338139) (lf 136350985551916) (lf 10268893321)) (node (lf 15637749897) (lf 128108608659625) (lf 15637749897) (lf 15637749897)) (node (lf 16980074669) (lf 8523800631) (lf 16980074669) (lf 16980074669)) (node (lf 663569) (lf 3359031) (lf 663569) (lf 663569)))) (node (node (node (lf 24740957921293) (lf 12618104422856315781190) (lf 3408215) (lf 24740957921293)) (node (lf 123705863954585) (lf 7181475939) (lf 138553766936676) (lf 123705863954585)) (node (lf 4362477613) (lf 1067481769849749676) (lf 4362477613) (lf 4362477613)) (node (lf 140200686117039) (lf 17114816747) (lf 140200686117039) (lf 140200686117039))) (node (node (lf 10109185075051814371347) (lf 8120901657) (lf 3391851) (lf 10109185075051814371347)) (node (lf 11544101026) (lf 9003074085041039229124) (lf 11544101026) (lf 11544101026)) (node (lf 11437512784544503578646) (lf 663601) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6778626117) (lf 1024097) (lf 6778626117) (lf 6778626117))) (node (node (lf 3691175955) (lf 123709890978005) (lf 3441023) (lf 3691175955)) (node (lf 819750800968704162) (lf 7047274537) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 136901614297241) (lf 1126034062429536434) (lf 136901614297241) (lf 136901614297241)) (node (lf 5436448837) (lf 3522835) (lf 5436448837) (lf 5436448837))) (node (node (lf 32437539397651) (lf 8523603999) (lf 1572928) (lf 32437539397651)) (node (lf 58827831877675) (lf 128108541542568) (lf 58827831877675) (lf 58827831877675)) (node (lf 16979959965) (lf 2039929) (lf 16979959965) (lf 16979959965)) (node (lf 696403) (lf 3522871) (lf 696403) (lf 696403))))) (node (node (node (node (lf 1335443) (lf 14698569875) (lf 3408201) (lf 1335443)) (node (lf 1286173) (lf 1843297) (lf 2031736) (lf 1286173)) (node (lf 1351139265060642828) (lf 9224444023324234498218) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 35738356244535) (lf 136905573990584) (lf 35738356244535) (lf 35738356244535))) (node (node (lf 1433745) (lf 729173) (lf 3211615) (lf 1433745)) (node (lf 123705863905425) (lf 15772459235) (lf 139654889193596) (lf 123705863905425)) (node (lf 106114751733905) (lf 69826438291503) (lf 106114751733905) (lf 106114751733905)) (node (lf 140200551833759) (lf 2089087) (lf 140200551833759) (lf 140200551833759))) (node (node (lf 12013756563) (lf 123159866671256) (lf 3359091) (lf 12013756563)) (node (lf 56627600613411) (lf 131407277777063) (lf 56627600613411) (lf 56627600613411)) (node (lf 105015642742935) (lf 1007715) (lf 105015642742935) (lf 105015642742935)) (node (lf 15302492357) (lf 3195139) (lf 15302492357) (lf 15302492357))) (node (node (lf 100066162565266) (lf 123709890928797) (lf 139648446742556) (lf 100066162565266)) (node (lf 10920940892388331929608) (lf 860261) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 864792845495894168) (lf 16980549845) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 14832738501) (lf 3359011) (lf 14832738501) (lf 14832738501)))) (node (node (node (lf 22541666164741) (lf 1531274456747122770) (lf 3195211) (lf 22541666164741)) (node (lf 12819095707) (lf 123709890961617) (lf 126456051843126) (lf 12819095707)) (node (lf 12819226795) (lf 8389500973) (lf 12819226795) (lf 12819226795)) (node (lf 69823216705583) (lf 8389615675) (lf 69823216705583) (lf 69823216705583))) (node (node (lf 5435957257) (lf 991321) (lf 3457381) (lf 5435957257)) (node (lf 1368227) (lf 13134568226422340206660) (lf 1368227) (lf 1368227)) (node (lf 12282388643) (lf 131407344877742) (lf 12282388643) (lf 12282388643)) (node (lf 12953575609) (lf 140204511576254) (lf 12953575609) (lf 12953575609))) (node (node (lf 14228357266) (lf 16846119067) (lf 3449251) (lf 14228357266)) (node (lf 56628540137507) (lf 130857387704486) (lf 56628540137507) (lf 56628540137507)) (node (lf 855785096552431766) (lf 13651140118577370775602) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 12101532535098593296392) (lf 3482023) (lf 12101532535098593296392) (lf 12101532535098593296392))) (node (node (lf 10330573015638421454856) (lf 139103053717661) (lf 123156577386536) (lf 10330573015638421454856)) (node (lf 15637749927) (lf 991337) (lf 15637749927) (lf 15637749927)) (node (lf 12819325099) (lf 8121147447) (lf 12819325099) (lf 12819325099)) (node (lf 663629) (lf 3522857) (lf 663629) (lf 663629)))) (node (node (node (lf 2751668233) (lf 14832804051) (lf 3473749) (lf 2751668233)) (node (lf 53328528777241) (lf 1013431976446263456) (lf 136354475212896) (lf 53328528777241)) (node (lf 1450033) (lf 139104127590605) (lf 1450033) (lf 1450033)) (node (lf 106115691372719) (lf 16980599019) (lf 106115691372719) (lf 106115691372719))) (node (node (lf 14027202705) (lf 8120901717) (lf 3457383) (lf 14027202705)) (node (lf 11611218083) (lf 15906676963) (lf 11611218083) (lf 11611218083)) (node (lf 30239992635415) (lf 909393) (lf 30239992635415) (lf 30239992635415)) (node (lf 869299194036617376) (lf 1040481) (lf 869299194036617376) (lf 869299194036617376))) (node (node (lf 30238650343447) (lf 68725718605853) (lf 3391869) (lf 30238650343447)) (node (lf 127005338443943) (lf 57731273498665) (lf 127005338443943) (lf 127005338443943)) (node (lf 136902151184567) (lf 2056403) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925325) (lf 3211535) (lf 1925325) (lf 1925325))) (node (node (lf 119307817394327) (lf 8523620447) (lf 139649520484396) (lf 119307817394327)) (node (lf 8560118009301034123400) (lf 136904835915945) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 16980074653) (lf 974951) (lf 16980074653) (lf 16980074653)) (node (lf 123709085556881) (lf 3408183) (lf 123709085556881) (lf 123709085556881)))) (node (node (node (lf 24740957888517) (lf 12618104422856315781142) (lf 3424599) (lf 24740957888517)) (node (lf 123708011454623) (lf 6778806307) (lf 139653278580836) (lf 123708011454623)) (node (lf 4362477609) (lf 1957999) (lf 4362477609) (lf 4362477609)) (node (lf 140200686117023) (lf 17114816731) (lf 140200686117023) (lf 140200686117023))) (node (node (lf 1237139) (lf 136904298930389) (lf 3375473) (lf 1237139)) (node (lf 15302230178) (lf 1892455) (lf 15302230178) (lf 15302230178)) (node (lf 11437512780695877238806) (lf 13577299093589848621104) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6778691653) (lf 1024065) (lf 6778691653) (lf 6778691653))) (node (node (lf 3691241495) (lf 139103322218715) (lf 3473791) (lf 3691241495)) (node (lf 1035923583082487970) (lf 8121032807) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 106115288604825) (lf 16980582645) (lf 106115288604825) (lf 106115288604825)) (node (lf 6241755205) (lf 3375385) (lf 6241755205) (lf 6241755205))) (node (node (lf 50031738724379) (lf 12913288357932669026334) (lf 1736788) (lf 50031738724379)) (node (lf 58827831861283) (lf 136355080093864) (lf 58827831861283) (lf 58827831861283)) (node (lf 105565599924380) (lf 1693419988264484952) (lf 105565599924380) (lf 105565599924380)) (node (lf 6107603027) (lf 3359035) (lf 6107603027) (lf 6107603027))))) (node (node (node (node (lf 1327250) (lf 119860996235410) (lf 3424585) (lf 1327250)) (node (lf 1810589) (lf 123710025212121) (lf 2064508) (lf 1810589)) (node (lf 7449468967) (lf 1941613) (lf 7449468967) (lf 7449468967)) (node (lf 34638576148527) (lf 1121530463204868280) (lf 34638576148527) (lf 34638576148527))) (node (node (lf 1433759) (lf 8120901717) (lf 3514795) (lf 1433759)) (node (lf 123708011454617) (lf 15772475619) (lf 123708011454617) (lf 123708011454617)) (node (lf 797232803100295312) (lf 140203773485287) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 7084410014100092207262) (lf 115457101795695841518534718) (lf 7084410014100092207262) (lf 7084410014100092207262))) (node (node (lf 10537345171) (lf 6376104027) (lf 3252619) (lf 10537345171)) (node (lf 30239724216359) (lf 130857454854370) (lf 30239724216359) (lf 30239724216359)) (node (lf 855785096552530086) (lf 811091) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 843847) (lf 3227907) (lf 843847) (lf 843847))) (node (node (lf 1253401) (lf 139103322218701) (lf 1376296) (lf 1253401)) (node (lf 1333122667527872520) (lf 7047258153) (lf 1333122667527872520) (lf 1333122667527872520)) (node (lf 1116994424628641944) (lf 16443547861) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15906480325) (lf 3375401) (lf 15906480325) (lf 15906480325)))) (node (node (node (lf 1677795333) (lf 1531272257522516036) (lf 3244363) (lf 1677795333)) (node (lf 12819095703) (lf 1013431976714764496) (lf 136353669906516) (lf 12819095703)) (node (lf 12819226791) (lf 59930162339885) (lf 12819226791) (lf 12819226791)) (node (lf 69823216705567) (lf 8523833403) (lf 69823216705567) (lf 69823216705567))) (node (node (lf 11879456905) (lf 729113) (lf 3506533) (lf 11879456905)) (node (lf 1466531) (lf 1603340847951945826) (lf 1466531) (lf 1466531)) (node (lf 12282388627) (lf 139654017663150) (lf 12282388627) (lf 12282388627)) (node (lf 12953575601) (lf 140203706269886) (lf 12953575601) (lf 12953575601))) (node (node (lf 1237015) (lf 9224371956933029675162) (lf 3473785) (lf 1237015)) (node (lf 56628540203047) (lf 1908841) (lf 56628540203047) (lf 56628540203047)) (node (lf 855784546461073558) (lf 2056437) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12101532535098593280008) (lf 3514795) (lf 12101532535098593280008) (lf 12101532535098593280008))) (node (node (lf 1261056276323049480) (lf 8265136760400524181660) (lf 138549740404776) (lf 1261056276323049480)) (node (lf 11879653513) (lf 860201) (lf 11879653513) (lf 11879653513)) (node (lf 12953542813) (lf 8523800679) (lf 12953542813) (lf 12953542813)) (node (lf 794705) (lf 3391789) (lf 794705) (lf 794705)))) (node (node (node (lf 92919001391241) (lf 121510599237829) (lf 3490133) (lf 92919001391241)) (node (lf 53330676293657) (lf 1013430876934635680) (lf 138553498501216) (lf 53330676293657)) (node (lf 26941055115281) (lf 139104127590573) (lf 26941055115281) (lf 26941055115281)) (node (lf 106115691372703) (lf 16980599003) (lf 106115691372703) (lf 106115691372703))) (node (node (lf 7674638256168252833928) (lf 5973385241) (lf 3506535) (lf 7674638256168252833928)) (node (lf 15369314467) (lf 130307766132933) (lf 15369314467) (lf 15369314467)) (node (lf 11437260579116744491030) (lf 909361) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1613893) (lf 1040449) (lf 1613893) (lf 1613893))) (node (node (lf 2080579607) (lf 53332555767837) (lf 3416479) (lf 2080579607)) (node (lf 127005875314855) (lf 8121032807) (lf 127005875314855) (lf 127005875314855)) (node (lf 101717107875993) (lf 2056371) (lf 101717107875993) (lf 101717107875993)) (node (lf 1925339) (lf 3244303) (lf 1925339) (lf 1925339))) (node (node (lf 12416458905) (lf 6510338079) (lf 1490998) (lf 12416458905)) (node (lf 32438747504683) (lf 136904835899561) (lf 32438747504683) (lf 32438747504683)) (node (lf 16980123821) (lf 7986798647) (lf 16980123821) (lf 16980123821)) (node (lf 14027423888) (lf 3473719) (lf 14027423888) (lf 14027423888)))) (node (node (node (lf 112161730035853) (lf 12618104419557378146326) (lf 3473751) (lf 112161730035853)) (node (lf 123705863938201) (lf 7181492323) (lf 139653412798566) (lf 123705863938201)) (node (lf 106114751783085) (lf 7449960551) (lf 106114751783085) (lf 106114751783085)) (node (lf 140200551866543) (lf 17114816699) (lf 140200551866543) (lf 140200551866543))) (node (node (lf 1269907) (lf 123709622493337) (lf 3441009) (lf 1269907)) (node (lf 15302230184) (lf 108203214782563847118798918) (lf 15302230184) (lf 15302230184)) (node (lf 11437512784544503480342) (lf 1007735) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 5704818693) (lf 991329) (lf 5704818693) (lf 5704818693))) (node (node (lf 100615582834835) (lf 139103053766869) (lf 3506559) (lf 100615582834835)) (node (lf 1035927981531652258) (lf 66527500754985) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 136902151184553) (lf 16712114405) (lf 136902151184553) (lf 136902151184553)) (node (lf 5167947789) (lf 3408153) (lf 5167947789) (lf 5167947789))) (node (node (lf 32437673615379) (lf 140202833862875) (lf 1835104) (lf 32437673615379)) (node (lf 837765199746654370) (lf 109412288176133265261609002) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 138550948757660) (lf 136904835801273) (lf 138550948757660) (lf 138550948757660)) (node (lf 745555) (lf 3375425) (lf 745555) (lf 745555))))) (node (node (node (node (lf 4630618117) (lf 1744981) (lf 3457353) (lf 4630618117)) (node (lf 10805829783) (lf 123710025212113) (lf 2080894) (lf 10805829783)) (node (lf 91277957943850287122169894) (lf 8389501029) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 34638576148511) (lf 136904768684216) (lf 34638576148511) (lf 34638576148511))) (node (node (lf 11678236816) (lf 5973385241) (lf 3375461) (lf 11678236816)) (node (lf 123708011454609) (lf 15504007331) (lf 123708011454609) (lf 123708011454609)) (node (lf 3959873587) (lf 140203773485231) (lf 3959873587) (lf 3959873587)) (node (lf 1581121) (lf 140204511707358) (lf 1581121) (lf 1581121))) (node (node (lf 14295441555) (lf 14967070931) (lf 3375481) (lf 14295441555)) (node (lf 56628003282983) (lf 1071984270166999206) (lf 56628003282983) (lf 56628003282983)) (node (lf 855785096552530070) (lf 811059) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 12101532535098593296452) (lf 3252619) (lf 12101532535098593296452) (lf 12101532535098593296452))) (node (node (lf 1261056276323049494) (lf 139103322218653) (lf 100066832859176) (lf 1261056276323049494)) (node (lf 11879653543) (lf 8121032805) (lf 11879653543) (lf 11879653543)) (node (lf 11585104751532957909034) (lf 8121147495) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14832738445) (lf 3408169) (lf 14832738445) (lf 14832738445)))) (node (node (node (lf 2751537157) (lf 1531274456747122756) (lf 3375445) (lf 2751537157)) (node (lf 1318945) (lf 1013431976714764448) (lf 138552693194836) (lf 1318945)) (node (lf 16040452263) (lf 139104127639781) (lf 16040452263) (lf 16040452263)) (node (lf 106115691405495) (lf 8255266875) (lf 106115691405495) (lf 106115691405495))) (node (node (lf 14026940553) (lf 8120901657) (lf 3359079) (lf 14026940553)) (node (lf 11476983971) (lf 1603338648727339076) (lf 11476983971) (lf 11476983971)) (node (lf 837769598262853778) (lf 909421) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12953575585) (lf 1040509) (lf 12953575585) (lf 12953575585))) (node (node (lf 30238247673875) (lf 1810525) (lf 3539321) (lf 30238247673875)) (node (lf 100616656707747) (lf 7047274597) (lf 100616656707747) (lf 100616656707747)) (node (lf 106115288719529) (lf 2007267) (lf 106115288719529) (lf 106115288719529)) (node (lf 181426532859980) (lf 3547567) (lf 181426532859980) (lf 181426532859980))) (node (node (lf 10805780631) (lf 1826911) (lf 1409068) (lf 10805780631)) (node (lf 15637815465) (lf 136904835916005) (lf 15637815465) (lf 15637815465)) (node (lf 16980123835) (lf 1040503) (lf 16980123835) (lf 16980123835)) (node (lf 6510223377) (lf 3522863) (lf 6510223377) (lf 6510223377)))) (node (node (node (lf 11275468937) (lf 9003002018649834406084) (lf 3359063) (lf 11275468937)) (node (lf 106113677910169) (lf 6913040483) (lf 136354743648356) (lf 106113677910169)) (node (lf 3288703017) (lf 139104127393965) (lf 3288703017) (lf 3288703017)) (node (lf 140200686117047) (lf 16980598971) (lf 140200686117047) (lf 140200686117047))) (node (node (lf 1204243) (lf 6510288921) (lf 3539303) (lf 1204243)) (node (lf 15369347241) (lf 15906709733) (lf 15369347241) (lf 15369347241)) (node (lf 11437512784544503578662) (lf 893009) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5704884293) (lf 1024121) (lf 5704884293) (lf 5704884293))) (node (node (lf 3691192343) (lf 68725718556701) (lf 3383707) (lf 3691192343)) (node (lf 127005875364007) (lf 860263) (lf 127005875364007) (lf 127005875364007)) (node (lf 136901614297257) (lf 1859763) (lf 136901614297257) (lf 136901614297257)) (node (lf 15705260236) (lf 3358995) (lf 15705260236) (lf 15705260236))) (node (node (lf 7969822190145161576584) (lf 8523604059) (lf 1523770) (lf 7969822190145161576584)) (node (lf 32438613270563) (lf 136355080093924) (lf 32438613270563) (lf 32438613270563)) (node (lf 16980123805) (lf 974903) (lf 16980123805) (lf 16980123805)) (node (lf 1728595) (lf 3506487) (lf 1728595) (lf 1728595)))) (node (node (node (lf 148437157003280) (lf 12618104422856315682838) (lf 3490135) (lf 148437157003280)) (node (lf 123708011454621) (lf 6913024035) (lf 138555109113976) (lf 123708011454621)) (node (lf 106114751783081) (lf 8523735143) (lf 106114751783081) (lf 106114751783081)) (node (lf 140200551866527) (lf 1711436586065690716) (lf 140200551866527) (lf 140200551866527))) (node (node (lf 1728659) (lf 136903762026649) (lf 3482023) (lf 1728659)) (node (lf 1368103) (lf 108203214755541699262988326) (lf 1368103) (lf 1368103)) (node (lf 105015777091751) (lf 974947) (lf 105015777091751) (lf 105015777091751)) (node (lf 125908377247941) (lf 991297) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 100615985504407) (lf 123709890928845) (lf 1245208) (lf 100615985504407)) (node (lf 1384489) (lf 7047274537) (lf 1384489) (lf 1384489)) (node (lf 136902151184537) (lf 16712114389) (lf 136902151184537) (lf 136902151184537)) (node (lf 14027432133) (lf 3473689) (lf 14027432133) (lf 14027432133))) (node (node (lf 50031738707987) (lf 140202833862815) (lf 1867876) (lf 50031738707987)) (node (lf 1417261) (lf 16040960235) (lf 1417261) (lf 1417261)) (node (lf 138551351410844) (lf 136905574121688) (lf 138551351410844) (lf 138551351410844)) (node (lf 679955) (lf 3547567) (lf 679955) (lf 679955))))))
set_option maxRecDepth 524288 in
private def p2456502 : Prog := (q (q (ReplayFast.packedGroup 6 0x109e0968060855706ec14b84f5084e0aac21783330579151e1ae85468aab03440d0814489cb139410e438187020d341d5455382e611822a8c35f08f5153e13e839b0755005e00b807684af095c273454d82b6047e091811f0326009c2a5c05f029512de1948199075112960aa805f00ed108e1b184a487f30a8415cc36105710fd625b82c087c30d7c1f0427b884609ea062c0c501820f1a1a4c37500ae08b40e283f9043a0d241a2813b07ea0afa1fcc375084210741fc83d702760d1c15f45218692087221fc37500ae071416342ab855610fc0e3438585ea0e1206cc2ef01b109c613a8271097502261eb8412810f021c04485208a930d740ab854785ea0e02285c15705e6142c29b454583760832070c2e501c1140e28181cc8a870b5c0e281ca8a4314840a345418a56087a29fc2a106b6074c18781c183820ae229ec2190a770d1415e4539854a0d6206cc2a101b20b22157c2d1052e0aba29bc2f307010abe20c84cb055d14d60af853386b60e0a105c1f904160864298c4a7083114be11d837e88231044033452d87220d62271c1c509c514ae1f18434822b046c08a450585420b22086c10d021e0ea2277c42b05610fde28083f70785131e0a98382881f129c26584ee866306ec14b823506e6071428284c7081e104c21783d5057a0cc40e34529812208d403642f985760be226fc3cf00ae019a1fac3d707e9035e0a88193028a051c06b84de8a4f015402883c68a47045c18482d289c70dd416f8523068e0d1427183f70431148e1ba80c9057e10dc21a83f907c6138c1a482188a2f054c2258351028d141e106841100d113ae04884ea87ef0f8c1fb44c7844e131a281c3d50825139e113851685330a641554457824e139a029c12700a6115a272c345057d13660cb8146897f03040704185826e061409c4457830e04e2072c36909b1002e00580e483b7082c0ed820c848b05e423741fb83f60914105445588b60f5c15e445184de086a225c1530701110e00984e0887f132c201443986260c3c0eb412b825a04ac00240d9858a043c05580d88867110c10c411580260bb40724019822a0064081442582ee1182204c30909e50ba617485228037138c25f80e0801f004c11b84e48013006c0de800f00110616062840882cf06140b3441f812a12b2204c0c1009d0fc61ad848486e301a41f88370867b0fdc1f1821c82cf049c06280f5026e0cf40b34303864a0a94181440786ca0a8c1ac434b85320d2a202c3750a050f0e1bb83c287ff0e5428341cf88a2073a000c4510001041e1ff810680730ffc01c43eb87fe0faa1f7c44b08090bf622a82fc8013115400443e3884a107a1ecc42508110f5e21f843287ab10fc20340a988ae02a21e4c45707910bf621c82fc820f0fbc08340a987c602a201cc3d900710f261eb8038803f0f5400f400987920022281c1b70a0501b6176806c8787089c1e145078402141a1b8c12706e113061ae84c089730d7425c4525832e06ca1e1c1f900ae086a000c3c30001148e0dd81c887f7115c1fd434b88ae0d2a290c3550755144e28983ab01a20d540a2451f85ce0dea28ec27904ee12ea28dc32507511466064831f0581145e0fc820a8a2b01340a54193832a064c01344cd82461332289c3ad07560d54180814501aa0caa288c1a10346009a287c417088d00d600a80348a1b08cc1bd42c783f20872069c0d306520b1a285c34f09b910a6224845508520ac2267c14f099d142621783e489c30b9407242d3852e0b4c27084f70559141e12e824c83df07bc0e5450583f2088c0dd820d08560aaa281c2d7037a0a7c15f82bd01960c74206429f853a0a7c20644ad8306049c0d484ad0a01013e029804f078d13d60dd84f48a03015c1bb813889ff071415f411d8242047401343e184760e0a1e7c3cf07c10f4e1e9801e897b0ddc25e81388967057c25943e982c212ca1e5c3cb07d113f606a814489f70d341c044f9868a0ab220ac2af08560832036c11b0026039403683e9087e0f7a208c415082113de26583e689eb0a5c15544f383760b8c15844f18722121a277c2af068a0832107c231041d13b60dd84c6841f06ec10744eb846a004c03644e985b60dea273c0c5030a04da272c2ed03da072a271c375019204da270c2d30192038220bc457082d137e02f802689bb035416444db8116020226cc1f9043500ae0e4802b038d0dc61b881890271102e08680f2839f102c0e7419f833a067c01344d7815603ca26ac0d1004d07961ad837e83c707940f183a0889b0e441d0438586ba0e121e5c3cb089912be25782be89a7033c095814889a3065c1d4442b885610fc20944cf81a2064c0a544cd823e009a265c455085102ee07980ab0175132611284c783f20832262c3bf09050fb622a83ec816f02dc23744c387220e9a260c2ef06fd12fe25583e4897b019c1f8c3f108ae0f6a25dc01f039e0f4c228840a811b05140a4808d00c112e6177838087a3086c20b83d107b6019a1fcc3cf07f112de21784468887116420dc44b0835105622a83dc8697110c1a543cd879a1052229c45508a512d60ac84b3847e0d7c1c144b18956111a257c427085f115c21744ad87fa12ae22b83f0878f000400f83c308a20f4a1e2c001078e0f12254c43f0855129e22a8410888b008401181a4881b00040e783c5088a1032252c2610741) (q (ReplayFast.packedGroup 6 0x8ee25c848082e305ac28e416189f2086a012c025084d03de0b0854680e7025c03984ce8017045c00540c182e21022010c021005a157a054c29b018203dc054422984520e941a28432845311541d2421381560b2a0eec30d0206077415841e58642031c16041e3842e093c1cf40c5824e014c062418385de14b406c416b863a0a7207ec16b021603f20bfc213074105e611c851e82e310ac2bc40e1822e03820abc21f0a1e0dea04ac369038a0b6c15f409189be113a01ec465007a15b404882e702e211dc04a839108ea049c0c183c108fa09842118315067902f621084370a7900f6033848d0122127c249839102e205e41b181e308460c440eb827d0a9e0ffc01e84da8123119424182e7012202560ab82288123119405e8483012a0b9c23a846f012205ce1e08119847611f2048c11901220d6c1c881e5095e0b3417a848108fe08b414b826705920c5a04ac09508c102f60bf809580ce02542418173055611a413580bd07220d6c1d0806708d215ac18781d7040211ac11d8247056a085a155c15700ce11ec114c3e10aa905ce23683c1012a120c155815707c2125204ac46f08ea15b424182e702e611dc1358331024e060c232833d08fa025402b822909790cf61ad8391047612bc0e1848b090207dc02b8501045a071419e433188ca0bd408c8247083e11f2173c06708f50b2624081c507f10aae03383bb091d099e0c0853b075209bc18d84f4848f0d7c297420586f612c42804067848e0efc03341a9889204d6253857882370b9c242406780ce04561dd80b787e2120a033c555046a1314102820700ce0454285811b016e13fc15084b905de15a4164813f0a9e075a08ac115040a14a4232411b8a5211b208ac067098a1524240833108fd02de23284eb07ba02c6253857908fd019e2628205016e019c06c826709120454233406788ea02c402b826700ce14141ed80bf026902de1028091016e046c0368466823702c41e7811b035102de23a809101620f3c13380b70351099e02b840f08fd0916137820a840b1554230856d07ee13141228267089a0c14102822703420aac23283c308fe10e4187827d09860cac25c82ef05421592155c50b0a92120423f8373038a0aaa1fbc56d08c205cc133844d076a0914278811908ee11d409380b1034e0fdc256826f011e0eac148844507fb07840fa43f986ee14821e8c26f09d90f3e1fe8417034612021e1c30909e50c5e1fe81a8816302c4123c3b5090d078e132814d862e1132086c1e306260fe2058c4c50aaa15b4086847503020ed427883ab04de0eec1f8822703f2153c1028461012202c403383d107ba0dcc25384cb0902139c28d850b049e075c23283a10ad20c5c23f833f08dd02c62b68181021a11d4026824708ca153c058851b03ae15a408a847e816315b40c0810d08ea0eec1f883b509e20134123820702560eac058814c848f142c0ab85490902052c26a847e840b0ed427883ab04fe153c24e806504ce0e84182843905fe11fc10284f308c908162858427065504362b68181030611dc02b83b509e2089c1d5826f078610841e780670aa502c608680db000602c41ac8247040915b61dd84848aab0f0423e44d5817e0222213c02302ae155421384d48abb00fc10245318af214c4276429d853a0af20bfc1a702fd148602b84ab082e1484280453f863e0b5c15e42e786c211fa119c2e7046504f61b9813c8a57053c2b641c386c6070a168c3730a5504f6168813c8a130dcc2ae408986e6022227fc2ef0a7d13b61b9857688230dcc27f40678122019a207c2350122104427642e582c2117a08ac2e5046a06ec08a840f07cd13ce279811481c714240714579844613b22bbc1f9044604ea044c2d10111105618384148a57088c0e282c70a560b0217ec12708ed03ee07d82fc8a131424160457582b20e0a2b9c17108dd14e6023800489ab13540a542af83760aba1c9c3930a7115c606a85048adf055406a814a8a9b03542a6451b8732146a2b6c0d50a9a03ca04bc0a1012e009a26ec0b5000912761c883a8808b0114002436f86de1272251c3b709450a9619282a505950d5e1ab84dc880f0e64203456986c209942b441bf837e075a2b5c36504d215a6189844c893f0eec24f44938782124a24ac3bb092912761b9849c8acf010c1264565827e0b22236c3bb08d911ae1e0846a8ac70f74034448b86e60ddc24541c3842e078c0e144af85e60dfa19fc33f06120b94156442982ba151a09dc1c504310316062813a846708cc0dd842906f504f614b81c5095e105209ac4ab027a0d0409a4541868e0cfc09b411b8236119227bc4e1061213ce27b84f28a7706040c183ab073a11da296c35d089508c6278836304ba0e82107c231041d0aae16b82aa89eb08b42a0420f85c6083a21fc3730a750cc616b83308347088c21f40878346021a20ac2d109e908961ad852c81cb0894072430387320c0a01dc03b00ed083620a849a81130a5c0fc81c5044606ec15f80890419105611181f9052e0b440dd8414838f07b416b81c685bf032416f4561804200542afc06300ed0b7e16f83488abb0b5c0e2853b882e10bc29d821c8253063c09481448ab70c1c18485598a0612122abc255084914161788504816f046405b450382ea11ba27fc2d1052e13fa107c1bb03da140c107454186ea071402b85410579) (ReplayFast.packedGroup 6 0x13ba042c09d076a021204ec09d00ca0dfc1c1815f05ca11e417c856d090e0bec1c1815f08f2127427882c507560f0404c827f04fa009c0eb81f304ca0a5204ec47500ca11fc0878485023e121c1bf84f10a660b340af82e508f2119417c810b01fe0f04094844d01c211140bd809d025b0ff414a40e188fe0c2407f8181033a067c04c829503e60c6415280bf01c20f941f384ab09961504156412984c2030423d410b88f20f042378573088a042c0948265029904a60fa81d704fa096c146410b86220ad416583a7021609fc0d2411f876a14d423c410f87760216042847881e3089c1ab40ef86a60e240f140eb875e1212074c379077202da073c3b3090d035e184850280b70d7c08c8382803f0f1402d801e81ab071409d821f03fa015425d40cf82ee11e205dc3a70752066c14040b984be085a059c26f046d02ae00d80aa80bb133402e40ab86c20c8a051c2d90a31025e12a820e8113037c16f80d8810b057c1c14073832e0eac1d6835507320a6c087814480e309741ca8201038501be0cb84d1075a0e6c140405f83aa0a6a02ec05d064206ca02ec0a70365012e0e2831f074a117422d83e307ae08641a28282808b0924126403f83b607ec0e7827a8047008c03880b8804700fc0aa836f016a00fc0aa8073099a03cc024802306f2093a01fc05f0282063c0cb815501ce03ac067805d040e01bc05d804500920de4025803f02fa006c1b0835901460acc151824b074101be02481750651017e0688097015501760aa805f010a0224002812d00ba136403784908157039c0aa81b2811314e4042c1550156047c26b4073832a152a02fc07300be01240aa812d00ba13641d8849080e7011c02fc05f000901be1d8804880bf01241bc80d500450126241808900ba1374044805f009201cc01184cd01420aec120823f0442013405980d7038a0abc163404981120214037804881670ecc24d408580e20222024c1550112017c266805d0046012400280e909ad012604281550112017c2668023070a028405980490766083424840b38112017425a804a810b0554044805f099a02cc0cb814301e6022402e802302aa03a41f483850706012c1ad8085051e09bc07784910a62126a077c0ef075e14c424740ef875e1262074c00501ab02d4127408982aa133c04b80b900ee120c110823f0112090205cc15501d200540c9814a8113133c04b80b902aa134c02280d5017e022406bc3b3092103560a4812d009502e60cb80a101de145a044c15509a6008c05c808904ea126a05cc023008a02e412a82bb038a09cc10540b98766118a059c15503661294266402380460054078830d01ad008e181802305ee0a74179812b05ce065c06a80b3054e084c19682ff06020c540bf8129017105fe1b1817f062d035606a815506df04ac0a4805d00090c5618a836f07621234060847086df1244060847286530ec42514315892e0ec424d430383260c0c18a815500de06ca051c3bd0766128204cc0a30132009a15fc16f08f104a60a780d5025109d61bc80f7094103f61b18261074102be18782cb05f60a9405780fc8497096c13281d6843b09941d0407b85f20cf203cc07900f610320ffc09b014e009a071c02f052502e6024817c811b15ac130831d051a09f40eb400d838a07b41ec83e30a86087410f800d03fe09d41e3401b89e20afc1bc83b5065213c41da847902ea0e5c15f847709e20ed41aa8361000611e42378465003613ec1bf844b02be088423a845f0026015c1b8401b876a11e416682ab022e006c125845e80370c7c1b683b508f20194009801b08ea054c04681c5017e038a001c00301710d5e0fc81db0a39006e09381890192006a194c4790852120a15fc4f10762120a125c15f07060ecc1204133868e04cc15f42498492092c1ac43218136009a018c28f00620a320c5c373031508de1b98328817b0dcc05e41ef846e07ba09dc373027507961b9832083430b640f2402583420092141c36d0a7d02860a98524806b028401a426d850609b2121c28304850a06141828085270a4c23e4291852211f2147c28f08f90a36146847c852b0a5423e40a3814611f2053c0a708f9026604c847c8137026c23e425b84b611f212cc25908f90296052847c85130a2423e428b851611f20f9c1f308f90a1e143847c84ff09fc23e427d84fa11f212fc25f08f90996132847c84c7098c23e409d813a11f2142c28508f908f611e847c84c3098423e4241848211f204fc09f08f90cf616181448663057429943298652143c190432b847213a2194c22b02750c9611685428647099c1ac403d81be00f218ec361061e1132173c155063908a60ae82e683170e340c58323045107be00881ee8247105c21784e4806b048c01a4321845613a206dc0ab01b5084e10984808307060c240410d821a120218ec4fd0901036606c8480862f0e4c24043158a9a1202186c35709010aee15d836e860715bc24042fb8a361202152c2a509010bde295848085e715c424042f1896e1202177c50b09010b9e29b848081af035c24042cb86061202069c0d309010b26260848085870b0c24042c58652120215ac32509010a9e153848081ab035424042ab85de1202150c2f109010a76179848081b70aec06d429b85760caa06ec2bb01b909ae162848084cf0a84240424f85760bda123c2bb05f5))) (q (ReplayFast.packedGroup 6 0x100420e80c7064a07241eb81d903e205c2008c1c5002e117c11a82d70006121c18f836d0a9211d40d180570832107420d82d1094e0f541eb8459019a0044141816b08ee0d0c05a8189000a0e9401b827701e21014015402585be119200bc2d70006121c18f836d076a11e400c800f02be013c12080a5070e131c17a8475038a119406480a3086a0f8c259847b05a213b4026826f00ee038c00b40198006039a008c003090e0ed415f400f86f2000c04e84868007000c22f800f08f2006400882c90091006600784790ada009400c800308be01241ae857508ea0dd407b84650192003c16b803108f6088c01e826f038a138c2768181083a12741eb831b058100f61c8835d0aea0eac1d3811101320a6c14981d303aa0a8c0fa844502d215741124031872215ac130808d00f607d413e8030804b003c1e084788033000c22f800f08f200461e08240801f000c22f815f00220d741c18241001e000c22f815f00220d741c1824100ce000c22f815f002208ec1ae8373038a0e0c1208221096611ec2ab8019004a0a6c0cc8245075500961b981c5048a0e9a00cc1d303aa0c740bb826c8023000c22f84b308f611fc024804f04420ee40dd81f9090a155c00c8208801f0e440334003800600f411680110aa211ec263837f070611d4166815d00ae119400982df059211fc01283070772003c131809f052a0a3c13e856308a6014c0d5804080a70e6407781df03ad003e0098057045a003c034404185e20bec1d5804104fe09f401381f303ad003e18382df00260ddc02b822d07b60f741ef84ab082e132c22983d5001e014c0e681b501de0eac020826f050e086c0fb821680a7118418381e903e207ac0208389073a03bc23b81b500a6115c14c839f04a612ea020c2fb05e20eac0ff827d052a097c0eb4025800600f40088551098e11d41c1815d08ca0b7c164847f00260ddc02b847b045a1214003839100e205dc05d8461056a024c0eb806b04d20f6c0d581c3082e0eac0fb84508023000c116803d03f2010423a805700aa0b2423f81bb004a05740088464804b000c02a82c908fe010423a822d070e0a74012846480ab010423a803d05be068c2328419085202c2020c003007a0de42638153032e0d441a6835d016e0e1c0a284d108fe0c1c05f813d0585000e01e82210006046423d804108ea054c02e842906ba08ec23282d7038a0dcc039801304de0a24142827f04fa13b405084210832107408e84a708a60f541eb846f0392072c0d081b7037a07c402a84850872113202ac37302d607e412b830b08c205b423b838b073e0ccc12882bd09760d1c14f805500fa00e202ec03d008211d40cb81530006046423d822108fe04d420c840300ba119400982e9038a017c1d683ab07020d5419e405f807a010423a8003023211ec23f828904fe028408e80c108dd017617783d10a250106001811908f600f402e847f000e04d41f9804080bb04c4214808908c90106001811908f600f402082df0346119420c84290996105423f4041807a000c02b8377001e04c408c847b0442010423280d9004a11fa020c229053a05741a7838101a609fc02e40258376015c0fc80118026141a006c14500820182001c00d08fe00f4001842900210036001803d01d20034114801188ca045c23783b902ea1212006c2e30006044c1108297038a0dcc0068435066a0af2007c18103220bf409c400d838a00f403283d9001e11940ae800d08ea009403980a1010e01bc02f8280801b07141ec81ef06e60d2402b80cb019a0032001c03d01d207b4110806500061194214822908fe0b3c00883b9090a01e41214011807a10a423f80e904520a5c16781ed087610f420b842f07de150c0e28373082200440e3816b057a04140dc827101a9000e036800308fe004c176803d03da0ee4242807908f6025c212407987460e4406b833b063602ec0e881d5046205d418c406d800611fc22083eb0885000e06f803d0306000c21e83ef038a003a001c00300ca090a001c00300cf0ee4242400380260bb406f81ed007a0e44001833b0636134423a82df04ce0aac135400382ea15ac1c880e903da08841d18305065e1134118816f042a08440eb80bb080e0a8c0578327015a0ae400180db038a150c1be812f0802065c28a843e807b11e4033847b02e611e41bc803d00ce11ec2a880650706058c03c83c100da0d4c1cc839b03ae06fc05c406d8782019c23d806d0ada01ee21c80fc80f311e41e0847908fe0eec003406d84fa096401885110755001e15483f1090a0de40038479076a121c278804f08be019c01e847b08ca0464038826100b603f41bf816305f208b403c81d703c20a54047806c80f30bec09f82a4809f09040244007800e046423d81f9044212142a28019882612a42048502800f069c15483f1090a0124263845f08ea01ec0b7847702ea001c1988464800f004c093826105c611bc0678309022e118427083e507ce12ac1fd80a907da132c0b381dd00320404081833f056203e400381b500f2013c10b80c503ee0f2203dc48508f60aa4024845f02ea11bc03d84650026045c27b407b86621212024c0850aea01240708478809302140ac8387069a0d441bc80490216065c03d84d08217121c1bc809d875e02da042c47f06f2021405b855103760272070c379022902762bc830705c6) (q (ReplayFast.packedGroup 6 0x1241d88003076e0012001c3b1000e000c23a84650192005c18d800a800f00841d88009076e121400f8559001a000c212801b02b6005403481ad000e004c01783a0801b006c0ad80a50031002e00182db06ce07940e2822b088e0154255842f00a604dc04a8181068a02cc038400987620edc0058005800600840118485003e006c00780350012001407e8247006d002e1db845f07621214001847502de11dc09382d504560d9c028844700160604018400b800611d40e28057011201ec2844009801a053c00e4005804e075a001c0490126000c01f83b100c201741de8023001e075a001c0490126008401f83b102de11d4007800305d610942818369001611ec23281170022111c227844909560fac00484bf0009003e00d802500560872002c4770006119422b81270082060403481390052003a001c01b004a002c01d803d007200b401b803303ae096c02680050406159c0014041803601d402e804d03ad00fe1db848480430ef4024400b8092002c03683bd0076006c07e8035009a008403a83ff010605a4045804308f201e421240038156000a00dc01b000500f615080028077099c0014039809e000a00fc01f023500de0e08002806b10e40014033861e000a017c2b7000500b605a800280570c4c00140278546000a012c3610005008e02f808c8043000c1b2805f009a09641008044803f0aa4001400f80b2007a001c00300170ec4024400380920ef400140078816001a001c09700da13c4005800f0042023c0ff800d035e00b423f82cf06e601940248475000602441bd4021801600ac03684f1012e006404b806d0042003c278802b0016007402d816f08ee060424182eb006d007603e80850101003e005806d09e2025c22f8023014a008411e80fd04c20a540f0800f03e900660d984cd00de01d2009c023014a003c14582850039002e036809708fe140c024800b0026117a005c09700da13c4005807d00de021c01580a50102042401380330032008604b804905d611fc2ad804b08f5006611e82610529002e01a809700da13c4005802b08be02940d98019047a03f413080210259006604b802b001601b422f80a50366044c024847f09e2140c00c8475004a11942ad82d2801711fc036809702de11dc281802b030201840358069035e00a402482eb06d200bc11c837b088e113c25583eb08ca11d40058038805f117c01d823d04c2011c14a8063005e01da01dc36908f6156c1194019812e006423f809908f500ae03684f1012e11fc015815b029e117c02081ab036200f407e826100920bac1b4847500060dec2238449099600fc137807105220bfc01d403f8612026a01ec09700da05bc23f802b08ee056c22f814f02ba019c02482eb06d208bc1bd8447089211d423d8417094e049c0c3805703f2039401e803e80cf120c1708477006f01fc23a402b812e00ac0a8845f006b010423f80490027004c232402b805600040b2402b80da02742788075013a01b402084f100e600ac01a8474805708f407e8261006e0bfc015403588fe01b404b809d09e201cc026806f00920da417580a5008200d402e80670496009c23d81d703e60a5411081a906f501060368503012d00d62918040803b029c01a829103ce007204ec1ab012d003e0ad800e80270da408b801280db0274242405d80ba01b4039409d876e0122012c069004900b60338072804300b4010409b882e015c0b0409986120da411940978092024e1df8478801b01840a78023013607fc068800d099d016e0ae805a806f078401b408d809a01f2044c4750092117c02b8156802b029400a806901da06ca043c06100e5021603784cc81070efc0244013802605e41e584e0804b01cc0d980670049020603081b280ff049c018406980d601a4013407d80c201d203dc26f063601c200ec083003901e6041808080eb0eac24340738752121a038c3ad090d01be13f848680db0ad4243406b8336121a034c199090d019e162848680c3065c243405f8736121a02ec399090d00c6117803080ab0dcc0914053868204ca028c3670655013e1b0810c809b09f4243404b83760ac421683cd09910126000848280770784015402180760082007c015001d01060ad8464807b0e3c1a54039824e061201bc0750529001e00380f280630dac102401d81fe0072015c0ff0631009607f81248033048423740038006117a00bc0c905ba0dac0e283f503c90046175850c801f00ec2b0400789ae0372001c0010472120a000c00f0006121c1da8479000208a40c18003090e006400340018032000c2438001000f11fc1d780068003005c22f8003090e0ed423c8019001e000423d8119098e11d4012815d07090006001848701d6005c22f823505ae000c243831f06da0ed423c81c503f20044232801305be11d40a9816f08ee0e34015813b017a012c0c5841d031a0f541eb832503920b04141816b03b207c40de80c300620d1c25d83d3000201fc01c402b802e117c008846505be11d40018487076a11e40a9816f08ee004c0e2823505ae0c7c1b6827704f200ac01882c1086e10c421a83d9064a07240ec81f1037a00dc0268003090e0ed423c8153030204ac0a3403780a20a7c1c6831f066e0ce401b810701ea140a01bc4bb01f6149a018c04d017e04ac0a4402b8026071411a82d7063e0db421f82c705a2) (ReplayFast.packedGroup 0 0x4184790002))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2456502 : (runProg 5 (evenMask 217) (s2456502,get4 s2456502 0) p2456502).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h26 h28 h36 h56 h58 h64 h74 h82 h94 h100 h107 h120 h123
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u74 (R u65 Z69 65) 74) 82)
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u18 := (R u82 Z864 82)
  have u90 := (R u94 (R u82 (R u74 Z1331 74) 82) 94)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R (R Z3903 u26 26) u90 90)
  have u67 := (R (R Z3904 u26 26) u90 90)
  have u33 := (R (R Z4020 u26 26) u90 90)
  have u97 := (R (R Z4021 u26 26) u90 90)
  have u39 := (R (R Z4023 u26 26) u90 90)
  have u103 := (R (R Z4024 u26 26) u90 90)
  have u43 := (R (R (R Z4026 u26 26) u90 90) u107 107)
  have u99 := (R (R (R (R (R Z1813 u67 67) u97 97) u100 100) u103 103) u107 107)
  have good : Claims4 f s2456502 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),(R u121 Z2096 121),Z3652,(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33)⟩,⟨(R Z646 u69 69),(R (R Z2430 u103 103) u107 107),(R (R Z4029 u26 26) u90 90),(R Z646 u69 69)⟩,⟨(R (R Z1098 u18 18) u30 30),(R u101 Z2740 101),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z1553,(R (R Z3100 u123 123) u128 128),Z1553,Z1553⟩⟩,⟨⟨(R u71 Z320 71),Z2223,Z3724,(R u71 Z320 71)⟩,⟨Z801,(R u121 Z2516 121),Z4166,Z801⟩,⟨Z1222,(R u56 Z2813 56),Z1222,Z1222⟩,⟨Z1597,(R Z3205 u128 128),Z1597,Z1597⟩⟩,⟨⟨(R u65 Z427 65),Z2268,Z3832,(R u65 Z427 65)⟩,⟨Z919,Z2619,Z919,Z919⟩,⟨Z1378,(R u57 Z2922 57),Z1378,Z1378⟩,⟨(R (R (R Z1760 u66 66) u97 97) u100 100),(R u64 (R u56 Z3284 56) 64),(R (R (R Z1760 u66 66) u97 97) u100 100),(R (R (R Z1760 u66 66) u97 97) u100 100)⟩⟩,⟨⟨(R (R Z541 u67 67) u107 107),Z2367,(R (R Z3962 u26 26) u90 90),(R (R Z541 u67 67) u107 107)⟩,⟨(R (R Z992 u18 18) u28 28),(R u56 Z2658 56),(R (R Z992 u18 18) u28 28),(R (R Z992 u18 18) u28 28)⟩,⟨Z1440,(R u121 Z2977 121),Z1440,Z1440⟩,⟨(R u101 Z1934 101),Z3439,(R u101 Z1934 101),(R u101 Z1934 101)⟩⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u18 18),(R Z2138 u58 58),Z3658,(R (R Z61 u10 10) u18 18)⟩,⟨(R u71 Z740 71),Z2468,Z4044,(R u71 Z740 71)⟩,⟨(R u71 Z1165 71),(R u56 Z2766 56),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1566,Z3105,Z1566,Z1566⟩⟩,⟨⟨Z334,(R u43 Z2230 43),Z3776,Z334⟩,⟨(R Z833 u18 18),Z2541,(R Z833 u18 18),(R Z833 u18 18)⟩,⟨(R u121 Z1274 121),Z2850,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z1627 u28 28) u30 30),(R (R Z3259 u123 123) u128 128),(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩⟩,⟨⟨(R u74 Z479 74),(R u101 Z2320 101),Z3859,(R u74 Z479 74)⟩,⟨Z926,(R (R Z2644 u99 99) u123 123),Z926,Z926⟩,⟨(R Z1391 u123 123),(R u57 Z2928 57),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u36 Z1842 36),Z3330,(R u36 Z1842 36),(R u36 Z1842 36)⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z2372,Z3990,(R (R Z570 u10 10) u28 28)⟩,⟨(R u82 Z999 82),(R u36 Z2663 36),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R u94 Z1474 94),(R u57 (R u43 Z3002 43) 57),(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2011,Z3512,Z2011,Z2011⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z2144,Z3708,(R u36 Z159 36)⟩,⟨Z770,(R Z2485 u128 128),Z4139,Z770⟩,⟨(R u71 Z1175 71),Z2788,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1583,(R u121 Z3132 121),Z1583,Z1583⟩⟩,⟨⟨(R u71 Z369 71),(R u36 Z2234 36),Z3786,(R u71 Z369 71)⟩,⟨(R u65 Z853 65),(R (R Z2567 u18 18) u58 58),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1341,(R u56 Z2862 56),Z1341,Z1341⟩,⟨(R u94 Z1644 94),(R u64 (R u56 Z3269 56) 64),(R u94 Z1644 94),(R u94 Z1644 94)⟩⟩,⟨⟨(R u43 Z497 43),Z2335,Z3868,(R u43 Z497 43)⟩,⟨Z948,(R u36 Z2650 36),Z948,Z948⟩,⟨Z1426,(R u121 Z2934 121),Z1426,Z1426⟩,⟨(R u101 Z1891 101),Z3341,(R u101 Z1891 101),(R u101 Z1891 101)⟩⟩,⟨⟨(R u74 Z574 74),(R u43 Z2383 43),Z4014,(R u74 Z574 74)⟩,⟨(R u82 Z1012 82),Z2677,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u94 Z1535 94),(R u57 Z3012 57),(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u56 (R u36 Z2030 36) 56),Z3572,(R u56 (R u36 Z2030 36) 56),(R u56 (R u36 Z2030 36) 56)⟩⟩⟩,⟨⟨⟨Z261,(R u43 Z2191 43),Z3718,Z261⟩,⟨Z791,(R u57 Z2493 57),Z4156,Z791⟩,⟨(R u56 Z1197 56),(R Z2802 u120 120),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z1588,(R u121 Z3142 121),Z1588,Z1588⟩⟩,⟨⟨(R Z410 u10 10),(R u36 Z2243 36),Z3803,(R Z410 u10 10)⟩,⟨(R (R u82 (R Z911 u66 66) 82) u90 90),Z2588,(R (R u82 (R Z911 u66 66) 82) u90 90),(R (R u82 (R Z911 u66 66) 82) u90 90)⟩,⟨(R Z1364 u28 28),(R u64 (R u56 Z2879 56) 64),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u36 Z1724 36),(R u64 (R u56 Z3278 56) 64),(R u36 Z1724 36),(R u36 Z1724 36)⟩⟩,⟨⟨(R u43 Z509 43),Z2356,Z3883,(R u43 Z509 43)⟩,⟨(R Z964 u67 67),(R u56 Z2654 56),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1430,(R (R u121 Z2945 121) u123 123),Z1430,Z1430⟩,⟨(R u37 Z1906 37),Z3410,(R u37 Z1906 37),(R u37 Z1906 37)⟩⟩,⟨⟨Z605,(R u43 Z2401 43),(R (R Z4019 u26 26) u90 90),Z605⟩,⟨Z1032,(R (R Z2696 u100 100) u120 120),Z1032,Z1032⟩,⟨(R u94 Z1546 94),Z3052,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u57 (R u43 Z2067 43) 57),Z3579,(R u57 (R u43 Z2067 43) 57),(R u57 (R u43 Z2067 43) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2109 121),Z3653,(R u65 Z31 65)⟩,⟨Z652,Z2435,(R (R Z4031 u26 26) u90 90),Z652⟩,⟨(R (R Z1102 u18 18) u30 30),Z2748,(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨Z1554,(R (R Z3101 u123 123) u128 128),Z1554,Z1554⟩⟩,⟨⟨(R u71 Z321 71),(R u43 (R u36 Z2225 36) 43),Z3752,(R u71 Z321 71)⟩,⟨Z802,(R u121 Z2519 121),Z4167,Z802⟩,⟨Z1225,Z2824,Z1225,Z1225⟩,⟨Z1598,Z3211,Z1598,Z1598⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z2271 u100 100) u107 107),Z3833,(R u65 Z430 65)⟩,⟨Z921,Z2627,Z921,Z921⟩,⟨Z1384,(R u57 Z2923 57),Z1384,Z1384⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),Z3319,(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z2368,Z3979,(R (R Z545 u67 67) u107 107)⟩,⟨(R Z995 u28 28),(R u56 (R u36 Z2659 36) 56),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R Z1441 u90 90),(R u121 Z2978 121),(R Z1441 u90 90),(R Z1441 u90 90)⟩,⟨(R u101 Z1936 101),Z3477,(R u101 Z1936 101),(R u101 Z1936 101)⟩⟩⟩,⟨⟨⟨Z155,(R (R Z2140 u10 10) u58 58),Z3663,Z155⟩,⟨(R u71 Z745 71),Z2472,Z4045,(R u71 Z745 71)⟩,⟨(R u71 Z1169 71),(R u56 Z2768 56),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1568,(R u57 Z3112 57),Z1568,Z1568⟩⟩,⟨⟨(R u7 Z341 7),(R u43 (R u36 Z2231 36) 43),Z3780,(R u7 Z341 7)⟩,⟨(R u82 (R u65 Z840 65) 82),(R Z2562 u58 58),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u121 Z1276 121),(R (R Z2855 u103 103) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u94 Z1633 94),(R (R Z3260 u123 123) u128 128),(R u94 Z1633 94),(R u94 Z1633 94)⟩⟩,⟨⟨(R (R u74 (R Z491 u66 66) 74) u90 90),(R u101 Z2322 101),Z3861,(R (R u74 (R Z491 u66 66) 74) u90 90)⟩,⟨Z932,(R (R Z2646 u99 99) u123 123),Z932,Z932⟩,⟨(R Z1392 u123 123),(R (R u57 Z2929 57) u58 58),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨(R u36 Z1843 36),Z3335,(R u36 Z1843 36),(R u36 Z1843 36)⟩⟩,⟨⟨(R Z571 u28 28),Z2374,Z3992,(R Z571 u28 28)⟩,⟨(R u82 Z1000 82),(R u56 (R u36 Z2664 36) 56),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨(R u94 Z1475 94),(R u57 Z3003 57),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R u56 (R u36 Z2023 36) 56),Z3515,(R u56 (R u36 Z2023 36) 56),(R u56 (R u36 Z2023 36) 56)⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R u74 Z2150 74),Z3712,(R u36 Z161 36)⟩,⟨Z771,(R Z2486 u128 128),Z4150,Z771⟩,⟨Z1182,Z2796,Z1182,Z1182⟩,⟨Z1584,(R u121 Z3136 121),Z1584,Z1584⟩⟩,⟨⟨(R u71 Z370 71),(R u36 Z2237 36),Z3789,(R u71 Z370 71)⟩,⟨(R u82 Z891 82),(R u82 Z2574 82),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨Z1355,(R u64 (R u56 Z2867 56) 64),Z1355,Z1355⟩,⟨(R Z1657 u128 128),(R u64 (R u56 Z3272 56) 64),(R Z1657 u128 128),(R Z1657 u128 128)⟩⟩,⟨⟨Z499,Z2339,Z3874,Z499⟩,⟨Z950,Z2651,Z950,Z950⟩,⟨Z1427,(R u121 Z2940 121),Z1427,Z1427⟩,⟨(R u101 Z1892 101),Z3384,(R u101 Z1892 101),(R u101 Z1892 101)⟩⟩,⟨⟨Z579,(R u43 Z2388 43),Z4016,Z579⟩,⟨Z1021,Z2682,Z1021,Z1021⟩,⟨(R u94 Z1536 94),(R u57 (R u43 Z3013 43) 57),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2052,Z3574,Z2052,Z2052⟩⟩⟩,⟨⟨⟨Z264,(R u43 Z2193 43),Z3719,Z264⟩,⟨Z794,(R u57 Z2497 57),Z4157,Z794⟩,⟨(R u56 Z1200 56),Z2806,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z1589,(R u121 Z3143 121),Z1589,Z1589⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z2261,Z3826,(R u74 (R u65 Z415 65) 74)⟩,⟨(R (R u82 (R Z915 u66 66) 82) u90 90),Z2594,(R (R u82 (R Z915 u66 66) 82) u90 90),(R (R u82 (R Z915 u66 66) 82) u90 90)⟩,⟨(R Z1365 u28 28),(R u56 Z2882 56),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u36 Z1726 36),(R u64 (R u56 Z3279 56) 64),(R u36 Z1726 36),(R u36 Z1726 36)⟩⟩,⟨⟨(R u43 Z512 43),Z2358,Z3884,(R u43 Z512 43)⟩,⟨(R Z966 u67 67),(R u36 Z2655 36),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1437,(R u121 Z2973 121),Z1437,Z1437⟩,⟨(R u37 Z1910 37),Z3432,(R u37 Z1910 37),(R u37 Z1910 37)⟩⟩,⟨⟨Z609,(R Z2406 u39 39),(R (R Z4025 u26 26) u90 90),Z609⟩,⟨Z1041,(R (R Z2698 u100 100) u120 120),Z1041,Z1041⟩,⟨(R u94 (R Z1547 u90 90) 94),(R (R Z3076 u28 28) u58 58),(R u94 (R Z1547 u90 90) 94),(R u94 (R Z1547 u90 90) 94)⟩,⟨(R u57 Z2070 57),Z3589,(R u57 Z2070 57),(R u57 Z2070 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97),(R (R Z2112 u97 97) u107 107),Z3654,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u97 97)⟩,⟨(R u94 (R u74 Z697 74) 94),Z2462,(R (R Z4032 u26 26) u90 90),(R u94 (R u74 Z697 74) 94)⟩,⟨(R u7 Z1148 7),Z2753,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1564,(R Z3102 u123 123),Z1564,Z1564⟩⟩,⟨⟨(R u71 Z330 71),(R u43 Z2226 43),Z3763,(R u71 Z330 71)⟩,⟨Z803,(R u121 Z2525 121),Z803,Z803⟩,⟨(R Z1231 u120 120),Z2843,(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1600,Z3237,Z1600,Z1600⟩⟩,⟨⟨(R u74 Z467 74),(R u37 Z2278 37),Z3854,(R u74 Z467 74)⟩,⟨Z922,(R (R Z2641 u99 99) u123 123),Z922,Z922⟩,⟨(R Z1389 u123 123),(R u57 Z2926 57),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨(R u43 (R u36 Z1773 36) 43),Z3321,(R u43 (R u36 Z1773 36) 43),(R u43 (R u36 Z1773 36) 43)⟩⟩,⟨⟨Z546,Z2369,(R (R Z3981 u26 26) u90 90),Z546⟩,⟨(R (R Z996 u18 18) u28 28),(R u56 Z2660 56),(R (R Z996 u18 18) u28 28),(R (R Z996 u18 18) u28 28)⟩,⟨(R Z1444 u90 90),(R u121 Z2980 121),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u101 Z1937 101),Z3508,(R u101 Z1937 101),(R u101 Z1937 101)⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),(R (R Z2141 u10 10) u58 58),Z3665,(R u36 Z156 36)⟩,⟨(R u71 Z748 71),(R Z2482 u128 128),Z4137,(R u71 Z748 71)⟩,⟨(R u71 Z1172 71),Z2772,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1569,(R u57 Z3118 57),Z1569,Z1569⟩⟩,⟨⟨(R u71 Z366 71),(R u43 (R u36 Z2232 36) 43),Z3782,(R u71 Z366 71)⟩,⟨(R u82 (R u65 Z845 65) 82),(R (R Z2563 u18 18) u58 58),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R u121 Z1277 121),(R (R Z2856 u103 103) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u94 Z1634 94),(R (R Z3262 u123 123) u128 128),(R u94 Z1634 94),(R u94 Z1634 94)⟩⟩,⟨⟨Z493,Z2325,Z3862,Z493⟩,⟨Z935,Z2647,Z935,Z935⟩,⟨(R Z1393 u123 123),(R u121 Z2931 121),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R u36 Z1844 36),Z3337,(R u36 Z1844 36),(R u36 Z1844 36)⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z2377,Z3997,(R (R Z572 u10 10) u28 28)⟩,⟨(R u82 Z1008 82),(R u56 (R u36 Z2666 36) 56),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u94 Z1529 94),(R u57 Z3010 57),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u56 (R u36 Z2028 36) 56),Z3528,(R u56 (R u36 Z2028 36) 56),(R u56 (R u36 Z2028 36) 56)⟩⟩⟩,⟨⟨⟨Z184,Z2154,Z3713,Z184⟩,⟨Z777,(R Z2487 u128 128),Z4151,Z777⟩,⟨Z1194,Z2797,Z1194,Z1194⟩,⟨Z1585,(R u121 Z3137 121),Z1585,Z1585⟩⟩,⟨⟨Z386,(R u36 Z2238 36),Z3791,Z386⟩,⟨(R u82 Z894 82),Z2579,(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R Z1362 u28 28),(R u64 (R u56 Z2868 56) 64),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z1712,(R u64 (R u56 Z3273 56) 64),Z1712,Z1712⟩⟩,⟨⟨(R u43 Z500 43),Z2342,Z3875,(R u43 Z500 43)⟩,⟨Z952,(R u56 Z2652 56),Z952,Z952⟩,⟨Z1428,(R u121 Z2941 121),Z1428,Z1428⟩,⟨(R u101 Z1901 101),Z3385,(R u101 Z1901 101),(R u101 Z1901 101)⟩⟩,⟨⟨(R u74 Z584 74),(R u43 Z2389 43),(R (R Z4017 u26 26) u90 90),(R u74 Z584 74)⟩,⟨Z1025,Z2688,Z1025,Z1025⟩,⟨(R u94 Z1541 94),(R u57 Z3014 57),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R (R (R Z2060 u100 100) u103 103) u120 120),Z3577,(R (R (R Z2060 u100 100) u103 103) u120 120),(R (R (R Z2060 u100 100) u103 103) u120 120)⟩⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R u43 Z2194 43),Z3721,(R (R Z298 u66 66) u69 69)⟩,⟨Z797,(R u57 Z2499 57),Z4161,Z797⟩,⟨Z1210,(R u56 Z2807 56),Z1210,Z1210⟩,⟨Z1594,(R u121 Z3144 121),Z1594,Z1594⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z2262,Z3828,(R u74 (R u65 Z418 65) 74)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u90 90),Z2615,(R (R u82 (R Z916 u66 66) 82) u90 90),(R (R u82 (R Z916 u66 66) 82) u90 90)⟩,⟨(R Z1366 u28 28),(R u57 Z2919 57),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u36 Z1727 36),(R u64 (R u56 Z3281 56) 64),(R u36 Z1727 36),(R u36 Z1727 36)⟩⟩,⟨⟨Z522,Z2361,Z3885,Z522⟩,⟨(R Z969 u67 67),Z2656,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1438,(R u121 Z2974 121),Z1438,Z1438⟩,⟨(R u37 Z1912 37),Z3433,(R u37 Z1912 37),(R u37 Z1912 37)⟩⟩,⟨⟨Z611,Z2411,(R (R Z4027 u26 26) u90 90),Z611⟩,⟨(R Z1070 u69 69),Z2722,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u94 (R Z1551 u90 90) 94),Z3098,(R u94 (R Z1551 u90 90) 94),(R u94 (R Z1551 u90 90) 94)⟩,⟨(R u57 (R u43 Z2076 43) 57),Z3614,(R u57 (R u43 Z2076 43) 57),(R u57 (R u43 Z2076 43) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z2117,Z3656,(R u1 Z42 1)⟩,⟨(R u71 Z736 71),Z2463,(R (R Z4033 u26 26) u90 90),(R u71 Z736 71)⟩,⟨Z1151,(R u56 Z2764 56),Z1151,Z1151⟩,⟨Z1565,(R (R Z3103 u123 123) u128 128),Z1565,Z1565⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),(R u43 Z2227 43),Z3775,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨Z804,(R u121 Z2529 121),Z804,Z804⟩,⟨(R u57 Z1248 57),Z2847,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1606,(R (R Z3258 u123 123) u128 128),Z1606,Z1606⟩⟩,⟨⟨(R u74 Z470 74),(R u101 Z2313 101),Z3858,(R u74 Z470 74)⟩,⟨Z924,(R Z2642 u123 123),Z924,Z924⟩,⟨(R Z1390 u123 123),(R u57 Z2927 57),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨(R u36 Z1839 36),Z3322,(R u36 Z1839 36),(R u36 Z1839 36)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z2371,Z3982,(R (R Z569 u10 10) u28 28)⟩,⟨(R u82 Z997 82),(R u36 Z2661 36),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨(R Z1469 u30 30),(R u57 Z3001 57),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u101 Z1940 101),Z3509,(R u101 Z1940 101),(R u101 Z1940 101)⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),(R (R Z2143 u10 10) u58 58),Z3707,(R u36 Z157 36)⟩,⟨Z758,(R Z2484 u128 128),Z4138,Z758⟩,⟨(R u71 Z1174 71),Z2784,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1580,(R u57 Z3123 57),Z1580,Z1580⟩⟩,⟨⟨(R u71 Z367 71),(R u43 Z2233 43),Z3784,(R u71 Z367 71)⟩,⟨(R u65 Z849 65),(R (R Z2565 u18 18) u58 58),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1282 u90 90),(R u64 (R u56 Z2861 56) 64),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u94 Z1635 94),(R u64 (R u56 Z3266 56) 64),(R u94 Z1635 94),(R u94 Z1635 94)⟩⟩,⟨⟨Z496,Z2329,Z3864,Z496⟩,⟨Z945,(R u56 Z2648 56),Z945,Z945⟩,⟨Z1425,(R u121 Z2932 121),Z1425,Z1425⟩,⟨(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),Z3339,(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39),(R (R u37 (R (R Z1888 u5 5) u33 33) 37) u39 39)⟩⟩,⟨⟨(R u74 Z573 74),Z2382,(R (R Z3999 u26 26) u90 90),(R u74 Z573 74)⟩,⟨(R u82 Z1009 82),Z2675,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u94 Z1530 94),(R u57 (R u43 Z3011 43) 57),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u36 Z2029 36),Z3543,(R u36 Z2029 36),(R u36 Z2029 36)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u100 100),Z2164,Z3716,(R (R (R Z190 u66 66) u67 67) u100 100)⟩,⟨Z790,(R u57 Z2490 57),Z4155,Z790⟩,⟨(R u56 Z1195 56),Z2799,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z1586,(R u121 Z3138 121),Z1586,Z1586⟩⟩,⟨⟨Z387,(R u36 Z2241 36),Z3792,Z387⟩,⟨(R u82 Z903 82),(R u82 Z2580 82),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R Z1363 u28 28),(R u64 (R u56 Z2873 56) 64),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u36 Z1723 36),(R u64 (R u56 Z3275 56) 64),(R u36 Z1723 36),(R u36 Z1723 36)⟩⟩,⟨⟨(R u43 Z503 43),Z2348,Z3881,(R u43 Z503 43)⟩,⟨Z961,(R u56 (R u36 Z2653 36) 56),Z961,Z961⟩,⟨Z1429,(R u121 Z2943 121),Z1429,Z1429⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3401,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩⟩,⟨⟨Z597,(R u43 Z2394 43),(R (R Z4018 u26 26) u90 90),Z597⟩,⟨Z1028,(R (R Z2694 u100 100) u120 120),Z1028,Z1028⟩,⟨(R u94 Z1542 94),(R u57 (R u43 Z3015 43) 57),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2064,Z3578,Z2064,Z2064⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),(R u43 Z2195 43),Z3722,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨Z800,(R u57 Z2503 57),Z4165,Z800⟩,⟨Z1213,(R u56 Z2811 56),Z1213,Z1213⟩,⟨Z1595,(R (R Z3183 u30 30) u58 58),Z1595,Z1595⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z2265,Z3830,(R u74 (R u65 Z422 65) 74)⟩,⟨Z917,Z2618,Z917,Z917⟩,⟨Z1372,(R u57 Z2920 57),Z1372,Z1372⟩,⟨Z1755,(R u64 (R u56 Z3282 56) 64),Z1755,Z1755⟩⟩,⟨⟨Z525,Z2366,(R (R Z3942 u26 26) u90 90),Z525⟩,⟨Z970,(R u36 Z2657 36),Z970,Z970⟩,⟨Z1439,(R u121 Z2975 121),Z1439,Z1439⟩,⟨(R u101 Z1932 101),Z3436,(R u101 Z1932 101),(R u101 Z1932 101)⟩⟩,⟨⟨Z618,Z2418,(R (R Z4028 u26 26) u90 90),Z618⟩,⟨Z1076,(R u101 Z2729 101),Z1076,Z1076⟩,⟨(R u94 (R Z1552 u90 90) 94),(R (R Z3099 u123 123) u128 128),(R u94 (R Z1552 u90 90) 94),(R u94 (R Z1552 u90 90) 94)⟩,⟨(R u57 (R u43 Z2080 43) 57),Z3620,(R u57 (R u43 Z2080 43) 57),(R u57 (R u43 Z2080 43) 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2456502 ok2456502)
