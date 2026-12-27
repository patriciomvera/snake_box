import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s2288098 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 548871) (lf 548869) (lf 548869)) (lf 2751766563) (lf 140200551866551) (lf 7584161865)) (node (node (lf 1302663) (lf 11274879016) (lf 1302663) (lf 1302663)) (lf 1053937981860438178) (lf 468418346611163204) (lf 62129856946257)) (node (node (lf 118209782161559) (lf 589891) (lf 118209782161559) (lf 118209782161559)) (lf 91882494649641645491191824) (lf 102157552558725185994768402) (lf 140754603065566)) (node (lf 2214846487) (lf 12416639129) (lf 123710025162911) (lf 3326257))) (node (node (node (lf 2483134469) (lf 15436144742) (lf 2483134469) (lf 2483134469)) (lf 88859811084653856798556166) (lf 35738356162593) (lf 7181459499)) (node (node (lf 9731940489) (lf 11543371820) (lf 9731940489) (lf 9731940489)) (lf 130304007577771) (lf 1794255) (lf 1085498367919390896)) (node (node (lf 252219172996694024) (lf 1597560) (lf 252219172996694024) (lf 252219172996694024)) (lf 132504104607889) (lf 122060287959190) (lf 3219847)) (node (lf 12819095703) (lf 4501284809600976371738) (lf 123710025179297) (lf 3293509))) (node (node (node (lf 40134925950981) (lf 10201194520) (lf 40134925950981) (lf 40134925950981)) (lf 22542605918217) (lf 869299194036617376) (lf 893005)) (node (node (lf 10134659219) (lf 12214501430) (lf 10134659219) (lf 10134659219)) (lf 7449468967) (lf 15906480269) (lf 8121147495)) (node (node (lf 32437673615379) (lf 15033172047) (lf 32437673615379) (lf 32437673615379)) (lf 34638441930775) (lf 6510305365) (lf 3244303)) (node (lf 53330676293649) (lf 11658630518499585654812) (lf 6644342821) (lf 3277139))) (node (node (node (lf 112711552966797) (lf 10469572636) (lf 112711552966797) (lf 112711552966797)) (lf 101166882300040) (lf 4899512325) (lf 69826438324271)) (node (node (lf 85772108734610) (lf 126456320278586) (lf 85772108734610) (lf 85772108734610)) (lf 62125695688749) (lf 53331750363153) (lf 8255266875)) (node (node (lf 1946378261) (lf 123159664394326) (lf 1946378261) (lf 1946378261)) (lf 101167352037526) (lf 53332690034775) (lf 3277089)) (node (lf 123708011454617) (lf 69823216672815) (lf 4353927053985891008550) (lf 3187075)))) (node (node (node (node (lf 548899) (lf 589831) (lf 548899) (lf 548899)) (lf 2751766533) (lf 140200551833759) (lf 7047028777)) (node (node (lf 1695919) (lf 117659019165736) (lf 1695919) (lf 1695919)) (lf 33538124898341) (lf 468418346611146760) (lf 62129722499121)) (node (node (lf 6715326495144419672198) (lf 1695939) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751783081) (lf 5704818709) (lf 140203706269886)) (node (lf 4228112411) (lf 12953526441) (lf 140202699612319) (lf 3244349))) (node (node (node (lf 1105927) (lf 1106040) (lf 1105927) (lf 1105927)) (lf 127004935774371) (lf 292768064666468384) (lf 130857723322538)) (node (node (lf 11879456905) (lf 123156845821996) (lf 11879456905) (lf 11879456905)) (lf 1062946280693907596) (lf 1925339) (lf 1007735)) (node (node (lf 88520954929289) (lf 1695816) (lf 88520954929289) (lf 88520954929289)) (lf 8855301943827497320592) (lf 15034163414) (lf 3285391)) (node (lf 1318945) (lf 104466155389082) (lf 141302345441441) (lf 3162443))) (node (node (node (lf 40134926082057) (lf 123155503644696) (lf 40134926082057) (lf 40134926082057)) (lf 3837174995301750325284) (lf 9445602264933327044768) (lf 132507057627309)) (node (node (lf 1220629) (lf 131953610063926) (lf 1220629) (lf 1220629)) (lf 12819243183) (lf 647239) (lf 8523800663)) (node (node (lf 102815008792731) (lf 16107044943) (lf 102815008792731) (lf 102815008792731)) (lf 34638307581975) (lf 745501) (lf 3227925)) (node (lf 106113677910173) (lf 35738356244511) (lf 57181181870116) (lf 3342685))) (node (node (node (lf 253969) (lf 117658213859356) (lf 253969) (lf 253969)) (lf 10994520702001000833058) (lf 1614018) (lf 110621361574202983892762670)) (node (node (lf 47830433718291) (lf 12885450816) (lf 47830433718291) (lf 47830433718291)) (lf 35737416605737) (lf 101553901283135817486237712) (lf 892989)) (node (node (lf 88521223397525) (lf 139652339056726) (lf 88521223397525) (lf 88521223397525)) (lf 35737953558569) (lf 69825498701855) (lf 3309861)) (node (lf 1335331) (lf 96114251522628260181950494) (lf 130857387475110) (lf 10469212167)))) (node (node (node (node (lf 1335443) (lf 1695879) (lf 1335443) (lf 1335443)) (lf 30239321546787) (lf 9371810785588751483038) (lf 66527500509225)) (node (node (lf 5435957261) (lf 11275272232) (lf 5435957261) (lf 5435957261)) (lf 59927477723173) (lf 876623) (lf 508967238280806448)) (node (node (lf 1253401) (lf 14362894422) (lf 1253401) (lf 1253401)) (lf 97318390276241) (lf 52232641372183) (lf 141303419248833)) (node (lf 6375858207) (lf 864792845495894168) (lf 1843297) (lf 3211583))) (node (node (node (lf 581639) (lf 92369177608216) (lf 581639) (lf 581639)) (lf 100617059360931) (lf 106115691389089) (lf 893035)) (node (node (lf 7674638256168252833928) (lf 139649520484396) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3288719403) (lf 663629) (lf 1007715)) (node (node (lf 119309428007061) (lf 15435874376) (lf 119309428007061) (lf 119309428007061)) (lf 3691405347) (lf 778331) (lf 3178761)) (node (lf 53330676293663) (lf 35738222026781) (lf 1153045214162190496) (lf 3293515))) (node (node (node (lf 83572548509830) (lf 139648178307096) (lf 83572548509830) (lf 83572548509830)) (lf 3837174995301750308872) (lf 581699) (lf 62129856929895)) (node (node (lf 15944596496389) (lf 12482797626) (lf 15944596496389) (lf 15944596496389)) (lf 16040452267) (lf 1695943) (lf 7986667575)) (node (node (lf 120409073885339) (lf 17046683727) (lf 120409073885339) (lf 120409073885339)) (lf 4353683833214512447510) (lf 794701) (lf 3326231)) (node (lf 88521223381137) (lf 69823350956087) (lf 61029942616135) (lf 3318163))) (node (node (node (lf 385055) (lf 10469965852) (lf 385055) (lf 385055)) (lf 96218878664867) (lf 98531217785703672605851654) (lf 140203907735783)) (node (node (lf 30238650327059) (lf 13893107776) (lf 30238650327059) (lf 30238650327059)) (lf 62126769446957) (lf 132505178579089) (lf 69826438225983)) (node (node (lf 720662262378037388) (lf 139653010145376) (lf 720662262378037388) (lf 720662262378037388)) (lf 66524279136297) (lf 69825364418591) (lf 3326247)) (node (lf 2886000675) (lf 140200686117051) (lf 8121032807) (lf 11543085063)))) (node (node (node (node (lf 1409359877) (lf 14362402902) (lf 1409359877) (lf 1409359877)) (lf 56628540153895) (lf 35738356260921) (lf 7315742763)) (node (node (lf 3288604689) (lf 105564659515436) (lf 3288604689) (lf 3288604689)) (lf 3984766962290204688396) (lf 1695949) (lf 141303419363505)) (node (node (lf 18143619751945) (lf 15436636262) (lf 18143619751945) (lf 18143619751945)) (lf 132503030833297) (lf 531476438915268630) (lf 141303352131776)) (node (lf 12819112095) (lf 4501284810151336230954) (lf 6510223393) (lf 3350935))) (node (node (node (lf 1630343) (lf 105563317338136) (lf 1630343) (lf 1630343)) (lf 8486285992611741450374) (lf 106115288670369) (lf 7584194637)) (node (node (lf 3422724115) (lf 13087719478) (lf 3422724115) (lf 3422724115)) (lf 3154468903) (lf 893005) (lf 811059)) (node (node (lf 7969822186296669536392) (lf 688207) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 11289668611578869858322) (lf 6376087635) (lf 3178765)) (node (lf 53330676293661) (lf 35738221912093) (lf 7181492323) (lf 3244369))) (node (node (node (lf 9887797112474236461060) (lf 102265050841116) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 101166882300070) (lf 1630403) (lf 62129856897071)) (node (node (lf 86321931657363) (lf 13893058618) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 53331750395977) (lf 1007675)) (node (node (lf 981886983952629915) (lf 15435874388) (lf 981886983952629915) (lf 981886983952629915)) (lf 105015642742935) (lf 696349) (lf 3277083)) (node (lf 123705863938193) (lf 34638576148511) (lf 4353927054535982596166) (lf 3285391))) (node (node (node (lf 1187975) (lf 102265856147496) (lf 1187975) (lf 1187975)) (lf 129204227498147) (lf 44535120453701) (lf 140203773485231)) (node (node (lf 84023517546408279781031942) (lf 126456722931776) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 62125695639569) (lf 6107603027) (lf 572024230268092478)) (node (node (lf 86321998758028) (lf 16107110512) (lf 86321998758028) (lf 86321998758028)) (lf 66524816023577) (lf 123710025195735) (lf 3326251)) (node (lf 3615787041520735256611) (lf 140200686117039) (lf 66527500755017) (lf 12482723847))))) (node (node (node (node (node (lf 286727) (lf 1597447) (lf 286727) (lf 286727)) (lf 3020202019) (lf 140200551866543) (lf 7584161833)) (node (node (lf 1433735) (lf 11274936360) (lf 1433735) (lf 1433735)) (lf 1053944579064422562) (lf 360328107062231048) (lf 62129856946225)) (node (node (lf 100615985488019) (lf 1597512) (lf 100615985488019) (lf 100615985488019)) (lf 97318524526761) (lf 5704933445) (lf 140754603065534)) (node (lf 4228128799) (lf 106115288719529) (lf 140202833862815) (lf 3195187))) (node (node (node (lf 2483200005) (lf 16107044871) (lf 2483200005) (lf 2483200005)) (lf 88859811120685952352403462) (lf 35738221944865) (lf 4501501009324950700074)) (node (node (lf 10805715085) (lf 13892943916) (lf 10805715085) (lf 10805715085)) (lf 130303739125901) (lf 1925327) (lf 9445818464107209818288)) (node (node (lf 252219172996677640) (lf 17046683715) (lf 252219172996677640) (lf 252219172996677640)) (lf 7084346957107568115856) (lf 118761685827734) (lf 3227907)) (node (lf 14966579351) (lf 105015911211163) (lf 123710025113761) (lf 3211591))) (node (node (node (lf 22541666230281) (lf 13892780056) (lf 22541666230281) (lf 22541666230281)) (lf 26940786663433) (lf 1153027620231119024) (lf 892973)) (node (node (lf 10403094675) (lf 117659958689846) (lf 10403094675) (lf 10403094675)) (lf 7449600047) (lf 1062963875027648652) (lf 8121147479)) (node (node (lf 10404368998033204142098) (lf 15034081376) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307680295) (lf 794715) (lf 3260687)) (node (lf 87046200935750735069642768) (lf 1564735) (lf 7315431461) (lf 3178845))) (node (node (node (lf 112160656195725) (lf 10469629980) (lf 112160656195725) (lf 112160656195725)) (lf 1400875) (lf 5704884293) (lf 69826438291503)) (node (node (lf 1237015) (lf 131953878499386) (lf 1237015) (lf 1237015)) (lf 35737416622121) (lf 62127843385361) (lf 8255135803)) (node (node (lf 4093911069) (lf 126458199326806) (lf 4093911069) (lf 4093911069)) (lf 855785096552431766) (lf 69825498701915) (lf 3326241)) (node (lf 123708011454609) (lf 69823216672799) (lf 131407143297191) (lf 3219847)))) (node (node (node (node (lf 9518817198302440767492) (lf 1105992) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 3020201989) (lf 7084410014100092207262) (lf 66528037642313)) (node (node (lf 927837191354318982) (lf 123156577386536) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926403964965) (lf 647245) (lf 508967238281003088)) (node (node (lf 7895918115861830975622) (lf 688195) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 132503030849705) (lf 46734747664404) (lf 141304358904033)) (node (lf 6375596059) (lf 12953526425) (lf 140202699579551) (lf 3277117))) (node (node (node (lf 73735) (lf 17046683655) (lf 73735) (lf 73735)) (lf 100617059377319) (lf 292768064398032928) (lf 1941613)) (node (node (lf 14026940553) (lf 126455380754476) (lf 14026940553) (lf 14026940553)) (lf 129753983303820) (lf 1053962173398220994) (lf 974947)) (node (node (lf 101715631349911) (lf 688200) (lf 101715631349911) (lf 101715631349911)) (lf 8855301943827497287824) (lf 14564376728) (lf 3293443)) (node (lf 35736342749213) (lf 12550750362) (lf 1013431976446263456) (lf 3195211))) (node (node (node (lf 79791760533807327459983364) (lf 126454038577176) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 3837138962656239321096) (lf 1153027619828400288) (lf 131957302051020)) (node (node (lf 15944596496403) (lf 12214796342) (lf 15944596496403) (lf 15944596496403)) (lf 16040468655) (lf 778319) (lf 8523800631)) (node (node (lf 120407194837147) (lf 16107823216) (lf 120407194837147) (lf 120407194837147)) (lf 2287648496959042666518) (lf 6510256205) (lf 3326229)) (node (lf 123705863954589) (lf 69823350956091) (lf 59380205125668) (lf 3211615))) (node (node (node (lf 385041) (lf 123155772080156) (lf 385041) (lf 385041)) (lf 10994736874783114616866) (lf 1630279) (lf 132507192090855)) (node (node (lf 30238650343447) (lf 13087801408) (lf 30238650343447) (lf 30238650343447)) (lf 26941055115281) (lf 101553901350691461298487312) (lf 8188166204)) (node (node (lf 88521223397517) (lf 126458870415456) (lf 88521223397517) (lf 88521223397517)) (lf 35737953558553) (lf 69825364451415) (lf 3211559)) (node (lf 2617548835) (lf 106115691405495) (lf 15503769766) (lf 10470088732)))) (node (node (node (node (lf 1597587) (lf 688135) (lf 1597587) (lf 1597587)) (lf 56627600613411) (lf 9371810785588483047582) (lf 1925227)) (node (node (lf 2214731785) (lf 139649252048936) (lf 2214731785) (lf 2214731785)) (lf 2213825486369090469900) (lf 876611) (lf 508967238012370992)) (node (node (lf 18143619768341) (lf 15033172035) (lf 18143619768341) (lf 18143619768341)) (lf 132503030833321) (lf 531476438915366982) (lf 141304291786976)) (node (lf 3468267126628559306774) (lf 1531963) (lf 6510338129) (lf 3277119))) (node (node (node (lf 1122439) (lf 94568200896536) (lf 1122439) (lf 1122439)) (lf 127005875298467) (lf 141300197744825) (lf 7315742765)) (node (node (lf 1204243) (lf 102266795671606) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 7315529805) (lf 1007699)) (node (node (lf 6789122479188201341064) (lf 16107044936) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 3691405331) (lf 745555) (lf 3211529)) (node (lf 18143888220177) (lf 4362575931) (lf 843875) (lf 3342667))) (node (node (node (lf 92368641532038) (lf 92369446043676) (lf 92368641532038) (lf 92368641532038)) (lf 101716705222823) (lf 680003) (lf 69826572574827)) (node (node (lf 46731190542357) (lf 13087752250) (lf 46731190542357) (lf 46731190542357)) (lf 12819226791) (lf 1827023) (lf 1040507)) (node (node (lf 102815008776339) (lf 17047347326) (lf 102815008776339) (lf 102815008776339)) (lf 4353710855362368028694) (lf 794653) (lf 3162395)) (node (lf 106113677893785) (lf 69823350956079) (lf 61029808365639) (lf 3342687))) (node (node (node (lf 647199) (lf 139648446742556) (lf 647199) (lf 647199)) (lf 102816082665643) (lf 98531217821735768159698950) (lf 132507192058031)) (node (node (lf 47832446984211) (lf 12885590080) (lf 47832446984211) (lf 47832446984211)) (lf 62125695672337) (lf 132506252353681) (lf 572024230805094494)) (node (node (lf 720662262378037388) (lf 131956831289446) (lf 720662262378037388) (lf 720662262378037388)) (lf 66524279136281) (lf 105784551419033653416149022) (lf 3195179)) (node (lf 3422871587) (lf 106115691372719) (lf 7047274569) (lf 11543830572)))) (node (node (node (node (lf 2483101701) (lf 15033171975) (lf 2483101701) (lf 2483101701)) (lf 56628540137507) (lf 35738356260913) (lf 7449960547)) (node (node (lf 5436088337) (lf 11543273516) (lf 5436088337) (lf 5436088337)) (lf 3984766960640735870988) (lf 1679555) (lf 132507191877809)) (node (node (lf 144128933447761928) (lf 16107044931) (lf 144128933447761928) (lf 144128933447761928)) (lf 106114751733905) (lf 122610110881991) (lf 3162371)) (node (lf 10671579287) (lf 4501284810151336230938) (lf 53332622835744) (lf 3178821))) (node (node (node (lf 1122313) (lf 10201096216) (lf 1122313) (lf 1122313)) (lf 8486322024707362447494) (lf 141300197695665) (lf 7584194605)) (node (node (lf 1812127763) (lf 12214403126) (lf 1812127763) (lf 1812127763)) (lf 4228243499) (lf 630797) (lf 679987)) (node (node (lf 7969822190145161576584) (lf 1695828) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1515669) (lf 6376087579) (lf 3326221)) (node (lf 35736342700049) (lf 4362575917) (lf 6913024035) (lf 3260753))) (node (node (node (lf 95118293082253) (lf 105563585773596) (lf 95118293082253) (lf 95118293082253)) (lf 96768366002312) (lf 46734412161093) (lf 69826572574767)) (node (node (lf 10268876947) (lf 12482936890) (lf 10268876947) (lf 10268876947)) (lf 1450033) (lf 62128917192781) (lf 8523833451)) (node (node (lf 981886983952621714) (lf 16107044948) (lf 981886983952621714) (lf 981886983952621714)) (lf 855785096552431766) (lf 630813) (lf 3326235)) (node (lf 123708011454621) (lf 69823216705591) (lf 4353927054535982596134) (lf 3309935))) (node (node (node (lf 1302673) (lf 105564391079976) (lf 1302673) (lf 1302673)) (lf 129205167038635) (lf 40136939708425) (lf 140203773452463)) (node (node (lf 100615582834835) (lf 131954281152576) (lf 100615582834835) (lf 100615582834835)) (lf 62126769446929) (lf 5704933395) (lf 572022031244836926)) (node (node (lf 87971467526284) (lf 139654083887216) (lf 87971467526284) (lf 87971467526284)) (lf 66524279021593) (lf 140202833862875) (lf 3178801)) (node (lf 11476983971) (lf 140200686117023) (lf 66527500754985) (lf 12483354682))))) (node (node (node (node (node (lf 286739) (lf 1105987) (lf 286739) (lf 286739)) (lf 24741763391493) (lf 140200551866527) (lf 8121032777)) (node (node (lf 1433759) (lf 13892911144) (lf 1433759) (lf 1433759)) (lf 1417261) (lf 468414498119122952) (lf 62129856716849)) (node (node (lf 118209782145171) (lf 1695811) (lf 118209782145171) (lf 118209782145171)) (lf 106114751783085) (lf 5704933397) (lf 140754602934462)) (node (lf 6375612447) (lf 106115288719513) (lf 140202699612375) (lf 3309875))) (node (node (node (lf 4630683653) (lf 16107233392) (lf 4630683653) (lf 4630683653)) (lf 96218610196643) (lf 292768064666533936) (lf 15906726059)) (node (node (lf 14026940557) (lf 11543412780) (lf 14026940557) (lf 14026940557)) (lf 96768634470540) (lf 1794243) (lf 1153054011731607728)) (node (node (lf 88520954929301) (lf 17047249022) (lf 88520954929301) (lf 88520954929301)) (lf 8855301943827497320616) (lf 122060220711062) (lf 3252619)) (node (lf 14966841503) (lf 12752216234) (lf 141302345490593) (lf 3227975))) (node (node (node (lf 40133852274697) (lf 10201235480) (lf 40133852274697) (lf 40133852274697)) (lf 26940786647049) (lf 1153027620231119008) (lf 7315497005)) (node (node (lf 10403111059) (lf 123157516910646) (lf 10403111059) (lf 10403111059)) (lf 11879702699) (lf 1695823) (lf 8121147447)) (node (node (lf 10404369013426501156891) (lf 15435874383) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 34638307680279) (lf 745557) (lf 3293455)) (node (lf 87046201075363972919820304) (lf 35738356244535) (lf 59380608024644) (lf 3244381))) (node (node (node (lf 112161729937549) (lf 13892812828) (lf 112161729937549) (lf 112161729937549)) (lf 32438747504683) (lf 5704818693) (lf 110620845065368920025317422)) (node (node (lf 17044108140563) (lf 12483231802) (lf 17044108140563) (lf 17044108140563)) (lf 62125695688745) (lf 62128917192721) (lf 1007725)) (node (node (lf 4093878293) (lf 131955757547606) (lf 4093878293) (lf 4093878293)) (lf 104465886920854) (lf 69825498701911) (lf 3178789)) (node (lf 8264866511433774596240) (lf 96114251527134608856825886) (lf 15973802182) (lf 10200743943)))) (node (node (node (node (lf 1204359) (lf 1695751) (lf 1204359) (lf 1204359)) (lf 10773096719422698307588) (lf 9371810785588751548590) (lf 66528037642281)) (node (node (lf 1187857) (lf 126455112319016) (lf 1187857) (lf 1187857)) (lf 33538393350181) (lf 876621) (lf 508967238281003056)) (node (node (lf 7896026205551489900678) (lf 1597524) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 132504104607919) (lf 1761367) (lf 141304358904001)) (node (lf 4228112407) (lf 12416524441) (lf 8265145767599913156766) (lf 3309885))) (node (node (node (lf 188423) (lf 17046757502) (lf 188423) (lf 188423)) (lf 127005338443943) (lf 292766964886405152) (lf 7584194667)) (node (node (lf 11879587985) (lf 131952938975276) (lf 11879587985) (lf 11879587985)) (lf 129754184654988) (lf 1679437) (lf 974931)) (node (node (lf 119307280507017) (lf 14362001480) (lf 119307280507017) (lf 119307280507017)) (lf 8855301943827363070096) (lf 15034163352) (lf 3326211)) (node (lf 35736342749209) (lf 104466155389082) (lf 1153045214564909216) (lf 3244363))) (node (node (node (lf 79791760605864921497911300) (lf 131951596797976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 3837174991453258285064) (lf 1597507) (lf 130307833036972)) (node (node (lf 46730922074131) (lf 139650191573046) (lf 46730922074131) (lf 46730922074131)) (lf 11745452199) (lf 909391) (lf 7986798679)) (node (node (lf 102814874558611) (lf 983119) (lf 102814874558611) (lf 102814874558611)) (lf 4353710855362368127014) (lf 794709) (lf 3211543)) (node (lf 106113677910169) (lf 35738356211759) (lf 59380607778852) (lf 3244383))) (node (node (node (lf 647185) (lf 126454307012636) (lf 647185) (lf 647185)) (lf 10994736881380318609451) (lf 56630687899719) (lf 140203907735787)) (node (node (lf 47830836387863) (lf 12885491776) (lf 47830836387863) (lf 47830836387863)) (lf 62125695672361) (lf 132506252353741) (lf 2089087)) (node (node (lf 86322065875085) (lf 131956428636256) (lf 86322065875085) (lf 86322065875085)) (lf 66524816023607) (lf 52232909938719) (lf 3227943)) (node (lf 2885984291) (lf 106115691405487) (lf 130857387475110) (lf 11274616839)))) (node (node (node (node (lf 1597603) (lf 1106004) (lf 1597603) (lf 1597603)) (lf 30239724216359) (lf 9371806279240076607646) (lf 7449976939)) (node (node (lf 3288473609) (lf 100067101294636) (lf 3288473609) (lf 3288473609)) (lf 3984766962290204688420) (lf 876635) (lf 508966138500743216)) (node (node (lf 13745439023113) (lf 15033983072) (lf 13745439023113) (lf 13745439023113)) (lf 106114751766673) (lf 531476438915366934) (lf 141304291786944)) (node (lf 10805829787) (lf 34638710399019) (lf 6510338081) (lf 3309887))) (node (node (node (lf 1237127) (lf 100065759117336) (lf 1237127) (lf 1237127)) (lf 127005875364007) (lf 141300197744817) (lf 7315742765)) (node (node (lf 1543675923) (lf 105565330604086) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 5436448781) (lf 1007667)) (node (node (lf 7969714099905612644488) (lf 983112) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 3959840803) (lf 1007707) (lf 3227913)) (node (lf 35736342732825) (lf 4094124077) (lf 876643) (lf 3178833))) (node (node (node (lf 92369178402950) (lf 94568469331996) (lf 92369178402950) (lf 92369178402950)) (lf 101716168335497) (lf 811075) (lf 62129856929839)) (node (node (lf 46730922074117) (lf 12482838586) (lf 46730922074117) (lf 46730922074117)) (lf 16040452263) (lf 1958095) (lf 1007723)) (node (node (lf 120409073868947) (lf 14362001492) (lf 120409073868947) (lf 120409073868947)) (lf 105015777091751) (lf 696397) (lf 3195163)) (node (lf 123705863938201) (lf 69823350956063) (lf 56631493189671) (lf 3211631))) (node (node (node (lf 647215) (lf 94569274638376) (lf 647215) (lf 647215)) (lf 129204361732267) (lf 963883583311200390) (lf 140203907735727)) (node (node (lf 47832447049751) (lf 117660629778496) (lf 47832447049751) (lf 47832447049751)) (lf 35737416572945) (lf 1008921229322190992) (lf 572024230805094462)) (node (node (lf 87971467575444) (lf 15436021862) (lf 87971467575444) (lf 87971467575444)) (lf 35737953443865) (lf 105785658228184424664121374) (lf 3260715)) (node (lf 6644097059) (lf 106115691372703) (lf 7047274537) (lf 12214255623)))) (node (node (node (node (lf 4630585349) (lf 15033491552) (lf 4630585349) (lf 4630585349)) (lf 56628540203047) (lf 35738356260897) (lf 8255299691)) (node (node (lf 5436219409) (lf 13087637548) (lf 5436219409) (lf 5436219409)) (lf 3984766962290204639244) (lf 1794253) (lf 1153054011731837136)) (node (node (lf 252219172996694036) (lf 16107724912) (lf 252219172996694036) (lf 252219172996694036)) (lf 132504104607913) (lf 122060287959238) (lf 3187075)) (node (lf 12819095707) (lf 4501284810151336165402) (lf 123710025179345) (lf 3195205))) (node (node (node (lf 22541666164741) (lf 13087473688) (lf 22541666164741) (lf 22541666164741)) (lf 1384489) (lf 141300197695649) (lf 7584194637)) (node (node (lf 5570224147) (lf 12214460470) (lf 5570224147) (lf 5570224147)) (lf 7449468971) (lf 15906513101) (lf 549504032302579762)) (node (node (lf 7969822190145161560200) (lf 14362001487) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 1507476) (lf 14967070875) (lf 3162383)) (node (lf 53328528744465) (lf 4362575901) (lf 7315677253) (lf 3342673))) (node (node (node (lf 112710479126669) (lf 10469531676) (lf 112710479126669) (lf 112710479126669)) (lf 101166412513416) (lf 5167980613) (lf 69826438324327)) (node (node (lf 10537312403) (lf 117660227125306) (lf 10537312403) (lf 10537312403)) (lf 26941189365801) (lf 53331750395921) (lf 8523833435)) (node (node (lf 1286173) (lf 983124) (lf 1286173) (lf 1286173)) (lf 104465954168998) (lf 12839366270349736509468) (lf 3178785)) (node (lf 106113677861009) (lf 69823216705583) (lf 4353900032388126785574) (lf 3342703))) (node (node (node (lf 1433745) (lf 11274838056) (lf 1433745) (lf 1433745)) (lf 102816082649251) (lf 57729259986953) (lf 8855513644349823500462)) (node (node (lf 118207768879251) (lf 12885884992) (lf 118207768879251) (lf 118207768879251)) (lf 91880723694654925561987088) (lf 6107619411) (lf 141304358887647)) (node (node (lf 1302559) (lf 17046683768) (lf 1302559) (lf 1302559)) (lf 12953526455) (lf 123710025195679) (lf 3211569)) (node (lf 11409866915) (lf 105015911309487) (lf 57731273269289) (lf 12885426183))))) (node (node (node (node (node (lf 548883) (lf 1597575) (lf 548883) (lf 548883)) (lf 3020234789) (lf 140200551833775) (lf 8121032745)) (node (node (lf 1695903) (lf 11274977320) (lf 1695903) (lf 1695903)) (lf 59926672416811) (lf 468418346611163144) (lf 62129722695729)) (node (node (lf 118209782210711) (lf 1597519) (lf 118209782210711) (lf 118209782210711)) (lf 132503030849709) (lf 46734814781461) (lf 1153061708313116862)) (node (lf 2080595991) (lf 101717107875993) (lf 122610245099679) (lf 3195197))) (node (node (node (lf 4630814725) (lf 983047) (lf 4630814725) (lf 4630814725)) (lf 100616656707747) (lf 292768064666533920) (lf 16040943787)) (node (node (lf 10805715081) (lf 117659287601196) (lf 10805715081) (lf 10805715081)) (lf 129754184655018) (lf 1925315) (lf 1153054011597390000)) (node (node (lf 84122774184073) (lf 647240) (lf 84122774184073) (lf 84122774184073)) (lf 8855234388183685070992) (lf 123709622509721) (lf 3260675)) (node (lf 8191210140627843104918) (lf 12752216218) (lf 141302345441489) (lf 3342663))) (node (node (node (lf 40134926016521) (lf 117657945423896) (lf 40134926016521) (lf 40134926016521)) (lf 57727649128457) (lf 1153027620231053472) (lf 132507057873069)) (node (node (lf 84672462880915) (lf 126456051843126) (lf 84672462880915) (lf 84672462880915)) (lf 11879702695) (lf 663631) (lf 8523800679)) (node (node (lf 87421711769747) (lf 15436734566) (lf 87421711769747) (lf 87421711769747)) (lf 30239992635415) (lf 6107602973) (lf 3326223)) (node (lf 88521357631641) (lf 35738356244527) (lf 59380608024612) (lf 3277149))) (node (node (node (lf 139271) (lf 10469670940) (lf 139271) (lf 139271)) (lf 58827831877675) (lf 97926090784102505085681668) (lf 110621361578709332567638062)) (node (node (lf 30238247673875) (lf 139650460008506) (lf 30238247673875) (lf 30238247673875)) (lf 62126769446959) (lf 101553310987325458780586000) (lf 1007677)) (node (node (lf 2213753419977885646860) (lf 14362280022) (lf 2213753419977885646860) (lf 2213753419977885646860)) (lf 1515577) (lf 53332690001951) (lf 3227941)) (node (lf 8265006124671624741008) (lf 96114251527134608588390430) (lf 15973802150) (lf 10201653272)))) (node (node (node (node (lf 1335431) (lf 1105999) (lf 1335431) (lf 1335431)) (lf 1368103) (lf 9371810785588751548574) (lf 62129453998121)) (node (node (lf 2214731789) (lf 131952670539816) (lf 2214731789) (lf 2214731789)) (lf 59927477755949) (lf 745551) (lf 4169459615997977296944)) (node (node (lf 7896026205551422750854) (lf 14362001475) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 106114751766697) (lf 47834326425623) (lf 141304358772929)) (node (lf 6375596055) (lf 106115288604825) (lf 9371954918371161129118) (lf 3326269))) (node (node (node (lf 319495) (lf 85772107743256) (lf 319495) (lf 319495)) (lf 127005875314855) (lf 106115691389105) (lf 7584194667)) (node (node (lf 14027202705) (lf 11543707692) (lf 14027202705) (lf 14027202705)) (lf 1433647) (lf 5436448837) (lf 974899)) (node (node (lf 119309428007063) (lf 15033172040) (lf 119309428007063) (lf 119309428007063)) (lf 3959873587) (lf 1794139) (lf 3350935)) (node (lf 53328528793625) (lf 35738222026797) (lf 1153045214564843680) (lf 3260747))) (node (node (node (lf 92919001391241) (lf 10201530392) (lf 92919001391241) (lf 92919001391241)) (lf 3837174995301750325256) (lf 565315) (lf 1957999)) (node (node (lf 46731190509587) (lf 105565599039546) (lf 46731190509587) (lf 46731190509587)) (lf 12819226795) (lf 1712335) (lf 7986798647)) (node (node (lf 120407060603027) (lf 1695864) (lf 120407060603027) (lf 120407060603027)) (lf 4353710855362368126998) (lf 6510256157) (lf 3277079)) (node (lf 123708011454623) (lf 35738356211743) (lf 1892455) (lf 3277151))) (node (node (node (lf 253959) (lf 131951865233436) (lf 253959) (lf 253959)) (lf 10994736881380318601250) (lf 98530627489893313900199942) (lf 132507192090799)) (node (node (lf 47832447000599) (lf 12885549120) (lf 47832447000599) (lf 47832447000599)) (lf 35737416605713) (lf 123709085556881) (lf 69827243663423)) (node (node (lf 88521223348365) (lf 15033368672) (lf 88521223348365) (lf 88521223348365)) (lf 31339772715033) (lf 69825364451359) (lf 3309863)) (node (lf 3422855203) (lf 106115691405471) (lf 7584161895) (lf 11275395112)))) (node (node (node (node (lf 106663500726406) (lf 14362001415) (lf 106663500726406) (lf 106663500726406)) (lf 56628003282983) (lf 1581121) (lf 7315742819)) (node (node (lf 5435957257) (lf 102266124582956) (lf 5435957257) (lf 5435957257)) (lf 3984712917445207425036) (lf 12175328519692063703106) (lf 132507192107217)) (node (node (lf 18143619768329) (lf 15435874371) (lf 18143619768329) (lf 18143619768329)) (lf 132504104607917) (lf 531472590289027094) (lf 141304291655872)) (node (lf 10805829783) (lf 33539064487979) (lf 53332689952801) (lf 3326271))) (node (node (node (lf 1368199) (lf 102264782405656) (lf 1368199) (lf 1368199)) (lf 6715398561535624495238) (lf 141300197744801) (lf 925805)) (node (node (lf 1812111379) (lf 12214362166) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 630853) (lf 811091)) (node (node (lf 7969822190145161576596) (lf 17046683720) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 3959840787) (lf 745499) (lf 3326217)) (node (lf 35736342732817) (lf 4094124061) (lf 811043) (lf 3211601))) (node (node (node (lf 1155085) (lf 100066027552796) (lf 1155085) (lf 1155085)) (lf 828759099802173576) (lf 1614019) (lf 69826572574823)) (node (node (lf 10182981046450943836164) (lf 12482895930) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 16040583343) (lf 1712209) (lf 1007707)) (node (node (lf 981871590655615122) (lf 15033172052) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015777091735) (lf 5704884253) (lf 3244315)) (node (lf 106113677893777) (lf 34638576148527) (lf 61029808136231) (lf 3260783))) (node (node (node (lf 9961593105864873607174) (lf 100066832859176) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 102815948431523) (lf 1035941177349128326) (lf 140203773485287)) (node (node (lf 84023517438318590189256710) (lf 123158187999296) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 62126769446953) (lf 5839167571) (lf 572024230804963390)) (node (node (lf 87971467575436) (lf 139653412798566) (lf 87971467575436) (lf 87971467575436)) (lf 66524816023593) (lf 105785658223678075989245982) (lf 3309867)) (node (lf 6644129827) (lf 140200686117047) (lf 66528037642343) (lf 12214919222)))) (node (node (node (node (lf 1409392645) (lf 15435874311) (lf 1409392645) (lf 1409392645)) (lf 88858040197222780681601030) (lf 35738356228129) (lf 7449960491)) (node (node (lf 2951695242168969035784) (lf 11543314476) (lf 2951695242168969035784) (lf 2951695242168969035784)) (lf 97318390292621) (lf 1925325) (lf 1153054011731837104)) (node (node (lf 252215324504653832) (lf 983107) (lf 252215324504653832) (lf 252215324504653832)) (lf 132503030800529) (lf 999917878962077846) (lf 3195139)) (node (lf 14966579355) (lf 4501275802401721630746) (lf 141302345490649) (lf 3227973))) (node (node (node (lf 40133852209157) (lf 10201137176) (lf 40133852209157) (lf 40133852209157)) (lf 26940786663461) (lf 141300197630113) (lf 7584194605)) (node (node (lf 3025491222364862709779) (lf 13893025846) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 4228243495) (lf 14027432077) (lf 8523817079)) (node (node (lf 1269787) (lf 14362992726) (lf 1269787) (lf 1269787)) (lf 1499191) (lf 14899962010) (lf 3211535)) (node (lf 53330676293657) (lf 4094009373) (lf 7315677221) (lf 3227987))) (node (node (node (lf 112711552868493) (lf 13087506460) (lf 112711552868493) (lf 112711552868493)) (lf 828759099802173576) (lf 5704851525) (lf 61030076833839)) (node (node (lf 10537345173) (lf 123157785346106) (lf 10537345173) (lf 10537345173)) (lf 35737416622125) (lf 62128917192777) (lf 8523833403)) (node (node (lf 2214830107) (lf 17046683732) (lf 2214830107) (lf 2214830107)) (lf 104465954168982) (lf 1826911) (lf 3211553)) (node (lf 123705863905425) (lf 69823216705567) (lf 4353927054535982366758) (lf 3252619))) (node (node (node (lf 1695889) (lf 13087604776) (lf 1695889) (lf 1695889)) (lf 129205167022243) (lf 44535120437257) (lf 1974385)) (node (node (lf 100615985504407) (lf 139650862661696) (lf 100615985504407) (lf 100615985504407)) (lf 91882494582086001678942224) (lf 5839151123) (lf 140203773386943)) (node (lf 2214846491) (lf 12416639145) (lf 140202833862871) (lf 3309873)) (node (lf 24741763391523) (lf 105015911309471) (lf 8121098345) (lf 12886007872))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ca4bfc5ff1191 0xd3a4c0c5ff0be2 0x176a4c1c5150d76 0x97a4c2c21d0cb2) (w 0x76c2234987845e 0x7640e5808a9313 0x26361d182a89317 0x263e39e87e10ef5)) (q (w 0x2644c8c07705fe 0x2c397872c9327 0x13cc18f86a48e5b 0x265e36c86ea932b) (w 0x125c39187df0f59 0x1f420549998016 0x1c94391499b80f6 0x1cfa392c00b0e47))) (q (q (w 0x2c03b871f0fc6 0x98405586a6933b 0x13c130499f863e 0x268e1c484429343) (w 0x109a4d2c4f30b5d 0xb6c35349a7837e 0x26ae027825e9353 0x78c04549ad863e)) (q (w 0xc5c22349af839e 0x1dc39787469363 0xab23a3c7a70e5f 0x5241d349b380b6) (w 0x1cf43f08730936b 0x102a4dbc077009a 0x17aa4dcc53f033a 0x6d421649bb845e)))) (q (q (q (w 0x66c0628108937b 0xd840d0810a937f 0x1f8c3d549c186ba 0x1dc24b873f1387) (w 0x196632c8651138b 0x55a4e3c3db0ded 0xe3444849c9833e 0xe2c1c6887a9397)) (q (w 0x1dd63ec8774939b 0x1fec00b49cf8eb2 0x24ec04548d391a6 0x243400b49d1902a) (w 0x1dce3f18772921b 0x274e44c831d1159 0x274c187831311f5 0xc3c1c4825693a7))) (q (q (w 0x1d563f1875493ab 0xe9a4ebc4f70a15 0xc2404549d987e2 0x27761f9835a93b7) (w 0xb244efc1990115 0x278e113835a93c3 0x22a4f2c22b13b9 0xfdc38149e787de)) (q (w 0x16cc2f885c893d3 0x27b6113836093d7 0x1b4c4f7c6430dd5 0x27ce33a808a93e3) (w 0x9824fac40906bd 0xb3c04549f78626 0x27ee13b82a693f3 0xd7a4fec22b0115))))) (q (q (q (q (w 0xfec04549ff87d6 0x10041af4a0187f2 0x2816181808a9407 0xe9c1d5819913f1) (w 0x1bda503c19513f3 0xfb44f34a098aca 0x282e13b83aa93cf 0x1c12506c3db11fd)) (q (w 0x83c0fe4a0f8afe 0x100c202808a9423 0x188631083a09427 0x22a250ac36d0859) (w 0xff41d24a178776 0xcbc1e2839a9433 0x28763d584969437 0xe9a50cc2731431))) (q (q (w 0x22c50fc14907fe 0xf6c1a74a219432 0x16c5104a238d96 0x1abc35a86f6944b) (w 0x28a636f8398944f 0x1be637d86a90df1 0x1bee24280970901 0x1712515c4f70a29)) (q (w 0x10aa516c6150c36 0x1baa517c0950126 0x14f43844a318da6 0x139434a4a33874e) (w 0x28de3f1871e946b 0x125a51cc5b30b8d 0x22a38ec71d0f52 0x22a3d4c0ad0596)))) (q (q (q (w 0x179a51dc321061a 0x28fe3388a3d845e 0x22a520c60b10c1 0xf442124a438616) (w 0x291e0d48426948b 0x96a524c1a50115 0x18dc3754a4b8bc6 0x1d0c3ec8792949b)) (q (w 0x294603b83e9149f 0x932529c3eb074d 0x92252ac2190bfa 0x1baa52bc5f50432) (w 0xd4252cc5c70d62 0x265a52dc02d005e 0x8641a64a5d8c7e 0x4041b04a5f8d9e))) (q (q (w 0x183c26f848694c3 0x299635885c694c7 0x56a533c049023d 0x7ec1414a698336) (w 0xf5c1a64a6b859a 0x1cfc03b8a6d842a 0x1b14005871f0e42 0x1c8619780e701d6)) (q (w 0x1772537c0610559 0x1ca43d74a71841e 0x1ebe3e38729892e 0x9423e3c3af0849) (w 0x89c1ae4a73840a 0x4a6094825694eb 0x5ea53bc06102f5 0xe1c1af4a798192)))))) (q (q (q (q (q (w 0x25da53ec10114f7 0x1240914a7f8d82 0x2a0e080835e9503 0x142a542c45f13ad) (w 0x29a2543c5c90d6e 0x18042e64a69818a 0x4042914a8988be 0x2a362d985c49517)) (q (w 0x125a547c1b5084d 0x1b1446647ad8f5a 0x2a4e1d88a8e9523 0x17aa54ac10506c1) (w 0xd7a54bc20f08d6 0xddc2164a998786 0x47402187209537 0x8bc1ae47218246))) (q (q (w 0x1ed43f0873c953b 0x16cc2ec4a9f80ee 0x1cfe39f80769543 0x1da551c0ef0239) (w 0x22a17ec2fd131e 0xd3a4c7c315060a 0x2702552c0ef0da2 0x83c12749c1844e)) (q (w 0x2a3622f8a8c954f 0x265a554c20f06c1 0x39c4ce4aab8766 0x16ec4cc4aad81d6) (w 0x117c2854aaf8b72 0xd7c16989de9563 0x138424349df86c2 0x1ece3d9849689c3)))) (q (q (q (w 0x2792559c3890679 0x19c42f249e58706 0x1cd63ef8734956b 0x145a55bc0e7023d) (w 0x3bc08f4ab981c6 0x1e7e3ef879e9577 0x1c6e3f0871b0015 0x289455ec1d102f5)) (q (w 0x16c55e4abf9442 0x2b0636986f6957b 0x158627e85610a25 0x2b0e11686730bcd) (w 0x7f2562c14d02e9 0x9dc1524ac784ee 0x2b2e31382809593 0x1c02566c7fb0115))) (q (q (w 0x19c42f34acf8ce2 0x8b433d85e695a3 0x2b4e26f8694845b 0x22a56ac4f70a2d) (w 0x276a56bc4070812 0x17ec49849db8636 0x17e44464ad99102 0x297a56ccad90c22)) (q (w 0xfcc0454adb8786 0x1afc53f4add87ea 0x2b7e115835c94ff 0xd7c1ae80ff13f9) (w 0x1adc28385c893fb 0x22c18284468a0f 0xe3c2254ae19402 0x19b432386a295c7))))) (q (q (q (q (w 0x2b9e1f8844695cb 0x2b0441689e711cd 0x19243514ae98786 0x2bb602d817095d7) (w 0x2bbe36186c51185 0x1772548c6bf1521 0x1f643a145118a22 0xf9452780768e87)) (q (w 0x135c3278692949f 0x2bce33b870295e3 0x2bd603e807b0829 0x1d7639e87e10eb9) (w 0x1da57bc6051101 0x19c434f475d8eba 0x26d451d4af98e1a 0x15ac4e24afb87e2))) (q (q (w 0x29a409a4afd8ae2 0x2bee57d8ae695ff 0xe92580c66d0e05 0x23645664b0384f6) (w 0xd401b835a959b 0x2c1e080851e960b 0x2c2601a803706c9 0xa92585c10706bd)) (q (w 0x1f8c3ea4b0d8746 0x1eae24b86650f56 0x103620780850819 0x50c00587230ead) (w 0x1c8e13b83a4881f 0x1d5e18c83070115 0x160c2d7869b0e0d 0x2c3e2af86f68d37)))) (q (q (q (w 0x2782588c10506bd 0x193c2ed49e1815a 0x2c5613c82a69627 0x1a5432982f91389) (w 0x15f40d34b178d16 0x2c6610c824c8afb 0x2a58dc45f0909 0x270c3e5471f8e3e)) (q (w 0x1d324e1c573092e 0x1da51bc00b146e 0x1c4443547438e86 0x13dc0778514963b) (w 0x2c862d985da963f 0x186c3d54b238cae 0x297c1a686f5042a 0x19fc38889890786))) (q (q (w 0x1c1c57885ae9313 0x2bc6500870f0b06 0x2b2a4dfc035137d 0xcc02a4acb85a2) (w 0x11de22c847680ab 0x163223ac45908e9 0x115c234458d89a6 0x11a6269858e88af)) (q (w 0x19f211bc037046d 0xdc11c458f89aa 0x8ee01b823a8473 0x422086c0350219) (w 0xd40874109806a 0x42e01a810a821f 0x14227ac4cf09e9 0xcc02940518066))))))) (q (q (q (q (q (q (w 0x19f626a87a880a7 0x3da3d4c4010e11 0xb407c40f7805a 0x13ae26384ea81f3) (w 0x11ba273c4c709cd 0xc4238446f8062 0x11ce018847288e3 0x132025c02b0095)) (q (w 0x113c233404d8056 0x15d6265857488cf 0x15da2b9c4cb0ae5 0x133433445778996) (w 0x199626686648cd3 0x199a274c4c709d1 0x114c2804667899a 0x88601782208a03))) (q (q (w 0x88a10fc02f043d 0xcbc5114223805e 0x28e62f88a389447 0x26da4c2c6cf1309) (w 0x21c50349b78056 0x29761dd8a5c940f 0x2aba533c37b14cd 0x13343d54aaf88aa)) (q (w 0x2ab60168aac8f57 0x1c824fec38713f9 0x1c9c005472186e2 0x2e395800a8e4f) (w 0x1da395c74100ed 0x1d1403b473d8e7a 0x1d063c1833880ef 0x125a19cc7850671)))) (q (q (q (w 0x1f0428044978f62 0x14063df85008e8b 0x1cf23a9c7e10ea5 0x1f8c3c3473d8fc2) (w 0x1e163f1879c8f07 0x287238fc7e30e3d 0x1f8c3a047878fc6 0x1e763ef87a48e83)) (q (w 0x1d9a3a4c7df0e91 0x1f7c3b647678fbe 0x14063ef85008edb 0x1f5a3d2c7d90f75) (w 0x1f6439347b18fb2 0x1e863e887a08e4f 0x1da005c7d10015 0x1f4424b40778fa2))) (q (q (w 0x1cde3cc8736892f 0x1d2a39dc7990e75 0x1e643a8474b8f32 0x1d6e3cc875a8ea3) (w 0x1dc23b1c7990ec5 0x1e643bc47718f32 0x1e063cc87808ef3 0x1e5a3c7c7990f1d)) (q (w 0x126c00b47978f32 0x129e25380168937 0x5a226c44d002d 0x129400b445988b2) (w 0x1e664018016894b 0x5a3ddc907002d 0x240c00b47bf9212 0x1f4644e80168f83))))) (q (q (q (q (w 0x5a3ebc87f002d 0x217c00b47d9924a 0x1f8648c80168fbf 0x5a3f1c911002d) (w 0x22e400b480391d6 0x21fe490801690bf 0x5a41ec83d002d 0x247400b489d922a)) (q (w 0x4e00984aa802f 0x12aa00ac0150955 0x114423744ab900e 0x11c6228847088df) (w 0x11ba239c45108e5 0x1324238446f8992 0x11ce264847288e3 0x11da3dfc8110f7d))) (q (q (w 0x134423a447789a2 0x1136402844c88eb 0x1e6222cc03908b1 0x203c3dd47998052) (w 0x12ae40884aa8f77 0x1f423e0c80b0f81 0x1fbc3eb47d18fe6 0x1f6641687d88faf)) (q (w 0x1f823efc7eb0fbd 0x20643f147e19042 0x1fae40a890c8fc7 0x217a3f9c7ff1005) (w 0x20a443f48038fee 0x20f63f3883c900f 0x5a42fc81d1139 0x1b4458f4017904a)))) (q (q (q (w 0x22760408a0690ff 0x1fca45cc70d15f5 0x1efc04548eb8026 0x1faa481c27304ee) (w 0x55425249078026 0x22c0a483a89213 0x18dc447490d93ce 0x24562db86bc9223)) (q (w 0x1eb43a285b50d79 0x3bc07387250e4e 0xc1418a890c8e4f 0x246620083a48e8b) (w 0x24760a483ff0751 0x1afc53f82330fb1 0xeb620083ac9243 0x111a492cb030025))) (q (q (w 0xab2503c3170e22 0xe3c2204a1d8c96 0x3fc1af4afb861e 0xfac1c28441131e) (w 0x2c9639787d2963f 0x61429885730132 0x2c9e5608427084a 0x2ca6173862f1389)) (q (w 0x2cae279870b0b61 0x244c4a0881b1339 0x2cbe02d82a4965b 0x43e0cd80c5021d) (w 0xd32598c6071115 0x81c1284b338d96 0xda41b58830966b 0x2ce61788694966f)))))) (q (q (q (q (q (w 0x1d1e264874708e5 0x2cee10881ff0499 0x2ab259ec2ed0d29 0x4c4034b3f8422) (w 0x1f3c2b94b41802a 0x2cfe10a8b3e9687 0x298a483c015120d 0x4c3ef4a638092)) (q (w 0x4c4694b45802a 0x1de41354b47802a 0x288c59f834c9693 0xf6c365832f06de) (w 0x1f1e17487c69697 0x1bd45a6c64f0bcd 0x4c00a87d0969f 0x5dc06e815a96a3))) (q (q (w 0x11ac28f4b5382f6 0x2d5e3048b1a96ab 0x19925acc4db1389 0x187c5adc0770fb6) (w 0x1b7c37a83a1057a 0x2d7e31d8a8896bb 0x273e0a189cf04d5 0x201a5b0c87f11b9)) (q (w 0x32419e4b6381ba 0x1b2c10a834c96cb 0x23c400a88ea96cf 0x13ec07380be91d7) (w 0x2dae01e824c96d3 0x48c08e80431559 0x183c1284b6d86de 0x6f40914b6f8092)))) (q (q (q (w 0x50c1d04b718086 0x1d0c3bb875904d6 0x117c5434b7380ee 0x17725bbc60916eb) (w 0x8642fa8b798b66 0x1e742384b7b8d9e 0x1bd25bfc72b16fb 0x28225c0c6c70cae)) (q (w 0x194c3c34a098d92 0x2e1626b85ae9707 0x15062a0854b0f65 0x2e025c3c45f0b91) (w 0xb4c11c4b898dbe 0x2e3602488ec9717 0x22fc00a80131005 0x6fc0da886a971f))) (q (q (w 0x2e4e22f84889723 0xd840d080c10215 0x81c2e34b9586ba 0xb4015811e972f) (w 0x2e6e07183649733 0xfd44c74b9d841e 0x14525cfc44b088a 0x193c3814ba18abe)) (q (w 0x2e961e58a929747 0x2e9e042807b0655 0x1bda5d4c6c912cd 0x18b43464bab87be) (w 0x16d42e34bad8ca6 0x1b1c379462d8c5a 0xf0c2204baf8cae 0x2ece1fa8a3a9763))))) (q (q (q (q (w 0x2ed600a80130fad 0x2ed25dbc3c5084d 0x118c3c34bb5910a 0x2eee31685cd1773) (w 0x2ef635e85c10a15 0x804104871f09f6 0x18b45dc8a86977f 0x119438f4bb9977e)) (q (w 0xcd419b8bc18a16 0x1bd25dccbb90d76 0x2f0e36f83dd0cb6 0x1a5434684db1705) (w 0x16dc28386bc9707 0x15a45d545078402 0xcd42834bc58dbe 0xbe4272809e8a0f))) (q (q (w 0x115435e4bc78086 0x132c3794bc988a6 0x2ec2074bcb899a 0x2f3e3ae81c4979b) (w 0x2f460c181850ded 0x2eae36f818f1755 0x3e25e6c53b1799 0x28de27b84fb146e)) (q (w 0x4725e3c1bd178d 0x10aa5e9c1ad031e 0x4725eac2f50376 0x2f5e36f8bd11756) (w 0x10925ecc7cb0ae5 0x109a5edc2e3078e 0x9225eec1ad0792 0x113c2854bdf85b6)))) (q (q (q (w 0x14c42b94be188a6 0xf6c55286f717c7 0x297c5ae4be58dbe 0x2d7636f8bcb07b6) (w 0x1dac3e58be50445 0x2f9e38f876a97cb 0x1c925f4c4b70a15 0x132c2cd4beb866a)) (q (w 0xcd448a4bed898e 0x2fbe3d9872d122b 0x922310c6210d79 0x1a4c34a82c10b86) (w 0x170c3464bf185ca 0xb9415f82c30492 0x2fd617b842a97e7 0x1a4a5fbc4e70d29))) (q (q (w 0x4825fcc4c7099a 0x17725fdc02d0056 0xcbc45b4bfd8b76 0x1241264bc99792) (w 0x300630f83a097ff 0x1c9439f86550f59 0x37441e4c038e3e 0x92400d824e980b)) (q (w 0x301e53780148037 0x30261d881b9084d 0x1a545c184e50e7d 0x10c0dd81229707) (w 0x303654088d49817 0x234a607c18d0239 0x8042e34c1181ba 0xf8c1f0873e9827)))))))) (q (q (q (q (q (q (q (w 0x15a40d78192982b 0x305e60a8aad0e7e 0xd7a60cc1bf0859 0x307628a8c1b81c6) (w 0x176a60fc6c31455 0xb041244c21841e 0x1b7c1ee82dd0dea 0x10c0d981229847)) (q (w 0x309e27685ae984b 0x241a614c2eb04a1 0xdf446049079276 0x30ae1e183db0882) (w 0x18a2616c275054d 0x2a7c2734c2f8c9e 0x1a3434a82c1153f 0x30ce19b87249863))) (q (q (w 0xd7a61ac0cd0a15 0x30e61be8c3787ee 0x30ee1be83f706b9 0x47261ec7d50cd1) (w 0x1e1a61fc0cd01ca 0x18e63168bbb0c72 0x1c92620c3d9069d 0x310e06680d50a0e)) (q (w 0x1a325cecb9d049d 0x1842614c458caa 0x8046198bbe8987 0x311e111824e977f) (w 0xe6a624c37d0679 0x1afc5eb4c4b865e 0x9440f5824e989b 0x1b8c5f487b2989f)))) (q (q (q (w 0x942371c6b30dc2 0x1c1a628c03d0412 0x314e2bf89a515ae 0x15ec045805b16a5) (w 0x1245c94c558b06 0x31665ce812098af 0x2b8262dc37d0889 0x12a450e4ae195e2)) (q (w 0x1ec02d8b53093a 0x2bc62bf852a943b 0xd3a62dc3f718b5 0x2cfc1a74c5d865e) (w 0x8441244c5f869a 0x1a6c51d4c6183fe 0xf4539469b888e 0x318e630872514e7))) (q (q (w 0xdf42258bb30889 0x31965f489989767 0x1762633c9b315b9 0x226c4e24c698ca2) (w 0x2712635c8a10fe2 0x2932636cb9917c2 0x31c61d98c6f8db2 0x1e1c07286550e79)) (q (w 0x1ee43db87b50e4a 0x39634a868d09ce 0x1adc4e28c3f17dd 0x9142e3862d0d56) (w 0xf402180e505ca 0xdec540811d0246 0x1d7c32a878698e7 0x2fa63ac1c5179e))))) (q (q (q (q (w 0x1ee4392833709f6 0x8c413881fc98ef 0x139c01e8c7698f3 0x6040bf8a67023e) (w 0x1a54346809b18ea 0x16dc6094c7586f6 0x2fec5f08c729827 0x2662639c37b1826)) (q (w 0x171422a8c778b6a 0x31cc06680d50a12 0x31ce1bd8c1317f6 0x31ee26384cd0d15) (w 0x15342a2855518e6 0xd32639c6d90c6e 0x2fba63ec21107b6 0x1ae435586b7017e))) (q (q (w 0xf412285c70c5a 0x2f3c0c0817f023e 0x2f8463a82e505f2 0x31d61bd8c131732) (w 0xe8252dca5b0fe9 0x139a63fc18d030e 0x22ea640c69516de 0x1c3c4624c838d8a)) (q (w 0x1a52642c6c51522 0x322617c8c878136 0x322e639854518e9 0x1b642aa88ef0c6e) (w 0x323e63a8c72991b 0x1b642aa8c7b1915 0x1712645c3b70c6e 0x1ff46098c7798ee)))) (q (q (q (w 0x1bc0e24c9191d2 0x16d43d987630e5a 0x322460985c508aa 0x31ec2a2850918e6) (w 0x354066854d0aaa 0x325602484869927 0x153464586371925 0x37442f4c8b876e)) (q (w 0xf5c4e24c9390d6 0x10c01e8c5f07b2 0x32660c3839a992f 0x293264dc3490735) (w 0x2302645c6d91916 0x47439080e31872 0xdec49c890b1026 0x2ec1f383a09873))) (q (q (w 0xcdc08f879501ce 0x187c601824500ee 0x1664345869517e2 0x8242e28c39035e) (w 0x242c409862d0b6a 0x2dc437688f31272 0x30e21f3c37b1826 0x1e561bd8123007a)) (q (w 0x16644e282e50d29 0xf9c3ca8bf1835e 0x2dc460985510a86 0xdec36c85910e26) (w 0x24e448588130cfe 0x1bd261cc63711e6 0x16d43298623072a 0x2ec54c83a0993b)))))) (q (q (q (q (q (w 0x1c7c1be826b066e 0x1c8439f88c10ee6 0x48c071803d0086 0x242c409837b023a) (w 0x32245e74c9f9272 0x204c1bd8c4d193e 0x1afc5e188f31272 0x1ebe3d7855c9943)) (q (w 0x328e2208b0b131d 0xf0c1ed88c106fa 0x3282652c8151276 0x257c35f8c13193a) (w 0x18dc61c89570e1e 0xed41db88f30db2 0x47c12183509873 0x32a632986f4994f))) (q (q (w 0x150c64b8bf10245 0x1b141978b710aa2 0x8541274bf186f6 0x325c4e28cab85ca) (w 0x1242424cad865e 0x9c432582a6995f 0x53c0a587eb0116 0x32c640a893b120e)) (q (w 0x32ce0d780eb0241 0x184c64bcc97195a 0x150c362832f1962 0x10ec1be88c10aa2) (w 0x19fc1bd833d178e 0x15c49c890b1026 0x1a3221dc06100b6 0x184c3298cb105b6)))) (q (q (q (w 0xbe404f4cad8cfe 0x14c43d78b730962 0x4545d580e70dee 0x2f0c1978a2307b6) (w 0x44c1a68211196b 0x1afc6568a2307b6 0x10ec4ab870f12be 0x242c409837b0db2)) (q (w 0x18402d80571272 0x32462488c1065e 0x5d431b88a510ce 0x219c61c80c902f6) (w 0x293447983b5076e 0x10ee36c8c711916 0x30e635f83cb0de9 0x252461c870b12a1))) (q (q (w 0x10b2645c4cd1282 0x32de17a8cad8376 0x32e640d89131389 0x32ee411891b1389) (w 0x32f641589231389 0x271459384510a2d 0x200428b89c2997f 0x1bdc0898cbf0062)) (q (w 0x32f435f83cb084e 0x141465c8cbb0e16 0x2f746458cb718da 0x153425c85450c62) (w 0x1b641d98bdb0dd6 0x2efc2e349c386f6 0x1cac091803d0b6a 0x2efe1bd8bcf0e7e))))) (q (q (q (q (w 0x322e1ee86610de9 0xdec62686bf177e 0x1dac32e8222977f 0xcdc1cb871f0c46) (w 0x171428186bd065e 0x330612785b518a2 0x10c0918099189e 0x23a44778bbf1987)) (q (w 0xdec35f8c8b0ffa 0x3542848c90998b 0x2fba648c8ef019a 0xf42b984f701d2) (w 0xf7408e81230dee 0x313435f8c6d038a 0x1f2c3d9876306f6 0x16cc5f24cc78f0e))) (q (q (w 0x1c9419b84fb0d7a 0x264627824f18a2 0x331c03580430246 0x33143c387ad17cb) (w 0x1afc6488cc5989a 0x155447b870b11fe 0xdec36c854d0a8a 0x1ff447488ef11f6)) (q (w 0x117c4764cc9876e 0x33263748cc89997 0xdec5f2cc4d17c9 0x31363d687870d7e) (w 0xe7c1cc81890285 0x1cb419a86bd03ee 0x313406680d50a0a 0x1afc31887b30eb6)))) (q (q (q (w 0x151447b870b11fe 0x1bac2ac854d0972 0x23bc47487fd1992 0x62636c89c311f6) (w 0x1afc5df8c8b1985 0x25b4386897103ef 0x2e642498491082e 0x7dc4bd49c386f6)) (q (w 0x2e644e187110e1e 0x124c248841706f6 0xcbc1ed862083ef 0x25c464288c51387) (w 0x5d43868c49027e 0x2322642c86b12da 0x1afc624813f1386 0x1c3c437897b02ea))) (q (q (w 0x3242828c850e22 0x1afc5f241f783ee 0x1eb438689711387 0x105c4a0896d0f0e) (w 0x2f961bd8be11732 0x25ec3c389c30f59 0x2f94388870f1292 0x105c1bd8b9917c2)) (q (w 0x1eb460987249387 0x2f9640d89411226 0x2322642c2110699 0x1cb4624833518fa) (w 0x25244bd87b30d7e 0x1c4438788231236 0x32406680d517ca 0x15142aa81f71386))))))) (q (q (q (q (q (q (w 0x1b6437583b70a9a 0x312454841f786f6 0x31f63bf830097cb 0x1bd2661c3db0741) (w 0x2f942834cc987b6 0x25b43d9870f0e5a 0x324411891b1292 0x1ecc283872c999b)) (q (w 0x206c4a0891317ca 0x32466687110e1a 0x270e4e180cd01aa 0x270a58ecb1d10dd) (w 0x153425c85450c62 0x1b640c481f70ab2 0x7de31886ea8313 0x270e47983b30db2))) (q (q (w 0x257c35f83cb1581 0x150c29889570e16 0x1cbc25c89c30f66 0x2f6c5ee8cb70dd6) (w 0x204c36c88f30766 0x270e1bd89391216 0xcdc53380bd0d79 0x1714628871f08ce)) (q (w 0xc041bd8c130b6a 0x1cf439f877f0f36 0x204c1bd8b7100ee 0x2f1420b89391216) (w 0x1bd2666c6bf1916 0x230419783db1802 0x3240ba8c49027e 0x300643386bf199a)))) (q (q (q (w 0x333609180491255 0x1cbc1ee86f70b2a 0x2f1449c881316e2 0x1ac108826a999f) (w 0xf6c5ae834d0742 0x312409f88c1065e 0x1de466780c902ea 0x150c4338c010f66)) (q (w 0x1bac1da83b70aa2 0x242c409837b0db2 0x2d7635f8bc51272 0x1bd42b28ca512a9) (w 0xcbc52f4c018de6 0x185460088a4994b 0x2302600c6d90c6a 0x5d4624813f1896))) (q (q (w 0xc5c6678c2b0192 0x81461983989857 0xf74611826503fe 0x2d401180d684cb) (w 0x6f4175812104a2 0x994397804316e2 0x1eb43a58c2b114a 0x150c4338c010f66)) (q (w 0x2d7437484b90aa6 0x255c4af86bf178a 0x256c4e187110e1a 0x624409890b1272) (w 0x6261bd86d90876 0x2712132cc711071 0x109430a8bd105ea 0x1afc1e58c39084e))))) (q (q (q (q (w 0x994426870b10a2 0x153425c85451092 0x20ec36c8bdb0dd6 0xecc1bb88410fca) (w 0x1afc64e443b9072 0x212438788511387 0x300636c862f0a9a 0xcdc1ef81410741)) (q (w 0x25c2e082508283 0x50458b873f013a 0x13ec135850b0d7a 0x1de43c38005066e) (w 0x151435f8bc30f66 0x932611c6d90aaa 0x1aec2858027003a 0x288c0c582230742))) (q (q (w 0xf7c5d586f71712 0x138c41f43df9786 0x1f9441d8b170e7e 0x308c39683df1082) (w 0x9ac3b887870fca 0x1ecc3bc86bf1786 0x20ec36c85550a8a 0xcbc66143df9082)) (q (w 0x4fc62488351847 0x9ac1ef80c902ea 0x214435f8bc31826 0x21243d9870f0ef2) (w 0x210441d854d0a8a 0x20bc1da86d90aaa 0x293431b8c01076e 0x153442443df8db2)))) (q (q (q (w 0xf7e1ef884d0e22 0x195c2e082230495 0x271404e80970d1a 0x50428586bd162e) (w 0x1dc45e1833709f6 0x82454341418f66 0x30ae39685c188ca 0x1ecc5a487b30282)) (q (w 0x214460086bf1786 0x2124388870f109a 0x1b642a685450aaa 0xed442087e51076) (w 0x319c220414186e2 0x18dc42683171693 0x30140f481410c56 0x20cc4178c490192))) (q (q (w 0x210c3f383b5076e 0xf7c1b8883506ce 0x1c4431b884c8283 0x504375854d1092) (w 0x624422843b0db2 0x142c0c08a368283 0xdec22f8a671502 0x1e1c32a872e8313)) (q (w 0x4743db87bd035a 0x302c0c480e509ce 0xbdc628868d0d2a 0x1eca072c37b1826) (w 0x334284872d145a 0x1a346288c1301ca 0x179a072c37b05ee 0xcfc07243df8466)))))) (q (q (q (q (q (w 0x164446b88d10ff2 0xd4a21dc837119e 0x2db408f841d0482 0x302c3168655155a) (w 0x39c53384e68cab 0x1ecc3c3872d0f6e 0x31443628c0b0caa 0x304c5b2837b05ee)) (q (w 0xe4417b868d0d2a 0x15542a2843b1166 0x20dc46b88d10ff2 0x233c33f87190b22) (w 0x6b416189c48877 0x109436a86d70aaa 0x195665b86eb085a 0x1fe417b868d0876))) (q (q (w 0x20dc1bd88d711a2 0x53c5a3443b919e 0x5ec0ba806111a6 0x30fa51bc8d91822) (w 0x62446a4c01835a 0xcfc46887f90b82 0x142463b4c339826 0x304c61980cd01aa)) (q (w 0x30ce46b88d10ff2 0x1cb439f86610f65 0x2f4c62f83330e3e 0x2d94633c3d10b82) (w 0xf445ea86f70dea 0x1afc61988b30722 0x155446f870b11ce 0x23443fc854d0a8a)))) (q (q (q (w 0x10ec47188cf11ae 0x1b9c41b837b1826 0x237a63bc14111b6 0x28c4473854d0e16) (w 0x236c21d88e318ee 0xe4419e443b8282 0x3276374843a98ef 0x333e17183d30849)) (q (w 0x27140d683d5084d 0x239c669cccf19a3 0x15342a288df0e16 0x32dc46b88d10ff2) (w 0x18dc318864111c6 0x20dc46d8c9d06f6 0x10ee21d8141119e 0x194c17282690c45))) (q (q (w 0x1ca464ec5b5175a 0x33561e0878b0eea 0x9443db80431901 0x335417682071776) (w 0x155446f870f11ce 0x15642a686e70a8a 0x304c20b88d711a2 0x153446f4bbb86f6)) (q (w 0x237a66ac7111903 0x28c4473854d0e1e 0x2eee66a88e31776 0x335e5e880eb0239) (w 0x2eea66cc349049d 0x33544714bbb8c6e 0x20dc46d843b1776 0xedc64641418282))))) (q (q (q (q (w 0x15542a28c910a9a 0x10ee36c86eb0766 0x160c475806116a5 0x11ac2924bbb8af6) (w 0x124533848701c6 0x16b426b852b11da 0x31525ddcbbb0b5e 0x32362d78ae5060e)) (q (w 0x323426b8c5711d9 0x2eee3ff88f11776 0x2eec47f86bf1989 0x23dc648843b11f6) (w 0x23a43fe889910b6 0x15342a2855511de 0x1bac1d983b5076e 0x10ee1bd86d90282))) (q (q (w 0x15344a086311971 0x48a646c5550a8a 0x117c4934c918842 0x15fc5674cc58a16) (w 0x13dc2ec893d128a 0x133426486ad0d6e 0x33563388c52959f 0x31b44a48acf1989)) (q (w 0x10841ce4acf86f6 0x2fec3bc824f04d6 0x1ecc015802f0006 0x19d462a4003938a) (w 0xe4456b87050e06 0x33160bd805b067a 0x4fc0018905100a 0x21744e24cdb82ea)))) (q (q (q (w 0x32ec66d8cdd8fd2 0x2524662886299b7 0x32466d84c5101e 0x18dc36c8631159e) (w 0x32342aa85450ab2 0x1ba465b8bdb17ba 0x18c46354acf86f6 0x2f7456785550a8a)) (q (w 0x1ba41bd8cb717b6 0x1eb42db8724959f 0x2eec0648cc4991b 0x23ec42d88f71132) (w 0x50456788f10ffe 0x15342ac843b0c6e 0xc4008cbe959f 0x5d4213813f0226))) (q (q (w 0x32428286bf0796 0x1b6466e8c6d197a 0x15542a2854d0ab2 0xdec5ee8bdb196e) (w 0x133461c89508007 0x1ba431880029777 0x3132001c6d91776 0x1afc31887ad1886)) (q (w 0x23bc47487fd11fe 0x10ec36c8acf0006 0x15542a2854d0ab2 0x2b3e06e87ba8007) (w 0xe21d86430005 0x171221dc66d0e01 0x31cc2da8c750a12 0x15142a686eb076e))))))))) (q (q (q (q (q (q (q (q (w 0x2eee63d86d90aaa 0x2eea61cc2e51889 0x1adc2ee4bbb882e 0x1bac1db8c8e9887) (w 0x1b642aa85450a9a 0xdf452d4c4598f6 0x115419e87b30e5a 0x304c2e286b90d56)) (q (w 0x2f2436288b698e7 0x14246394c759892 0x311406480cd01aa 0x151420b8c7b1776) (w 0x25ea5ddc37b0aaa 0x316c22588b1062e 0x323e45d8c4586fa 0x311464186bd065e))) (q (q (w 0x48c04c8cc0997f 0x1afc5df8c8b0086 0x1714281845f197e 0x124420b8c130b6a) (w 0x124e1bd8b990926 0xdec53381811501 0xcbc0758c40977f 0xdec5df8c8f1883)) (q (w 0x322e1eb8c5e977f 0x29b2660c9a51401 0x16d42e24a6d865e 0x124e249850919b7) (w 0x1afc3628189197d 0xdec5cc86ab0d5a 0x6246474cbf97c2 0x6265f0837b1732)))) (q (q (q (w 0x322e19780751915 0xfe45008c551349 0x218c4a88c8f940e 0x131440789411292) (w 0x6246458c6d18d6 0x2efe5f0837b177e 0x105c5df8bcb198d 0x170465f8be11732)) (q (w 0x2ef41284bbf86f6 0x1c9404c833709f6 0x1b402187ad0246 0x304c2e08cbf177e) (w 0x2ef61bd8be11732 0x131c2648481124d 0xadc3d54c7398e6 0x3542848c729917))) (q (q (w 0x124c5de80c9019a 0x15342a285551776 0x1b6437583b5076e 0x5fc1cd449386f6) (w 0x316c6578c829777 0x1b0c3608be508e6 0x140c6418bee977b 0x141008a8716ee)) (q (w 0x10c55b400597c2 0x145df81890e4a 0x105c62687ad188a 0xdec2e08be11732) (w 0xf0c3628c84800b 0x2efc50388bd066a 0x25044a488a11766 0x14262806d101e))))) (q (q (q (q (w 0xdec36c854d0a8a 0x124c32186410c62 0x1bc0e28bfa800b 0x2ef4283872500ce) (w 0x1e1c3d687a30ebe 0x354066841706f6 0x312a0c4c0c918ea 0x281c45e813f0786)) (q (w 0x22844a08bb302ea 0x1314407894910c6 0x15342a285090312 0x190431886d90dd2) (w 0x22ea0c4c0c90c86 0xadc124450788be 0x6240024b778582 0x1af2002c5590926))) (q (q (w 0x2ef619b818989f6 0xc24986370009 0x33544ac40038282 0x1b044af89551182) (w 0x24ec35f86c30d8a 0x32446284005902a 0xe7c19b8725007a 0x1722249c26b073a)) (q (w 0xcdc06b80250046 0x9ac249839f0d72 0x14dc4ab8005122a 0x27142a485430a66) (w 0xdec36c86310c86 0x1d2425c83b31216 0x24e403b87770e56 0x3743f544939026)))) (q (q (q (w 0x1b6424986ea8e93 0x256c5ee8cb717b6 0x31c41bd88f30766 0x124e001814111e6) (w 0xf9e1f389c312bd 0x2fc24e1c37d173d 0x204c2a1855107ce 0x1b6437589391216)) (q (w 0x7140c1834e87cf 0x1c8439387631912 0x18b42ae82090f92 0xcbc3628495091a) (w 0x2f3a393c37b1826 0x1d8e1728ca701d6 0x1d8c57083151439 0x32844af87951912))) (q (q (w 0x204c1f389570e4e 0x19fc20b89391216 0xcbc36283b710ce 0xed445289c31182) (w 0x24ec40a86d90dd6 0x263a1f3c37b1826 0x24ec4838cb10296 0x2f1c64b4727902a)) (q (w 0x1d8e19785430aa2 0xd3c4af81131969 0x242c40983c31402 0xcbc49c88151276) (w 0x1a540cf8b848f2b 0x1e5422382db131e 0x1c9c309876312ae 0x5d402b805b00c2)))))) (q (q (q (q (q (w 0x304c1f380c902f6 0x19fc49c890b1026 0x230436283b710ce 0x1bac1da88a51386) (w 0x24ec40a837b0db2 0x18860a1862087cf 0x1cac3a185010eb2 0x10c64481228e4f)) (q (w 0xf9e31b83e68ec7 0x2dc42a887271389 0x1882393c6d90a86 0x1f143e185010ea6) (w 0x123624a848d0aba 0x15cc33287b10f9d 0x1bdc37a855d8a62 0x2f3c0468a0112be))) (q (q (w 0x1b64393848d193e 0x24ec485881306f6 0xf0c20b8939102a 0x1bd4246855c8e4f) (w 0x28044af8b5d0dee 0x1c9c064817b00b6 0x297c0738211042a 0xf0c552834f069a)) (q (w 0x1b141978c41088e 0x229443388c1062e 0x1bac1da83b71766 0x256c40a893b0db2) (w 0xf0c4d8448d86f6 0x186431a8399114a 0x150c4e2855d8db2 0x242c40986e90972)))) (q (q (q (w 0xcbc6208a6d1272 0x24ec5d988c10d8a 0x12341bd895b102a 0x1d4e2a988668e4f) (w 0x1e561bd8b710e4d 0x33344e28549179d 0x310449c890b1026 0x326c12747b194da)) (q (w 0x48c3d780990a6e 0x1ec40218c25023e 0x1b6437484b90aba 0xcbc20b89391216) (w 0x24ec1bd8bb31182 0x255c002895b102a 0x16246895b0f2a 0xe6c01183490499))) (q (q (w 0x1d2c073813f01ae 0x219c3d9812102ea 0x154c2a18043037a 0x24e448586d90e4e) (w 0x157425c80050192 0x2ecc460832f0dd2 0xdec24688151276 0x1a6c4af40d792b6)) (q (w 0x205449d83c307b6 0x5840ba88668abb 0x255c2ae839b027e 0x123436c86e901ae) (w 0x230419780050192 0x205449d895b1766 0x1dcc3ea8664800b 0x124c1f3800481af))))) (q (q (q (q (w 0x109a001c1410006 0x27ca002c3c91776 0x307c4238c53020e 0x210c3f3836501c6) (w 0x5841e2883482c3 0x93c4288575041e 0x109404983c30796 0x271404682f5085a)) (q (w 0x21241bb8bdb0fca 0x210441d87870f96 0x9ac0bf839c82c3 0x143e38427066a) (w 0x1ecc3bc81610792 0xddc5ed88411076 0x1bac132884d0c62 0x1b642aa85450a9a))) (q (q (w 0x58642288390766 0x214416d831515c1 0x1f9c1e183db088e 0x2ec0a1417f9086) (w 0x20ec5dc873e84cb 0x2e121cec8410fca 0x2144423868b0afe 0x31fc5d580f50c3e)) (q (w 0x2d431043e7865e 0x1d0c1ce87590a0a 0x21421cec8410fca 0xbe43468ae10ca6) (w 0xcbc1f3839d011a 0x1f9c4e1883502fe 0x31fc132439d9086 0x1d6c3bc826b0742)))) (q (q (q (w 0x5fc1a7839d0f66 0x304c2a685451092 0xcbc1db88411076 0xdc4362855514da) (w 0xed441989c3106a 0x18dc36c88430fce 0x15cc3a887d282ff 0x1af45de84f701ee)) (q (w 0x214437b89891756 0x15142aa8849191e 0x210441d86d90a9a 0xc5c22383c3069e) (w 0x20d419786c506e2 0x213442187e71386 0xedc419882f02fe 0x281a0bfc845076a))) (q (q (w 0x18d41cc88330786 0x2142132c6d90c32 0x1f9c1e183db0d36 0x61c0a1439d9086) (w 0xe741cd834f0176 0xcbc13287b30eb6 0x2ecc41a86c506e2 0x15342a285551092)) (q (w 0x31bc42685590dd6 0x21143f386d902fe 0x58442188411076 0x2802001c1410006) (w 0x586222844b062a 0x5fe46f8af111cd 0x1afc37b83d101c9 0x16bc2d8855f02fe))))))) (q (q (q (q (q (q (w 0x15542a6854511be 0x235c46887f90282 0x233c17b869509ae 0x1b9c001883711b6) (w 0x8c41b240e58c6e 0x160c62a810b080e 0x4446c87fb0afe 0x269456b870482ff)) (q (w 0x5fe46c87fb02fe 0x9962af857f16c1 0x336c1cec45f11a9 0x12362af8ac087cf) (w 0xf9e00183e711b5 0x19b402d8ad70e05 0x5fc6088a3702f6 0x33120bfc8d90ff6))) (q (q (w 0x124e46c87fb1822 0x30042aec14516d1 0x7a461546218666 0x124c66280c90c42) (w 0x1fec0a0817f1166 0x236c46887f911b2 0x2164467883706f6 0x1cb20bfc75b0006)) (q (w 0x1bd463380cd01aa 0x22cc1e88bd51582 0x239c35f8c131866 0x15541f387b302fe) (w 0x235c46887f90a8a 0x236c1bd8897119e 0x237c3748003106e 0xeec1de88db0a9a)))) (q (q (q (w 0xc07288e3119e 0xccc35e40e58dce 0x336c10485030e4a 0x28dc0f485b50c5a) (w 0x1fe42a284970c26 0x1b142aa88d711a2 0xf043c4878d0c6e 0x21621f3c28502ba)) (q (w 0xf9e1f384938ab2 0x1242868473090d 0x16b446a84d70a56 0x1bd42af865d0b5e) (w 0x1ca464788e71582 0x15342a2855511be 0x20dc46d88d711a2 0x1fec4e188b30d8a))) (q (q (w 0xc5c22383c311b2 0x1c9e02d817a8c43 0x1e243c5879d0c41 0x238c142815d0782) (w 0x1fec4e188b307ce 0x124c46d841711b2 0x2d8445943e791b6 0x124e2af8c5b0afe)) (q (w 0x305463180cd0ec5 0xf0c222837d1166 0x194c56087870f5a 0x157c24988e70d7e) (w 0x151426b88df0b5e 0xbb434a868d0a9a 0x23443fc85550c7e 0x2e5a310c37b11ae))))) (q (q (q (q (w 0x330434d474b8b6a 0x1d8e46c87fb0926 0x16062af858116c1 0x2d1c071814b0af9) (w 0x16bc46a84ed14ce 0x1fec2238a3b0b02 0x11ac243457d91b2 0x235426b85e50092)) (q (w 0x193c32e85af11c2 0x20dc37b86f50abe 0x12fc0a58b468ef3 0x16040bd81750b5e) (w 0x111c2be8a3b0192 0x1d8c47387790786 0x1b14309854d11be 0x18844718bb31166))) (q (q (w 0x1fec46c88db106e 0x335c2ae872c8afb 0x173435c850908ca 0x239c60982070b8e) (w 0x1ca43d987630eb2 0x15342a2855511be 0xdec46b88d10ff2 0x238c5d988b30d8a)) (q (w 0x15763fd88d90c42 0xa44128804911a9 0x21642be855d051e 0x236c1f38897077e) (w 0x394373883706f6 0x334a072c0030282 0x2934471428f996e 0x1ecc14788e702fe)))) (q (q (q (w 0x235c46887f90c62 0x15542a286eb119e 0x3942a688df0ab2 0xc46d883706f6) (w 0xf9e3218896851f 0xc07286eb051e 0xbdc32a868c851f 0x15f615d82988abb)) (q (w 0x29cc0d68059138a 0x225c174842d084a 0x1ce42ae88e302fe 0x155446f871d0f66) (w 0x23443fc85590a9a 0x236c4678cb711ae 0x1b5441b837b01ca 0xa3c36988e70dae))) (q (q (w 0x5fe14786e50006 0xb943838adb0cd1 0x135c34586950c9e 0x124c3ed88e30b5e) (w 0x237c24b88b30ec6 0x239c2a6855518b6 0x28c435a86d50dae 0xa3e46b88d10dd6)) (q (w 0x16bc46a84d718ad 0x239c1e186f70abe 0x29344718763140e 0x1b1446d854d11be) (w 0x23643fd89c31166 0x236c1bd828f0dca 0xdec46d828f07ce 0x20dc0a080e502fe)))))) (q (q (q (q (q (w 0x3743f040038006 0x181c00140e590da 0x5064a08cb88007 0x1eca0bfc3c30e0d) (w 0xf5c395428f8a8a 0xf6c52f43e787b2 0x136c32c4493865e 0x160634a868d09ca)) (q (w 0x22d2310c61b0d79 0x26f232ac36f06ea 0x6d4540465985ee 0x1eca3b1c37501a6) (w 0xe6c30c81430eb6 0xe6c05d86198732 0x1de63218b968eb7 0x1bca3cac3170895))) (q (q (w 0x1bda3d8c6c90aca 0x1b4c1e887c38d96 0x19e633c87028f8b 0x1f1e38584011601) (w 0x13c618c84f115d5 0x1cca3e4c0ef06a5 0x1c7a3fdc4670f0a 0x295a40ac3310666)) (q (w 0x26724c4c20705da 0xd82076c0ed01d2 0x18cc3a549c38702 0x27ce35a86f48e97) (w 0x287601e80d10245 0x290a51bc1970211 0x7ec1404a43863e 0x2b860a683a695b7)))) (q (q (q (w 0x11ba56dc2cd15b5 0x1774575c71f0f46 0x2bc635684f709f6 0xb5616982d50e05) (w 0xf3c580c1b1084d 0x2d8636c88b296bb 0x2e7e071855f0a41 0x2ab24e0c37f1381)) (q (w 0x11b446a4bb9930a 0x75c18d844a9777 0x2f9631d868c977f 0x2fc635d86ad18bd) (w 0x48a205c2d50815 0x1aec28a4c01848a 0x2d62615c0ef154a 0x1adc2ec4b5989ca))) (q (q (w 0xec16d82569867 0x312e36e89c4988b 0x312a626c4f70a25 0x8bc1b04c4b8db6) (w 0x68c060810898a7 0x166a62ac5230a3a 0x263c2214c5789be 0x319e33885ec98b7)) (q (w 0x2942639c3bb0849 0x2c8a63ac5650ace 0x195c5504b238bde 0x2712550c5ef0d8e) (w 0x1baa63fc65b0ca6 0x2ca44e28c838daa 0x18bc6414c8585ce 0xf4c1ea89c49907))))) (q (q (q (q (w 0xafc0d68a509913 0x93c65b842d084a 0x72456e8c5a991f 0x65c1af4c5b83ae) (w 0x325e31b86949923 0x10b264dc6b10b89 0x271264fc2f50382 0x10b45ae83cd0382)) (q (w 0x14c43d54ca1884a 0x32be0648ab2994f 0xd42658c20f04b1 0x33640904cb5902a) (w 0x15144e24cb986de 0x33406a871e997f 0x1a32662c11f1983 0x3240914cc78c6e))) (q (q (w 0x3bc2368ad4999b 0x8044cc4cd38d9e 0x1aec28b4cd58c62 0x336640a873e99af) (w 0x47a5f8c36f17e1 0x8444ce4cdf8482 0x15443c3499d842a 0x15d2671c54319c3)) (q (w 0x18f45944ce58f96 0x1f4028463d85f6 0x1b5431a86ea9653 0x32143d982ff0c6b) (w 0x1cf43bd85430aa2 0x1dee1e683cf0e5e 0x176a673c3130d3d 0x33a652f82190d72)))) (q (q (q (w 0x14fa675c6750d3d 0x310c2894ced8296 0x25c049859a9887 0x1c040d2870299df) (w 0x1c2c3804cf18ce2 0x326c3754cf38afe 0x110c648867c9937 0x2b8a33ec3f7088a)) (q (w 0x25c34a4cf583a6 0x7240454cf7812a 0x33ee1c6833c99f3 0x235267ec31314dd) (w 0x96267fc8e50c0a 0x33e2680c31d0712 0xacc2ed4cf983ae 0x83c12d4d03856e))) (q (q (w 0x19ec1fc87029a0b 0x1c6c3cd84669a0f 0xd8e07f83628e37 0x171a646c5b51919) (w 0x1adc2e24d098d72 0x1b540fb4d0b8a16 0x1c341fb844283ef 0x337e66f83509a1b)) (q (w 0x14fa58ac6471629 0x149c0844d0f8186 0x1f8c2bf85250a3a 0x3446009801508b2) (w 0x344e26884d30a49 0xb3c68ac2d303f9 0x1afc1e886f69a2f 0x346e3698a4c9a33)))))))) (q (q (q (q (q (q (q (w 0x9725a2c8651689 0x4ea054c2590152 0x8cc1b04d1d80a6 0x34862bd87049a3f) (w 0x42a691c03f0245 0x1b1c5914d258336 0x16cc2f785c69a4f 0x34ae2b486f69a53)) (q (w 0x30563658c150e7e 0xfe4696c6750e05 0x34c61f584429a5f 0x22923c0c7810f65) (w 0x27c2699c8f305e2 0x2b2c1d64d358776 0x34e656587089a6f 0x1bd269dc6d31701))) (q (q (w 0x1b1c1e98d3d8cc6 0x35060f8821e9a7f 0x1974311876d0bc2 0x1b4c4e2872b0c62) (w 0x1a326a1c5b30d8e 0x351632b86370bde 0x28c2692c0c51a49 0x3041af4d478c7e)) (q (w 0x8ac203835c9a93 0x96405483289a97 0xd401b83608653 0x110c1fc8cf89a9b) (w 0x10043814d4f8896 0x354e36986f29aa3 0x35561b081a106b9 0x2de26abc05104b9)))) (q (q (q (w 0x35662368b798be6 0x356e22e84611331 0x14926aec14d02f1 0x2a46ab4d5f820a) (w 0x17a434c82589aaf 0xc2467c4d61845e 0xd726b1c443088a 0x11d26b2c22b07fa)) (q (w 0x2efc56e44758072 0xb843464d679ac6 0xfac1ae42e18c76 0x30ce61985169ad3) (w 0x35ae04d80990d21 0x1f6232cc3750cb1 0x35b64a980150026 0x35be39787d30ae9))) (q (q (w 0xeaa652c3c51949 0x1cbc2a04d7184f6 0x35ce13983a48a83 0x3366021803d19b1) (w 0x1e9c3d9846f18d1 0x35d60fd823898d3 0x13e427d872d18d1 0x5d40a687d898d3)) (q (w 0x11de01c84769aef 0x2d1a5a0c94f1681 0x228c5a84b4791b2 0x301606f8c0496a3) (w 0x2a4244ec07b1139 0xc43a349219242 0x34be3868d2e8e8f 0x2da2546c5f31519))))) (q (q (q (q (w 0xdd46054b698666 0x32de1ba8cb69817 0x324267ec64919f9 0x35344ef4d798812) (w 0x33764318cdc93bf 0x32ea5fac37717e9 0x254465e4cbb9292 0x270600889c0997b)) (q (w 0x359a38dc44f0e35 0x1b346194d678706 0x2bf62658afc9867 0x1f22076c02d01d9) (w 0x1b3c67447c98da2 0x30ae3688c2a99d3 0x26725f8c45317e1 0x1b444c1499d805e))) (q (q (w 0x2d662638b589307 0x31d263fc4cd18fd 0x113c6ad4c758996 0x33660158cd89ab7) (w 0x2fca34dc7110d35 0xdbc62f4bf38c06 0x300e2668c0298bf 0x2bc2631c36f18c5)) (q (w 0xdbc66f4af18d6e 0x16065fc858099bf 0x1dea5fccbf91861 0x31ec58b477b8836) (w 0x30c61ba8c8e962f 0x2fba642c2fb1909 0x1f41964bef889e 0x13542f44325864a)))) (q (q (q (w 0xe42f4432d89a2 0x3345b44c8f806e 0x270600789c096d3 0x2eda6bdc6cd1ab1) (w 0x114c5784bb786d6 0x2fe60178bf895e3 0x18a26bec1510a7d 0x19ae13d86470cd6)) (q (w 0x2ab25a6c20f1699 0xcc410482f505c6 0x297c1a98a55049e 0x35fe10c86cf0092) (w 0x2cd216ac2d506c9 0x289c52f4b358c12 0x1d763ae81c29b03 0x10426c1c5b3172d))) (q (q (w 0x35541ae81fd059e 0x19042a189c48823 0x3e26c2c1f71462 0x2b1207cc7430e9e) (w 0xe926c3c0db03aa 0x5441d34d898c4a 0x363613982a49b17 0x112c22283211401)) (q (w 0x364603b87da9b1f 0x6f46c9c0430241 0x1bdc16186f29b2b 0x36661b3833c9b2f) (w 0x353c6c781c91475 0x15344604d9b8e1a 0x367e032817a9b3b 0x10ce21982d70d45)))))) (q (q (q (q (q (w 0x1c446d0cd9d1189 0x22c21984471b47 0x10ce3fb88bf1476 0x67c6d185af1b41) (w 0x12fc26081750866 0x1102219c17b1b3e 0x367e4f381491476 0xcf26d2c2d70d41)) (q (w 0x81c14e44338866 0x5dc02b83b50c86 0x21dc6d18445033a 0x225416d831d1476) (w 0x9626d3c8bf0fee 0x368c2254da983f6 0x367c1d34da39b4e 0x22fc6d188b313ce))) (q (q (w 0x141c5434d9f8fee 0x232c43b8607040e 0x225406483891182 0x21da219cd9f0866) (w 0xe244658d9f8006 0x117c6854da381be 0xeaa6d5c6051b4f 0xf0c5604dad84fe)) (q (w 0x26942238daf8abe 0x232c54883210e22 0x10ce37684331b42 0x366c1c583891b3d) (w 0x233445f87f71172 0x232a219c8cb0866 0xe2443b838b0006 0x345c524853e9b3f)))) (q (q (q (w 0x2c545c78da30882 0x18402d80dd1006 0x1fdc45f817702ea 0xa92524c433062e) (w 0xcf4045816d059e 0x366c2208af5033a 0x1fdc45f8a491b3e 0x2c2524c433062e)) (q (w 0x191c5c74af580aa 0x5dc4c681510c92 0x1fdc45f89e700b6 0x26365248433062e) (w 0x10cc4c68a071b41 0x263623b85248867 0x292635284bd0d3d 0x10ce21981db1b41))) (q (q (w 0xea26cdc2710549 0xfc41d24d9f87da 0x3242838d0a9b43 0x232c4bf8637067a) (w 0x141e46084331192 0x170221ec43d0005 0x544505497f81aa 0x2cce1ed8b329b47)) (q (w 0x25e2270c04709c1 0x36c64be896f0e16 0x24ca6d9c6370b99 0x36de3018db58c12) (w 0x17be44785ef1119 0x17bc2fa860312e5 0x288468b84128bdf 0x279c50983ab033a))))) (q (q (q (q (w 0x36e613b800f00b6 0x25b2504c6d31411 0x22326ddc88b05ee 0x36f644788931a76) (w 0x28126dfc63712f1 0x28160078ac90622 0x1c8a563c229158d 0x1d141524db99b72)) (q (w 0x3c13b8db91b83 0x371650882489b87 0x371e35c86ab0699 0x3726443860712b9) (w 0x372e13b823303f9 0x37361b486c50699 0x93a6e7c5451805 0x104c3914dd18092))) (q (q (w 0x370c03e807b1ba7 0xb1c1954dd59b96 0x37546ebc2a503fa 0x370c5638db904ee) (w 0x1e1c61c873c9bab 0x12427387b70f6a 0x6b412785450d2a 0xdd417b8bf5037e)) (q (w 0x22f406f88350aaa 0x232c0bd88b70fea 0xa940fe80ad041e 0x18dc3018dcb1182) (w 0xe94509808d1b72 0x1c6a6ecc00f04ee 0x113c257847f1b9e 0xccc2e2802d0302)))) (q (q (q (w 0x37346e38353049e 0x7f46e2820f0412 0x1b1421586950d1a 0x18dc17b860303d2) (w 0xd2a38dc369011a 0x1c9440a804b01ce 0xac3dc87b70e6a 0xd4c357834a9b8b)) (q (w 0xd4e6e28bf68697 0x180c10484651b65 0x2fdc1a9824e97ef 0xda431b82f70c06) (w 0x83c480854d0aaa 0x213a1a9c08d03d2 0xbdc30180df1ba2 0x83c1a9817b06d2))) (q (q (w 0xd2c08b824e86a7 0x25726e6c42b1b8b 0x37546ec871b06a6 0xa940fe8dd7015a) (w 0x370c56382771b72 0x1c6e1e183538cfe 0x2a3449b4dcf8e46 0x157c560895f12ee)) (q (w 0x15344b84dd58b5e 0x5026edc95f1bb3 0x2f4425885990a62 0x376c36986f70cb6) (w 0x1a543468dd50c26 0x441bb89210856 0x35144ba4ddd85ee 0x246438a8ddd12fa))))))) (q (q (q (q (q (q (w 0x2b4057808d0476 0xa940fe8dd71a2e 0x105c31582770786 0x1c8c32385ef05ee) (w 0x9dc1d58149140a 0x373c6d180151b72 0x8ec48c8dbc9b9f 0xf0c13b81fd1a2e)) (q (w 0x22043008b749bbb 0x2dd6443817b0192 0x2cdc6efc0df0679 0x9c6014b3786ce) (w 0x342c2aa85450d1a 0x17fc21581ad16d2 0x32406f88311122 0x1fb443e813f03d2))) (q (q (w 0x2dd40bd8de1910e 0xb6c4f0808d166e 0x372c43b82a51bae 0x1c8c1e18dcf1bba) (w 0x9dc1d58149140a 0x54323862b1b72 0x2cde20b800f1b46 0x37325bac9e102f5)) (q (w 0x2dd406f884d1b6e 0x2cdc44783c31192 0x83c39182a505b6 0x524502864703fa) (w 0x3c6d180150756 0x16ba5bac2771b72 0x1afc2a6896d161e 0x25ec38a89790da6)))) (q (q (q (w 0x256c1e18b751232 0x191c6eb80af166e 0xeac0a48a05082e 0x36e415289e1002a) (w 0x3c6d1872304ee 0x2dd61bb8978961f 0x281459b888f161e 0x36e413b83ab0292)) (q (w 0x2c3e6d180150c8e 0x36e413b8dc111f5 0x3c6d180150c8e 0xdc447e4b37961e) (w 0x23e26e7c2491b6f 0x246411988ff1a8a 0x1cb45f4828e9bbb 0x37c41c8b6917e2))) (q (q (w 0x23bc3fe833d0192 0x37c0bd428f91d2 0xa3c6f2c3911bc7 0x377445a8dcf0412) (w 0x7a44798dd7011a 0x180c09f83c30c26 0x28143238b0f166e 0x278416d83ab0292)) (q (w 0x83c3918db9054a 0x3c6d1801503fa 0x3c152874504ee 0x21ea3a2cdb904ee) (w 0x281458787451b82 0x9dc00783ab0292 0x9dc6dc82ab1b72 0x7f4163823a8e8b))))) (q (q (q (q (w 0x2c3e13b8db9054a 0x5da59bc7571b79 0x27845878a050292 0x3c6dc87231592) (w 0x23fc69d88fa9593 0x37544b54b0f91f2 0x29fc215854d0352 0x2e044ac897506ee)) (q (w 0x37546ec4da38da6 0xddc53f842b0352 0x368e6d1895f12fa 0x25b46ea81a90855) (w 0x25cc4bd86c70a9a 0x2c3c6d18b7512b6 0x2cdc31584bd0e2a 0x370c15282ab05b6))) (q (q (w 0x281448c8745001e 0x36e413b8ac9123a 0x1d5c32482a8897b 0x281632b868c9233) (w 0x2c3e449888d111e 0x246425e83c30e45 0x36e43a28ac9123a 0x213225ec00f04ee)) (q (w 0x36d4447491d9bc6 0xb1c5d38dd29593 0xa9415581fd0c92 0x2b1c3a282771b72) (w 0x2cde25e8dcb1b86 0x101448c86031591 0x12f45638745074a 0x2dd600782771b72)))) (q (q (q (w 0x2b245ba85ff1121 0x101448c84bd158e 0x9dc6dc8745074a 0x37842e34b75801e) (w 0x2784107817b1b8e 0x244415281fd05b6 0xf0c43d8877111e 0x2e9e0078919011a)) (q (w 0xa3c61c8aad0695 0x92406f82091072 0x2784107817b1bca 0x23bc47488b505b6) (w 0xd4c15281fd11e6 0x23409f83c303d2 0x284c2028b75174e 0x372c59b83a50756))) (q (q (w 0x1d1425e8ac71b86 0x18dc00782771b72 0x83c6e6891c851f 0xa940fe82db13c2) (w 0x2e9c14788c911f6 0x284c202891916ea 0x2cdc1d283ab0786 0x3c13b8db90e8a)) (q (w 0x12f46e58dc3158e 0x213438d8838851f 0xaac06f8649074a 0x36e413b8655067a) (w 0x12f46e58dc30e8a 0x22421a9c28f06ce 0xd4c43d887706da 0x372c6e18ac7051e)))))) (q (q (q (q (w 0x5240ba428f897a 0x12f6007808b06a7 0x19566aa8d650115 0x1c6e5df89e71ac5) (w 0x371a3a2c32f1665 0x13442f248ef8582 0x24764a3891989aa 0x1314599c50916d9)) (q (w 0x39c1a84b37920a 0x2a344944b758666 0x247648e893b0c56 0x1e1c16f82ef0e7d) (w 0x368e1bc8424974f 0x27124dec3791379 0x2d41a84db585de 0x36f60b683aa9b73))) (q (q (w 0x1b4c5a387a912a5 0x134c24c84d50db2 0x1efa6e0c4a10946 0x117c4944dc383fa) (w 0x373e22f85cc9b9b 0x1c1c68983590bd9 0x254c4a388bf127e 0x1afc36086c50d86)) (q (w 0x374e26884d309aa 0xcf26eac50f0bb9 0x376606f8dd78702 0xe426eec2190695) (w 0xcf406381750256 0xa9c48180dd029a 0x4ae408808700fe 0x1c1c16d83c30849)))) (q (q (w 0x134c26a870b0d46 0x378648e894b099e 0x254a6f1c1a90b5d 0x374e35f8dd30e16) (w 0x3744818dbd0555 0x36f6408808700fe 0x5345708357018d 0x1fc48183aa86af)) (q (w 0x27126f2c811010e 0xadc25c8bd10132 0x1bd451884270c2a 0x254c36983d1148a) (w 0x13141de85491bc2 0x6f0c905101a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,6862945488128483205161),(2,36874635845224189064003615),(5,14942159955973048942596),(9,1053962173398220947),(10,1053962173398220963),(11,131952268165232),(13,3837174995301750325253),(37,9740205143287027277828),(38,9740205152083120300036),(40,10201727113),(41,11275468937),(42,11275534473),(59,14942214005766452543494),(84,101166412513425),(107,11031657420266587078702),(114,1035916984737120284),(118,1764762774112797123438590556241924),(123,10256777031044749778962),(124,1744480360882367976155257424183302),(132,819742003801809042),(133,963857191877664914),(134,963870386419859607),(135,117659959255191),(148,55617081717386495095152791),(149,4787161231673397611023028115013789),(160,554629177676250378731163729936),(176,633902376736042987621337792646),(191,1153061708313116735),(196,4501537032622934736915),(251,876604),(271,10846928735012546469922),(272,10847144907794660253730),(273,10847144912193109418018),(278,140203236122793),(283,819750800968704162),(284,1035923583082487970),(285,1035927981531660455),(306,631417430340982836227918454809),(327,927844339186688157),(362,9445881488110156898454),(368,508967238012100653),(382,1582186420220897410657437207363590),(402,1080969475564863656),(404,72542633555360055442088102),(406,15503843494),(412,14905230450025941975058),(421,279253966913847318),(425,842261101920100500),(427,6899915550114287091859),(433,7010591510957521100953),(462,102260286201914),(470,1148520721598988442),(495,130857387352227),(499,119686534117683002794442758),(517,633902376219525147458331271326),(518,1144019871287689398),(519,1825580282690812405835944039596036),(520,76773873933023955104612515),(537,1085473625283469366),(541,1153061708514549982),(542,636359517726503920876024438825),(550,10872832067),(555,197),(556,13355991186),(563,11953868503918762827780),(564,1144037465621479582),(567,179226167279687),(568,179227241021511),(569,179227241136199),(570,1753287),(571,1884359),(582,122604070289470),(585,4685936897923196837929),(587,14942340130748496445506),(589,112710814679174),(594,120407396073606),(595,129203489095814),(597,128657491853447),(606,510087819887844769534009573520),(609,8707800064226498027677),(624,3837359656632314044433),(627,12396644407632368042000),(628,12396716465226405969936),(629,12396716473473078755344),(632,9445818464105129156753),(634,123159329734800),(640,14647120165776485146642),(643,869295895367360566),(648,292185285143130409415026720791),(672,2150175604047250084860973906264070),(686,1260139122981178196071796802860510863566249990),(688,531478088451285062),(697,12913153249393756520478),(698,12913288357932669026334),(699,12913288357382577635358),(702,32643321689590644196352012),(704,18777536198221792675459945463086825478),(710,1008928926708973726),(711,1080995317913796782),(736,468421093242339333),(759,131956831748201),(780,11145165497776068276387617025959889626595806380050),(784,4501537039771236974642),(790,62129588469796),(794,7181140013),(796,973055026870041147377426382884),(798,2292182183344911901483935348277254),(810,510087820256869727949154287750),(812,4169256927622238281753),(818,13503521126143666995246),(819,13503584177088541573166),(820,13503584176538450182190),(821,1085496718316232877),(828,1153061708111528111),(830,77380661371280285215678598),(845,631422266118138402414490026118),(881,123314971882583162079371284),(892,69826371108926),(893,468414498119122961),(909,633887566915110340899466616966),(910,14352044320389790793794),(911,14499438098204019703812),(912,1349301263576909796441479993949771851439849476),(913,104466155413667),(914,14647012050793696116740),(915,779210707002622097),(916,14794766178158820032578),(917,14610172612439680614406),(918,15089733908562725355524),(919,15089787958356128956422),(922,3252489),(923,3350793),(925,3350797),(926,14351918195407746891782),(927,14462598659850004201478),(928,14499402080404331839506),(929,14794640053176776130566),(930,571989592027619366),(931,3763523139640452431888),(932,89070979162196),(933,58830851776553),(936,3350807),(937,10469777492),(938,3219739),(939,8892258482369632387206),(941,11145165497776068276387617025959889626595806380055),(942,1947304454500553425822304321011718),(945,3136275291040301424665),(947,3252517),(950,3252519),(952,3350823),(953,3219755),(954,3285291),(956,57181181681705),(957,16118471640268922344028140709901107206),(960,11252991316006586122306),(961,3219773),(962,3219781),(963,14499618272979467206722),(967,3350845),(970,9445818439364708245664),(971,3350847),(972,10872832007),(974,3252551),(975,3252549),(976,3318085),(978,3285329),(980,1148548761762881719),(981,277332120402588647808542720046),(982,14610298737421724516418),(983,262472305868963647901279993884),(984,572024230268117079),(985,15053020595190753755202),(989,10872832079),(991,13892862098),(992,10872832072),(993,572024229194088503),(994,69825297129527),(995,9408924974309784903863),(996,3210012722792375828505),(1000,94568872820780),(1003,92369849565224),(1004,139648849559678),(1007,89070912028700),(1008,126454710026342),(1009,117658617004118),(1013,10872832084),(1017,105563989098560),(1021,9777152703221035737092),(1025,100066430959670),(1027,10872832120),(1034,14499438109751106387972),(1054,89070643593240),(1071,123156175143008),(1087,423386199433338905),(1102,12550676639),(1116,631422265417103577517823074438),(1129,102265454215226),(1141,1053962173263904832),(1143,4095623074815249145903),(1153,56523665410635824920395910),(1155,128657491853396),(1156,986391133604241542),(1158,510089633756239082487679156358),(1160,131952670515240),(1162,549504031228649507),(1164,1892559),(1166,1941711),(1168,1144006124371910775),(1170,65894058146394448495747219),(1215,468421093242380293),(1216,131956831363177),(1217,3468379733113595944982),(1218,4169432591651031146543),(1219,8523224525002375504008),(1220,4169428062209994760233),(1221,8301962670360853979270),(1222,126458737123478),(1223,7600927850414807957638),(1224,2271823009066154195719340926566406),(1225,2271823009066154195719341128007686),(1226,9445818464106471301265),(1227,7248248891),(1228,2150158270771006118228631549427716),(1229,864796144299327633),(1230,1582191373794258791636246970105860),(1231,9445818463004208210065),(1232,828759099802067089),(1233,1153027620231053481),(1234,9445818456959444320401),(1235,3578961118364319547417),(1236,1153054011597389873),(1237,6789194545579406074001),(1238,8892159398779313922193),(1239,8301962680807086891142),(1240,9445818439365110898848),(1241,1062946280693801105),(1242,104466155298973),(1243,193140408490553001469529890820),(1244,67103463527312348279128238),(1245,127006882062505),(1246,4464404832802060869657),(1247,100065961246871),(1248,963870936913961112),(1249,100616455266454),(1250,2150158270771006118235229424582662),(1251,4686022498754260066359),(1252,1004422574141300882),(1253,101715094208552),(1254,101715093749800),(1255,17614096474918247351157474233877225490),(1256,95668115996756),(1257,797230050293841964),(1258,869289847181066376),(1259,47834460618772),(1260,140200686084250),(1261,7600927850414539522182),(1262,7121271975400382447766),(1263,7600887321315891134608),(1264,927846538478362758),(1265,7010591510957722460310),(1266,869295345141883030),(1267,7600927858112328761478),(1268,1153061708312879287),(1269,66527366250532),(1270,828762948092846230),(1271,8187772973),(1272,8523317293),(1273,572022031244574771),(1274,1148519072331456662),(1275,1085468676877262984),(1276,7600900820019675529350),(1277,1062952328209211555),(1278,62266690297153062937165958),(1279,869297544769233046),(1280,9408767325230800699526),(1281,1148520721666203798),(1282,4685981960860727042096),(1283,8892344059559786422432),(1284,69825498636350),(1285,102815948365978),(1286,9371810715761507786807),(1287,1153061707440644286),(1288,11409842215),(1289,9408767324131020636294),(1290,4464404832802530787360),(1291,1008900880973963325),(1292,102816619552941),(1293,4501298320950218383386),(1294,2066220001434324377605),(1295,102816619421853),(1296,62266579616690819971547270),(1297,571989592027619350),(1298,62266579616690819971522694),(1299,69825297104947),(1300,4685752250888431747114),(1301,531476438915391510),(1302,61030076842052),(1303,292768064397778953),(1304,8523710524),(1305,1148548761561579707),(1306,4169450606599229276177),(1307,819743653069250706),(1308,66527702081572),(1309,8892258491165993844870),(1310,130857387352233),(1311,1148550411634270377),(1312,702628069907439644),(1313,8892258482369363951750),(1314,4685765761687112572976),(1315,725115278295793720),(1316,1153054011731583152),(1317,8818584108160307765384),(1318,8188207164),(1319,2555776748051376657561661292544006),(1320,2555776747748960717202868393869318),(1321,106115422937242),(1322,31132533331943281297489928),(1323,3800281511003091705892),(1324,59380607713316),(1325,819720007125975047),(1326,62126769528877),(1327,3800308533151081578537),(1328,968375087236694169),(1329,4169401049959085973529),(1330,67627213717540),(1331,4464440851152175808532),(1332,119859250946199),(1333,128655344099495),(1334,4353697344563485990953),(1335,1062962223813861533),(1336,6161744002556537618502),(1337,31434137561514137889218565),(1338,855785096552456355),(1339,923333042105458836),(1340,87971467460629),(1341,855784545856987286),(1342,968378385771602073),(1343,139653412757623),(1344,2693476858882863341588),(1345,968378385838825625),(1346,47834460659732),(1347,468421095054409748),(1348,508966137225617444),(1349,972895730301067417),(1350,59380540809289),(1351,2398355985748245848089),(1352,139650191532151),(1353,2398355985198490034201),(1354,968375087236694163),(1355,15502729255),(1356,101167351906367),(1357,4464404832802060967968),(1358,1040435979876753577),(1359,1947311891813782304172406491709446),(1360,69826572509254),(1361,3209985700643312181268),(1362,3210012722792375926809),(1363,6161680925769783910408),(1364,101167351906343),(1365,7248289851),(1366,1582191373794443236556237485244420),(1367,255045572327589054522597621764),(1368,46734747705364),(1369,12953395348),(1370,140203907670214),(1371,2066283047980212838408),(1372,680108420758126662),(1373,3209985700642842378248),(1374,779209057466744977),(1375,510087820219931197207519330438),(1376,69826907979838),(1377,132506654728361),(1378,842261101785809043),(1379,1040434329870999715),(1380,131952670539881),(1381,131403183644834),(1382,837765198806908986),(1383,89070979162191),(1384,140203907670182),(1385,4169450606599229481008),(1386,531472590490353686),(1387,9408767324130752200838),(1388,126455112474729),(1389,128654404575399),(1390,7600927858112060326022),(1391,855785096552505513),(1392,104466155282579),(1393,9445602257235738886297),(1394,77380661380310575825158317),(1395,9445881489759692783776),(1396,628935806757986812204723978298),(1397,212947450041573385342862540804),(1398,6383294111765882896529),(1399,117659958976631),(1400,2109625640120602663034315274764292),(1401,1153061708111863998),(1402,62870636630567371377090700),(1403,92367097765928),(1404,9408924974859943420080),(1405,7121298991500185829529),(1406,2576128491667288936085706539925510),(1407,539807145985594446414204797064),(1408,3578961118364319547423),(1409,129205368479917),(1410,104465954168967),(1411,8191327264457341984921),(1412,12752183431),(1413,968378385838825631),(1414,7047498506056001347724),(1415,628946083992408995423637078056),(1416,968378385838825619),(1417,8818075149170713051174),(1418,1085496714625130659),(1419,1416251145683230370221536005524320078893662214),(1420,31435871591491361164263432),(1421,468421095390232584),(1422,9482495734384215982108),(1423,510089633756279616533794332806),(1424,531485236149411878),(1425,572022031446237222),(1426,12949965645805820968966),(1427,172883050456098838162288916306713312083974),(1428,11745296521),(1429,9408924968811622563985),(1430,554626153516774707917492453380),(1431,792728653582803089),(1432,1008898683628757088),(1433,115708966125727667868886412916496946896900),(1434,2693476862732026585096),(1435,34395498566603358452059343348190879748),(1436,4169450606598088564781),(1437,31434137593039335280893960),(1438,4169450606598088400937),(1439,1582191373794258791633498526580740),(1440,128657491853432),(1441,14757827656764711682078),(1442,1053962173263609884),(1443,1053962173263855674),(1444,39216404529933842998929760095741124742),(1445,2576059158259343650326785458044932),(1446,15503056935),(1447,8523143429419132960830),(1448,1053962173263740972),(1449,8043618173639590125708),(1450,999917878961684551),(1451,382846105198862344),(1452,2292174757820739162940200003551238),(1453,2271904730338006148787891343589382),(1454,3578961117264539475999),(1455,508953492036362276),(1456,102266796204086),(1457,89070979162232),(1458,1507349),(1459,38385682421261435339661353),(1460,382836206641291283),(1461,31434137529985091871383557),(1462,12961311734124079252163651856108781572),(1463,34154847880976005943558169),(1464,3578920574420452016145),(1465,747937150781231509090952775926875795875586614177655029766),(1466,4353683833213707034643),(1467,4095645589514247020580),(1468,531481385778069542),(1469,56629546901545),(1470,218259903807559),(1471,252563344724350988826827685894),(1472,572024230469492798),(1473,1416251145683230387555718943855657895103545350),(1474,1153045214564450385),(1475,468428243021144100),(1476,572019281995743291),(1477,1035932928931324066),(1478,864726315578892297),(1479,1053962173263822902),(1480,1008892082800304153),(1481,468421095860019208),(1482,7896035226495579521173),(1483,486445940937695273),(1484,30788003463175),(1485,104465886920727),(1486,470472527121866869048160215048),(1487,118761684983831),(1488,1004367593928802326),(1489,140754602672239),(1490,4685765761137356546073),(1491,17614096554156082120668578286408024070),(1492,117656267980919),(1493,572022027821768727),(1494,572019282264522800),(1495,572024230469492830),(1496,869295894964731967),(1497,77380144713827433577709702),(1498,1053962173263708200),(1499,2398346977999168208921),(1500,1260133678297417632908114007417335278865612804),(1501,837726161378795578),(1502,4501537032622934810643),(1503,9445602261633785372817),(1504,973046563577538991297487060998),(1505,572022031445876783),(1506,572022030372134943),(1507,4169401032363879833612),(1508,819722210310119483),(1509,69827176611919),(1510,1926992330709070757955680631570436),(1511,1947304459941199242945950717706246),(1512,572024230804463647),(1513,3505174138769000046612),(1514,2398355983548215926801),(1515,38387748470109038172119060),(1516,14462679751585358856222),(1517,2398346977999235440681),(1518,2398346977999235309593),(1519,6530615807243505156132),(1520,5704802324),(1521,1576312652513853470),(1522,508967238012108845),(1523,10883876259756947587076),(1524,46734747738132),(1525,119988322832710092019777540),(1526,6510207008),(1527,1360506088001651258648640794260587015095500804),(1528,205521622862499596563317391364),(1529,4169274943671021985833),(1530,4464621008333893345312),(1531,62128111558661),(1532,18777536198219676280431294076728623120),(1533,30788473266183),(1534,4353900032386247475235),(1535,31434764786839241808445465),(1536,16926769440191959816937492),(1537,153826074712310752356334116195437035700228),(1538,89070979162136),(1539,584378428746855199988344184989),(1540,3578961118364252438557),(1541,292756517445337105),(1542,56217190686616928200630292),(1543,2324541972460802875412),(1544,837758601670074426),(1545,59380607557667),(1546,7951019038277249810684646955024390),(1547,35808206343969747867618013822442468038230304407556),(1548,3578961117264539418649),(1549,104465954168855),(1550,57430765657737620217323602),(1551,544987237797502998),(1552,6161744005855139651682),(1553,4686022466316049661978),(1554,2066219999784788459537),(1555,9445818456959444689056),(1556,31434137548001139648241672),(1557,3468379733113595944985),(1558,1062978716488294573),(1559,129758144053359),(1560,1405088517933359832415054265497814194859343878),(1561,4058752127208035762198),(1562,382851052866838547),(1563,1148524020201087126),(1564,4169450608248966471721),(1565,140200686051494),(1566,14462814868371346866222),(1567,3136198711704023146515),(1568,4353697344563485859865),(1569,35667149065321336745279526),(1570,828755251309191177),(1571,48851238468251133071095738901568176136),(1572,12953510036),(1573,2576170576490284032236265043787782),(1574,531476438915391558),(1575,3837174995301750300680),(1576,3837174995301750218757),(1577,1040432681274646678),(1578,7969961822626277163157),(1579,508960090515644448),(1580,3854110942182333391242529085792264),(1581,5192806948168473227682587933384838),(1582,4353710857011702718486),(1583,19607695129203419520865495694713159684),(1584,31434137593040984816820259),(1585,65965048824849939653355528919397318662),(1586,144294679113638350865364395617479913684996),(1587,1148550411634393254),(1588,723422461428338222297947442793271527132944177917847453700),(1589,425883413369146834369548369936),(1590,144294679113628446740218321935185498767376),(1591,7583793211),(1592,7583834171),(1593,292768064398032941),(1594,1967628966458137380985054450286598),(1595,864791195288797332),(1596,100617059410083),(1597,62129655578703),(1598,122105640140007374858846224),(1599,2576145827663652890332513010057222),(1600,123157785255994),(1601,7584178236),(1602,18777171050467883509459415511735713798),(1603,4169450606595940818961),(1604,21103644591356310488466182758950109190),(1605,277332120402588647808542720049),(1606,245139331487481008941919420420),(1607,15973802119),(1608,855785096552390815),(1609,1008895386972848156),(1610,3837283095438648746009),(1611,62129386946608),(1612,36874525164759746403885079),(1613,59380607778876),(1614,405637685338925512727152368892453115469858),(1615,3578961117264539361297),(1616,1182071540035885519341440904007363515587624966),(1617,4361228154418976105738733136117894),(1618,3800322045599298281513),(1619,277332120402588650557321789486),(1620,4686022498755535527998),(1621,34155991579112424629149704),(1622,2398346976349430947857),(1623,12953395221),(1624,101166882299943),(1625,3578920582117436104712),(1626,7971279148033720133052654503903236),(1627,292766963879583761),(1628,257510570782376071020819980296),(1629,594245072691046850945888796688),(1630,628911625031406149845175746576),(1631,2150145891370613264432480433340422),(1632,118780098020886115820675078),(1633,38387896044061079367925786),(1634,7971197443991127203371772161359878),(1635,62129789796400),(1636,4686022498755333808183),(1637,105558821085248),(1638,671067132951470088),(1639,4685765761687112507433),(1640,11601851308324177642391557139300670295669666349062),(1641,3800421139085892444185),(1642,18112557052575425572899412944074358788),(1643,531472589483565078),(1644,1582191373794627758048966672064521),(1645,59380809400388),(1646,386269332112014665571836854288),(1647,292170473846228521325665894420),(1648,14499618276828563226690),(1649,1769972934183075906),(1650,14462814860124271362078),(1651,9445818464107209531561),(1652,33249297426074484129325097),(1653,9445881516151260184751),(1654,122060488827037),(1655,53332622319625),(1656,1153061708514517151),(1657,1148550412104376535),(1658,9445602257235738861721),(1659,508966138500227081),(1660,7600927848764735201414),(1661,11342651540),(1662,1085480221749354653),(1663,12483108922),(1664,132504104542374),(1665,4353900032388126613551),(1666,96768365756455),(1667,1153061707843117231),(1668,59380607639588),(1669,486445940065468436),(1670,9408924951217289224368),(1671,122060488745107),(1672,5172593872879682577667915949260886),(1673,14430101654),(1674,105015105896611),(1675,12819226787),(1676,4686022500403527557175),(1677,8523751484),(1678,65288783417701809146478736),(1679,1040432681274597526),(1680,1153061707440677054),(1681,2693476853934591213573),(1682,117658147291287),(1683,69826572509222),(1684,62129655570468),(1685,4686022498754461417503),(1686,1153061708514181295),(1687,140203907358895),(1688,9445602263284059660464),(1689,864785694039113777),(1690,8523358253),(1691,77077839386373590229467290),(1692,9408839381174296338594),(1693,69826572509246),(1694,4686022498754864070703),(1695,572024229798092847),(1696,10846928735012747804711),(1697,11601817857206379846466748658047593300804906385414),(1698,69826572509232),(1699,69826572156973),(1700,855785096552292499),(1701,1148519072331587753),(1702,12349530247),(1703,633902376736042987621539094662),(1704,1153061708312830135),(1705,69826908110942),(1706,101167352037535),(1707,101166412513432),(1708,531481386717618214),(1709,262470492037462823641966329862),(1710,842259451914379404),(1711,999917328065290387),(1712,77682376281323830402015401),(1713,633887566915123851698348728454),(1714,842274297670394025),(1715,77378853383189980255592582),(1716,869297544769233062),(1717,508967238280421393),(1718,1144042962843959422),(1719,2555821323262962247516906628186118),(1720,129205167038618),(1721,104466155430061),(1722,1035923583283822759),(1723,76773689357483631067693182),(1724,1148519072331473055),(1725,56630687899686),(1726,122060489056413),(1727,141574580031764839872867811420468096081945),(1728,38387195225416114056388649),(1729,486445941273239593),(1730,2576106203607872230558898334072838),(1731,1013412731032903827),(1732,130307900031163),(1733,120409275457693),(1734,842269899086995596),(1735,633902378027373624524702744710),(1736,13540261456164526620678),(1737,2066220001434055917585),(1738,3578920574420452032529),(1739,572024230804963375),(1740,1212473),(1741,792729753295806604),(1742,12214607926),(1743,869297544165146778),(1744,140200686084266),(1745,4464404833902377959449),(1746,8892393607402091839663),(1747,486445940065509396),(1748,828759099936415907),(1749,544994934244581396),(1750,129205166956698),(1751,122608365330550),(1752,1157494381520748640),(1753,62129386848292),(1754,144294678971646624732516993322805295824902),(1755,864726316652879913),(1756,35665377961693285969993747),(1757,8855446054062535483441),(1758,8707795550729722372245),(1759,16107110509),(1760,13893034107),(1761,113810863341714),(1762,2109524120271635943892842774274073),(1763,445890451728687142),(1764,11275149396),(1765,1040434330542121123),(1766,13892231237),(1767,486445940065509412),(1768,31434764786843090300485657),(1769,1085491219146940535),(1770,292185285143130405016711774231),(1771,12282175636),(1772,12282208409),(1773,17047486590),(1774,3800308533151081504790),(1775,12349317273),(1776,557135583943522221056003072029),(1777,1153045214564843553),(1778,932347938813984914)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2288098,get4 s2288098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2288098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x30226f3cd5f127d 0x153449d4c09878a 0x3ec1b04de99286 0x16ac0ea8b449bd7) (w 0x133c26984990ab2 0x37b649d84a10946 0x1a841898d351145 0x1354267891d1296)) (q (w 0x15646ec8b449bdf 0x37c625084a30932 0x37c0bd829f0749 0x37841d98b45168e) (w 0x37c445f8413148a 0x37bc442832306ee 0x254c6f685a91276 0x1c446e9870b11e2))) (q (q (w 0x1fc25184991bd2 0x253c2508089010e 0x252c34e86a105b6 0x378626a84cf123a) (w 0xcb44a3846d1635 0x124308824f041e 0xc4c44282db1252 0x313c660873e865b)) (q (w 0x4845e881bb15b2 0x38c494804914ce 0x24644a38d3f1a26 0x2034262832d127e) (w 0x254c36982db120a 0x1a8418988850e16 0x1a7438888f11ba6 0x1354267891d1296)))) (q (q (q (w 0x3784421894f1276 0x27142a2893a865b 0x28c431a83d30c8a 0x10b40dd81ad18e6) (w 0x254c19688a30776 0x1314388870b11e2 0x1a8416d8905101a 0x133c48e894b0d3a)) (q (w 0x37a46f0884309aa 0x221418e88f0865b 0x210c196837b06f2 0x133c26a86a11bc2) (w 0xcb64a7891d1296 0x8da267c0e30a31 0x16dc0fc491983f6 0x13540fd85ec83f3))) (q (q (w 0x74c220491d89a2 0x252e10c8b229253 0x17b449f820f0f91 0x1b4c5c089471a26) (w 0xfc445f89bf12a6 0xcb426884d507d6 0xf0c4a7884306f6 0x31cc15388a28f93)) (q (w 0x128c24c864b127f 0xbdc4a7837b0cfe 0x1f24478832b065a 0x22403f83c30746) (w 0x210c196823d0cfe 0x21c03f89028f93 0x1b5c3d74b1b9022 0x1bac60c855d096a))))) (q (q (q (q (w 0xeec31a82990d2a 0x57458d88a30c7e 0x1314250808702ae 0xdec3068905101a) (w 0xcb417b8263129e 0xef432c44b591e2 0x2d1457084b48abb 0x128c24c88f10aba)) (q (w 0x12d61d2832d0942 0x1b144a9894b128d 0x22fc48c87090bda 0x134c26a833d06fa) (w 0x8f419684d10112 0x12c44cc494b929e 0x1c3c4a9865314e6 0x151445f894316d2))) (q (q (w 0x1a3434a837d0a9a 0xbb431f84470882 0x240c0f488a3064e 0x24ec4a581690f7e) (w 0x224043807f15c2 0x2414408880d098a 0xcb4306823d0cfe 0xe944a7837b027e)) (q (w 0x156449d44b5896a 0x12d44a5cb450f7f 0x1f2425084a30932 0x18fc37544b59086) (w 0x2c8e4ce83508f93 0x8f4155816b0005 0x293432583b51146 0x253c196867f0932)))) (q (q (q (w 0xa0c46c86d902b2 0x21c250815b0022 0x12d625184b50112 0x74c689c0530265) (w 0x1fc1b3837711e2 0x374e06c894f047a 0x3646f0c38b0679 0x22fc1c0835e9bd3)) (q (w 0xecc21283c3078a 0x374c6f488f105ee 0xe4c0ac815b14d2 0x12d419684a1010e) (w 0x1c2468d895294d3 0x374e19684d309aa 0x3684451832b0255 0x29646e08953040e))) (q (q (w 0x192c31b86eb1462 0x22403f8dd30746 0x253c306823d0cfe 0x12645348b47065a) (w 0x24fa095c4a30942 0x1fc478832b05ee 0xcb411e867f0112 0x37c33f864b1bc2)) (q (w 0x2d1c1d1832d096a 0x128c250849914d2 0x228c58d83a48657 0x23c417b8c73127f) (w 0x29a45a3814d065a 0x378425184a10932 0xcae25a80df0656 0x24fa6e9c0df1bc1)))))) (q (q (q (q (q (w 0xf0c6e988f10776 0x53425a812b0656 0x128424c8a69168e 0x374c478412b8946) (w 0x12d44a7812b06ee 0x1264251894a8257 0x379a095c12b0942 0x134c36288bf0d86)) (q (w 0xbdc212432b89a2 0x27641e188f1096b 0x1b644a98b47074e 0x128c24c86eb1462) (w 0x18dc196812b0942 0x3744a5493f865a 0x29a625084a30932 0x2cdc28183390d79))) (q (q (w 0x30e466d85b50766 0x7543d688f11086 0x250c005872503b6 0x15342a2855517ee) (w 0x5d40d48c131276 0x1ba453487bf168a 0x128425184990dce 0x1834482880d098a)) (q (w 0xcb419580b30256 0x31a195c93f129e 0x210c45f80db01f6 0x253c195837b06e2) (w 0x37c4a5432b8256 0x12641bd88431b32 0xce64a784a10946 0x134c26a83f70e11)))) (q (q (q (w 0xc06f81748dcf 0xedc5a287bf83b6 0x128c24c8a5311b2 0x4ac4a7823d0942) (w 0x254c518854d1286 0xcb431b893b0dce 0x2d1c6f288a28dcf 0x128c24c83b30776)) (q (w 0x2934195812b0942 0x370419686e711e2 0x210e135839e8dcf 0x1b6449fca4d0659) (w 0x1efc4a1494b91b2 0xedc5a2893b0a9a 0x128c24c88d91296 0x253c095823d0942))) (q (q (w 0x1efc09583aa8f7f 0x21c03f89031287 0x1fe3df832b1022 0x2244a1891d0501) (w 0xbb43468657128e 0x4ac4ec89530c7e 0xcb44a7860d0f7e 0x1fe251807f1146)) (q (w 0x12c404d86d71389 0x320c37583cd079e 0xeec6398695085a 0x241440684c50c7e) (w 0xce437388bf0c1a 0x1fc47882f7129e 0xe9c5a347bf865a 0x126421283c3078a))))) (q (q (q (q (w 0x22fc09584a10946 0x23c417b83390dce 0x2d1a19cc32d00fe 0x126419c83b31bca) (w 0xcac09584a10946 0x1efc451807f11e2 0x4ae236851280ff 0x95a195cdc1127d)) (q (w 0x12dc4e2433980a2 0x326c0c082fb05ce 0x17fc1a78425084e 0x241440684c506da) (w 0xcb431b832b117e 0x1429b8c848943 0x2212373c39b084a 0x94c6e1407f80fe))) (q (q (w 0xcf41d582a7029a 0x5d2129c07f1b7a 0x1c0428e87190b52 0x2b840638413021a) (w 0x21c26984d5029a 0xcb433f84d10112 0xdfc1c682531636 0x228c4328dbd067a)) (q (w 0xecc1dd83bd11b2 0x1264325841700fe 0x21e196867f0946 0x32144e28c870859) (w 0x128425b83cd079e 0x1ac436a86d70b8a 0x1b141b686eb0d6a 0x241440684c50bfe)))) (q (q (q (w 0xcac45f832d0c6e 0x1da41064087810e 0x21c4a7400b8016 0x3246e68d0a810f) (w 0x17fc31b893b067a 0x1fc1c4832d129e 0x1e9a03fc08711e2 0xdcc55240878e5a)) (q (w 0xdb41e284248113 0x94e00e89b6821b 0x166a195cc450855 0x90c090432d8962) (w 0x128613a82d88933 0x97e05580af04bd 0x262a251c5430f0d 0x1fc04544c580fe))) (q (q (w 0x134603f89e68117 0x27e2269c07f1441 0x1fc4d744d580fe 0x1efe03f8a248ed3) (w 0x2afa406c07f1475 0x1fc4ef481180fe 0x1d5e03f875690cb 0x2ba2442c07f13f9)) (q (w 0x1fc45c48a380fe 0x22fe03f8a009173 0x2b5a46cc07f1425 0x1fc4f048f180fe) (w 0x247603f8adc920b 0x5249dc07f163d 0x1fc486401580fe 0x24fe03f898e921b))))))) (q (q (q (q (q (q (w 0x4a492c07f1249 0x1fc5d9401380fe 0x1a6e03f869a9287 0x301a4a3c07f1945) (w 0x1fc521494b80fe 0x58603f8160929f 0x316a4a9c07f19f1 0x1fc6b3498b80fe)) (q (w 0x26be03f8d10931f 0x2d224efc07f1ac5 0x1fc6c749e180fe 0x27e603f8d4e93cf) (w 0xa3a4edc07f13b5 0x1fc25e428f80fe 0x195603f8654897b 0x15da03fc07f0e35))) (q (q (w 0x1b3c46245778a62 0xf0c1ad471b92d6 0x63409049fd841e 0x284e546896a9403) (w 0x293233ec67d13d1 0x19d404549e98d52 0x289617b842c9443 0x22aa51dc67119e5)) (q (w 0x5442f4a439362 0x543f14a698026 0x28c0f34abf8026 0x79e0ba8179032e) (w 0x29a256bc40106c9 0x18144994add82a2 0x1b344ba4ae98bfe 0x1b0c4b14b1b92ce)))) (q (q (q (w 0x355a58dcb1b0d82 0x2c444034b1f845e 0x2d2630a8c8a966f 0x22a5d9c58d0e11) (w 0xd741af823501fe 0x1c1a603cd4d11e2 0x31161e1864f0abe 0x221262dc22704b9)) (q (w 0x2c2a643cd4d11e2 0x1a7a651c08b11e2 0x201a34ec69d015e 0x7440454cf981b2) (w 0xf3417384249a23 0x355e009883c9a9f 0x2d026b1c5850e01 0x359e45786490c8e))) (q (q (w 0x146e380851b0bc9 0x363e0ee81cd0115 0x27d26dec5850e11 0xe1c62949f581fe) (w 0x370e0a4808a9b83 0x5ea6abc0151aad 0x5340634dcd80ba 0x2ea65d4897c9bcb)) (q (w 0x379e1bf822f0821 0x134a3adcc990eb5 0x1eac3794c999a9a 0x15344b74d979b2e) (w 0x201a6f6c95d1bd3 0x83c5ef4def81b6 0x37c622c852497bf 0x1c926f9c2e90491))))) (q (q (q (q (w 0x2b5440b4df58402 0x2dfa6fbc02d0062 0xf545804b7f8992 0x28242a689549bf3) (w 0x37ee2a688669413 0x255a6fec4270372 0x38064358dff8ab2 0x6e4701c3bd084d)) (q (w 0xddc174842c9c0b 0x37f61de8dfc9c0f 0x8e2704c54d0ea5 0x8e61b283a5059a) (w 0xe92705c05d0029 0x22a706c36503f6 0x383e006814d15da 0x384601680310a31))) (q (q (w 0x144a709c0930eb9 0x1144229890f0aca 0x109c17a875c88a7 0xb346ba4e15884a) (w 0x385e1d2835d1aeb 0x204658280df1021 0x14a270cc54d110d 0x16cc5c34e1b8a1a)) (q (w 0x2e2e5c589c2970f 0x4ca0e3c1c71a21 0x1772688c04f03a2 0x1acc35b86f713fa) (w 0x36442f49fd8a26 0xc0c188808a9c3b 0x1f543334e1f84ae 0x40423b85229c43)))) (q (q (q (w 0x389604e859a9c47 0x4e409b80a710c9 0x15344ae40a78202 0x388e2e78e2290cb) (w 0x389e2d985f50ef1 0x2562714c0df1c01 0x37c7044e2b8a9a 0x153c4434e2d9bae)) (q (w 0x29c68f8dee9c5f 0x1162718c3810202 0x15344794e3381b6 0x38de2ac886a9c6b) (w 0x38b671689571bb2 0x27f26a2c2f71a89 0x16cc3bc44cf899e 0x38e61e186f693fb))) (q (q (w 0x38ee28c846d1255 0x133e2fc846d099d 0x377a515ca2b1c75 0x3ec09c4e3b870e) (w 0xbc4216413981b6 0x18d4671873e9c7b 0x37ce10c8df299c7 0x38fe3a182f50035)) (q (w 0x3dc3a6874f102a 0x133433184510ad2 0x17741998a27005a 0x297c6ee8ce91b8e) (w 0x17f46ce8e418432 0x391622f89ea9c87 0x391e1e883cb1165 0x390c724c3d11b39)))))) (q (q (q (q (q (w 0x38b41b381111c32 0x2b647204e439c6a 0x22ec440893507a2 0x38b472188ed0222) (w 0x176a720ce2b06ce 0x3902377c6bd0dde 0xbd439f4e419c36 0x1bd43c3842b16ee)) (q (w 0x1ac42da854b0b2a 0x15a42b1845f0b92 0x390e22f889e8a97 0x152c2e486b11a31) (w 0x228444d889f1c86 0x10aa2a5c6070fe2 0x12042428597048a 0x181c44f8e430a96))) (q (q (w 0x157c292846b0776 0x164c240454b9582 0xa3c3e048a188be 0xecc46a8de51c97) (w 0x157c292846b1142 0x152e303854b1582 0x157c6f2828f1be1 0xeec56088db114a)) (q (w 0x4c41b3854b0766 0x17222a5cd9d025e 0x152c29448a188ca 0x296c2668b5a8a97) (w 0x346451386f90db6 0x90c40a834c96b7 0x2d6c2cb84870082 0x242c49c892b0e7e)))) (q (q (q (w 0xbdc3a3854d1026 0x109c2128df90382 0x173c1b38607199e 0x39047168d9d0a96) (w 0x165e1748c728a97 0x15022a5c54b10c9 0xba43a58b35008e 0x2d6e14788028a83)) (q (w 0x22ec3088541112a 0x22dc45e88c11bca 0xf4c72388cb0fea 0xd9c2a583d107aa) (w 0x386c716812f0262 0x26471245419c32 0x15062a08e348a97 0x1d343a78e3f0e3d))) (q (q (w 0xccc0c7866301ee 0x36046ee8ce90662 0x1d3e1e8821914be 0x33a66f2828f10bd) (w 0x1d141d982430849 0x33a423588df090a 0x34d42af88a90a4a 0x24bc3088ac108be)) (q (w 0xf444b789570a52 0x1442674c88b11ee 0x17ec6c08ddd1b8e 0x12e42e645118432) (w 0x33a2231c4631b03 0x2314097813106ce 0x24d2097c5411c5a 0x4c656c89750bfa))))) (q (q (q (q (w 0x31fa2a0c1990825 0x21c2384ce98aaa 0x37e607e8de4810f 0x232a097c12f1bbd) (w 0x22d270dc36906ee 0x36126dbce1b1b6e 0xecc5368a4505ea 0xb4017834a9b0b)) (q (w 0x37ec7248dfc9c37 0x38640978e2d1b6e 0x6dc2154dfd9c6a 0x4bc7004e2585ea) (w 0x8646ac412f9bfa 0x37e606c8df89ab3 0xd326cece2d1b39 0x6c0254dfd8582))) (q (q (w 0x390614787ea9c7f 0x22946c288db1bf2 0x24e456085970ad2 0xf442a688131216) (w 0x36167168db71b3a 0x1f5a450c2091141 0x361470c4df9851e 0x36741e88a089b0b)) (q (w 0x2302504cdfb1b0a 0x38126c2ce2d0ab2 0x36141e88e2d1b6e 0x27cc1a64d859412) (w 0x392615982b71b3b 0x28265048d851c5d 0x38d26c2c2191641 0x35c40094a099412)))) (q (q (q (w 0x6740ab4d71829a 0x13dc27d80f69c5f 0x31fc62586f49c9b 0x393e1d988969897) (w 0x2e7e1a78b9f1581 0x1eac3ee84dd0e5d 0xeaa26ecb590cca 0x310a5acc3a51c5e)) (q (w 0x1d3a621c5fd08da 0xda41e885fb0a22 0x1214120834a8e9f 0x1ae423580e30b92) (w 0x117c5cf851d0a42 0xf44560855f125e 0x11d42f24b9f86d2 0x1bd45cf864f12d6))) (q (q (w 0x25bc3a786d31662 0x244c4a0812f0222 0x38b446283d11036 0x28244ab88f71116) (w 0x2826649833c825f 0x1be626684cb0df1 0x2ce25cfc0df19f5 0x2ce6300863b09be)) (q (w 0xe34717cddf10e1 0x345c0ce84129ca3 0x394e13b87230756 0xdb47028b9f10cd) (w 0x2304097895d07a2 0x38b62a688f31c5a 0x109a6c4cd89171d 0x21aa72ac87106da)))))))) (q (q (q (q (q (q (q (w 0x395e4ab8559173e 0x32f2097ce2d025e 0x15344af4e2d85c6 0x4be0978dda9cb3) (w 0x2d7431a8db51941 0x2e9c6504ddb86da 0x328617a8e2c974f 0x36025aecb5d174d)) (q (w 0x158c37b4ba7896e 0x383c41e46dd8dba 0xcae19581229b03 0x882716cae1100d) (w 0x13dc35e4e5b8cba 0x13e427d81429cbb 0x398601e81229cbf 0x398e107803b04b5))) (q (q (w 0x399626983191365 0x1854733c5450281 0x33bc0904e698972 0x36d631a8db499df) (w 0x176a3dec7370f79 0x193c3504e6b857e 0xba459a4e6d8dea 0x115422785ca9cdf)) (q (w 0x12242fc84728b97 0x3743eb44838906 0x39c64298875051e 0x5a739c2630741) (w 0x1244304e7581ba 0x39e604684d29cef 0x39ee024861104a1 0x39f619e828f1809)))) (q (q (q (w 0x2d8a73fc2270821 0x29d459b4e81851e 0x3547304b3792ce 0x3e601680f89cc3) (w 0x21c2741ce7d106d 0x2394742c8af1d02 0x3a265b188709d0f 0x3a2e1ba8377109d)) (q (w 0x32dc31a85551ccd 0xf541e98a171152 0xa3c570885e9ccf 0x237c2ac886b1d1b) (w 0x399c2a683c30796 0x105c2a6812f1092 0x12641a54e678dda 0x5340f380c68933))) (q (q (w 0x187c29d8b7283cf 0x1d145a686f48a77 0x79e0f3885e969b 0xa3c649828f082e) (w 0x32dc73486ea96e7 0x237c1d98bdd199e 0x38dc2ac86f516e6 0x21241ba8e670da6)) (q (w 0x105c376812f0a9a 0xdd42cb854d1152 0x1bb4097854d1092 0x1cfa5b9ce67082e) (w 0x29d46494e678376 0x23141bf833d0ab2 0x79a734c3c307a2 0x156471b828f1926))))) (q (q (q (q (w 0x1bb420b88a9025e 0xadc4c841e78a9a 0x109c2a2863d0132 0xecc5ee86eb084a) (w 0x1b4c37a81e711be 0x39a4489881b1282 0x25bc097884906f2 0x1bb420b8b731116)) (q (w 0x20f20f3cd350a9a 0xcf41af8a750182 0xf4441a8e8b1062 0xd7a31ec3670786) (w 0x12940ab4b7381f6 0xe9c1d280ff03f6 0xcf406f835f06ba 0x20ba734cb73160a))) (q (q (w 0x182449a4e8f8ab2 0x3a4e2ac88709d23 0x89c4f1812704b9 0xd9c1e180db0fbe) (w 0x3a56546886093c7 0x239274bc63f10dd 0xf0c1e583771cd2 0x278c43c4e9986ce)) (q (w 0xcf4734855901be 0xf0c1e5863d1d32 0x156442b49e386ce 0xcf41e880df1d33) (w 0x18f631e89e306ce 0x278e103863b1a51 0x34a6369863d1701 0x3a6e6aa894f04b1)))) (q (q (q (w 0x399419e8e7f1809 0x18ac4198e8f1a9a 0x1bb420b8a8d1a6a 0xd9c694884d107e) (w 0x2d3a694ce8b1062 0x34a4425822f0da6 0x2d3e74588310c7a 0x1e1a095c4f70255)) (q (w 0xeec6a34d298aaa 0x39962938b069a8f 0xddc747cddf10a5 0x15647178e9d86ce) (w 0x11ac5384e9f86ce 0x29c60808b071386 0x394274fce9f169d 0x3a8674f8b4f0ab2))) (q (q (w 0x15c432086fb1a85 0x117c546846d0ad6 0x10a26a1c85d10d2 0x377c6a144298776) (w 0x15642af8e651bee 0x17e437c8ac11a7e 0x18f41b381e71d42 0x8f43698b4f067e)) (q (w 0x39962e784771d3e 0x156474fcddf10c1 0x39965a783671cca 0x38ca545c5271515) (w 0x4040538a8b13da 0x117c6d94a8b8a4e 0x38be2ac8e2e9c67 0x21b274ec5591d39)))))) (q (q (q (q (q (w 0x3a8e2ac8ea19bbe 0x79c54584751376 0xd9c7178e9d1377 0x70a5a7cb4f1cca) (w 0x2af464c4e6580d6 0x2aa65548b789933 0x4f274ec2f117c9 0xdb4427413d809e)) (q (w 0x3a9e5a78ea5906a 0x38ba74ccddf1d31 0x3a9c1b38e9906da 0x1b4c37a4b4f969e) (w 0xc2e18582589d4f 0x1baa719c6011c65 0xde46df8d3b0832 0x3aa633f8b4f0da6))) (q (q (w 0xd9c7548b1f12e9 0x232c1ba88910222 0x3aa65a7836b06f2 0xde4755cb631d25) (w 0x9dc2084ead969e 0x18ac1538ead044e 0x1b4c37684170dd6 0xdd44488d35115e)) (q (w 0xde41b588cb06ce 0xef47434411969e 0xde469a84110766 0x22bc189833d169e) (w 0xdd444883671a6a 0x2d3c1bc8ea912f2 0x3a1e11382588823 0x40e0818147018d)))) (q (q (q (w 0x212a74dc22f1d35 0x27f26a2c84d1a8a 0x61470a49fd8bde 0x1352754cccf084e) (w 0x12454f4ead80b6 0x2eb46444a9f8086 0x13140bb4eaf85ee 0x1712759c2731d63)) (q (w 0x33a275ac44f08aa 0x10ac0d681bb0a8a 0x22dc3c34eb78dea 0xe640f882209d73) (w 0x3af634184249d77 0x3afe0ba814d002d 0x311a760c1810eb9 0x6143ae4c47989e))) (q (q (w 0x3b161d181709d87 0x932763c2090e49 0x1cfc3a081ef03e6 0x8823a0ccb7199e) (w 0x139a764c34b0662 0x399a3dec04b0f7a 0x3b241a74e67835a 0x1e1c0758ec98ed6)) (q (w 0x882765c65318fe 0x16dc6e387870ed6 0x145a766c5c519b6 0x13dc077834b152e) (w 0x33406a8c8c952f 0x117c3008d0b0b8a 0x11b455c8aa89d9f 0x2ae66ef886e9553))))) (q (q (q (q (w 0x2134768c5590702 0x35144184ed39a36 0x3b5620d8b809a8b 0x331a76bc3c31701) (w 0x3b6636986571daa 0xe0427b8aa91265 0x17bc76c8965109a 0x3b5c1af4ed98b9e)) (q (w 0x1b4c2e78d450202 0x20c417b8cc69a8b 0x3b5c1c08d449daf 0x35162e785ef0cae) (w 0x4040ea80df026d 0x213443783810a4e 0x3b4c1de8ed91a8a 0x18dc5024d4583ce))) (q (q (w 0x281420d86f4940b 0x281636986571a36 0x246c4bc874f1191 0x281444788231292) (w 0x35166a285cf0bde 0x18dc32b82f70d19 0x3b4c76a8b0e9da7 0x1b4c2e786ed0c6e)) (q (w 0x2c3e2e785ef1a36 0x7dc320854519a1 0x334636986eb196e 0x8e611c8d25074d) (w 0x5a769cae1002d 0xa3c73a833d06ae 0x34fc66883b311c6 0x27f4456855910de)))) (q (q (q (w 0x223c41189491236 0x173c20886d3161e 0xf446bf893293fb 0x223c4a4891b1192) (w 0x17bc6a289fd140a 0x32fa2f7c5cf0822 0x361c40349fd996e 0x22bc4728871051e)) (q (w 0x346c1dd83b3077a 0x3aba502c1e7109e 0x88c127802b012e 0x1a542a287b30ee2) (w 0xbdc31b8eb51826 0x39a2587c3d307a2 0x2eb45874cbf8702 0x2e1434a4b0f85ee))) (q (q (w 0x2e162af81a90c6e 0x79c58786f70856 0x2f2c37684170e2a 0x10442aa82f70c0e) (w 0x28162f78a050da6 0x37e2668c02b1c25 0x21d443c88531b0e 0x1bac1dd83b3077a)) (q (w 0x281441886d31222 0x39e47574a0583ce 0xeec45785550a8a 0xf4468d88e51196) (w 0x209c48f88290796 0x180c2ae8871129a 0x104448f88271d6e 0x2c3a6a2c2f70da6))))))) (q (q (q (q (q (q (w 0x1bda587c5550c1a 0x18340f38bf5170a 0x2f2c58786d305ee 0x105c38a84111a8a) (w 0x28142f786d30dda 0xf0c57087d6961f 0x2e164298875051e 0x3546a2c04d0241)) (q (w 0xbec3978bd3031e 0x1e1c39b8e670856 0x1bdc329865b0f66 0x21e47678b850dea) (w 0x244452683b30a8a 0x1564441887d0fda 0x1b4c20885551a8e 0x3262441ca05161e))) (q (q (w 0x238c4648a058702 0x2c3e06f83cb07a2 0x238c1478d87002d 0x2c3c37b8ea90766) (w 0x156469a886f115a 0x1b4c20881e70b22 0x2c3e42689491046 0x223a5c2cea90ded)) (q (w 0xa3c7694b0f961e 0x32661e183cb11c6 0x7dc66785450f55 0xa3c75f4d7f8aaa) (w 0x171c2848c009bf3 0x151464585b519b6 0x15bc6c84c018aaa 0x300431887ab0cca)))) (q (q (q (w 0x6a421582e305ea 0x238c1478e751bf2 0x1bd437b8d7f0766 0x34d42aa88ad1932) (w 0x252441186d30c0e 0x10442ac886f1236 0x220c4478b0f12f2 0x2f4464245ef8bde)) (q (w 0x220e2a28425084e 0x3a62587c37f1cd1 0x384e41a8d7f871a 0x20bc419837f1cf9) (w 0x2162587cb0f1d33 0x38ee58788371c76 0x22161c38b051109 0x15646a38e3b1c25))) (q (q (w 0x17bc1e183cb07a2 0x3946728884e9d53 0x20fa1a9c3531b01 0x18dc2a28ecd08be) (w 0x155432d8e99106a 0x8f45c086f51a8e 0x210441d84110da6 0x182c41f4d818ab2)) (q (w 0x3aa42ac8e511b02 0x15544414d818bde 0x21046c088370766 0x3aa436987e51076) (w 0x3af437548838822 0x26ee1c689ba9b03 0x384c766845f1d3d 0x18dc75a85451376))))) (q (q (q (q (w 0x2e045e5823d071a 0x156437a865b0aaa 0x39442ff84110da6 0x360437a49bb8ab2) (w 0x26ec4414d818da6 0xcf2441c5ef1d52 0x321465649bb9d0a 0x1fc444d8c6b1c27)) (q (w 0x2d9408e4e519906 0x3aa61bf835f01c6 0x215c1478ae11005 0x346c20e8ea9112a) (w 0x351c2ac83d10786 0x3aa62f788830822 0xdfc19e8a751821 0x15647548e4710b2))) (q (q (w 0x3aa62f783c30796 0x10aa716c28f1c59 0x194c32d87871cce 0x247c36984110dea) (w 0x3abe2a2894d104e 0x247c11e8ecb0de9 0x1554465894d104e 0xb9c69d86d30a8a)) (q (w 0x15542088eaf05f6 0x15642f789bb06fe 0x3abe7548d471106 0xdfc19e8e7f16c5) (w 0x2f0c073853a96c7 0xe6c5148ac10dea 0x14ee19786d31446 0x14ec3a281f11451)))) (q (q (q (w 0xcbc5db81ad0376 0x23941d98b631196 0x209c4a688711d5e 0x351c2f786ed082e) (w 0x10444418ea90ab2 0x6ec17d842a8a77 0x2f4c2988c6c96c7 0x39fe1bf833c976f)) (q (w 0x15142848c8d0b89 0x3abe45b87f50c6e 0x18dc75a85451d95 0x2e047578e1b0cb6) (w 0x2d8c5db80d5019a 0x155437a86530cb6 0x10443698bcb1582 0x32473f823d0bfe))) (q (q (w 0x196c5b18bcb176e 0x2b042aa86f50ca6 0x3aa429d88830da6 0x22b229dc5ef0822) (w 0x15644378c991a6a 0x36d44c948838a76 0x10942138571056e 0x1b4c2088ac10dea)) (q (w 0x2ae24c9c5450aaa 0x14ec2f7838d0ab2 0x109415b8b269573 0x10440f385911326) (w 0x2f624c9c6d30dea 0x1514284878717a6 0x1312593c5550b8a 0x29bc139827b0956)))))) (q (q (q (q (q (w 0x14245514c99854e 0x17c42d985c5164e 0x357400b4aa38cba 0x322c309864b0982) (w 0x326431585451546 0xdfc21588c905b6 0x37e42aa833d0352 0x238c1478d7d1cea)) (q (w 0x264c1dd83b3115a 0x21bc56086f50abe 0x220c55c884d0ab2 0x8f420881e70b22) (w 0x252441186d30bde 0x14ee29d89791236 0x10b22f7c815069d 0x41c0454823836e))) (q (q (w 0x12cc2734883806a 0x93a551c68d0d26 0x1fb417b8ab98c1a 0x1222754c02b005e) (w 0x16dc22f85c50d12 0x246616689189d5f 0x4e2098c23d0261 0xc45bf41398702)) (q (w 0x4ae366812a96ff 0x279a5b9c38116e5 0xe1c64349e78e1a 0x387e0078e1e990f) (w 0x36126acc6d11ab1 0x8f40014d858bea 0x35de1478d768007 0x19525b7c37b16dd)))) (q (q (q (w 0x115464646559a9a 0x28ae3668a2a991b 0x2d9a545c3811515 0x2c144a34b6787c2) (w 0x10f611e843c928f 0x310a2fac5f51b05 0xac54f4c438d9a 0x14463648510953f)) (q (w 0x312a26ec4cd09b9 0xeec6ed4c4b8df2 0x36d61dd8db49b07 0x3612634c6ad18d1) (w 0xddc5124d858d9e 0x376e3028dce944b 0x2a7a2f9c5f3170d 0xdc42884a9f898e))) (q (q (w 0xd4e14783528a23 0x31a25c3c2df1b69 0x2647614c6989ee 0xd3a6dac427084a) (w 0x61e0c58187144e 0x367632d82151b39 0xcbc36f8ebb0e89 0x2f4435a834e9d6f)) (q (w 0x19fc29d4ebb8302 0x38c42938de89d7b 0x213a718cba912ea 0x232a75fcebd0d7e) (w 0x1b1c3768e319c62 0x3afc75e86bf0d96 0x201c0828de49d7b 0x351c4578e85051e))))) (q (q (q (q (w 0x157443886ed1752 0x19fc29d86bf1d7a 0xf2c1d984248abb 0xbdc1ba855d11ca) (w 0x19fc29d86bf1d7a 0x351e05486548abb 0x201a6f2c37f045e 0xdfc54a8de51bce)) (q (w 0x25d42ae8891045e 0x1b1c37684171752 0x232c33f853b0d7e 0x19fc29d86bf0d96) (w 0x37962aa8ece8abb 0x13143934ebd8c6e 0x1240218b7e8e4f 0x2a9275fcad50242))) (q (q (w 0xd7a4f9c6cb13e6 0xdfc6294ec386fe 0x369c0dd825298a7 0xde408e811f1a16) (w 0x3b2e1bf8a9c84a7 0x113c22a85ff0b91 0x1846878b409d9f 0x104c0bb8ac5034a)) (q (w 0xeac167827b098a 0x343e414814d15c2 0xf0c4278cbf1195 0x3b4e1e588e507a2) (w 0x3b5642783811c5d 0x213a76bc6410b89 0x2b144034e2f9c5e 0x165c457828f1db3)))) (q (q (q (w 0x156443880df03aa 0x10447698e2f1396 0xe6a717c84f03ce 0x37c0ea8175027e) (w 0xcbc1d9855910e2 0x3b4c3698e2f11ca 0x3b54465884f03ce 0x3b4e3b887dc9c5f)) (q (w 0xb0430f8eb70cca 0xcbc3a28a290dea 0x3ade65887448ccb 0x1b1c3658e31109d) (w 0x3222717c6ed1c5e 0x389c0fb88331cf2 0x2c1441d88410fca 0x15141e588370786))) (q (q (w 0x16442088b850aaa 0x20bc42087e503ce 0x3b12582c6d30ab2 0x1d5c26282a5180a) (w 0x286470b87bf051e 0x20dc4198d4d143e 0x20bc58283b30776 0x1afc0f3823d0ab2)) (q (w 0x2c3c41b4b058b9e 0x190c1e183cb0ab2 0x1afc2ae86eb1326 0x20ec42087e51c5e) (w 0x20da587c8310da6 0xef41d983bb1d32 0x14ec5828831161e 0x1772582ce2f0d7e))))))))) (q (q (q (q (q (q (q (q (w 0x32fa587c031005e 0x16cc5878b850786 0x2f2c2fd81e70b22 0x38c62ac86bf0822) (w 0xf2c73ccddf10b1 0x2f2c2d98b0f170a 0x17ec0f385911c62 0x1b4c2ac86bf0822)) (q (w 0x29c62938a709c63 0x377c42e8afd10d1 0x16cc2aa8b0f14e2 0x1974046855f0d7e) (w 0xffc37a86f70116 0x353470b83c307fa 0x34fc2e786bf03ce 0x29c41d98e7894e3))) (q (q (w 0x1b4c2fd83bd047a 0x350c0954a719c62 0x3a7c2fc8ddf10d2 0x2f2c7478a8b1bee) (w 0x38bc35f81e71a7e 0x2c1453886d30ab2 0xecc5c24a719c5e 0x39f441b8b058796)) (q (w 0x164435f8d351066 0x20bc36988410fca 0x1afc0f384110ab2 0x350c74d88309a87) (w 0x1afc29d884b1a9a 0x21546e587de9a87 0x34d419e80df01b6 0x21626e5c5591d42)))) (q (q (q (w 0x1b4c5e587e9160a 0x10446e586bf1bbe 0x350c2ac81e70b22 0x351c6f34b058d7e) (w 0x36c42987df045e 0x105c376833d01be 0x351e717895c9a87 0x355a717c4b90c31)) (q (w 0x3502718cb031b16 0x35061cc8d7b1a7e 0x208a73cc55b0f55 0xa3c3a44e7d85ea) (w 0x3a6e23084849d1f 0x130e27686490985 0x2a9276ac6411911 0x19241564cd799ae))) (q (q (w 0x3b761dd88949db7 0x335a5a6c6cb1699 0x26540454cd781de 0x1d063a086bc932b) (w 0x5c602d8b0d02e1 0xff43ab808b098a 0x1ed427543ff87fe 0x356c2424edf8e7a)) (q (w 0x197428984fd09fe 0x35ec2ec82130de2 0x84e23685b30c12 0x21c227ec45d0909) (w 0x3b8e4578ee19c5a 0x3b966a387631a6a 0xf0c49a889112ba 0x3b167628b2e9dcf))))) (q (q (q (q (w 0x25e44388e8507fd 0x20a42ae85591dca 0x351c1ba8597115e 0x2244773893512ba) (w 0x26ee2ac89ba87ff 0x25746a383750b2e 0xf4408884170722 0x22446a383ff1196)) (q (w 0x257469a89ba87ff 0x2a444149bb86fe 0x2a61bf8c53045e 0x201a1ffc9bb07fd) (w 0x1564438828f1a1e 0x257445786ed082e 0x109a1ffc3ff1a6a 0x190431887871cce))) (q (q (w 0xdd436986eb1a7e 0xf2c21349bb8a8a 0x135c2444d0f8766 0x157c68781a90b56) (w 0x1bb45d4852b1582 0x117c02483cb0222 0x351c1ba89350c12 0xdd41d984268b57)) (q (w 0x198427e87289dcb 0x1f3c3ce874308e6 0x2b0437a85730f9a 0x32428544fd8da6) (w 0x1ab41cd813f02ea 0x6b40dd84fd0d5e 0x16ac2868ee50352 0x117c43885451376)))) (q (q (q (w 0x2534413891f0ec6 0x18241d985910da6 0xf2c6a389350092 0x22444ae83ff11ca) (w 0x8bc18580a889fb 0x10443638ba912ea 0x15744bc86ed06ce 0x34d469e89908617)) (q (w 0x5ca208c55d0da6 0x34945ca80510142 0x25d4629822f130e 0x6a40dd82db0822) (w 0x2ea45ee8427084a 0x253441381110dda 0x21c41d9823d0796 0xdfc1858d470ab2))) (q (q (w 0x34d469f899080a3 0x261a208c55d0da6 0x10444ba80a91652 0x109c21281bb05b6) (w 0x2534413811117ba 0x351c1d9823d0796 0x146028837f0616 0xf2c36984110cc9)) (q (w 0x2914365855d0766 0xdac68781ad0376 0x209c6a380511196 0x257411e83b3129a) (w 0x37b41ff88e509fa 0x2a65ce811e80a3 0x28c425c85311691 0x14944df853e8617)))))) (q (q (q (q (q (w 0x104631283aa87ff 0x47227ec0491cdd 0x362472345ab8176 0x2dda312c3c307a2) (w 0x175c1a546658b86 0x133c37885d88d5f 0x16cc2f8892b08da 0x29f4765895512b2)) (q (w 0x18f442288871182 0xf0c35f836706ee 0x2a0a31ec05107a2 0x20dc46e87638702) (w 0x211c1c08dca930f 0x26ee1e583c3130e 0x11c54d809b0905 0x322441887a305ea))) (q (q (w 0x19043188e990f0e 0x117c37585590a8a 0x20ec420883f0da6 0x26ea53ec0510fca) (w 0x29f41c0876314e2 0xf441e583c3130e 0x1dac1098c46930f 0x1e1c41882f5008e)) (q (w 0x155474c85451912 0x20fc2ac81f70c0a 0xf2c41d8841106e 0x1afc6fb83d307a2) (w 0x21e2023c50d00a2 0x2c1465f88e11d96 0x261c023838114e2 0x1441e883cb0786)))) (q (q (q (w 0x211465f88da808f 0x27c41e583c3008e 0x215c6c38b5a808f 0x391c44a85590427) (w 0x27c402388351182 0x130a023c63d07a2 0x20cc4178e3108ae 0x21e2261c83708af)) (q (w 0xe045388b051cd2 0x14435f853b0986 0x130e1e883cb0786 0x229443383811021) (w 0x38ec261884511b6 0xef41dd83cb0786 0x391c10988948987 0xeec1de84c3106a))) (q (q (w 0x365a023c3d1008e 0x84e5e5878717b2 0x1441c08a711609 0x4bc0f388448987) (w 0x14435f86ed082e 0x20c2023c0470c7b 0x2d3c4f88e99170a 0x21043f280510d7e)) (q (w 0x20f2408c5590da6 0x13141a94987801a 0x301422b83fd130e 0x20441dd8833051e) (w 0x14ec023863d0b22 0x156441780510d7e 0x15745c2899286a7 0x1b4c02886bf169e))))) (q (q (q (q (w 0xd4c41b83b308af 0x1f94023863d0b22 0xd4e2ac88411076 0x29c41c08d431d45) (w 0x130e19f83810986 0xd4a408c2b71b69 0x3a0a1a9c5590986 0x2e14419882f0766)) (q (w 0x164436985970ab2 0x2d3c42087e50c7a 0x8f41c880510d7e 0x23bc76644c3882e) (w 0x15ac3748a8d0b8a 0x1eaa477c45f0c0a 0x15144ddc21300e2 0x28b447786e9151a))) (q (q (w 0x210441d860508be 0x155435f86f51582 0x16444c9883f0da6 0x1f9441d88410aba) (w 0x130c02886bf169e 0x200a261c63d106a 0x22cc06f828f158a 0x115c0ea88950766)) (q (w 0x1fd445b88570b2e 0x1afc5a786f90b22 0x385222bc55900a2 0x1afc66784271d76) (w 0x210670d80510df2 0x1afc3a7845116f5 0x3994215474f80a2 0x1ca464587ab0ec2)))) (q (q (q (w 0x2d3c2ae856b0ae2 0x26ec02886f90d7e 0x14435f86f50aba 0x23bc3748eb491df) (w 0x2b0422f8a2d0a8a 0x1afc36986f50aaa 0x2b143e048ef80a2 0x227c0ea80df051e)) (q (w 0x23bc4c9c86111aa 0x21042cb83b311df 0x1be470d874f0b22 0x14435f8b4f0c0e) (w 0x130c31e855908ae 0x130c6bf887688af 0x1d3e023835308ae 0x6dc0d58e491321))) (q (q (w 0x386c35f8425084e 0x10920dbc0510df2 0x1be456086f51022 0x1b4c02886bf1c36) (w 0x164402886bf169e 0x20463748a8c8df3 0x2044440838d1d3d 0xecc1dd859111de)) (q (w 0x18144c948118df2 0x1441dd83b31022 0x130c31e85590df2 0x1d3c023835308ae) (w 0x19040d589c486a7 0x7dc2138ccf0a92 0x389436983bd0dd6 0x24e4023805106ee))))))) (q (q (q (q (q (q (w 0x115e1a9890b1026 0x35046bd8335043d 0x358467344c39a7e 0x236c04686548df3) (w 0x35ec261872f041e 0x11d437c89591a7e 0x230440989391256 0x1bd43278955110e)) (q (w 0x1ecc3b880510d7e 0x15242b8862b0c82 0x130e5608a3103ee 0x2a2c4aa8d1b12b6) (w 0x1afc1b3836d1182 0x221c028890b1272 0x360232ac3bd0da6 0x130a37cc0510d7e))) (q (q (w 0x242c49c80510d7e 0xef437c895b0da6 0x6dc4608a8b12aa 0x195437c8887071a) (w 0xef44f883bd114a 0x2114023863d08ae 0x2b143f541b786a6 0x236c06f8457851e)) (q (w 0x165c5c288a50766 0x24e402385910da6 0x6dc43381d51026 0xddc35f863d108a) (w 0x2112023c05106a6 0x6dc43384c3973e 0x11e1a98047110e 0x22520dbc8010f0d)))) (q (q (q (w 0xeec7274353851e 0x302c2aa8bb68cab 0x1afc1bc86d31796 0x2b0469f865d00a2) (w 0x14435f86d30dea 0x9cc39389028df3 0x1f842888abe8e9f 0x2e3c08485ed0a4a)) (q (w 0x16c04584d305a6 0x129c3a783a50552 0x2b042af87570936 0x1afc36986f50c9e) (w 0x5340a4845900a2 0x37d42e44511851e 0x15145168c8d0f5a 0x210622f87c09023))) (q (q (w 0x1bd45e588119022 0x181c22680d5019a 0x1b4c0a6828f0aaa 0x5343cc80510d7e) (w 0x155440848ef851e 0x35c45fd844d0c0e 0x5e40ba80610352 0x1bd45e5828f11de)) (q (w 0x14435f83790da6 0x35f406a80cd0192 0x14435f8ac10abe 0x240c27986a09023) (w 0x1d5c288816d0552 0x1afc36986f50c9e 0x5240a6815100a2 0x79c0a687e1191e))))) (q (q (q (q (w 0x1b4c37a864f051e 0xaa2288c0510d7e 0x7640e589030eae 0x8dc2f648ef82ee) (w 0xa3c22c827309a6 0x8f447783ab00b6 0x23be14787e1191e 0x264e6ae80611ae1)) (q (w 0x14446be88ef01ba 0x157c32788110df2 0x79c0888ac10dea 0x144636980510d7e) (w 0xde45408ae11c95 0xa7c64c481180a2 0xa7e1d4817902ea 0x1d5c477c74f054d))) (q (q (w 0x362c14f814d0292 0xa7c0a688031612 0x10746c588110192 0x79c28883c307a2) (w 0xa7e14780510d7e 0x369a288c3c3074d 0x1f04408c6050dd2 0x35747568ac49377)) (q (w 0x3262538c00d01ba 0xc4c06481751afa 0x157c53887d71376 0x1afc0f385111582) (w 0x240a4ddc28f00a2 0xa9c4d9827b0956 0x5343eb8cfd0626 0xa7c4dd81510292)))) (q (q (q (w 0xa3c02886bf0a76 0x12ac1518eb2853f 0xeaa481cd8b0752 0x1be460049bb8546) (w 0x5e40d480c90856 0xf0c37a89bb02ee 0x29c422686071206 0xa3c35f81e70aba)) (q (w 0x1441bc862b0da6 0x5b43df8c768df3 0x2a2e3a782a494fb 0x2a2c0648da70f81) (w 0x12ac303875714fa 0x1be40a88149029a 0x1afc0f384170222 0x191c315828f00a2))) (q (q (w 0x1aba37cc23d0c92 0x2afc3f08cd701de 0x42416985250bda 0xf0c22c81110116) (w 0x2642169c4ab0c9e 0x48c5e982b7012a 0x5e40d480c90856 0x2b0437a89bb02ee)) (q (w 0x29c448187990786 0xa3c14281e70aba 0xde435f86d31796 0x157c16945ed80a2) (w 0x189468c86f5074a 0xa8c02d87bf171e 0x52402886bf06f2 0x53414781510956)))))) (q (q (q (q (q (w 0x3246d587c08547 0x1d5c15182a50e9e 0x5440a4814d0956 0x192436986f90bda) (w 0xa3c14f862b0c8e 0x14435f853b03ce 0xa8e50587de853f 0x1712169c45f10c1)) (q (w 0x151464685c919aa 0xb4e05982d30bdb 0x1fa442e88630546 0x144303897f0aaa) (w 0x66c0ce8e0c8547 0x3c4fd87571ca6 0xa8c169819b8fbe 0x1bb420b860712fe))) (q (q (w 0x1fa442e88630a76 0x14435f829f0aaa 0x2b042af853e8547 0x18961d383c305a7) (w 0xf0c73646af968a 0x79c35784ed074e 0x9ec02886bf0da6 0x1abe4298313054e)) (q (w 0x554045805f1689 0x1abc0cd800d02a6 0xab4153827304f6 0x105c15188530626) (w 0x14435f853b0dda 0x1afc312419b853e 0x191c3248b4500a2 0x394c1aa81fc8547)))) (q (q (q (w 0x38413b8723067a 0x2d1415181550fbe 0xa7c0cd86470c92 0x14ec37684170222) (w 0x5d20aac0510d7e 0xff43e8800f098a 0xcf41c883a706ae 0x79c08883bb082e)) (q (w 0x66e02886bf047a 0x19419184ed0d41 0x14fc5a8429f847a 0x193c68b829f00ba) (w 0xf0c56086f50abe 0x1b4c0f38417074e 0x1f446d680510d7e 0xa7e0cd83bb01ba))) (q (q (w 0x3c1d4827d1d61 0xa8c68b8eb08547 0x3743e8800f053e 0x14435f81e70336) (w 0x15040ba419b8776 0xdfc1d383ab059e 0xa7e43a86ed067a 0x324191c811113d)) (q (w 0x66c20b829f06ab 0x55402886bf0a76 0x9f468a419b8776 0x1f4400782a3098a) (w 0x79c1dd817901ba 0x13040bb80510d7e 0x5540cd84110c9a 0xd2c07782128337))))) (q (q (q (q (w 0x1bd433182c10cc2 0x34fc57e8b268427 0xf7c45585b30be2 0x1bd432786290c56) (w 0xe9420983c31582 0x19413f808d00fa 0x164437684170fa2 0x226c3f88bcb03ce)) (q (w 0x1afc1bc86d30aaa 0xeec5a8861300a2 0xe941648da480cb 0x1743e884bd04fa) (w 0x5ac03284ed0982 0x54402886bf03ce 0x1961dd814d0292 0x131413e8d150749))) (q (q (w 0x14435f81e7001e 0x534032817b0fa2 0x1441dd83550776 0x14435f853b0336) (w 0xeec42a406582aa 0x17b2032c15500ca 0x234c0598155873a 0x1fe45e5887912fe)) (q (w 0x1b4c2aa88d119fe 0x1941d980510d7e 0x13142508b468337 0xd2c10781750a7e) (w 0x234c00680c701c6 0x2b0437a855f0c9e 0xdfc72388b3081a 0x66c1898cfd067a)))) (q (q (q (w 0x79c37684171822 0x14435f853b06f2 0xecc36980650caa 0x5d463c84c48337) (w 0x3c088833d0722 0x13143ab8d9a853f 0xc0e5816f0547 0x3c0888879053e)) (q (w 0xdfc72382d2853f 0xb2602886bf067a 0x94a169c37f1d0d 0x2f4c3698bcb0dd2) (w 0x1441bc86bf1582 0x9c411282d884a7 0x94c07181a70116 0x157c5e9864f0426))) (q (q (w 0x22cc2068ac10dea 0x5dc02d82d31c8e 0x16442ae86ed082e 0x15544688cff03ce) (w 0x8f400786d30766 0x5416480c90a5e 0x14ec67e8313162a 0x14435f83790caa)) (q (w 0x84e6cd84c4834f 0x5416481a702de 0xa7c1898cfd162a 0x79c20b819b001e) (w 0xecc35f86550a76 0x12920cdc05100ca 0x191c3248b47029e 0x2b340418307055a)))))))) (q (q (q (q (q (q (w 0xc0ec81cb02d6 0x195429d81e70222 0x21e40cd80510d7e 0xa8a0d3c0650766) (w 0x3c00181cb02d6 0x79c0888879034e 0x195402886bf0a76 0x69e0cd83b300ca)) (q (w 0x22c5a386471859 0x234c006814f028e 0x53c469414780b6 0x51c1568647168e) (w 0x33f4189819b0766 0x14435f853b034e 0x7f20a3c0650caa 0x22c138814f844a))) (q (q (w 0x896007817b00b6 0xab43158da711a9 0x52c11280c902da 0x33f41898b15002a) (w 0x52c0b582128297 0x69c1898147001e 0x79c1d98cff0336 0x195402886bf0a76)) (q (w 0xecc42c414780ca 0xef403281470297 0x51e0fb8c6c80cb 0x2541e983d50a8a) (w 0xde42aa842d0246 0x2f2a0cdc05100ca 0x1afc0cd81a78da6 0x32343a0421380a2)))) (q (q (q (w 0x1441bc86bf0c0e 0x454112c3d507a2 0x32342e442538726 0x91e1228247053f) (w 0x15744c882530242 0x3345fd83d307aa 0x15542a286d301aa 0x10b410985050a12)) (q (w 0x94e032805106f2 0x214c43b84d310e9 0xa8e0468cb70fde 0xa8c3698bcb04a5) (w 0x1afc032855907a2 0xf540a3425380a2 0x15542a282a307a6 0x15641e8806506f2))) (q (q (w 0x1845da42a380a2 0x21d46c58b0302f6 0x181c12742c990a6 0x14141648225005e) (w 0x32406680d50232 0x151436984210546 0x6a403283790aaa 0xe4c2ac83c304a6)) (q (w 0x1afc3698bcb00a2 0x370a112cd3500a2 0x94e13988570fee 0xcf4153837f074e) (w 0xa8c73f88948547 0x3240468a310c56 0x2fec10982db1322 0xf0c032855d085a))))) (q (q (q (q (w 0x8f41e983d507a2 0x1afc1bc81a7044a 0x215a109c55900a2 0xa8c19e89b306fe) (w 0x7dc63542a38626 0xa8c064814685a7 0x15142aa862b05a6 0x19410981bb1462)) (q (w 0xf541e883c30a76 0xde40d3822507a6 0x34d42ac80510d7e 0x31ac01488ee828f) (w 0x34d411e82db1322 0x1e6430385ec8427 0x8964fd87d7089a 0x84c1128d3518d5))) (q (q (w 0x14240ba8149029a 0x337406480cd01aa 0x18ac15b861518da 0x28c437a85450aaa) (w 0x69c0f3855d0da6 0x6a4212809905b6 0x51c21381ad036a 0x19402886bf06f2)) (q (w 0x3b2c4f588e0828f 0x1af443c872d03de 0x7dc64689fd0f66 0x33406a85090a0a) (w 0xf541e186bf034e 0x1b4c46887f907a6 0x391c03285550a8a 0x79e0a383cb00a2)))) (q (q (q (w 0x66c0dd81f71389 0xf5435f81a703ce 0x151446887f907a6 0xf2c02880650aaa) (w 0x20043c0419b828e 0xc69a899105fe 0x15142aa82b70c2a 0x4443698a310dea)) (q (w 0x2640a381a70aba 0x109c0d681a9084a 0x14435f83790336 0x323435e406580ca) (w 0x2b2c67941478dca 0x22c445488ad114e 0x21b451d88688337 0x69e439886b10de))) (q (q (w 0x22c019803704b5 0x66c13981a70292 0x1ac41d383a50bc2 0x120c23781470dd6) (w 0x1e8c04685090a0a 0x1ecc39681e90f0e 0x3bc198854d00ce 0x1cb41f486670692)) (q (w 0x1e1c3d987910faa 0x35406683930786 0xb44045406780ce 0x1c2c0a48703074a) (w 0x246c42e8923074e 0x155403388051226 0x2340fb83c30a9a 0x25404e81210a8a)))))) (q (q (q (q (w 0x19421682db05f6 0x225476588aa80cf 0xe9c12983a4828f 0x1b140a3833d06fe) (w 0x3241e180670d82 0x134c63b4067811a 0x51e42988750fde 0x19c0a382f50859)) (q (w 0x32420b8111011a 0x241068ece80cf 0x3544c88555190a 0x262a2873d0eca) (w 0xcfc004823d18ed 0x4442168bfb14a2 0x3241c98065082e 0x1c2c507400980ce))) (q (q (w 0x22a445688a700cf 0xdfc75c419b9162 0xbfc3be833d03ee 0x17fc2e241e7847a) (w 0x79c2848c8d0c6e 0x79e2aa80c90a8a 0x51c44581d90591 0x105c284824710a6)) (q (w 0x15540f385450192 0x44421681210a9a 0xf3c0c680d5019a 0xf0c004806f00d2) (w 0x3212004c3c31dc6 0x151404a89910aaa 0x28545fd812317c2 0x10b404a812283cf)))) (q (q (q (w 0xb6016811c83df 0xfa43c981ef0e86 0x241c9806503ce 0x7dc13681f883cf) (w 0xd141228aad0eee 0x39845f080770692 0xbd45fd811d0246 0x79c0048393142a)) (q (w 0x79c605802d14a2 0x303c004839300ca 0xf0c77140098012 0x2712004c009005b) (w 0x79e2a281f70aaa 0x240f7c2b50859 0x241bc8ee28013 0x243a004c5590786))) (q (q (w 0x2e1c65d887f00ce 0x15540a08575197a 0x1f4c17880650a9a 0x151431a82ef0e5e) (w 0x7e61e183cf17f6 0xfa452881b70f21 0x98c101829a836f 0x1c9439c8059074a)) (w 0x109c7ad0e3a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,837757501822672937),(2,36874635845224189064003615),(4,3793021069265992726899484816310297),(5,163421384845592134983488684036),(9,128657491853459),(10,128657491853475),(11,131952268165232),(13,3837174995301750325253),(22,842239105244168220),(35,8523358232),(37,9740205143287027277828),(38,9740205152083120300036),(40,8523808833),(41,11275468937),(42,11275534473),(50,69824693149721),(51,1148550411231879358),(59,14942214005766452543494),(63,77378373740823015798841478),(67,252561531298705554139634515972),(68,4464503913093844582425),(69,95668115996806),(83,7969961814929762885780),(84,3854110942182333391242528615989256),(107,11031657420266587078702),(114,1035916984737120284),(118,1764762774112797123438590556241924),(123,10256777031044749778962),(124,212949262803023434589264822288),(129,824246153520513171),(132,819742003801809042),(133,963857191877664914),(134,4464404832802799280176),(135,117659959255191),(148,55617081717386495095152791),(149,463922444504834121),(151,1144037463540572278),(152,15435898921),(156,972878135094829192),(158,65288783422205408773832849),(160,554629177676250378731163729936),(163,3894685684256306354245430201876508),(165,837755296960454684),(167,96218677321891),(170,253187362677321378651644766906423380590596),(176,77380661164109753815924870),(184,472949618783115373578147758225),(191,1153061708313116735),(195,38387748483619838664892443),(196,4501537032622934736915),(205,57430322679171374027292716),(211,47152756048936352422215708),(219,171519927024707141667550758737006783873040),(227,783714856385847430),(243,210473383167237590999841767430),(247,2398360489347873366048),(251,876604),(252,947887849837286222443071827128002695215185945),(265,1164836550937158256315074661259538456090956923612090646532),(271,10846928735012546469922),(272,10847144907794660253730),(273,10847144912193109418018),(278,140203236122793),(283,819750800968704162),(284,569517102613229330870981378200),(285,1035927981531660455),(303,941353488532947089),(306,631417430340982836227918454809),(327,102815948365981),(335,2109593451563702786389035813224452),(356,470473738409338154449186914332),(362,9445881488110156898454),(368,508967238012100653),(382,1582186420220897410657437207363590),(389,314470623997072403198013571121),(401,6346224943644335767572),(402,1080969475564863656),(404,72542633555360055442088102),(405,3732381840978005686529868502867988),(406,53332622811168),(412,6789194545579406065808),(421,279253966913847318),(425,6899902028320287932460),(433,7010591510957521100953),(470,1148520721598988442),(499,119686534117683002794442758),(511,8191340775256224088216),(517,633902376219525147458331271326),(519,1825580282690812405835944039596036),(532,292768063861137440),(537,1085473625283469366),(541,1153061708514549982),(542,77680605191223622079815721),(553,963840147165290563),(555,6899861494274374926420),(556,13355991186),(561,57180309528612),(563,11953868503918762827780),(564,1144037465621479582),(567,179226167279687),(568,179227241021511),(569,179227241136199),(570,1753287),(571,1884359),(577,98531918798011668768522248),(582,122604070289470),(585,4685936897923196837929),(587,14942340130748496445506),(588,153521491862224305927865180182),(589,112710814679174),(593,14499618276827757903938),(594,120407396073606),(595,129203489095814),(597,128657491853447),(602,4169256928723025199145),(606,56523702268096275570393232),(609,92919269326872),(610,1013405584475791494),(615,3732416491514145223498608512000073),(616,869299743993495686),(617,6899906537417474179206),(618,842261651340263558),(622,18445188629502782599727253331441336326),(624,3837359656632314044433),(627,12396644407632368042000),(628,12396716465226405969936),(629,12396716473473078755344),(632,9445818464105129156753),(634,123159329734800),(638,2693517399526719430681),(640,14647120165776485146642),(643,869295895367360566),(648,12550619199),(653,9445881514501657534679),(669,1080933737476825153),(677,53332622581777),(686,69826572361793),(688,531478088451285062),(697,12913153249393756520478),(698,12913288357932669026334),(699,1576329145188270110),(702,32643321689590644196352012),(704,18777536198221792675459945463086825478),(710,1008928926708973726),(711,1080995317913796782),(715,292768064398008361),(725,2066179466288630497299),(736,468421093242339333),(741,7248306212),(758,17281688143161834967881982279688437764),(759,7971279148033941498494484494729220),(761,56630553681956),(762,59380540481577),(780,11145165497776068276387617025959889626595806380050),(784,4501537039771236974642),(790,62129588469796),(794,7181140013),(796,973055026870041147377426382884),(798,123153825669144),(810,102266124640317),(812,4169256927622238281753),(818,33551713352926326436519977),(819,13503584177088541573166),(820,13503584176538450182190),(821,1085496718316232877),(828,1153061708111528111),(830,9445881489759491514502),(845,77077913344492169673834630),(846,1153054011731837073),(878,572022030372397118),(881,123314971882583162079371284),(883,1360499277701730861279704065623895607679008774),(887,2576158204948905274243567503949862),(893,468414498119122961),(909,1035951071812313184),(910,14352044320389790793794),(911,14499438098204019703812),(912,1349301263576909796441479993949771851439849476),(913,104466155413667),(914,14647012050793696116740),(915,68008497599469599132360838),(916,14794766178158820032578),(917,14610172612439680614406),(918,15089733908562725355524),(919,15089787958356128956422),(922,3252489),(923,3350793),(925,3350797),(926,14351918195407746891782),(927,14462598659850004201478),(929,14794640053176776130566),(930,571989592027619366),(931,3763523139640452431888),(932,89070979162196),(933,58830851776553),(936,3350807),(937,10469777492),(938,3219739),(939,1085464828586475654),(941,1360493835177742709519972781489244339184042007),(942,1947304454500553425822304321011718),(945,118210252169369),(947,3252517),(948,1013416030708703366),(950,3252519),(952,3350823),(953,3219755),(954,3285291),(956,57181181681705),(957,16118471640268922344028140709901107206),(961,3219773),(962,3219781),(963,14499618272979467206722),(967,3350845),(970,9445818439364708245664),(971,3350847),(972,10872832007),(974,3252551),(975,3252549),(976,3318085),(978,3285329),(980,1148548761762881719),(981,277332120402588647808542720046),(982,14610298737421724516418),(983,262472305868963647901279993884),(984,572024230268117079),(985,15053020595190753755202),(989,10872832079),(990,237708971094869580593655521284),(991,6899906537417474154630),(992,10872832072),(993,572024229194088503),(994,69825297129527),(995,9408924974309784903863),(996,67077793087533),(1000,94568872820780),(1003,92369849565224),(1004,139648849559678),(1007,89070912028700),(1008,126454710026342),(1009,117658617004118),(1013,10872832084),(1017,105563989098560),(1021,9777152703221035737092),(1025,100066430959670),(1027,10872832120),(1030,1085473624947933318),(1034,14499438109751106387972),(1041,2398346976349430980625),(1054,89070643593240),(1056,89070240440389),(1057,49516217559421186162194378247150780442),(1071,123156175143008),(1074,983137),(1087,423386199433338905),(1089,968374536876777616),(1090,855784545856987280),(1102,12550676639),(1104,468428243020881925),(1105,76773910849008106065346618),(1116,77077913200373681049804934),(1119,1148524020670529670),(1129,102265454215226),(1132,1148522920890466438),(1141,1053962173263904832),(1144,1148522920622030982),(1154,105015240040582),(1155,128657491853396),(1156,986391133604241542),(1158,58337570662409229239976070),(1160,131952670515240),(1162,549504031228649507),(1164,100067035119783),(1166,869299743725060230),(1168,1144006124371910775),(1170,8043699254927503499411),(1172,7121298997547969519769),(1181,58337570702943275355152518),(1183,869292046472691846),(1185,9445818439364641030278),(1187,64986884103283866579869856),(1189,71335257415371104779002013),(1191,1085464828318040198),(1193,869290396399935622),(1215,468421093242380293),(1216,131956831363177),(1217,3468379733113595944982),(1218,4169432591651031146543),(1219,89070643503128),(1220,4169428062209994760233),(1221,633883637574137179581516587142),(1222,126458737123478),(1223,9445602261084029558918),(1224,2271823009066154195719340926566406),(1225,8043622684385975894163),(1226,633898146676410066826886889606),(1227,7248248891),(1228,2150158270771006118228631549427716),(1229,864796144299327633),(1230,1582191373794258791636246970105860),(1231,9445818463004208210065),(1232,828759099802067089),(1233,1153027620231053481),(1234,9445818456959444320401),(1235,3578961118364319547417),(1236,1153054011597389873),(1237,6789194545579406074001),(1238,8892159398779313922193),(1239,631420150498008126055739801686),(1240,9445818439365110898848),(1242,104466155298973),(1243,193140408490553001469529890820),(1244,67103463527312348279128238),(1246,4464404832802060869657),(1247,100065961246871),(1248,963870936913961112),(1249,100616455266454),(1250,2150158270771006118235229424582662),(1251,4686022498754260066359),(1252,1004422574141300882),(1253,101715094208552),(1254,101715093749800),(1255,17614096474918247351157474233877225490),(1256,95668115996756),(1257,797230050293841964),(1258,869289847181066376),(1259,47834460618772),(1260,140200686084250),(1261,869292046204256390),(1262,7121271975400382447766),(1263,77378373754333814680952966),(1264,4787126566934298380170235009540230),(1265,62129319551017),(1266,869295345141883030),(1267,9408924951217289035910),(1268,7986880572),(1269,66527366250532),(1270,828762948092846230),(1271,8187772973),(1272,8523317293),(1273,38387453448307948598517785),(1274,1148519072331456665),(1275,1085468676877262984),(1276,77380661164109754017226886),(1277,1062952328209211555),(1279,869297544769233046),(1280,2324541972460802875400),(1281,1148520721666203798),(1282,6899906537417474252948),(1283,8892344059559786422432),(1284,1008907482473168924),(1286,9371810715761507786807),(1287,1153061707440644286),(1288,11409842215),(1289,8486511139602995781705),(1290,4464404832802530787360),(1291,1008900880973963325),(1292,102816619552941),(1293,4501298320950218383386),(1294,2066220001434324377605),(1295,102816619421853),(1296,9408924976504311513222),(1297,571989592027619350),(1298,4464621008333759127584),(1299,69825297104947),(1300,4685752250888431747114),(1301,56631157776406),(1302,61030076842052),(1303,292768064397778953),(1304,8523710524),(1305,1148548761561579707),(1306,4169450606599229276177),(1307,819743653069250706),(1308,66527702081572),(1309,1148550411634614487),(1310,130857387352233),(1311,1148550411634270377),(1312,702628069907439644),(1313,633898146381118055254946791468),(1314,4685765761687112572976),(1315,725115278295793720),(1316,1153054011731583152),(1317,8818584108160307765384),(1318,8188207164),(1319,2555776748051376657561661292544006),(1320,2555776747748960717202868393869318),(1321,106115422937242),(1322,31132533331943281297489928),(1323,3800281511003091705892),(1324,59380607713316),(1325,819720007125975047),(1326,62126769528877),(1327,3800308533151081578537),(1328,968375087236694169),(1329,4169401049959085973529),(1330,67627213717540),(1331,4464440851152175808532),(1332,1053965472738410592),(1333,128655344099495),(1334,4353697344563485990953),(1335,1062962223813861533),(1336,842268248611438739),(1337,31434137561514137889218565),(1338,855785096552456355),(1339,923333042105458836),(1340,87971467460629),(1341,855784545856987286),(1343,139653412757623),(1344,2693476858882863341588),(1345,968378385838825625),(1346,47834460659732),(1347,468421095054409748),(1348,508966137225617444),(1350,59380540809289),(1351,2398355985748245848089),(1352,139650191532151),(1353,2398355985198490034201),(1354,968375087236694163),(1355,571963964671640627446456705049),(1356,101167351906367),(1358,1040435979876753577),(1359,237708971094752496350132379657),(1360,69826572509254),(1361,831929862612931781365135179792),(1362,3210012722792375926809),(1363,6161680925769783910408),(1364,55617339742085306450067529),(1365,7248289851),(1366,1582191373794443236556237485244420),(1367,255045572327589054522597621764),(1368,46734747705364),(1369,12953395348),(1370,140203907670214),(1371,2066283047980212838408),(1372,36574175259731161057116168),(1373,3209985700642842378248),(1374,779209057466744977),(1376,69826907979838),(1377,132506654728361),(1378,842261101785809043),(1379,1040434329870999715),(1380,131952670539881),(1381,131403183644834),(1382,837765198806908986),(1383,89070979162191),(1384,140203907670182),(1385,4169450606599229481008),(1386,531472590490353686),(1387,1148520721598955670),(1388,126455112474729),(1389,128654404575399),(1390,70730425507637967457575008),(1391,855785096552505513),(1392,104466155282579),(1393,9445602257235738886297),(1394,77380661380310575825158317),(1395,9445881489759692783776),(1396,16107118697),(1397,212947450041573385342862540804),(1398,6383294111765882896529),(1399,117659958976631),(1400,2109625640120602663034315274764292),(1401,1153061708111863998),(1402,62870636630567371377090700),(1403,92367097765928),(1404,9408924974859943420080),(1405,7121298991500185829529),(1406,2576128491667288936085706539925510),(1407,539807145985594446414204797064),(1408,3578961118364319547423),(1409,129205368479917),(1411,8191327264457341984921),(1412,12752183431),(1413,968378385838825631),(1414,7047498506056001347724),(1415,531481937547378695),(1416,968378385838825619),(1417,8818075149170713051174),(1418,1085496714625130659),(1419,1416251145683230370221536005524320078893662214),(1420,31435871591491361164263432),(1421,15436791927),(1422,9482495734384215982108),(1423,1040432681274646680),(1424,531485236149411878),(1425,1315850145779053014503085802869068566347513860),(1426,12949965645805820968966),(1429,9408924968811622563985),(1430,554626153516774707917492453380),(1431,792728653582803089),(1432,1008898683628757088),(1433,115708966125727667868886412916496946896900),(1434,2693476862732026585096),(1435,7010591510957722107990),(1436,508960089106292781),(1437,31434137593039335280893960),(1438,4169450606598088400937),(1439,1582191373794258791633498526580740),(1440,128657491853432),(1441,14757827656764711682078),(1442,1053962173263609884),(1443,1053962173263855674),(1445,2576059158259343650326785458044932),(1446,69820152105212800424935479),(1448,1053962173263740972),(1449,8043618173639590125708),(1450,999917878961684551),(1451,382846105198862344),(1452,981887534513750162),(1454,1182071540035885519341440904007363515587600390),(1455,508953492036362276),(1456,102266796204086),(1457,4169256928722756509713),(1458,1507349),(1459,4685725226541284450345),(1460,382836206641291283),(1461,31434137529985091871383557),(1462,12961311734124079252163651856108781572),(1463,36574175336292354722398233),(1464,3578920574420452016145),(1465,104465886814355),(1466,4353683833213707034643),(1467,4095645589514247020580),(1468,531481385778069542),(1469,56629546901545),(1470,218259903807559),(1471,3763460089245669244944),(1472,572024230469492798),(1473,1416251145683230387555718943855657895103545350),(1475,1825610005946804693134737693458438),(1476,572019281995743291),(1477,69520282108328436252745878),(1478,864726315578892297),(1479,1053962173263822902),(1480,1008892082800304153),(1481,468421095860019208),(1483,486445940937695273),(1484,30788003463175),(1485,104465886920727),(1487,11342684313),(1488,1004367593928802326),(1489,140754602672239),(1490,4685765761137356546073),(1491,6979952676),(1493,572022027821768727),(1494,572019282264522800),(1495,572024230469492830),(1496,869295894964731967),(1497,77077802659537873295360158),(1498,1053962173263708200),(1500,1260133678297417632908114007417335278865612804),(1501,837726161378795578),(1502,4501537032622934810643),(1503,9445602261633785372817),(1504,973046563577538991297487060998),(1505,572022031445876783),(1506,572022030372134943),(1507,4169401032363879833612),(1508,819722210310119483),(1510,1926992330709070757955680631570436),(1511,1947304459941199242945950717706246),(1512,572024230804463647),(1514,2398355983548215926801),(1515,38387748470109038172119060),(1517,2398346977999235440681),(1518,2398346977999235309593),(1519,6530899560409315221540),(1520,5704802324),(1521,1576312652513853470),(1522,508967238012108845),(1523,10883876259756947587076),(1524,46734747738132),(1525,119988322832710092019777540),(1526,6510207008),(1527,1360506088001651258648640794260587015095500804),(1528,205521622862499596563317391364),(1529,4169274943671021985833),(1530,4464621008333893345312),(1531,62128111558661),(1532,18777536198219676280431294076728623120),(1533,30788473266183),(1534,4353900032386247475235),(1535,31434764786839241808445465),(1537,153826074712310752356334116195437035700228),(1538,89070979162136),(1539,9408879910273145839760),(1540,3578961116714783662109),(1542,56217190686616928200630292),(1543,2324541972460802875412),(1544,837758601670074426),(1545,59380607557667),(1546,7951019038277249810684646955024390),(1547,35808206343969747867618013822442468038230304407556),(1548,3578961117264539418649),(1549,104465954168855),(1550,57430765657737620217323602),(1551,544987237797502998),(1552,6161744005855139651682),(1553,4686022466316049661978),(1554,2066219999784788459537),(1555,9445818456959444689056),(1556,31434137548001139648241672),(1557,3468379733113595944985),(1559,129758144053359),(1560,1405088517933359832415054265497814194859343878),(1561,4058752127208035762198),(1562,382851052866838547),(1563,1148524020201087126),(1564,4169450608248966471721),(1565,140200686051494),(1566,14462814868371346866222),(1567,3136198711704023146515),(1568,4353697344563485859865),(1569,3800452665382795550758),(1570,1153061699789250623),(1572,12953510036),(1573,172883050800909704340255580229150282219526),(1574,531476438915391558),(1575,3837174995301750300680),(1576,3837174995301750218757),(1577,127005875314838),(1578,7969961822626277163157),(1579,508960090515644448),(1580,3854110942182333391242529085792264),(1581,828762948092846216),(1582,4353710857011702718486),(1583,19607695129203419520865495694713159684),(1584,31434137593040984816820259),(1585,65965048824849939653355528919397318662),(1586,144294679113638350865364395617479913684996),(1587,1148550411634393254),(1588,10323015092612445390802234088533407480576980598788),(1589,425883413369146834369548369936),(1590,144294679113628446740218321935185498767376),(1591,7583793211),(1592,7583834171),(1593,292768064398032941),(1594,1967628966458137380985054450286598),(1595,864791195288797332),(1597,62129655578703),(1598,122105640140007374858846224),(1599,2576145827663652890332513010057222),(1600,123157785255994),(1601,7584178236),(1602,18777171050467883509459415511735713798),(1603,1148518521636069520),(1606,29924234800717893378031620),(1607,15973802119),(1608,855785096552390815),(1609,1008895386972848156),(1610,3837283095438648746009),(1611,62129386946608),(1613,59380607778876),(1614,405637685338925512727152368892453115469858),(1615,3578961117264539361297),(1616,5152044032257279179542126351687710),(1617,77076953929147253422948486),(1618,3800322045599298281513),(1619,277332120402588650557321789486),(1620,4686022498755535527998),(1621,34155991579112424629149704),(1622,2398346976349430947857),(1623,12953395221),(1624,101166882299943),(1625,3578920582117436104712),(1626,7971279148033720133052654503903236),(1627,292766963879583761),(1628,257510570782376071020819980296),(1629,594245072691046850945888796688),(1630,628911625031406149845175746576),(1631,104466155495577),(1632,118780098020886115820675078),(1633,38387896044061079367925786),(1634,7971197443991127203371772161359878),(1635,62129789796400),(1636,4686022498755333808183),(1637,105558821085248),(1638,671067132951470088),(1640,237708063293524588113074257929),(1641,3800421139085892444185),(1643,35666521727386448650756121),(1644,1582191373794627758048966672064521),(1645,59380809400388),(1646,386269332112014665571836854288),(1647,292170473846228521325665894420),(1648,14499618276828563226690),(1649,1967586870149830390566318051033094),(1650,14462814860124271362078),(1652,2576145827663652930864909656391686),(1653,9445881516151260184751),(1654,122060488827037),(1655,29319919365759787879022609),(1656,1153061708514517151),(1657,1148550412104376535),(1658,9445602257235738861721),(1659,508966138500227081),(1660,729669461565677688),(1661,11342651540),(1662,1085480221749354653),(1663,12483108922),(1664,132504104542374),(1665,4353900032388126613551),(1666,96768365756455),(1667,1153061707843117231),(1668,59380607639588),(1669,486445940065468436),(1670,9408924951217289224368),(1672,55616823408919120069165201),(1673,55616786528941771532173456),(1676,4686022500403527557175),(1677,8523751484),(1678,65288783417701809146478736),(1679,1040432681274597526),(1680,1153061707440677054),(1681,2693476853934591213573),(1682,117658147291287),(1683,69826572509222),(1684,14499618272979936985154),(1685,4686022498754461417503),(1686,1153061708514181295),(1687,140203907358895),(1688,9445602263284059660464),(1689,864785694039113777),(1690,8523358253),(1691,77077839386373590229467290),(1692,9408839381174296338594),(1693,69826572509246),(1695,572024229798092847),(1698,5354734415656135444941298471141380),(1700,855785096552292499),(1701,1148519072331587753),(1702,12349530247),(1703,4169256927623245127727),(1704,1153061708312830135),(1705,69826908110942),(1706,101167352037535),(1707,1053962173263577112),(1708,463918595274367017),(1709,262470492037462823641966329862),(1711,999917328065290387),(1713,1153061708313092311),(1714,842274297670394025),(1715,1085497816954896428),(1716,869297544769233062),(1717,508967238280421393),(1718,1144042962843959422),(1719,2555821323262962247516906628186118),(1720,8043699253277296402579),(1721,104466155430061),(1722,126455314186407),(1723,76773689407023226968768638),(1724,1148519072331473055),(1725,56630687899686),(1726,122060489056413),(1729,164712784304793114368036961795618009096198),(1730,60480052191273),(1733,120409275457693),(1734,842269899086995596),(1735,869290396399902854),(1736,13540261456164526620678),(1737,2066220001434055917585),(1738,3578920574420452032529),(1739,21103969179244888091607775611196112962),(1740,1212473),(1741,792729753295806604),(1742,314472437459408636010303971369),(1743,869297544165146778),(1744,140200686084266),(1745,4464404833902377959449),(1747,486445940065509396),(1748,828759099936415907),(1749,544994934244581396),(1751,122608365330550),(1752,1157494381520748640),(1753,62129386848292),(1754,130684215062279215876428040008729442320390),(1755,105565330546729),(1756,35665377961693285969993747),(1757,8855446054062535483441),(1758,1148548761561784510),(1759,16107110509),(1760,1040432130579177622),(1762,2109524120271635943892842774274073),(1763,445890451728687142),(1764,11275149396),(1766,923325895078477969),(1767,486445940065509412),(1768,31434764786843090300485657),(1769,12953297049),(1770,292185285143130405016711774231),(1771,12282175636),(1772,12282208409),(1773,544994934244581412),(1774,3800308533151081504790),(1775,12349317273),(1776,12953264276),(1777,1153045214564843553),(1778,2292179707465091639188012199518214),(1779,76775312806084401725513891),(1780,15033368661),(1781,828762947891437715),(1783,89070710726776),(1784,999917325649100946),(1785,257522660409543135281230979108),(1787,117655663714311),(1788,72542449038372024857297008),(1789,10469777436),(1790,35667407135069891088236591),(1791,15033171997),(1792,15033663584),(1793,292768064397901853),(1794,436884902144049181),(1795,4464404832801859641376),(1796,1278049),(1797,8634058100835571867789),(1798,855786745819848854),(1799,463042169349179571497212215443),(1800,64877494984711),(1801,1260114618330586330804154629128087619879706630),(1803,8486358060652280864936),(1804,11275083816),(1805,34088619008007),(1806,8264871014483444801632),(1807,55616971036922052972101768),(1808,14462814868921438257198),(1809,972895729294188647),(1811,6912581673),(1812,123155571187808),(1813,15435874401),(1814,855786745148711032),(1815,1360493835177742684759962996170539368416772114),(1817,62128111820836),(1818,12885696576),(1819,123155772080213),(1820,860257356004376670),(1822,4169256927623245045792),(1823,43866633409781295969191187450475708425),(1824,842268248611373140),(1825,94563704807468),(1826,544992185465511972),(1830,10256772556582583205911),(1832,1918017909658879023073478847039270787255353369),(1834,47150505320956285992304668),(1835,123156644962400),(1836,17046683745),(1837,727947130590235460932083179554),(1838,4501537032623069241394),(1839,10404346509172259651611),(1840,3136198716651892580357),(1841,96768364961801),(1843,118477608307068424572575750),(1845,35667370430758769427734575),(1848,6899838970221339934748),(1849,6309335946452026146842),(1850,1080952981548081264),(1851,702584083737419785),(1852,277332120402588647807871467549),(1853,36572699520205264292970521),(1854,2398346976348961218577),(1855,12282306708),(1856,842268248611397752),(1858,842255051987976220),(1859,828762948562657443),(1860,89070442053660),(1861,83567246254121),(1862,8264997131767027834976),(1863,842268248611397716),(1864,8053923881),(1865,10469965909),(1866,702620922410606620),(1867,1080949679791120412),(1869,468414498118631429),(1870,508967238012248109),(1872,1035929079633461276),(1874,819738699427684376),(1875,69826908110910),(1876,6198651006448090677255),(1877,89070442053717),(1879,34155991709726709561712648),(1882,7248609347),(1883,55617081717365047772512311),(1885,38387748483619838664908831),(1886,279801652845735084721795440646),(1887,160630226608409314683124939502725529542678),(1888,1947304454500553416812905975906310),(1889,104465886945430),(1890,3874403277071281140352186435379340),(1891,119988322751637603219554310),(1892,7950996749310622204602201426690070),(1893,127006345191593),(1896,1080964526151434325),(1897,3006759),(1898,21103705478202829551855443579838267398),(1899,57181181943876),(1900,6899811954678473851000),(1901,1085480221950713996),(1902,819749694543994934),(1903,2271867584580155762065474714730502),(1904,855786745148407836),(1905,855786741591015452)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2288098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x248c48780671235 0x1b9410940679226 0x35431a806713de 0x15542a68545019a) (w 0x6340c88c1f023a 0xf0c2aa81b700de 0x7e431a85450726 0x2403282f105de)) (q (w 0x2e1a033c1ef085a 0x15142aa891f104e 0x1be1e7800900ce 0x6de35581f506a1) (w 0xcf4465837f1121 0x7bc064811c83df 0xe4c4138a51031a 0xbbc0338065056a))) (q (q (w 0x19e037800905d2 0x2b543e584511a51 0x283c4b3406f8aea 0x1ac03483e883df) (w 0x7d639d879700b2 0x2b543e584510f0d 0xf3c43f80ef0aea 0x840fa41f980ca)) (q (w 0x247c14c82950f66 0xe4c1e183a504c6 0x1564033842c83eb 0xde41b588ca80cf) (w 0x7ec2538ada8427 0xe9419e835d0186 0x7ee5848367074e 0x1c0a112c62715b5)))) (q (q (q (w 0x7ec10942479596 0xf0c004828500ce 0x151431a8d288013 0xf344138e67123e) (w 0x8402c40678012 0x1ce4010c299052a 0x151431a85550e3a 0x15540fa40598c7e)) (q (w 0x19c32185450c6a 0x2421081b500ca 0x1c8c57087d880cf 0x1f620fac8b110e6) (w 0x1846bb81770186 0x6d40338ee284a7 0x29e2033c3c30012 0x12b40458c6d00ba))) (q (q (w 0x189c56589af001e 0x96e2bf870905a2 0x9b648788171389 0xe9c1d2814904b5) (w 0x337465e826d1b16 0x151431a85550282 0xf0c032833f079a 0x6ec0d681b50352)) (q (w 0xa14004841f037e 0x1cec32180208283 0x151431a825b8f66 0x1740bd80c917c2) (w 0x3c00a808b095a 0x1c2416886271596 0xe9413182850afe 0x9b61d381491b16))))) (q (q (q (q (w 0x151431a855504b5 0x98c1368913052b 0x1f8a136c3c3074a 0x9b44618d251c1a) (w 0xf0c1d3811115c2 0x1c2c02c886e84db 0x2e4442e8869141e 0x6ec0da81a904da)) (q (w 0x5040048421037e 0x1661e183a504c6 0x98c02c89230529 0x6d41e18065074a) (w 0x16600484210376 0x18d42a288b704b5 0x129c14041418aaa 0xa140a08b091c1a))) (q (q (w 0x4442868d25074a 0x3a5a0a0c3a715c2 0x1cec14080210f8e 0x217442b87b31c1a) (w 0x6ec0da81411722 0x155431a8545050a 0x14341d38d25074a 0x248c12d40218222)) (q (w 0x6ec0da80650042 0xaec2aa86350a8a 0x15540fc8a51055e 0x1b0c6fb85450c6a) (w 0xf0c03280590a1a 0x6fc0dd81ad0726 0x8603380090842 0x1940cd85551ca1)))) (q (q (q (w 0x1c2c73a40598a8a 0x31b43f18c83141e 0x26bc030817b0192 0x206c0f341418a8a) (w 0x9ec39181411226 0x5245708d8b074a 0x26bc5344141874e 0x362c0a48141095a)) (q (w 0x5061d2827b074e 0x50442e87e903cd 0x6fc0dd81ad00b2 0x35ba02cc1a9036a) (w 0x164286887f1bee 0xcfc1e686c50a8a 0x6ec0d683c300ca 0x19c004841f037e))) (q (q (w 0x2b843cc40598042 0x5063f887e90e46 0x13bc02e832515e9 0xd745a8837f03f3) (w 0x1c2404582250c4e 0x225433f857f1612 0x524454819b114e 0x183473882c88337)) (q (w 0x1c2c2c78ecb1592 0x96e2bf8a0f0f52 0x96c3858cc7002d 0x9ec40187e3141e) (w 0x217c5708723074a 0x362c570819b0e46 0x2a8a12dc3a5074e 0x1edc3068c310092)))))) (q (q (q (q (q (w 0x1554765878710a6 0x21bc2c785451906 0x15fc50787a90e16 0x215442b886904f6) (w 0x44412d8b9110ba 0xe940dd8393082e 0x6d40df80650282 0x38343e8426d8352)) (q (w 0x5ea14acae1112a 0x280c02d829b8676 0x1c8c4018b0909a6 0x2722151cae1052a) (w 0x331a15dc7a91466 0xb26338886f0c1a 0x44c08b860d0151 0x157c3858c1f10de))) (q (q (w 0x214c16487a90e06 0x280c56b837f1aea 0x34941518b9110ae 0xabc161826d0a1a) (w 0x44402c814114a2 0x10840dd81ad0726 0xe941d38067083e 0x240d481b50042)) (q (w 0x840fa83c300ca 0xf0c0328009036a 0x48c01f889e8013 0x1cac39f87251982) (w 0x3c0f4808b011a 0x15fc38482d11596 0x2fec50b889b114e 0x1f8c2bf8df08043)))) (q (q (q (w 0x2da4010872310be 0x26fc09f83a50776 0x5245708111067e 0xeec3e84021874e) (w 0x1c94046872a80b3 0x1640f4827d097a 0x2da408e80c901aa 0xe941dd87f11136)) (q (w 0x3bc57083a7027e 0x6dc36b86bc80cf 0x1f3c39288150aea 0x5063a1872b0e7e) (w 0x2340458a770955 0x114406480d50282 0x2da46fb8517023a 0xef4032802d183e))) (q (q (w 0x5246c5813f0776 0x3bc27b850d074e 0x19c139827b0da2 0x10741e683cf0042) (w 0xf0c00483a50832 0x2b2c00784c48043 0x229c2bf870905a2 0x16a428f4067942e)) (q (w 0xe43f1857f141e 0x1c8c139885f098a 0x6de57083a500ce 0x164007827d0115) (w 0x2b841d28a1703b2 0x325a136c3a70292 0x51c67e80170bfe 0x3540a08043012e))))) (q (q (q (q (w 0x12ac5b4811d0242 0x131460f8029100a 0x106c20b802d03b2 0xf3409f83bd083a) (w 0x13dc5708d8b079e 0xe94139827b0e46 0x6dc07786d104da 0x106419f83bb137e)) (q (w 0x840b4811100ca 0x217c00483c3074e 0x2b84010826d0e46 0x331a010c3c30012) (w 0x193c43788610c16 0x283c38488710e16 0x1c8c3ef402d8afe 0x841e183bb10aa))) (q (q (w 0x15d20a0c009077a 0x1f3c7718c1f0a8a 0x54c045808d0e86 0x21a40778141001a) (w 0x21544358273005a 0xf341e780210fd2 0xeec1de841b00ca 0xf0c00483a5074e)) (q (w 0x15fc16887a88043 0x105c03388a70336 0x22546c583a5074e 0x14346928294805b) (w 0x1ea2016c3a7005a 0x1f8c12d857f0c9e 0x280a033cb09098a 0x19c2868d250536)))) (q (q (q (w 0x3b8c26984c500b6 0x1c8c13988031612 0x19420b8111005a 0xe941d383bb077a) (w 0x1c8c42f414195c2 0xeec57081411152 0x183473b8c588283 0x163c4378ecb10a6)) (q (w 0x15fc50787a90e16 0x54e32782c8828f 0x18345288bf30bd9 0x21bc256818d011a) (w 0x2d140598c1f0116 0xaec2af819f0e16 0x54c3d487031466 0xdfc6ba88531cc2))) (q (q (w 0x21a46928a0315ae 0x9cc5848ee3028e 0x215442b886b04f6 0x840a0885d0fd2) (w 0x10641c980650222 0xeec1de841d0836 0xf0c00483a5074e 0xef41e1806503ea)) (q (w 0x262a680090776 0xcec50180e30239 0x1f5a010c0c91006 0x373404541419cfe) (w 0x9f413f8015098a 0x54e29e89c8828f 0x1a420cdc6c31899 0x1eea0fac2f10c7e))))))) (q (q (q (q (q (q (w 0x218a12dcae10e46 0x7d4635825b0ab2 0x131c507870b1292 0x1d4039806d099a) (w 0x24f4248848f0916 0x254426484cb0336 0x6fc5f6406d80ca 0x241e1806d1282)) (q (w 0x2d4a004c009129a 0x13140458b4100ba 0x17641486750cda 0x27041bf8e890679) (w 0x160c02e406d9122 0x25e438287031a42 0x36fa02ec5911b62 0x19402e86eb0cfe))) (q (q (w 0x37a447286d90766 0x16c76d405d9d26 0x19b43ab808b171e 0x172039c7f70cea) (w 0x25f202ec0090786 0x285202ec05d00ca 0x320c64289c50376 0x33fc66340758a8a)) (q (w 0x1d412dc41b03eb 0x234446b87f90aaa 0x22cc00483cd079e 0x271203ac00911c6) (w 0x320c2aa826d9c26 0x232414ac3790a8a 0xf1445e88b70fea 0x1d41d983c70792)))) (q (q (q (w 0x15fc38587090c9e 0xa6e02e83c3141e 0x21fc2af870b0e09 0x1d432787088547) (w 0x237443f855f0546 0xa6c00483c31166 0x32b44e2407580ba 0xa8e1bc8635170e)) (q (w 0x1c0c690858300e5 0xa8c44a870b0e0a 0x215c2aa82951192 0x15642a28bc9117a) (w 0x1b641e383c9078a 0x2bbc6fb80750766 0x1ce02e83c30536 0x1d603980091901))) (q (q (w 0x1d41e2854d1189 0x160c510407380e6 0x1d638587050e06 0x234446b87f90529) (w 0x193c374868c8537 0xb52164c57f0e12 0x160c60f808b01c6 0xd92169c7050abe)) (q (w 0x22c07188790456 0x16942c18c1f0006 0x193c66342d58abe 0xb4c16a8709060f) (w 0xa6c67f82c911ba 0x23403a88e305f6 0xcfc02e811114a2 0x1cc1e180651612))))) (q (q (q (q (w 0xa6e00488d70ff2 0x29d4761810511a5 0x238c512887906fe 0x1c24471864f04b6) (w 0x2374507857f0e16 0x60c0c68191183e 0x1cc02e80090786 0x66c5dd88e084b7)) (q (w 0x1c0c46e855f0ce2 0xb263858a0f0e0a 0x7d616481f511c5 0x19b41568649168d) (w 0x1c0c690805b0632 0x7d2164c70b00ea 0x96c14d82c3056a 0x32041e1805d0012))) (q (q (w 0x1c2c4d441f58012 0x313449e425b89e6 0x14ac595429b8992 0x96c21681a905a7) (w 0x1d450786eb0c56 0x2c241bc81110e16 0x50212dc6d90766 0x3b0c73a8141820a)) (q (w 0xb5611e837f14ea 0xc26282d1054d 0x2e1c45682d5111e 0xb6c584891b10de) (w 0x12046a242d58a8a 0x1c227873101f2 0x1a2439e84510002 0xbec14a8a250d0e)))) (q (q (q (w 0xcfc1bc811105aa 0x2522000c62b0a1a 0x15545fd8001149a 0x15fc38485590dd6) (w 0x96c36c83b306f2 0x3b2c51288888003 0x1e3618b1b12ca 0xdfc53a8e750679)) (q (w 0xd5617a81e685ab 0x246c43782d5111e 0x37dc2ac8a4d1292 0x1b641d98001000e) (w 0xecc1bc842d04b6 0xc16a888e8003 0xecc0888a4d10de 0x6d40d4825b0db2))) (q (q (w 0x324c0a040018002 0x8f41bf8a751d86 0x1c1aa888a800f 0x50640d89131282) (w 0x6a400180071115 0x15642a68141085a 0x1e1d983790222 0x5061bf8a751411)) (q (w 0x1af45de83351659 0xbd473089c50c2e 0xde45fd89131282 0xb560a0888a84b7) (w 0x15141bc842d04b6 0xecc2a685550dd6 0xb5212dc5590db2 0x156412d81a90006)))))) (q (q (q (q (q (w 0x15344b084f70d86 0xf240008111000e 0xf0c03981f5078e 0x1f62000c05d0012) (w 0xdfc53a8ec3020a 0x1c1aa8892800f 0xecc49189511056 0x1c449407391ce)) (q (w 0x1cc21681a90006 0x3332003c8e70766 0xdfc4c8833d012a 0x2ef45f54073847a) (w 0x328439586170d7a 0x1cc44982f51cc2 0x248c4a8882b085a 0x6ec0f3407380ca))) (q (q (w 0x25a427b86c300e6 0x1bac2aa82a3000e 0xde408882950a8a 0xecc49189511056) (w 0x233403288e70db2 0x239c1e383c9078a 0xf0c032805d0002 0x13144d240018012)) (q (w 0x2600788d2800f 0x17636b86d504d9 0x17842ed847d08dd 0x6340c88c1e80e7) (w 0x96e0c18c0e83eb 0x29ba136c4cb0535 0xa8e18c829b8c92 0xb560cf853d0b19)))) (q (q (q (w 0xd5630182070491 0x10b21abc55f10fd 0x163a1b2c1bb05f6 0x307a1b5c62705a2) (w 0x44c054439d81de 0xba44db40a9822e 0x15145c343a9812a 0x151464243d58aaa)) (q (w 0xb7c65d43df8aaa 0x151417885550c6a 0xff6178842487d3 0x2d1a206c001134d) (w 0x1c043368c270a7e 0x266c56644118afe 0x104450782d7033a 0xf7c471870b19e6))) (q (q (w 0x109c21281a9035a 0x1fe446b840d11be 0x420b88dd11a2 0x104e11481fc8823) (w 0x50a20cc287139d 0x1d54371839b0a6e 0xacc0dd8e670e5e 0x109c21280e70226)) (q (w 0x41a7834d1882 0x106220dc32f0d8a 0x39c15c81f10922 0x106c21285450dd6) (w 0xd34620839b0732 0x1b145e48e1b069e 0x7c636c8001065e 0x109c21281ad07bd))))) (q (q (q (q (w 0x15d41598b248573 0x335c43f834b0992 0xf7e2868df701de 0x22a20cc52b0b59) (w 0xdfc3f742d385a6 0x33045e0441b9a9a 0x6ec1ea8990883b 0x42138425035a)) (q (w 0x107e0778c5c87ab 0x2662210c40106b9 0x1b4420f444d8662 0x11f60a68a70883f) (w 0x202449982e70529 0x6b42128935124e 0xae214ac001084e 0x116c76f42b98002))) (q (q (w 0x335a22dc485090e 0x16141ff448b8da2 0x10642c182d287ff 0x421342d39052) (w 0x1d2248c1b5091f 0x2a3449a407591e2 0x253c12f86a48943 0x10344b5425f8ce2)) (q (w 0x215c6f18e54894f 0x684045800709e6 0x1c2c23b8525006a 0x33cc50786750afe) (w 0x340c1ea41a18e16 0x1c6c2d985f1084a 0x25bc48989411036 0xf5620684a70002)))) (q (q (q (w 0x123c1a581170909 0x25bc462860508be 0x12440d044858002 0x12120d0c0011476) (w 0x179c235892f041e 0x6841ea8671156a 0xf5633f840d047a 0x6ec0f382e30849)) (q (w 0x206c242c48f035a 0x68444589131282 0x686206800107aa 0xf566df84a112e9) (w 0x31ec75a8a5b0571 0x293431b89e90d6a 0x24d42a28de48943 0x253448f8dbf12f2))) (q (q (w 0x39d46fc44a7904e 0x7c420884cb851e 0x124443788c9115a 0x6b421283e90352) (w 0x128400084270376 0x68428684a715d2 0x7c641480068343 0x220c24781a91349)) (q (w 0x1c2c67986750afe 0x6842bf8a3b131a 0x44d3896e8343 0x79a208c1a107d3) (w 0x6b40dd84251a06 0x1b042d985f1091e 0x13ac24044918002 0x1c743ce87b508e6)))))))) (q (q (q (q (q (q (q (w 0x109c0fb81bb0f5a 0x117c30285450aaa 0x24bc250c40d0002 0x244c4a0881b0922) (w 0x19fc0d08411081a 0x1ac452641a18a1a 0x24d422f86010b8a 0x10460d08dbf12f2)) (q (w 0x2c3c48d89490921 0x129e36085f10b66 0x155463d8eb51909 0x10942a284a70c6e) (w 0x17c424781ad161e 0x129e00086c10b66 0x246c4a484a11265 0x171422f829489df))) (q (q (w 0x293431b86b11d6a 0x10442538ae909de 0x34b20d0c1a10a1a 0x236214ac08b11b2) (w 0x1c04382867503e2 0x23941ab88290e16 0x42ac841f10e2 0x24d21abc1a112ce)) (q (w 0x10460d08967150a 0x76403e870b05a5 0xd5c46580750222 0x34c43881a11052) (w 0xf54169c3e90822 0x16c16d8ec486af 0x38b446c842503b2 0x107c45788e51d02)))) (q (q (q (w 0x20a400088cb07fa 0xf5643881a112ce 0x104676584b51121 0x12d62008c6f11c9) (w 0x15641ab83d50822 0xfa4169800112f2 0xd5e250892c85a7 0x68448782b90922)) (q (w 0x33c44ca43d585a6 0x231c43b870b0ce2 0x124415782e31192 0x1fdc45b81e70572) (w 0x10942a283d507be 0x6b40dd826d1bee 0x10340008065091e 0xf5616981a115de))) (q (q (w 0x79c1a582b30849 0x3bc24781ad0376 0x244c4a0881b118a 0xf54206800112c2) (w 0x19fc1ab43d58342 0xb4c49e88170922 0x25921abc1a1121e 0x24f448783570572)) (q (w 0x10621abc1a1102e 0x2df43d643df8abe 0x11445f48a850922 0xf7c60f819b0226) (w 0x9b46fb854503ee 0x13dc088848f0352 0xd5c0d0870b0d86 0x28f444543df85a6))))) (q (q (q (q (w 0x79c338842505c6 0x12440d681bb12d6 0x244c4a0881b091e 0x10341ea800107be) (w 0x15d40cd43d585a6 0x1e1c3ce87cb08e2 0x2fa45428be10f5a 0x1bc60f43df89ee)) (q (w 0x15140fb83df0226 0x129c24781ad04da 0xf54361840d00ca 0x1be16981a106ae) (w 0x46a0d0c70b03dd 0x6d406982570076 0x7c4071835910e2 0x259c2bf8a3b131a))) (q (q (w 0xc7c3858d4b0342 0x46e4488d4d00ea 0xd9c3668aa91269 0x8bc12f41a189ee) (w 0x1ec08d81a112ea 0x22446a6870b00ea 0x84c1b3837506f2 0x1d603783791bd2)) (q (w 0xdd444884b5166d 0x1d44bc821306ce 0x1b203ac06f06f2 0x1d428682130ab2) (w 0x1bc1bc811106ea 0x1be032897d00db 0x254441580010909 0x1d6032806d1246)))) (q (q (q (w 0x7dc1ef84a1126d 0x103424781ad0a8a 0x254441584910cfe 0x194036806f1246) (w 0xdfc1a588cc80df 0x79c19e84250566 0x6b40dd80c90226 0x1d4449848f00de)) (q (w 0x248c4a8882b0002 0x25ea037c06d00ca 0x2544415806f0572 0x1be032806d1246) (w 0x1b4037837912f9 0xe8c0bc406d80ca 0x1be02d8311165e 0x3a044148ee311b2))) (q (q (w 0xecc47283bb115e 0x1d603683bd10e2 0x31da08dc4011c59 0x46c740811100ea) (w 0x21c445783b311ca 0x105c03683bd0776 0x34007805880eb 0x6861dd88a68237)) (q (w 0x100c1d282d10e11 0x1b42a68a1683df 0x5e4051817483e3 0x1b41dd832284bf) (w 0x682136c0750192 0x1b42af857f10fe 0xb4e69c83a48573 0xc7e1d28d8b028d)))))) (q (q (q (q (q (w 0x35f44c681470825 0x7f41d1825e828f 0x684077834b041e 0x1ec084831f028e) (w 0x4441368059097a 0xae40f784c50002 0x51e036811b1dba 0x13140a380dd1589)) (q (w 0x46c76e82b903de 0x15fc169414780da 0x287c5708a750216 0x51c1bf8a030802) (w 0x2a143e041478222 0x9ec147849b135e 0xcc01b825c84db 0x362c0a4826d04bb))) (q (q (w 0x11f406483a7074a 0x9b41888b2e863f 0x9b614784a50116 0x139c1a688150f6d) (w 0x9b2191cbf908ca 0xc7c201840504ba 0x97623e80c90676 0x2a136c7270115)) (q (w 0x4741988d0901aa 0x17fc5b480ef0112 0x5c0d481b70c6e 0x12ac0308cfd02f6) (w 0x200c1368029100a 0x5244df827304f6 0xe9c1d28d8b027e 0x164403a80010222)))) (q (q (q (w 0x11f41478285047a 0x5e0a3825d00da 0x22c262831102e1 0x12ac2bd8d7c82e3) (w 0x9ec1d1817900c2 0x6de2bf898c82f3 0x48406a8a2f0099 0x10743998e67023a)) (q (w 0x334c1a58331043a 0x1f8c27b80ef0112 0x1d400087e1036e 0xeac09f8b690bd6) (w 0xdc01c87f702f2 0x5c4014880f100a 0x5c20184050212 0xa3c11e811104ba))) (q (q (w 0x19a00bc14708fa 0x324286811d0846 0x287c19e80e30216 0xdfc5018d4b0802) (w 0xa3c23e8017067e 0x105c0888147050a 0x57403a806d00ca 0x7e404540178b22)) (q (w 0x9fc0a4870b002a 0x362c1d382d30e0a 0x51e0f784c5074a 0x9fc0bb8d7d1c15) (w 0x169c05841718746 0x178c02a83250a36 0x68429285211476 0x8ec0b6834b01de))))) (q (q (q (q (w 0x5c40fe83ab041e 0x406e80590212 0x10140f784c51dba 0x44420b814711b2) (w 0xae419e806d0236 0x105c0888edd0722 0xb202ac06d002e 0x15419f84010776)) (q (w 0x164403680650222 0x2fc4420850a805b 0x2b3c303897f17aa 0x57400080c91ce2) (w 0x4444018c7700ea 0x11f41478285082e 0x42c286806680ab 0xcec0108a030846))) (q (q (w 0x57403284170222 0x287c200833f0b22 0x1efc0bd807500da 0x28642008b09098a) (w 0xa14147847d00aa 0x7c400bc017005a 0x1562a68e8c805b 0x22a02cc54d1925)) (q (w 0x1014201881d00de 0xe4292881880cf 0x1642a6806680df 0x5c02a828f02ba) (w 0x16463b4055805a 0xa3c0ae84170222 0xb600b802d00aa 0xdfc53a80210679)))) (q (q (q (w 0x6fc2008ae1067e 0x86200815d0282 0x36ec4b683070e05 0x2cc453482a30e32) (w 0x134c581854d082e 0x2c246c581f10042 0x5c01680750802 0x45ea8c5e802f)) (q (w 0x149452587088043 0xec46e857f036e 0x47409180e301de 0xcc40058d08805b) (w 0x2ab475788d480ab 0x18dc02a834f022a 0x1fe40008b6305ce 0xecc67f88d711a2))) (q (q (w 0x8f403a86c500da 0x238a02cc0d5019a 0xb6c01680590592 0xecc14280010856) (w 0x34004402d80da 0x2603683b3005a 0x238c0048423198d 0x1c14384870b0c9e)) (q (w 0x1b41d9826519fe 0x2d1c33a89b88013 0x1c2c67e843b0e02 0x7407589b6805b) (w 0x36ac685811d0246 0x2d8c173863700b2 0xa1420b802d11c6 0x99411e8cff11ae))))))) (q (q (q (q (q (q (w 0x22cc000842b0012 0x16603a806d0766 0x36ac68584b10645 0xd3a033c6950d8a) (w 0x33406a811300aa 0xb4471863700ce 0x1b1446887f9050a 0x22cc1328591047a)) (q (w 0x1640d681bb0846 0x1d467f8001082e 0x1b41d988b30012 0x2603683b31902) (w 0x84199855502a9 0x1b14004887912fe 0x1fe446888d719fe 0x1d403683b31166))) (q (q (w 0x2603680170caa 0x32460882270655 0xb6000837f067a 0x102456681d90005) (w 0x1c2c6798a0f0cea 0x1b41d98c0c80b3 0x1c045578b128163 0x1242af847108c6)) (q (w 0x2b542b682450486 0x1e8c39f8121183e 0x1b0c730871f01da 0x3b43748c1281db) (w 0x16446e80b1019a 0x2f5417188e30e16 0x10ac016887917ea 0x1fe400480010222)))) (q (q (q (w 0xecc67f88d711a2 0xb603a806d002e 0x38c70f803b023d 0x304411389ed1aaa) (w 0x1661bf833d0192 0xb4058c1a90005 0x2402c88790222 0xecc00b80750caa)) (q (w 0x5c1d98c8100da 0x7440a400980da 0x1cc35d87a30a16 0xadc1598dc7069a) (w 0x1fa442e81a71322 0x34141a6401790c6 0xec362885d102a 0xb63f488630e7e))) (q (q (w 0xb9c016803f10c1 0x28bc07580ef002e 0xeec0328123023a 0xb6c11e85910d8a) (w 0x1b41de80010856 0x28ec0db401780ea 0xb607180ef10d2 0xacc517877d05fd)) (q (w 0xb41a581210bde 0x10ac3f4885d10de 0x2ab47578860807f 0x17fc02a834f022a) (w 0xfc17d82e70c6e 0x10ac00b80cd01aa 0x218c3f4885d0002 0xeec11e80750d8a))))) (q (q (q (q (w 0x215a00bc06d077a 0x47a016c86f005a 0xc4c016834b1cc6 0xb642a885710de) (w 0x4520863700cd 0x164403a87e910ba 0x108c0dd81ad077a 0xeec000802d00da)) (q (w 0x1b41de8857002e 0x21b454b81a6805b 0x18dc2ff8054807f 0xd3c733821d007e) (w 0x35408985ef0696 0x8f400b802d019a 0x1fa442e800100ca 0x215c36283bb10c6))) (q (q (w 0x164403a806d077a 0xb8c5568498802f 0x3712016cbd50856 0xb40d68423133a) (w 0x25fc01083330662 0x44298bd50c0e 0x1b14431885d00da 0x1534435402190ae)) (q (w 0xef40108017005b 0xaea00bc07500da 0x1b042f885b31626 0xd7443680c5041e) (w 0x10041bf8ecb1406 0x1c0c33882388043 0x1004391870b141e 0x2a45338860807f)))) (q (q (q (w 0x21bc5fa860d05ee 0x100401088530002 0x15603a806d077a 0x18dc39f82c10d19) (w 0x4641278c4f1982 0x183417b81ad00aa 0x44401f886f17ea 0x2f5443187e910ba)) (q (w 0x10041d3802110a6 0x1b41de83bb10aa 0x5c016800100ea 0x6004806d077a) (w 0x400bc3bd0295 0x222000c06d0012 0x16246764009865e 0xab402d808a8043))) (q (q (w 0x100477081fa805b 0xfc1d988e4807f 0x41bc8213077a 0x11f43ec400180da) (w 0x1b41dd88b1051e 0x21ca01fc0650002 0x1b4032803f077a 0xecc473403f8002)) (q (w 0x40368065007e 0xfe6b887d88003 0x15d202ac00112b9 0x16628b85190a72) (w 0xa6414e81ed04dd 0x18fc375805d0976 0x12c43d7405d8c6a 0x19e6928d3680cb)))))) (q (q (q (q (q (w 0x219a036c22f18cd 0x274403c8007151e 0x283c1e18403080a 0x269a003c0010afe) (w 0x6fc50a82ef0ef6 0x17e461940738776 0x83c633895908da 0x1f741a8866708ea)) (q (w 0x1cfc39783a9102a 0xbbc16f83cf0032 0x2854213811d0242 0x242c40989390dda) (w 0x44aa80ef12b6 0x2e8420c40758d8a 0x6a432186eb0d66 0x2554077863500ea))) (q (q (w 0x22941dd8111000e 0x256c4ab88c10d8a 0x11dc1ff40078002 0x109c0d48c27120e) (w 0x83c2bf8ad10876 0xf14552834d12aa 0x256c00388db065e 0x1b1445283bb0222)) (q (w 0x1e00089571182 0x176733877300b9 0x38f40d683fd079a 0x1cc0038d3314ba) (w 0x204c49c84171182 0x445283bb1216 0x7644d2400780aa 0x357c629847680eb)))) (q (q (q (w 0x38419e40a9820a 0x15fc65180750152 0xeb203ac37f1a96 0x280c69287c70502) (w 0x236c36c89ee8153 0x1d44e080a9018b 0x445283bb0222 0xe9203ac37f1a96)) (q (w 0x1004381835d044a 0x256c315899e8153 0x236c36c86eb0c7e 0x106c6a58ca30152) (w 0x445283bb06fe 0x91c1d640ed800e 0x236c5ee8ce2820b 0xbbc1af8d25020a))) (q (q (w 0x269c60c83c3056a 0x242c40989390222 0x41600088a50776 0xd7c381806711b5) (w 0xff437583c30db2 0x255c03a895b0c7e 0xdfc20d89c1020a 0x1c45283bb0222)) (q (w 0x172003c00101da 0xff450a83cd079e 0x256c6998a5d0776 0x105c03989570e16) (w 0x229448588131272 0x15f202ec0550002 0x1b643d78a510976 0x6b431a86eb0dae))))) (q (q (q (q (w 0x26f471e836507fa 0x1c2c4ad8d330c7e 0x24e437684170b22 0x22941dd890b1026) (w 0x19e000805d00aa 0x10045888a750fd5 0x41dd80c506fe 0x1d663a8a2a80e7)) (q (w 0x1bac39f86450945 0x38c03a86d917ba 0xf0c765835f12b2 0x10b417782df134e) (w 0xdfc039863512aa 0x23040338957037e 0x22941dd800700ba 0x449c88131216))) (q (q (w 0xf3416f8c72800f 0x13346c8866680bb 0x1ce0c18a0080cf 0x177203ac37d06b9) (w 0x316361846d0bf2 0x109415882871321 0x1b643758399000a 0xecc36c86e681db)) (q (w 0xde41bb8830820b 0x21ec1bd88388213 0x81c43d41098212 0x44e3218a588217) (w 0x39f42a48ed50dd5 0x1af208ac6d3077a 0x89c70f40b98172 0x46e17683548233)))) (q (q (q (w 0x307c28980f3010d 0x11c428b408789ee 0x1eb44cc879d01e6 0x50627b80870ad6) (w 0x367a0a3c5ff1b65 0x32120a5c95304e6 0x152421284270356 0x5c62a887ac82ab)) (q (w 0x35ca0bccd8b1249 0x159428c41a187da 0x28c4341830a834f 0x1afc56086f5084a) (w 0xecc0dbc6d300a2 0x1d2443341ef8796 0x7e63cf87b883e3 0x7ee17c82e51389))) (q (q (w 0x122c6198c450a31 0xb0c66c423981de 0x8646ee8d8506a2 0x1c140cf83a68477) (w 0x3742123c8d9052a 0x3104591425d8bfa 0x33143d14265865e 0x6445bf84710086)) (q (w 0x2a941088219042a 0x13dc28b887f06a2 0x30bc2ed426d81de 0x48213fc20f1aea) (w 0x1af2140c045037a 0x8641a842878db2 0xa7636f8cc88533 0x28da151c2f9049d))))))))) (q (q (q (q (q (q (q (q (w 0x208a092c1250182 0x15242ad89c5190a 0xf3c0aa42b99906 0x5566a7855b0572) (w 0x112c22181dd09a1 0x1c7c02084868577 0x13844e2873f09b2 0xb261fb87628083)) (q (w 0xd4416180f30081 0x1ae42dd85b91b8e 0x3142b085df0ace 0x1b0c10c846d1886) (w 0x86407c40418c22 0x117c2f642d38e8e 0x11b411c42e78aaa 0x8e61b986c10bf2))) (q (q (w 0xbbe31b86010b89 0x296217dc55912b1 0x334217fc643040e 0x9241288183057e) (w 0x11cc5ab4307884a 0x245c40f8cc10f46 0x25d41bd8b3b0a1a 0x223449880490262)) (q (w 0x1b5c2cc80648263 0x18fc64186eb0d2a 0xc2e0a5817680cb 0x29d218fcd1b12e5) (w 0x35c13543238706 0x442540d78422 0xcae06f832592b2 0x2ec29b815f1c5d)))) (q (q (q (w 0xe6c00284270dd6 0xcbc1b686c5069e 0x2ee36c83b3078a 0x321a0afc945122e) (w 0xd561c382271356 0x4407d8b8b06bd 0x181c17f43578702 0xd96000804686b3)) (q (w 0x212c1c082fb1d41 0xdd647c89590002 0xea61dd86431935 0xf5623b848d0a49) (w 0xdf454183c30202 0xdd41648a7f12ee 0x29d43f042c992ea 0xfa60eb800287bf))) (q (q (w 0xb244ac855910da 0xdd41f58821123a 0x3a1c07242c992ea 0xb2444689db06fa) (w 0xbec410837507ea 0xff62ac886c8593 0xdd41be82c90679 0xb2458883de8593)) (q (w 0xcf21efc37506fa 0x15641ba837d01ca 0xed41ac43ff92b2 0x75c4a3840d9156) (w 0x220c47082fb10da 0x35d41ff8231074a 0x1d44ba83df111a 0xdd41be82c906be))))) (q (q (q (q (w 0x8c43b484448593 0xfdc38783df80ea 0x10461ba837d1042 0xdd41be882107bd) (w 0x25d418a840c87bf 0x112c4108375123a 0x20841ef891d03c6 0x25621efc37506fa)) (q (w 0x2342b5857119d2 0xf0c48e8ac10dea 0xdd448b8821103e 0x10361648b1b12c6) (w 0x1a5460f809715f9 0x155431b8bad049e 0x207c22082db12b2 0x258c1ba837d122e))) (q (q (w 0x1da44ba860d0592 0xd7c107823101c6 0x25cc5e1840d00ea 0x10444bb83df0e22) (w 0x1b641ba837d1042 0xff21efc2c91636 0x2704206c9591ba6 0x25ac1ff83df111a)) (q (w 0xf7e16483751c56 0x212c1bd89c11119 0xb241ba89751ba6 0x104e17d886c8823) (w 0xf7e1ef83ff0822 0x112c22283f513b5 0xd7c65f8d2487ff 0xfac164837d14a6)))) (q (q (q (w 0xb261ba83df11c2 0x139a1bac4650e49 0x81c5af8327011a 0xe941e082c5050a) (w 0xa162c23d0726 0x1ed416283df9ba6 0x1a5424b871d0f1a 0xc7c2aa8545175a)) (q (w 0xb6c20b8945122e 0x26044ac854d10da 0x2382162c9730c6e 0x22ac52683b5136a) (w 0xb14446830f13b6 0x1c3c4b989770da6 0x20842a6896b0e22 0x11044ba886d12b2))) (q (q (w 0xb164ac8559088a 0x25aa18fc30d0885 0x21b40f084118a9e 0xb1420dc95903a6) (w 0x34c54089308847 0x231c1b782c50352 0x10ee4ac888d0592 0x76c231c54d12d5)) (q (w 0xb1421d886d090b 0x106c425443b92b2 0x28c220dc2c50876 0x1236321843b877e) (w 0x21b40f2870f12ee 0xb14242808500fa 0x39203ec42312b2 0xff40ae816f1b36)))))) (q (q (q (q (q (w 0xb1419e807d1156 0x104203ec44312b2 0x254c43689590ed2 0x1f6162882100fa) (w 0x277c0e7841110d9 0x106c03e843f13b6 0x1f64ac82c51042 0x25da042c40d1095)) (q (w 0x1b6436988e107e2 0x15cc513897681cb 0x107447087cb07e2 0x39c0778331065e) (w 0x207c1a5834d01d6 0xdcc36283c3122e 0x614284811c83cb 0x88439f897f0bda))) (q (q (w 0x23437a8a270582 0x1dac1f884d112ee 0xd1c197841d11c2 0x208440f83310666) (w 0x3941e18945122e 0x15342a281e50aaa 0x142a0f2c3730d8a 0x39c4cc846501aa)) (q (w 0x1af41a785b70b6a 0x251448b881f03ca 0xdcc36280e50786 0x1e520f2c5450aaa) (w 0x18dc45589730e22 0x14142818d0b0c86 0x15344b581db03ca 0x21416488c700fa)))) (q (q (q (w 0x112a03ec55910da 0xc7423181db0e22 0x1f43038981111a 0x25d44ac855910da) (w 0x216159874680fb 0x25dc0f2c70f141d 0x39636980e50567 0x48a162c3f103c9)) (q (w 0x85465a43fd953e 0x10362388b7f0f46 0x34220d9c1b31b25 0x2241a581210482) (w 0x18dc43f81f5030a 0xe24446860d12b2 0x212c075836712ea 0xb24463807d0716))) (q (q (w 0x96c0c2898283eb 0x11320c2c0eb023a 0x30fc730856f0ca6 0x2f4456086f5069e) (w 0x25642aa897707c6 0x7d44b180e5058a 0x207c62080eb11c2 0xe2c4258945122e)) (q (w 0x25d43628389111a 0x1f41b382c9118e 0xbe404d8c9683eb 0x484208cbcf0483) (w 0xd3c1a5821519b2 0x105c4a28917103e 0x2645e7441b8b22 0xf8466c824f0242))))) (q (q (q (q (w 0xcbc47082c512ee 0x251448b881f0686 0x30f21a1c591082e 0x1a4c660862f0de2) (w 0x10c04d811f0d2a 0x267204dcbcf05f2 0x4847308043019a 0xd4415f8411023a)) (q (w 0x258c4ac841b0686 0x105c4a28917103e 0x18342c8838b1096 0x25d43628389111a) (w 0x1f41b382c9118e 0x26a1a1c1f505f6 0x1d7a15fc2bf0422 0xb940e2801b102a))) (q (q (w 0xd44198809b00d6 0x207c4ac887f057e 0x212c20b8945122e 0x223430685910716) (w 0x231c4ba86c50712 0xbec03e83670592 0x256204dc34303ea 0x10c00c840d15aa)) (q (w 0x207c08e81210092 0xe2c4258367122e 0x25d43628389111a 0xafe16488c700fa) (w 0x26c1a582150821 0x251440f8343057e 0x22343068591082e 0xb2446389750712)))) (q (q (q (w 0x7d417d807d06ce 0x223430682408137 0x90603e89750712 0x45c1208cab179d) (w 0x183420b8945103e 0xd9c4ba8389111a 0x231c03e838b1096 0xf544bb42418592)) (q (w 0x38c4ba86c5058a 0xe2c42580ef12c6 0xc16488c700fa 0xe24446897503b6) (w 0x21b403e838b0136 0x2ccc2f642bf85f6 0x25dc1f086371826 0x398415f83c303ca))) (q (q (w 0x258c4ac85550482 0x7d404d80e701de 0x212c4a28917103e 0x223430685910716) (w 0xb2446389750712 0x26e17d807d06ce 0x1bd42a4861f1cf1 0x1b143a282151452)) (q (w 0xa0fac3b7065e 0x245c0fa886d03b6 0xe24446838b06ce 0x1f44ba82c9118e) (w 0x39647080e50136 0x22fc04682d308b5 0xd3c1a680e703ca 0x1244ac8c4114da))))))) (q (q (q (q (q (q (w 0x3944bb893115b2 0xd9c4a28821103e 0xe24446838b1096 0x1f44ba85910d8a) (w 0x2384197850d0136 0xaca072c2c9118e 0x238407283c307b6 0x290a072c2c9118e)) (q (w 0x299c09081310352 0x25d41b382c9118e 0xe2444689310092 0x4c603e838b1096) (w 0x76c09180d310d9 0x93c16d84470352 0x2b6402481310692 0x22341c5884b1262))) (q (q (w 0x26c4b987110712 0xd9c16488c712ea 0x34e4ac83c300fa 0xb6c49882071cf5) (w 0x212c50384471156 0xd9c388888d0716 0xe244ba809b12e6 0x76c209413180fa)) (q (w 0x269426841318262 0x2b042af81310862 0x394162897701a6 0xb2446386c51042) (w 0x25cc388807d12ea 0x3440e240d38136 0x336453387610242 0x15c45bf8743133a)))) (q (q (q (w 0xfc42688977011a 0xccc197821511c2 0x122c044834b1306 0x251448b8821103e) (w 0xd9c1e180ef082e 0x1a6a072c591111a 0x258c072882103b6 0x25d404d897301a6)) (q (w 0x1f41c4838b1096 0x162098c2c9118e 0x1663a18b7f0f9e 0xd9c0d9813110d9) (w 0x34c4b180ef111a 0x1f41c4838b1096 0x992098c2c9118e 0x47c5e780cb01a2))) (q (q (w 0x4c402c80490242 0x207c20f83d707b2 0xd9c20b8945122e 0x16443628389111a) (w 0x34c4b180ef12ea 0x231c03e838b1096 0x91a02cc9770592 0x20843b484470642)) (q (w 0x34c4b180e50e22 0x212c4ba809b12e6 0x231c03e83890716 0x16447089770592) (w 0x25dc04d89731a5e 0x111c4da880c80b3 0x394388882103b6 0x23841c4809b12e6))))) (q (q (q (q (w 0x258c07789751446 0x231c1c5884b01a6 0x1f41b380590592 0x38ac4b540598826) (w 0x15c14b405980b2 0x10c00f809e80fb 0x13740fd81bd16e2 0x158c3298c7f1332)) (q (w 0x2b0437a80e70422 0x29b41ed8a230e8a 0x1f2200fc6d31882 0x33ac4a9409b876a) (w 0x154400f409f888e 0x1b7c4e3401f8d8a 0x34e1f08d9c81a3 0x1f52072c63f1679))) (q (q (w 0x2382098c66919c2 0x23e416488c702be 0xd3a0afc97500b2 0xef40aa41b38786) (w 0xa3c23e87e082ab 0x7961dd81c59156 0x7d602c832511f1 0xe3444683590389)) (q (w 0x23e41958975067a 0x57c17d886d00b2 0xbec43681e503ea 0x1660af805911f2) (w 0x27a0afc7370fb9 0xaa204fc70d062e 0x254c0a5827302d6 0x112c19084d0838b)))) (q (q (q (w 0x134418f41e5888a 0x7d60f281d712a6 0x1342120c3eb0645 0x9962258445062a) (w 0x4c2154c1690295 0x4c62a18c831462 0x2dc4536874714c5 0xbe434a42b39882)) (q (w 0x1b6404d42bf89ca 0x440a983a68137 0xb1456583a4858b 0x10b2162c7030e0a) (w 0x3b4c33442c9860e 0xa0e00a828285a7 0x3c00683650fd5 0x1fdc1be8d4c85f7))) (q (q (w 0x44e187e6860f 0x1fdc01b80350fd6 0xc1c007800d0fe6 0x217c2a687ea860f) (w 0x47218fc00f001a 0xc8e1b980eb035e 0xc9601c80350a45 0xcae51c80270b89)) (q (w 0x9321a1c1bd19dd 0xdcc73d8a55010a 0x12458c40858092 0x92404a824c87ab) (w 0x37c1c58132881b 0x10460e98033006a 0xc7a209c78b0781 0x21fc2af850d0832)))))) (q (q (q (q (q (w 0x106e183800f130e 0x1c444128ebd1015 0x203c014856b0836 0x261c43f81db100a) (w 0x15643ef83070822 0x106e18f800d001e 0x106c3ec870f0831 0x10444c3887f0abe)) (q (w 0x342ac87df03b6 0x143418f8307001e 0x35642f588208823 0x1fbc4058039006e) (w 0xc7c0ea8133071a 0x1f7c6028033006a 0x43f383070ab2 0x3c00684110fe6))) (q (q (w 0x7841c5813a806f 0xce01980350a4e 0x111c41283170fa1 0x36ac45186370c86) (w 0x15fc416880b01a2 0x1bc192855f0b3e 0x20643628079006a 0xc7c0ed8307006e)) (q (w 0x3400785590fbe 0x1fbc10c825c8823 0x1c4422382db063a 0x10443ff4419860e) (w 0x1f642bf806e8823 0x20640078035001a 0x2e2420c88248837 0x193c4058c8f00b2)))) (q (q (q (w 0x234c20a83db053a 0x20c040800f001a 0x10563768307067e 0x18141c482e70fdd) (w 0x167c451880b088a 0xe4c03783250abe 0x35420d86ed082a 0x1f7c0ed8411019a)) (q (w 0xcc4c383730ab2 0x3c01a800d0ffe 0x1e4402880f0052 0x206418f83070d8a) (w 0xbec416400d806e 0x1f9c293851f0afe 0xdc40c800d0002 0x274418f8039006a))) (q (q (w 0x36041808100f2 0x20a2007c3f10e05 0x173c23b400d801a 0xce33880588053) (w 0x16201ac5e500b1 0x17a402c40378bce 0x1be11780588073 0x16203cc67700b1)) (q (w 0x19cc02c40818cf6 0x8be11980588107 0x162114c22900b1 0x2ad402c4233846a) (w 0xbee5618058846b 0x162183caf900b1 0x341c02c431f99e2 0x10465638058864b))))) (q (q (q (q (w 0x16220ac66b00b1 0x2bcc02c44199b82 0x10762e78a128837 0x162211cb1f00b1) (w 0x379c02c443f980e 0x116e68f8058889b 0x162231c5cf1c2d 0x3b2c02c4477953a)) (q (w 0x1216629805888fb 0x162247ca3d00b1 0x1b402c4491969a 0x1266568805880db) (w 0x9fa24dca3f00b1 0x8b402c427f8b9e 0x8b62e7836a80b3 0x1421abc5cf06ad))) (q (q (w 0xfe4383436b8d7e 0xe2422544a18cea 0x129e176868c8947 0x12ae41e80010fd5) (w 0x232225ac5fb1be5 0x10ce45a88570866 0xd4e459835310ad 0x2ff225dc63712b5)) (q (w 0x81c6ed44bd88de 0x22e006808a898b 0x1352266c00d09a1 0x3440644d1801a) (w 0x1356006875689a7 0x22fa26cc00d1171 0x3446c44dd801a 0x13be00688f089c3)))) (q (q (q (w 0x2472282c00d1209 0x3449d4519801a 0x147e006890c8a37 0x24fa252c00d0949) (w 0x344844521801a 0x14de00689428a47 0x58229cc00d129d 0x344a94161801a)) (q (w 0x158e006898a8a83 0x27822b3c00d131d 0x344f3456d801a 0x15f600689f88adf) (w 0x1fa2c2c00d13b5 0x3433e407f801a 0x16360068d8e8b13 0xb22c7c00d1945))) (q (q (w 0x3414a402d801a 0xaee00682ba852b 0x52a0e3c00d038d 0x34123414b801a) (w 0xc2e006830a848f 0x71204fc00d013d 0x340f241c5801a 0x7d600681f483cb)) (q (w 0xaa2132c00d04c9 0x341ff42a9801a 0x22c44e8440801b 0xa3c5ac43ff899a) (w 0x93a008c01104ee 0x53a2cfc24d051a 0x734290414f84fa 0x22a13ec2650576)))))))) (q (q (q (q (q (w 0x11141638197015a 0x169e07f808a8b4b 0x1d1a2d4c2730115 0xd8c2c244e389c6) (w 0x1a321b1c38f086a 0xd32148c291051a 0x95610782551762 0x14622ddc20f0071)) (q (w 0xe14222844b0642 0x110c1f9858c8b9f 0x13341d345df8b9e 0xf240d584268bc3) (w 0x8840738be68bc7 0x9622f2c7451446 0x175c01c45e780de 0xd2c235864f041e))) (q (q (w 0xde41e88cd713e6 0x1c02235c0ef0d8a 0x73426945e98066 0x81c5af41cd8bbe) (w 0x117c30485cc8bbf 0x184e07f8d1c8bd7 0x185e435828f1925 0x185c312ce0f10bd)) (q (w 0x75c1f783ed051e 0x1c0a30bc86b099a 0x292453446278066 0x1362317c6790cea) (w 0x11d403644d98a82 0x19166e98e0080db 0x2b6c11284a91765 0x193671388a8844b)))) (q (q (q (w 0x22c32689a11115 0x1c6434c86750066 0xeb416a87050e12 0x10843b180ff044a) (w 0x4bc46f84011406 0x19141c086a90db2 0x22a41dd86ea844b 0x190c32288f7044a)) (q (w 0x374c43542259152 0x21ac6e988f685ab 0xeb645483bf142e 0x23141d6810d11bd) (w 0x22a4174896f044a 0x98c10382928c9b 0xf3c3ae83a5011e 0x165c703805d0786))) (q (q (w 0x374c47b82e90c9a 0x22a44a0881b02ba 0x222c1b883ad0222 0x38044b78225118a) (w 0x297c19788de844b 0x1372149c3c307e2 0xeb62b7844303ba 0x4f2112ccfb0449)) (q (w 0x38a4112413d83ba 0xbb41038b6e83bb 0x22a44b781dd1092 0x2acc0648da6844b) (w 0x222c4ab800111ee 0x2124497860b044a 0x25b4454863f03ba 0x1314497422592de))))) (q (q (q (q (w 0x182e55985979116 0x12bc23381f909cd 0x19361178c3a83f3 0x340232ac2290931) (w 0x136416246618452 0x1caa26cc70d1a5e 0x19ae631824f0086 0x190c4ab860b12dd)) (q (w 0x165c4ab460b9152 0x165e4b788a90c86 0x24ba336c06f1a01 0x22a432185f11b4e) (w 0x182c064895712de 0x19842ac8c928ce3 0x19c43058957044a 0x44ab42258b2e))) (q (q (w 0x212411288f70b2f 0x3ec50141dd83ba 0x165c72b8848844b 0x97c26881748b2f) (w 0x15040b78d9a84bf 0x23143a289708c17 0x16c107822709ba 0x182c22082a503fa)) (q (w 0xe24559815d1926 0x7742cb88f7061e 0x2acc1c48c931b52 0x165c47b815d061e) (w 0x191c56e467183ba 0x7740e2814b0c92 0x19ce6498ab2838b 0x57433888df051e)))) (q (q (q (w 0x38040ee859711ee 0x19c618789a28b2f 0x1634115812913c9 0xc44181808a8253) (w 0x23dc11386728607 0x165c1b98379118a 0x25bc72b88491bfe 0x23dc18782588623)) (q (w 0x2124188896f06f2 0x7742cb83671cae 0x380406f8c488623 0x2124462859791ee) (w 0x25bc1bd837706e2 0xeb2339c3111116 0xc5c1c583ad8e1a 0x100452f88c48cef))) (w 0x19cc188888b0786 0xcf3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5704785945),(1,837757501822672937),(2,36874635845224189064003615),(3,77075367441538040885215257),(4,4464503913094113058841),(5,163421384845592134983488684036),(6,9445602261634724995232),(7,1153061708312879291),(8,119859318202531),(9,128657491853459),(10,128657491853475),(11,102265050898493),(13,3837174995301750325253),(15,11602018595223132488739124583259379913233084391430),(16,140202430685341),(20,1630311),(22,8707655931994448314525),(25,140203907735654),(26,15973531750),(27,15973269606),(28,130855172620390),(31,628939433941256027261220659326),(32,164713781367789103805931638191988670799878),(35,8523358232),(37,9740205143287027277828),(38,9740205152083120300036),(40,8523808833),(41,11275468937),(42,8053596185),(44,140199477977190),(46,292764765796032557),(50,18777455019058219567157196791155531804),(51,311994743918519630106273644550),(54,9408924962762094092390),(55,100616656707686),(57,283757564930498568),(58,106115624263846),(59,14942214005766452543494),(60,140203773485158),(62,5202468243937148878884),(63,9445602263284059545757),(64,140203772993638),(65,132507191599206),(66,164713947298147406842863006143512188231696),(67,1349355714737853091205345470804717856746422276),(68,4464503913093844582425),(69,11678236816),(77,7583785005),(79,77077913394031765575016605),(83,7969961814929762885780),(84,9445881486460956631212),(88,837753101695131681),(92,4501537032622733172755),(93,4464463382896892665911),(98,4464575990481239482406),(104,572022030170808375),(105,38387748713303419660918825),(107,18611443550928945522320186194438463527),(114,508963937866588201),(118,152459461672049481499646863208133672697862),(123,10256777031044749778962),(124,212949262803023434589264822288),(129,824246153520513171),(130,18776927656597857180816770976599916550),(132,864783497633407033),(133,864783491727204389),(134,4464404832802799280176),(135,117659959255191),(137,57178631544868),(138,21103644561642122362316326904076148742),(140,55617339989819574940057736),(141,508937547238678566),(146,100066363891861),(148,58337460022480482969329817),(149,463922444504834121),(151,1144037463540572278),(152,2292187140546120814605140704591918),(156,972878135094829192),(158,65289115531157677758644369),(160,778598288489064117804222771648802520737366016249846349828),(163,66528037339172),(165,7121285480700766822554),(167,102816082632867),(169,122606016749714),(170,279798025367241409891565543430),(175,3006729),(176,9445881489759491432608),(184,14610298741270820536386),(188,7527127368818645770387),(191,1153061708313116735),(194,3209985700643245072404),(195,38387748483619838664892443),(196,4501537032622934736915),(205,544987237797503046),(208,106115422871725),(211,4686004472810408820758),(217,7047187691703095410710),(219,38387158205828826741047352),(226,596754805902737194085195685984),(227,95668317429913),(230,77380144655275690619576473),(238,15033794656),(242,9445818439364909662368),(243,210473383167237590999841767430),(247,4685932398172464177208),(248,89070441758748),(250,9445818439364909662365),(251,876604),(252,29017319088586640263872516),(253,18777495598732707710884511605890203654),(265,100059920670745),(271,10846928735012546469922),(272,10847144907794660253730),(273,10847144912193109418018),(274,9408681751889541537939),(276,92919941062758),(278,131957435752551),(279,100616522457190),(281,100617059360870),(282,140203907399782),(283,819750800968704162),(284,633902373599691117791224979481),(285,160630392579320059643583215604863561023497),(288,869297544702009507),(291,1153061708514156688),(297,628935504305089924768046751870),(298,32071195520875549962801565340388483122),(301,283757564930498580),(302,31132533331939433006809113),(303,102814874550420),(306,9445602263284059578528),(310,160627734265320215340222031107783877926918),(318,9445602263284059578521),(319,584378729133460023998747041890),(320,3578997143860454539281),(321,8634058123377506631851),(323,531478637602889778),(327,102815948365981),(328,4169459613796068073509),(329,5172569104406493725035260549718057),(330,9445881516147971702928),(332,35667111960142563879755798),(333,1085480221950714013),(334,572022031244550199),(335,2109593451563702786389035813224452),(337,34155991579104727443578888),(340,7121285480700766822549),(345,1315897791292779582473076245224882171302584340),(348,18776927631838753979159792337893433350),(349,9445602263284059603097),(351,4169450606599229218833),(354,9445881488110425309340),(356,141573416957248719217129620630979035234328),(361,10884146518071693852718),(362,1008912429671514140),(368,508967238012100653),(371,2109581072163199243117394089000964),(375,62128984236100),(381,132502896582758),(382,1582186420220897410657437207363590),(383,57178631544873),(385,97318390276254),(387,9408924974857393143910),(389,7121285480700498362508),(392,15033770080),(399,1153061708513927270),(401,4464548945240216772628),(402,1153061705292832870),(404,72542633555360055442088102),(405,4464598511778985164805),(406,53332622811168),(412,6789194545579406065808),(417,3579091719452629319697),(421,279253966913847318),(425,6715348961458999623708),(426,9408663733092046102681),(427,824251101054394471),(428,66524480380969),(433,77680605177708426292412569),(434,8523522113),(437,8523800641),(442,119989023854029136667492358),(462,4464535452037144829977),(468,57179168579629),(470,9408924951217289167001),(490,257522660704691040460315328537),(495,7121280969954045141033),(499,119686534117683002794442758),(500,58337533692349991745429545),(510,15952379012780698890287551004031524884),(511,7121285486749087547536),(517,633902376219525147458331271326),(518,3837174991453258285073),(519,1825580282690812405835944039596036),(520,842268249416818790),(521,14757683522882790326300),(522,1085496715363328102),(524,824251650810232934),(525,1153061708111528038),(526,8264627790412927115337),(527,3210012724441710518297),(528,1148520721666203814),(529,828762948092756070),(532,292768063861137440),(537,819716709127995420),(541,69826236489757),(542,77680605191223622079815721),(543,9408668240538890272870),(550,76773873933023404409249894),(553,963840147165290563),(555,6899861494274374926420),(556,13355991186),(557,828762947690086502),(561,7010605022307299950695),(563,11953868503918762827780),(564,1144037465621479582),(565,4686017978110256275481),(567,179226167279687),(568,179227241021511),(569,179227241136199),(570,1753287),(571,855785096552456294),(574,104465886945382),(577,98531918798011668768522248),(578,100616656568422),(581,3210048754887996923929),(582,8523194397),(583,130854166012006),(584,38387896237719712239648823),(585,4685936897923196837929),(587,14942340130748496445506),(588,140203907137638),(589,1148550408412930150),(592,9445881516150320799919),(593,1153027619291472032),(594,14698168466),(595,4169459615997977010217),(597,89070643593281),(602,299612621745246064627801202724),(605,16107020372),(606,807172572763133256171920867363),(609,92919269326872),(610,4464598501331611000873),(613,8855279423629397565552),(614,106115691405456),(615,3732416491514145223498608512000073),(616,102815142985872),(617,132504104607902),(618,132503030833310),(620,9408924951217691910316),(622,140200686117008),(624,140200551866512),(625,279805279660100927555956490270),(627,12396644407632368042000),(628,12396716465226405969936),(629,12396716473473078755344),(631,140200551833744),(632,9445818464105129156753),(634,123159329734800),(638,2693517399526719430681),(640,14647120165776485146642),(642,12819243169),(643,869295895367360566),(648,12550619199),(652,106115691372688),(653,7121285486199130292377),(655,7121285481251126616208),(656,106114751766686),(657,120409073926299),(667,1153054008711504032),(668,132503030800542),(669,1080933737476825153),(672,106114550341789),(677,53332622581777),(686,69826572361793),(688,531478088451285062),(689,77378373727311667429384349),(691,1153027619761234077),(694,584366036002721970235624390813),(695,1148550409084141728),(697,12913153249393756520478),(698,12913288357932669026334),(699,1576329145188270110),(702,9445881489759491457181),(704,18777536198221792675459945463086825478),(706,106114751733918),(708,1153061705292906679),(710,106114550341785),(711,9408807852679108083856),(715,1008906932113375296),(719,31434322064983672003805192),(722,77378373754333815217905815),(723,824254399589310608),(724,842268249550995600),(725,2066179466288630497299),(733,130855172096039),(736,468421093242339333),(741,7248306212),(743,9445818439364641030297),(751,508953492036362281),(752,106115422699664),(753,2398346977999235309597),(754,1416236166279726078438691394427333651801882628),(755,828762948562657382),(756,1153061708514443366),(757,486435493899477028),(758,17281688143161834967881982279688437764),(759,7971279148033941498494484494729220),(761,56630553681956),(762,59380540481577),(773,58337164829532159980314773),(777,534845714311251575385154068624),(779,67706967201922030446051356),(780,11145165497776068276387617025959889626595806380050),(784,4501537039771236974642),(786,37222177123428952994152286894771306592),(787,1153061708514181222),(790,62129588469796),(791,5192928280800908927486308721746016),(794,7181140013),(796,973055026870041147377426382884),(798,123153825669144),(802,123158255575136),(806,1148524020133814374),(810,1148550407473356902),(812,4169256927622238281753),(816,1085473624411103334),(818,33551713352926326436519977),(819,13503584177088541573166),(820,13503584176538450182190),(821,77829164741078730681353047408888077943660765295820806),(822,1085473625350676582),(824,1153027620231028905),(825,15033172025),(827,1148550409084051609),(828,77077286002067971844603954),(846,1153054011731837073),(878,572022030372397118),(887,2576158204948905274243567503949862),(893,468414498119122961),(910,14352044320389790793794),(911,14499438098204019703812),(912,1349301263576909796441479993949771851439849476),(913,104466155413667),(914,14647012050793696116740),(916,14794766178158820032578),(917,14610172612439680614406),(918,15089733908562725355524),(919,15089787958356128956422),(922,3252489),(926,14351918195407746891782),(927,14462598659850004201478),(929,14794640053176776130566),(930,571989592027619366),(932,89070979162196),(933,58830851776553),(936,3350807),(937,10469777492),(938,3219739),(941,1360493835177742709519972781489244339184042007),(942,1947304454500553425822304321011718),(945,118210252169369),(947,3252517),(950,3252519),(952,3350823),(954,3285291),(956,57181181681705),(961,3219773),(962,3219781),(963,14499618272979467206722),(967,3350845),(970,9445818439364708245664),(974,3252551),(975,3252549),(976,3318085),(978,3285329),(981,277332120402588647808542720046),(982,14610298737421724516418),(983,262472305868963647901279993884),(984,572024230268117079),(985,15053020595190753755202),(990,237708971094869580593655521284),(993,572024229194088503),(994,69825297129527),(1000,94568872820780),(1004,139648849559678),(1007,89070912028700),(1009,117658617004118),(1013,10872832084),(1017,105563989098560),(1021,9777152703221035737092),(1027,10872832120),(1034,14499438109751106387972),(1054,89070643593240),(1057,49516217559421186162194378247150780442),(1071,123156175143008),(1074,983137),(1087,423386199433338905),(1090,855784545856987280),(1102,12550676639),(1104,468428243020881925),(1141,1053962173263904832),(1155,128657491853396),(1160,131952670515240),(1162,549504031228649507),(1164,100067035119783),(1168,1144006124371910775),(1172,7121298997547969519769),(1189,71335257415371104779002013),(1215,468421093242380293),(1218,4169432591651031146543),(1220,4169428062209994760233),(1224,2271823009066154195719340926566406),(1225,8043622684385975894163),(1227,7248248891),(1228,2150158270771006118228631549427716),(1230,1582191373794258791636246970105860),(1232,828759099802067089),(1235,3578961118364319547417),(1238,8892159398779313922193),(1240,9445818439365110898848),(1246,4464404832802060869657),(1249,100616455266454),(1250,2150158270771006118235229424582662),(1253,101715094208552),(1254,101715093749800),(1257,797230050293841964),(1258,869289847181066376),(1259,47834460618772),(1260,140200686084250),(1262,7121271975400382447766),(1265,62129319551017),(1269,66527366250532),(1270,828762948092846230),(1271,8187772973),(1272,8523317293),(1273,38387453448307948598517785),(1274,1148519072331456665),(1275,1085468676877262984),(1277,1062952328209211555),(1279,869297544769233046),(1281,1148520721666203798),(1282,6899906537417474252948),(1286,9371810715761507786807),(1288,11409842215),(1293,4501298320950218383386),(1294,2066220001434324377605),(1297,571989592027619350),(1301,56631157776406),(1302,61030076842052),(1303,292768064397778953),(1304,8523710524),(1306,4169450606599229276177),(1308,66527702081572),(1312,702628069907439644),(1314,4685765761687112572976),(1315,725115278295793720),(1316,1153054011731583152),(1318,8188207164),(1319,2555776748051376657561661292544006),(1321,106115422937242),(1322,31132533331943281297489928),(1323,3800281511003091705892),(1324,59380607713316),(1325,819720007125975047),(1327,3800308533151081578537),(1328,968375087236694169),(1330,67627213717540),(1331,4464440851152175808532),(1333,128655344099495),(1334,4353697344563485990953),(1335,1062962223813861533),(1337,31434137561514137889218565),(1338,855785096552456355),(1341,855784545856987286),(1344,2693476858882863341588),(1346,47834460659732),(1347,468421095054409748),(1348,508966137225617444),(1350,59380540809289),(1351,2398355985748245848089),(1352,139650191532151),(1353,2398355985198490034201),(1354,968375087236694163),(1356,101167351906367),(1360,69826572509254),(1362,3210012722792375926809),(1363,6161680925769783910408),(1365,7248289851),(1366,1582191373794443236556237485244420),(1368,46734747705364),(1369,12953395348),(1371,2066283047980212838408),(1372,36574175259731161057116168),(1373,3209985700642842378248),(1374,779209057466744977),(1376,69826907979838),(1385,4169450606599229481008),(1386,531472590490353686),(1391,855785096552505513),(1392,104466155282579),(1393,9445602257235738886297),(1394,77380661380310575825158317),(1395,9445881489759692783776),(1396,16107118697),(1397,212947450041573385342862540804),(1398,6383294111765882896529),(1399,117659958976631),(1400,2109625640120602663034315274764292),(1403,92367097765928),(1405,7121298991500185829529),(1407,539807145985594446414204797064),(1408,3578961118364319547423),(1411,8191327264457341984921),(1413,968378385838825631),(1414,7047498506056001347724),(1415,531481937547378695),(1418,1085496714625130659),(1419,1416251145683230370221536005524320078893662214),(1422,9482495734384215982108),(1424,531485236149411878),(1434,2693476862732026585096),(1436,508960089106292781),(1437,31434137593039335280893960),(1439,1582191373794258791633498526580740),(1441,14757827656764711682078),(1442,1053962173263609884),(1445,2576059158259343650326785458044932),(1450,999917878961684551),(1451,382846105198862344),(1454,1182071540035885519341440904007363515587600390),(1455,508953492036362276),(1456,102266796204086),(1458,1507349),(1459,4685725226541284450345),(1460,382836206641291283),(1461,31434137529985091871383557),(1462,12961311734124079252163651856108781572),(1464,3578920574420452016145),(1465,104465886814355),(1466,4353683833213707034643),(1467,4095645589514247020580),(1468,531481385778069542),(1469,56629546901545),(1471,3763460089245669244944),(1472,572024230469492798),(1473,1416251145683230387555718943855657895103545350),(1478,864726315578892297),(1479,1053962173263822902),(1481,468421095860019208),(1483,486445940937695273),(1484,30788003463175),(1485,104465886920727),(1487,11342684313),(1489,140754602672239),(1490,4685765761137356546073),(1491,6979952676),(1493,572022027821768727),(1494,572019282264522800),(1495,572024230469492830),(1496,869295894964731967),(1498,1053962173263708200),(1500,1260133678297417632908114007417335278865612804),(1502,4501537032622934810643),(1503,9445602261633785372817),(1505,572022031445876783),(1506,572022030372134943),(1507,4169401032363879833612),(1508,819722210310119483),(1510,1926992330709070757955680631570436),(1511,1947304459941199242945950717706246),(1512,572024230804463647),(1515,38387748470109038172119060),(1517,2398346977999235440681),(1518,2398346977999235309593),(1519,6530899560409315221540),(1521,1576312652513853470),(1522,508967238012108845),(1524,46734747738132),(1527,1360506088001651258648640794260587015095500804),(1531,62128111558661),(1532,18777536198219676280431294076728623120),(1535,31434764786839241808445465),(1537,153826074712310752356334116195437035700228),(1540,3578961116714783662109),(1545,59380607557667),(1546,7951019038277249810684646955024390),(1547,35808206343969747867618013822442468038230304407556),(1548,3578961117264539418649),(1549,104465954168855),(1550,57430765657737620217323602),(1551,544987237797502998),(1552,6161744005855139651682),(1553,4686022466316049661978),(1554,2066219999784788459537),(1556,31434137548001139648241672),(1557,3468379733113595944985),(1561,4058752127208035762198),(1562,382851052866838547),(1563,1148524020201087126),(1564,4169450608248966471721),(1567,3136198711704023146515),(1568,4353697344563485859865),(1572,12953510036),(1573,172883050800909704340255580229150282219526),(1574,531476438915391558),(1576,3837174995301750218757),(1578,7969961822626277163157),(1579,508960090515644448),(1581,828762948092846216),(1583,19607695129203419520865495694713159684),(1584,31434137593040984816820259),(1585,65965048824849939653355528919397318662),(1586,144294679113638350865364395617479913684996),(1588,10323015092612445390802234088533407480576980598788),(1591,7583793211),(1592,7583834171),(1593,292768064398032941),(1598,122105640140007374858846224),(1599,2576145827663652890332513010057222),(1601,7584178236),(1603,1148518521636069520),(1606,29924234800717893378031620),(1608,855785096552390815),(1609,1008895386972848156),(1610,3837283095438648746009),(1613,59380607778876),(1614,405637685338925512727152368892453115469858),(1615,3578961117264539361297),(1618,3800322045599298281513),(1619,277332120402588650557321789486),(1620,4686022498755535527998),(1623,12953395221),(1624,101166882299943),(1625,3578920582117436104712),(1626,7971279148033720133052654503903236),(1627,292766963879583761),(1628,257510570782376071020819980296),(1630,628911625031406149845175746576),(1631,104466155495577),(1633,38387896044061079367925786),(1635,62129789796400),(1637,105558821085248),(1644,1582191373794627758048966672064521),(1645,59380809400388),(1647,292170473846228521325665894420),(1650,14462814860124271362078),(1652,2576145827663652930864909656391686),(1658,9445602257235738861721),(1659,508966138500227081),(1660,729669461565677688),(1662,1085480221749354653),(1664,132504104542374),(1665,4353900032388126613551),(1666,96768365756455),(1668,59380607639588),(1669,486445940065468436),(1670,9408924951217289224368),(1672,55616823408919120069165201),(1673,55616786528941771532173456),(1676,4686022500403527557175),(1677,8523751484),(1681,2693476853934591213573),(1683,69826572509222),(1685,4686022498754461417503),(1687,140203907358895),(1688,9445602263284059660464),(1689,864785694039113777),(1690,8523358253),(1693,69826572509246),(1695,572024229798092847),(1700,855785096552292499),(1701,1148519072331587753),(1704,1153061708312830135),(1705,69826908110942),(1706,101167352037535),(1707,1053962173263577112),(1708,463918595274367017),(1709,262470492037462823641966329862),(1711,999917328065290387),(1713,1153061708313092311),(1714,842274297670394025),(1715,1085497816954896428),(1716,869297544769233062),(1717,508967238280421393),(1718,1144042962843959422),(1721,104466155430061),(1723,76773689407023226968768638),(1724,1148519072331473055),(1725,56630687899686),(1729,164712784304793114368036961795618009096198),(1730,60480052191273),(1734,842269899086995596),(1738,3578920574420452032529),(1739,21103969179244888091607775611196112962),(1740,1212473),(1744,140200686084266),(1745,4464404833902377959449),(1747,486445940065509396),(1748,828759099936415907),(1749,544994934244581396),(1751,122608365330550),(1752,1157494381520748640),(1754,130684215062279215876428040008729442320390),(1755,105565330546729),(1756,35665377961693285969993747),(1758,1148548761561784510),(1759,16107110509),(1763,445890451728687142),(1764,11275149396),(1767,486445940065509412),(1769,12953297049),(1770,292185285143130405016711774231),(1771,12282175636),(1772,12282208409),(1773,544994934244581412),(1774,3800308533151081504790),(1775,12349317273),(1776,12953264276),(1781,828762947891437715),(1783,89070710726776),(1787,117655663714311),(1789,10469777436),(1790,35667407135069891088236591),(1791,15033171997),(1793,292768064397901853),(1794,436884902144049181),(1796,1278049),(1799,463042169349179571497212215443),(1800,64877494984711),(1804,11275083816),(1805,34088619008007),(1806,8264871014483444801632),(1808,14462814868921438257198),(1809,972895729294188647),(1811,6912581673),(1817,62128111820836),(1818,12885696576),(1819,123155772080213),(1820,860257356004376670),(1823,43866633409781295969191187450475708425),(1824,842268248611373140),(1825,94563704807468),(1826,544992185465511972),(1830,10256772556582583205911),(1834,47150505320956285992304668),(1836,17046683745),(1837,727947130590235460932083179554),(1838,4501537032623069241394),(1839,10404346509172259651611),(1840,3136198716651892580357),(1845,35667370430758769427734575),(1849,6309335946452026146842),(1850,1080952981548081264),(1851,702584083737419785),(1853,36572699520205264292970521),(1854,2398346976348961218577),(1855,12282306708),(1858,842255051987976220),(1859,828762948562657443),(1860,89070442053660),(1861,83567246254121),(1862,8264997131767027834976),(1863,842268248611397716),(1864,8053923881),(1866,702620922410606620),(1869,468414498118631429),(1870,508967238012248109),(1874,819738699427684376),(1875,69826908110910),(1876,6198651006448090677255),(1877,89070442053717),(1882,7248609347),(1883,55617081717365047772512311),(1885,38387748483619838664908831),(1886,279801652845735084721795440646),(1887,160630226608409314683124939502725529542678),(1888,1947304454500553416812905975906310),(1891,119988322751637603219554310),(1892,7950996749310622204602201426690070),(1896,1080964526151434325),(1899,57181181943876),(1900,6899811954678473851000)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2288098 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21fc4b08dbd0c5d 0x150432784a10abe 0xa4c10c89b10bb6 0x77418b8dff10d6) (w 0xc4444585fb0d82 0x447b870d0ce6 0x23da149c9571092 0xa4a317c00106fa)) (q (w 0x15f431788c50b66 0x23dc18b886b0e1a 0x21240ee8dff0002 0xa6c0ee429392ae) (w 0x217c26681788537 0x5ec0ee828f00b6 0xa3c0e28c930536 0x37fc47b831710d6))) (q (q (w 0xc445417983ba 0x212400081790622 0x29ac1ae41c592ae 0xcf214dc1dd054a) (w 0x15041f9829b02de 0xb6214dc37d10d6 0x191c13a866f04fe 0x77418b85b30536)) (q (w 0x15041f985fb0d82 0x23dc6ff886b038a 0x5e446f8493118a 0x25c44ab88490002) (w 0xc4444586730526 0x40bc427592de 0xc920bcc9571092 0x9fe00088f70e1a)))) (q (q (q (w 0x398454080cd05cd 0x33428485ec8527 0xb662aa86070537 0x2314119837d13b9) (w 0x47402180e31696 0x222c4a089130246 0x398416c86730622 0x6a42a0827f12e2)) (q (w 0x2504489881b038a 0x21ac33983111116 0x255c424800111ee 0x5e446f82751bfe) (w 0x3874502417992de 0x7720e2c1dd051e 0xb8c76042759d1a 0x24ba13fc425084e))) (q (q (w 0x9d433c833305ce 0x71446285b31142 0x4bc4a089131036 0xc4444585fb0d82) (w 0x245428189ea825f 0x7dc45089990402 0x16cc2a28555177a 0x4bc46f86d90766)) (q (w 0x2504489881b11ee 0xc4444585fb0d82 0x231424988de825f 0x11042cb89710c2e) (w 0xc5c0e9838b0cee 0x222c0ee812f082e 0x21ac4ab86730622 0x4be4b781791bfe))))) (q (q (q (q (w 0x18920e2c64502f1 0x9d42028403038e 0x37c0ee828f038f 0x23dc088863d12e2) (w 0x5e46ff886b038a 0x250448980ba84eb 0xe0455e843e85b3 0x9d446f82d9118a)) (q (w 0x23dc31e897101be 0x4444b7812f038a 0x7746ff886b02f2 0x46ec8848825f) (w 0x255c16c88c51c6e 0x324c624417992de 0x1b643268a4d076e 0x5e447b812f12da))) (q (q (w 0x6a414d8720838b 0x18dc5fb8c130006 0x21242aa860d0726 0x23144a089131036) (w 0x255c188888b038a 0x374c097896d12de 0x5e447b855910d6 0x1944311417992ae)) (q (w 0x151435e8bef072e 0x304c5de85c518d2 0x16cc5fb8a4d083a 0x2504489881b0c6e) (w 0x222c2aa86c10c1a 0x4bc4b689570622 0x5e64b781790db2 0x25bc00181a90525)))) (q (q (q (w 0x19cc4a089131036 0x183c4ab81110726 0x25b4188888b125e 0x156416a41c5825e) (w 0x157447b81c51092 0x25b44ab817912e2 0xfb42214179825e 0x9940e485410a42)) (q (w 0x7742ae88f71c6e 0x1bb4389817911be 0x7164ab812f12da 0x9a432985b50c45) (w 0x15143c587750e52 0x18dc5268c130782 0x244c1be88c501a6 0x157447b82851282))) (q (q (w 0x222c2aa86bf0c1a 0x25b44ab86730622 0x37fc0e286d3025e 0x4be4b781dd02f2) (w 0x7242a085211b19 0x7741f88e8c838b 0x5e446f812f12e2 0x71a134c9571c6e)) (q (w 0x1564435828f1c3a 0x237c097897103ba 0x23dc000884902f2 0x432097c95704d2) (w 0x11ec5bd410d8766 0x135c353417994aa 0x5e60bc89ea838f 0x12420eec25b1a55)))))) (q (q (q (q (q (w 0x7dc0b8426987b6 0x9d6699895a82e3 0x325214dc45f0901 0x34bc2a042d58c22) (w 0x76e0ed812e85b3 0x4ba173c70f025d 0x76409743118e22 0x7560ea812e83b3)) (q (w 0x4ba192c70b025d 0x15fc097439789da 0xfce2bd812e87db 0x4ba20ec583025d) (w 0x13cc097443f8b46 0x13b62ce812e8923 0x4ba279c527025d 0x78409745278b42))) (q (q (w 0x15762bc812e83c3 0x4ba0e7c1cf025d 0x78c09741cb8396 0x77e0ef812e83c7) (w 0x4ba2bcc5b1025d 0x16bc097457b8b5a 0x11a62c88468825f 0x1c6227ac59109e9)) (q (w 0x1644296457f8b22 0x14a62c885288a5b 0x1c4a2c1c5910e2d 0xdac29d45918b22) (w 0x128638684a08a77 0x342006c3830019 0x1b2c14e40d18d96 0x4f61c7813c853b)))) (q (q (q (w 0x69a2cbc1991921 0xec42f141a78d92 0x7361c281cc8763 0x4a226cc3f109b1) (w 0x1b2c0c34129871e 0x34e36580d2830f 0x3aea1eac5fd07a9 0x8f4003459d8306)) (q (w 0xa663678298800f 0x21a267c6c7099d 0xdbc13640878da2 0x8ee367823a84db) (w 0x2a02076c3b301d9 0x181414d45a186f6 0x24e426484c7124e 0xdf42c4429b929a))) (q (q (w 0xfb4279851c898f 0x20cc00088988993 0xa0c010802c8a3b 0xa9c537827104f2) (w 0x20f4147804710a2 0x8606f800101ba 0x20dc1d980b10859 0xb6c06e883d051e)) (q (w 0x213c4188e8b0042 0x2132141c00101be 0x1b641418313149a 0xa3c41b80210766) (w 0x37c00080dd107a 0xa0e1d986ea8043 0x20f41478aab106d 0x18ac06f800101ba))))) (q (q (q (q (w 0x8606f851d0042 0x1f2c3b68e5b0f0d 0x3441608be30f9a 0x31043a28089053a) (w 0xcbc1b983db0aaa 0x2a044c29b0d7e 0x28e46858bbd004e 0x2e2f885b30d82)) (q (w 0x7a447487fd0caa 0x233c36c88fd047a 0x1ff400545a3851e 0x222005c1e911d2) (w 0x2c22688b50a9a 0x23ac29785a311fe 0x274c47d8b1519fa 0x23f411e81e911d2))) (q (q (w 0x2e14788cf0db2 0x2c2ff8da711d9 0x17541a8400b91fa 0x13dc07786bd0a2e) (w 0x32400540898d8a 0x20e428e80dd0fe6 0xa1a005c0df0042 0x1b0c27b850b0b7a)) (q (w 0x3241bf88b5065e 0x1fcc47e828f119e 0x37c010851d01ba 0x36a415342878016) (w 0x23d4143863713a6 0x37c28e80dd0fe6 0xa1e005862b0042 0x9c429f85870115)))) (q (q (q (w 0xab4153816d00b6 0x274c47d8b151296 0x18ac06e87f30c6e 0x37c28e800b050e) (w 0x1354156400b8042 0xa1e58a894a82db 0x7f2226c15b02ed 0x83c1a4840f1ce6)) (q (w 0x10c08f824f01ce 0x15145b68bcf0132 0x1b144bf8c4114da 0x181c36c81e9065e) (w 0x2a9c1b0453f8536 0x47c09180e30132 0x76400145878086 0x1c7c39f817d0116))) (q (q (w 0x8bc11885b3177a 0x1b640f488e90ffa 0x181c4bf828f119e 0x47a2d1c29b1072) (w 0x16b61b080e3171a 0x14fc45a85870b46 0x1ff4474828f119e 0x32441c860702ba)) (q (w 0x20e406485ac8b0f 0x197c5788c648b47 0x2ef468185db04ba 0x168c107822f0b66) (w 0x22d436c81e90b0e 0x23a414788cf0a7e 0x181c4bf815d0ffa 0xa6c06488390a8a))))))) (q (q (q (q (q (q (w 0x1ab4665850a8a7f 0x42471a80c90a7e 0x2c43d833b11fa 0x37c28e80210fe6) (w 0xfd4290400b81ba 0x158c010c4450896 0x192c24e844c8677 0x146402d82a504f2)) (q (w 0xa3c2b6844107ea 0x13ec25c85ec84f3 0x226c3f8850b1a16 0x182a226c29b0c0e) (w 0x177229fc541060a 0x173a1a3c6b9068e 0xdc424941cd839a 0x15b60f185188ac7))) (q (q (w 0x2db22c3c29b1559 0xa6c39545a38536 0x16be14d87ac8b5b 0x1cf22d8c29b167d) (w 0xa6c03b45bd8536 0x173e14d873e80ef 0x1cba2eac29b0e85 0xa6c3d945e38536)) (q (w 0x182e14d87868bfb 0x1c72307c29b0e51 0xa6c24b46178536 0x189614d8638892f) (w 0x2712317c29b0f5d 0xa6c62f46398536 0x191614d8c168c7b 0xf9a326c29b179d)))) (q (q (q (w 0xa6c5c143e78536 0x197e14d8bb88cab 0x1862337c29b149d 0xa6c3ad46198536) (w 0x19e614d899c8ce7 0x356a33dc29b1829 0xa6c17e467d8536 0x1a0e14d8cd885fb)) (q (w 0x3232343c29b0eb9 0xa6c07c46898536 0x1a4614d8d8281f3 0x2642349c29b16b9) (w 0xa6c6da46998536 0x1a8614d8ebc8d37 0x79a14fc29b053d 0xa6c4cc41e78536))) (q (q (w 0x17b614d85ec8d53 0x452082c29b0209 0xa6c15c41158536 0x3b614d80ec8573) (w 0x7ea11dc29b0475 0xa6c0a041fb8536 0x10614d80408283 0xb2200fc29b003d)) (q (w 0xa6c03242c98536 0x2ee14d80ba80cb 0x552098c29b0261 0xa6c33541558536) (w 0xa4e14d82928cd7 0x5c213fc29b04fd 0x24c32641718536 0x1ab63c284668537))))) (q (q (q (q (w 0x1a3403282c30571 0xeec21681830c7e 0x109420e817e80cb 0x5fe19282db09aa) (w 0x16ba15cc7fb0099 0x1ad623386af8f3e 0x1b1e0f18321088d 0x2482364c1db0a6d)) (q (w 0xe0453080a701b6 0x14f423446e39522 0x25a427986e28dcf 0x1ec30946e38d86) (w 0x97e0a8825e8c27 0xddc1de81f70229 0x1be61bc8046822b 0x1ae41998ec70b8d))) (q (q (w 0x18e42d7818f069e 0x8fc6e3470b9826 0x12c45d385c50d2a 0xef447944b1896e) (w 0xbe432a84cd0c5e 0x12c43858069011a 0x242c25d8a4d0a62 0x34c306867f1026)) (q (w 0x1b2c37a86531582 0x5343f540698da6 0x97c4c987ea85f3 0x236c12fc28f0e92) (w 0xef41d988670963 0x78c266465591e6 0x1a92387c2650886 0x1c4620e86ff0a72)))) (q (q (q (w 0x1b1c15381cf0b51 0x1c4e1f687048b53 0x1a5e19286970e01 0x3b2167c2cf0115) (w 0x3b608684270132 0x2b943518649120d 0x19d425083f3087e 0xc5c18881cf0116)) (q (w 0x19243238906821b 0x137408684468943 0x4ba38bc3170622 0x1c6e0f187198622) (w 0x111a38ec4910d45 0xbac2c3472183b6 0x97459d820505ba 0x1c9e10c804907aa))) (q (q (w 0x1ca62a9809f10cd 0xccc35e80bd06a1 0x257c369865d0cfa 0x304c2e2852f1ac6) (w 0xc5c34f862b0942 0x36143bc864f114a 0x8642fd86c11026 0x16cc4ae892b06e2)) (q (w 0x1cbe3218a388e57 0x12c2398ccf50ea5 0x12c61dd88a50766 0x23ca39bce411149) (w 0x1840bd81d30766 0x269a39cc8db01be 0xadc31c473b86f2 0x26437a8bd10c2a)))))) (q (q (q (q (q (w 0x204c4858427084a 0x28c425c86d30d7e 0x130c443473d91e6 0x1c72261c37706f2) (w 0x256c702817f0942 0x204c48583bd02aa 0x219c0bfc95d06da 0xf0c1f888f305f2)) (q (w 0x3544460853d0022 0x154c0f142f98e06 0x150404588670e3b 0x14846d08ae704e6) (w 0x5b6250816c8e7f 0x221c42282f71379 0x5544608e7f197e 0xcf44338367077a))) (q (q (w 0x204c48580c3029a 0x256c4ae873f11e6 0x9cc045805f02da 0x67c1d2827b120e) (w 0x1c8c3f583a70a7a 0x5b637f86fd00bf 0x9ee061825f02ad 0x1bf629081e3088d)) (q (w 0x45439fc25f10cd 0x204c48588871582 0x23023a0c95d0d7e 0x25743a08e7f1a32) (w 0x1bf4479895f0da6 0x9ec2af8d730116 0x9ee0cf853d08d2 0x9ec369836b1c71)))) (q (q (q (w 0x17a37ec55f12be 0x17e0b682f909c2 0x23cc1f587c31181 0x9ec37e86d30786) (w 0x17e2af805f12be 0x36ba13dcac112bd 0x257c1f588c10d96 0x22a17cc05f13b2)) (q (w 0xe9a37ec1cf03c6 0x1d4a17cc05f05f2 0x12c4433474184be 0x1d1e3a48aec8e87) (w 0x2b023a7c4d50d45 0xde4213436b86d6 0x25741e181df108a 0x6a402f83a709a2))) (q (q (w 0x1d0412f8867077a 0x257a268c2f911e6 0xbe428888f306d6 0x23ca1b5c55f00be) (w 0x230417c851102fe 0x1d1c433816d1aa2 0xfcc00883a709c2 0x17c268836b0e82)) (q (w 0x23cc0aa88c080bf 0x204c48583f10802 0xfc4479895d06da 0x17c38284011182) (w 0x2c343a3416d92b6 0x109c21281a905b6 0x219c147805b0962 0x23cc460836d02da))))) (q (q (q (q (w 0xf0c27083f10802 0x5b64ae805f0e0a 0x6e40bfc491025d 0x97c4338e030352) (w 0x100447988c106da 0x17c1e184e107e2 0x17c382816d12ba 0x18ac1de8a3080bf)) (q (w 0x6e61de8a8e82db 0x4fc73f80c902cd 0xf4402b83a71182 0x5b40dc82ad0786) (w 0x97c43383bd036a 0x59e02883790626 0x1441bc81150371 0x59c443873f022b))) (q (q (w 0x257c409890b008e 0xef439f416780be 0x257c0b384bb1462 0xe24443416780be) (w 0x1484460870f00d2 0x17c4af83ef07d6 0x34c2034c16711e6 0x5f4460852106fa)) (q (w 0x221c6128c7f0e16 0x196c32980690ce2 0x204c4858ac10dea 0x156c369816711e6) (w 0x28c40b285490aa6 0x17c4af86bf0bfe 0x110c2cb852080d3 0x2c5a0b6c37d04ca)))) (q (q (q (w 0x23041f180d307fa 0xf0c338888702da 0x15240b1816500d2 0x242c518855b0aa6) (w 0x257c0b388f31026 0x5b2034c5ff00be 0xdcc034416d87d6 0x23cc0b688c112ba)) (q (w 0xe2c13e406982ce 0x211425d806884fb 0x256c0b388f304fa 0x193c3a740698e7e) (w 0xfbc26686f50922 0x1b4c2a982f98786 0x111c3a085a886d7 0x2304365862b06d6))) (q (q (w 0xc5c02f895f02da 0x219c0b388f300d2 0x1684495416d84be 0x257c518816302ca) (w 0xe242a9870e86d7 0x219c0b6836b110e 0x1a418b895d04be 0x59c479827d108a)) (q (w 0x340432a405f80be 0x1a63a28a31041e 0x219c5cf884506e6 0x59e02f88db0aa6) (w 0xdcc02f806911b5 0x23cc0f0879480d3 0x1a44228047071a 0x1c6c38b406982ce)))))))) (q (q (q (q (q (q (q (w 0xfcc34b80bb11e6 0x128402f88db1216 0x19541c4857c82cf 0x1b642a986eb10ce) (w 0x59c189805f11b6 0x1a64ae806912be 0x1c5c0f184910e31 0xa0b3c4a107e6)) (q (w 0x59c2a9886705b2 0x236c05d88f30cee 0x103a0b3c90b00be 0x171c6618027017a) (w 0x16d430f8a2d0d7a 0x76c1ef416d865e 0x2eac0b687ab0aa2 0x8444338a23053a))) (q (q (w 0x28c43a283b7042a 0x23cc0b3895f0926 0xdc436286070176 0x242c034888712ba) (w 0x17c46d86d91026 0x1a6250852f0cfe 0x1cf20b3c37d0675 0xecc02383790796)) (q (w 0x236c433816711e6 0xedc518427d80be 0x9f602f88db04fa 0xb6646d83b7132d) (w 0xa0c479433b80be 0x9f44af84c70507 0x14bc02f88db0db2 0x257403488c10942)))) (q (q (q (w 0x1274254864a80d3 0x17c55588da84fb 0x17c63788da86d7 0x14fc150844a87df) (w 0xa8619e874903fa 0x221c001801f03b5 0x34ec10782a10712 0x374c42283730e8a)) (q (w 0x219c0b388c107b6 0x242c4af83ef076e 0x23cc02f88db1026 0xa86034895b06d6) (w 0x7ea040c081006d 0x7ee6c285810ca2 0x192c16684c10549 0x15440fd841b0102))) (q (q (w 0x76c21c84310a86 0xe2444380030a82 0xa842ff88131216 0xdac47981671182) (w 0x1a6034895b00be 0x5842be81c90a41 0x1b141b98c4100d2 0x17c46d81671182)) (q (w 0x444150836b11e6 0x219c1db86ea80d3 0x236c36c80690103 0xc14221406980be) (w 0xe2c0b0858d07f2 0x23cc1508069108a 0xa0a034c95d06d6 0x7ee4ad86d9062e))))) (q (q (q (q (w 0x7ec35384bf0559 0x256c034805f11b6 0xa860cc82ce83f7 0x236c36c81670505) (w 0xa9619d886700be 0x242c26183c50209 0x221a082c32f1026 0xc1418785410006)) (q (w 0x1b64375873914de 0x230408288f311b6 0x236c19d8867054a 0x1a40fd84ad00be) (w 0x28c15082a6820b 0x15041ef41fb855a 0xe2c00142a5860a 0x257a167c44b059b))) (q (q (w 0x2cc0a18cc30e06 0x98c16882710fd6 0x2f1c2ea8759054e 0x236c197881300ae) (w 0x230421882ad00be 0x21140ed854102ce 0x7a138c86703a6 0x15f41e1895f14be)) (q (w 0x211462082710886 0xb3c0ed81d30a86 0x242c1b88a6d054a 0x1b1419780691026) (w 0xedc43381671182 0x17c46d86d90dd6 0xa9c150844a803f 0xe24338830f177e)))) (q (q (q (w 0xedc433801f110e 0x236c36c80690dd6 0x5bc031401f80be 0x2acc15687950146) (w 0x202051c3170712 0x20602f88db0db2 0x1eac1088dc902d9 0x158c511829d0e8a)) (q (w 0xdc436288131216 0xfe404f416d910e 0x150c2a8816d12be 0x211436283711882) (w 0x76c0e988c1055e 0x2040ae81670a82 0x221c02f88db0db2 0x41400f895b0146))) (q (q (w 0xc5c02f82cf00d2 0x7c4ad80a3110e 0x43200fc069020a 0x1a618b84470d8e) (w 0x1374040c4910d4d 0x1b6400f8282813f 0x112a00fc05f11b6 0x221c338830f03f6)) (q (w 0x7e00f895c8147 0x78c29084dd0885 0x1bd44af4105839e 0xc5c34f83070c9e) (w 0x23cc36c862b12b6 0x1b14485801f0176 0x18dc02f88db12ba 0xdc4051410d803e)))))) (q (q (q (q (q (w 0x257400f862b06ce 0x7c31384ba8147 0x4341e183db12be 0x1a2086c05f11b6) (w 0x297c44340698e52 0x18ac0fd87950712 0x17c46d832f003e 0x5b618b80a3021a)) (q (w 0x221c034849312bd 0x18ac02f88db0ce2 0x1a6051810d003e 0x1a603483c302d9) (w 0x242c03480bb11e5 0x12ec4ae805f11b6 0x95a034c8c1003e 0x257c643804f1842))) (q (q (w 0x1a8c023864f0b66 0x17e418988450d82 0x321c023895e8147 0x15ea086c8450922) (w 0x22c2958d790346 0xf0c6a5858f06be 0x4445d28a9312be 0x17c46d837f021a)) (q (w 0x7dc31c416d8922 0x204c4858bdb1cfa 0x2c020b7c5490762 0xb6c14341a38792) (w 0x6a431c842d0a5e 0x21140018bdd196e 0x2f6c409890b1bb2 0x22a138c8db06ee)))) (q (q (q (w 0x72c4af86a30cea 0x150c1e582db03b2 0x6a431c8427085a 0x21140018bdd196e) (w 0xddc5ed88131216 0x5ba141c8db0766 0xecc4ae84b906ee 0x5be00f805f11b6)) (q (w 0x484243846d01f1 0x32dc02481a909ae 0x2114001828317ba 0x9c43f580b306ae) (w 0x12e40b788670c62 0x8f41bb84bb17b6 0x1a419f801f0c56 0x17e402f88db0766))) (q (q (w 0xce207cc95d1256 0xdfc3a4805b044e 0x2a4c0608a9882df 0x21140b7886701c2) (w 0x13d40b640c186fe 0x28c43380a5097e 0x236c0608111173e 0xdfc4ae892b00be)) (q (w 0x12ec18982ad1cfe 0x18ac07c888700d2 0x13d408640c1803e 0xde405180a5097e) (w 0x12ec18982ad0182 0x24ac07c888706fe 0x2574034801f0c56 0x1bc18982588147))))) (q (q (q (q (w 0x7bc4af40a586fe 0x30644383771216 0xe5c48384ef0835 0xfcc20e874f0922) (w 0x30401987010aa6 0x257400f862b014a 0x28c034805f11b6 0x386433801f0976)) (q (w 0x189c26a84070059 0x12ec05280c1063e 0x7c315805f11b6 0x384051806912ba) (w 0x1c7428c402d91e6 0x8425d83170886 0xb40b3837d10ce 0x229200fc01f00d2))) (q (q (w 0x864ad801f0136 0x7e2016cdd310cd 0x1a5467b801d08fe 0x81c17682510b9a) (w 0x73c2c2405f8c76 0x1a61c48443088a 0x265a02fc5ff00bd 0x78c22540a3876a)) (q (w 0x3061fd84dd0b0a 0x193c6a88d3512bd 0x18ec47982750d1a 0x256c2ff801f114a) (w 0xd72070c02111b6 0x2b42c28327058e 0xdf469884450b2e 0x236c00f80e107d6)))) (q (q (q (w 0x1e1433d40ad8042 0x139400e86b108ce 0x2e5c2e684df09b6 0x17c069869504a2) (w 0xbb410385ff0c76 0x1e843ed40e186e2 0x136c00e866908ce 0x2ddc3a585cd09be)) (q (w 0x17c34a868d04a2 0xbb410385ff0c76 0x38407cc3711312 0x7c452881301c3) (w 0x10941dc8742821b 0x2e8c460836d0786 0xdb40aa41678d1a 0x2294178816682ab))) (q (q (w 0x16120b3c95b003e 0xe243828443033e 0x59c47989d907e2 0x17fc00f88a50c76) (w 0x256c460810d110e 0x111444e858482cf 0x219a0b6c3890886 0x22941c4807f0876)) (q (w 0xdb4639407f803e 0x1fc479827507a2 0x434443816712be 0x8446d80ad1182) (w 0x7c452895b0c76 0x16cc062402192ba 0xc741d6407f92ba 0x145a056c38d0042))))))) (q (q (q (q (q (q (w 0x1acc36b867d01e6 0x190c2e286eb03ee 0x17c42d986c10776 0x211405688f308da) (w 0x204c03f821b0472 0x3564443801f114a 0x11a03fc95d1182 0x1bc451540ad88d6)) (q (w 0xdcc077848b1866 0x236a086c46d0be2 0x211415d89f1076a 0x23cc1c4831d021a) (w 0x221c03f895f015a 0x7c45288c11ab2 0x133a03fc95d0042 0x123443340ad8aca))) (q (q (w 0x22941be80ad0d92 0x257403f8021003e 0x2b469a88f2815b 0x2112056c01f114a) (w 0xe04086c88709fa 0x19a0b3c36706fe 0xe6c1cc818b04ce 0x23416086bb0d66)) (q (w 0x17641d78a2b0a2e 0x236c07183c309de 0x83c210836106ba 0x16cc36088131af6) (w 0x5be4af846d0be2 0x5ba0cfc20f0189 0x19fc00f88a502ce 0x1fc056895d0042)))) (q (q (q (w 0xfdc0cf807482cf 0x2b44af816711e6 0x1fe4ae85b300fe 0x30dc08384d31a19) (w 0xefc2b38866815b 0x190c71386eb110e 0x257c00f88a50da6 0x1fc4aa8021015a)) (q (w 0x1b6405488da815b 0x190c69a86eb12be 0x229405688f30776 0x43447940a9803e) (w 0xd9c1be837f0702 0x2a600f88a50152 0x229469a800712bd 0xdb410384b4815b))) (q (q (w 0x117434884c8820f 0x17437585c50dae 0x11c4af83bb0c86 0x16cc409890b0222) (w 0x1fc4aa801f114a 0x2a4460836d0052 0x211202ec95d0be2 0x41c443805d015a)) (q (w 0x257400f88a506da 0x149202ec0a91182 0xcf462a81250a4e 0xe2418e80290896) (w 0x1fc4aa872b110e 0x230402e88f30042 0x315419e40ad8152 0xe2401480ad0a5a))))) (q (q (q (q (w 0x2a4460872b110e 0x23cc010807f12aa 0xc7439840ad80ba 0x23cc3958887015a) (w 0x255405488c100ba 0x9ea083c02100fe 0x1b042bd855f07da 0x13cc0f084490786)) (q (w 0xc741c480ad020e 0x174479872b110e 0x1fc4aa80a91182 0x176495895d0042) (w 0x257c242810100d9 0x221c42280471182 0x1b61bb837906da 0xdec460866d110d))) (q (q (w 0xed44f8407f86e6 0x2a41d6895e8153 0xd9c18e82bb11b6 0x257402e807f108a) (w 0x2b600f88a50042 0x221c1b881cd1181 0x8403f8845015a 0x236a03fc05d12ba)) (q (w 0xefc1da886703ea 0x13644cb88da815b 0x2b432189f112be 0x7c45280210716) (w 0x4364f788a4820f 0x432092c359110d 0x136446d83b50db2 0x436010801f114a)))) (q (q (q (w 0x524131807d02ed 0x219c46d84390a3e 0x27c41df83b5015a 0xc341908887040e) (w 0x190c16d84d3063a 0x2b0410a8ca680fb 0x1b4c35f834d0dea 0x365405a8c6282cf)) (q (w 0x18e42d78b7105d6 0xf84390854302df 0x2e9c0b383c307c6 0x81c3bc874b0d72) (w 0xe2446088871b92 0xefc056886706fa 0x211433f88131216 0x257c03e895d020e))) (q (q (w 0x8402e807f021a 0x257c4f8801f114a 0x1f600f88a5021a 0x22a03fc3bb06b1) (w 0x236c20185391342 0x1bac36c8627063e 0x190c03f8887071a 0x8469a895f0776)) (q (w 0x1f4479801f114a 0x492056c05d12ba 0x257c0568845000e 0x23cc03683bb1a6a) (w 0x844ae805d00fa 0x17a2003c01f114a 0x764045401f87e6 0x1760328c728043)))))) (q (q (q (q (q (w 0x36468881030115 0x182c710406581f6 0x1f62ac887280db 0x17f2056c95f173e) (w 0x33c39685470aae 0x173466d85b70046 0x181422f85c51b4e 0x28b43408066819f)) (q (w 0x1bec240818f0582 0x2b546bd85d9151a 0x11b42d9845f0256 0x41e18887948207) (w 0x1534458897b03b6 0x18146d386430c6e 0x447f838916ca 0x21cc4be80ad10a2))) (q (q (w 0x18dc68540ad8ab2 0x2b449b410d8bfe 0x44af40ad92be 0x14e41818328824b) (w 0x123c2f38d550596 0x10c151412b80de 0x7be1048b6a82cf 0x7120fac25504c1)) (q (w 0x52e6bb814b02d6 0x17820b5c28f04a5 0x35b40a8830b00b6 0x52e0a582a902d6) (w 0x52c24f84a9007d 0x84438f403f851e 0x20542f7834d01ce 0x161c3ce84bc8297)))) (q (q (q (w 0x5ae07780eb0b5a 0x35a20e2c6690d1d 0x215a0fcc38300de 0x183c5a1421b8a0e) (w 0x1bd41a78653031e 0x1bd211cc6d31582 0x24c3268c7f07c2 0x3bc0c2811d023e)) (q (w 0x47a049c7e910ba 0xa0c2c11d0536 0x15942a542538726 0x93c2cf830084ab) (w 0x23c048859a84cf 0x1b142b28ac0811f 0x1ac42e987b08123 0x9d66ea86ee84e3))) (q (q (w 0x159435b82710a25 0x9d613a835084f7 0xa0e35d83450a29 0x1c7a143c27b04ea) (w 0x91418082051676 0x20e41c488308537 0x17ec14342a1939a 0x159436283710432)) (q (w 0xc242c642878122 0x16442a680068547 0x1b146a942a58dda 0xaee1c589288553) (w 0x1102154c5650551 0xf4471a42c7863a 0x9433c42cb8122 0xd442cc84ff0912))))) (q (q (q (q (w 0x47c09083430a2a 0x2114308804901de 0x143422983e3110e 0x1b142b280910506) (w 0xd9c1c583890a9a 0x1d2c452411f8596 0x1844143825f0f56 0x150c2a8888711b6)) (q (w 0x2441ed83e10a9a 0x114c15282a90cfe 0xbea143c6c50a1a 0x153442280ef1456) (w 0xa1c16381d30a82 0x24415283c30aca 0x154c6fd811f0596 0xa1e1a08c1e823f))) (q (q (w 0x9ec2e885d704e9 0xa0c1f083e316fe 0x81438f42758aca 0xf0414b81eb0442) (w 0x1dc430f86150dd6 0x1e8c3d387830c16 0xd4427f85d708e2 0x16ba0f5ce110a2a)) (q (w 0x9c430d84710f3a 0x150c0f5850f0d7a 0x9d404782550aa2 0x47c1f083db07a2) (w 0x143422986d30aa6 0x15946a980910506 0x524269408f8d8a 0x1c15d8591074e)))) (q (q (q (w 0x7ae43388d511e6 0xdcc077808f034d 0xf0c37681eb108a 0x47c04883db07a2) (w 0x23c0cd411f8aa6 0x47c1438565023e 0x1452047c0910aca 0x1a1a048c4ff01e6)) (q (w 0x1bd4331859d0132 0xf440db8a451caa 0x1b4c3f4885d0d8a 0x216c0f288588133) (w 0x3442b5867281e7 0x3cc1ed832f1446 0x784526886f0622 0x12e404c885b0716))) (q (q (w 0x44442e808f1462 0xed442a40998da6 0x105c188879501e6 0x2a142328140823f) (w 0x36c4eb87df03d2 0x1fa442e86c50192 0x2e043298de10283 0x219c2aa86c50dea)) (q (w 0x78408f886f0da6 0x66e04780990716 0x2eb434686570281 0xb6c6f086e90bfe) (w 0x15540cd83c30882 0x78408f886f10ce 0x26604780990716 0x216a0a0c111008d))))))))) (q (q (q (q (q (q (q (q (w 0x2660888099008e 0x3244338a8510c1 0x26604c8367067a 0x214c0d48e770241) (w 0xbe418b8069088e 0x18ac31b886f0622 0x288c42d86d310b2 0x15ac28a419b81de)) (q (w 0x2e9c35b85b50c1e 0xbac32641a78b8e 0xf8473d8ebf03cb 0x1b14552808904da) (w 0x3bc3f4885d011e 0x20bc1b9887f0ae2 0x2ddc4f940898132 0x79412841eb87c2))) (q (q (w 0x2240f586830242 0x3bc3f4885d011e 0xdcc43f85710da6 0x2c72044c099105e) (w 0xc3c064870f0126 0x3bc51188591566 0x21ba0f2c85b0712 0x47404981a9023e)) (q (w 0x32bc42d86d301de 0xe240f2885513e2 0x1b4c2aa808f0d8a 0x21fc2b5800110b6) (w 0x264417837310ce 0x410380888127 0x181c04c882f10ce 0x337a044c09310a6)))) (q (q (q (w 0x1c940d38333019a 0x304c1e087890f16 0x22442a819b0dd6 0x24c429860712fe) (w 0x1b1436988670002 0x288c3f4885d011e 0x26441780ef06e6 0x5d40ce84d28113)) (q (w 0xe2c06f84450896 0x10140e88e0e8127 0x36457084e10806 0x3662c282608133) (w 0xe1c53d80ff025a 0x146421a89a0823f 0x25e208fc387023e 0xd8c12c412d8622))) (q (q (w 0x169c09b419b870e 0x4f62c68387027a 0x4ec02785191109 0x8ac2c68387023e) (w 0x49c06c41a78336 0x4f41c381a701fe 0x36608f819b0456 0x4a208fc67f0b21)) (q (w 0x3606c800d0546 0x25a206cc22d0e11 0x49e00688f50282 0x321c027838718b5) (w 0x77a09ec1270253 0x4e406d81330a52 0x13c1c387e301f6 0x3ee09e8127190e))))) (q (q (q (q (w 0xe941d3815301b1 0x280c0ac40d98802 0x357c0ce853d0dce 0x13cc0808065018e) (w 0x3ea032c387014e 0x77c09d41278ec6 0xa45834139809e 0x1bc09c808b034a)) (q (w 0xe1c2798a610456 0x4e609380fb0202 0x37c688413b8a9e 0x4ec23487df09de) (w 0xe1c4f687eb094a 0x40429281a50272 0x19209cc12701f6 0x4e454a822b01b6))) (q (q (w 0x19607d8127070e 0x40403280290831 0x182c672402981f6 0x3ee5f4853100cb) (w 0x13bc1ad80590b4d 0x31a02cc06f070e 0x1ec06d8d13032a 0x3ea063c38101fe)) (q (w 0x11b427b8c4d0b72 0x4cc4b480c9018a 0x24dc309805309e6 0x248c07f817d00f6) (w 0x31610786e30332 0x3fc062845b0fb1 0x270c1c089f5018e 0x3fc1af854d01fe)))) (q (q (q (w 0xe044fa895f0702 0x25f2062c111008e 0xe044fa80c500a2 0x13dc5b28ab0818b) (w 0x15342798969018f 0x275a07dc381126e 0x1f207fc38116ca 0x3fc4b480a701be)) (q (w 0x3ec49b838108be 0xe0427980a680fb 0x1f603e895e814f 0x3ee49a863b1519) (w 0x3fe1c38def0679 0x23f4028812912f9 0x3644880ff001a 0x108a07fc3830bcd))) (q (q (w 0x406448800d0706 0x2244080837f0255 0x213c02a88fc8203 0x2572006c00d00ab) (w 0x25e418788af01f6 0x404448800d063a 0x34448838304b2 0xc4437e844881f7)) (q (w 0x25747558ab28203 0x3444880fb044e 0x2f40778500801b 0x3ee0468518817b) (w 0x36c3e88e23045d 0xe040538a6109e6 0x4a61928626824f 0xe0409380c7114d)))))) (q (q (q (q (q (w 0x229428e854d113e 0x1774160821e818f 0x11e434541278bb2 0x16cc32b8aa10b8a) (w 0x83c590806e8257 0x4e604e82fc8267 0xa09dc5591149 0x8c443a84630a82)) (q (w 0x37c3e88a75045e 0xcf41ae813b10aa 0x134a09dc0c7115e 0x65c045413d839e) (w 0x54e2d284428283 0x4ee09d8d490679 0x1bdc0acc55f025d 0x14641e1844b015e))) (q (q (w 0x225c36f88af0d7e 0x4ec1fb88b107d6 0x390c08640af818e 0xc44456833d0192) (w 0x31c45788a5015e 0x2bc2a688a4815f 0x21542a788a4815f 0x31c28c81e303ae)) (q (w 0x110a057c13b015e 0x4ee1888445027a 0x4f6308837b17fd 0x2be063837d015d) (w 0x1bcc37a83e30ae5 0x1704721844c818f 0x112a0cac8af0c0e 0x15641c4885503b6)))) (q (q (q (w 0x22b44e9854d0622 0x40ca88750c6e 0x11220cac1110a3a 0x22644e981e1013e) (w 0xd9c1b8836d10ea 0x18ac0578895115e 0x22b419281951066 0x22646e98854813f)) (q (w 0x22bc44d80bb0ab2 0x65441980af112a 0x7841c5856e832f 0xccc1ba850a8333) (w 0x229a0cdc6bb0662 0xf3c3898575183e 0x2254362834f0786 0x67645888af015e))) (q (q (w 0x189c33385f11641 0x1b141e183cd0692 0x229c2d98e5c834f 0x225436287130c4e) (w 0x73e19288af015e 0x74606f838d1a21 0x84435480f10bc5 0x21d430385c1042a)) (q (w 0x73c270808d03a2 0x67407181a7069a 0x66444c855910aa 0x20cc3628197112e) (w 0x17f44568325032a 0x183c3e784970fb6 0x15142aa85af0336 0x225445788b1013e))))) (q (q (q (q (w 0x1b943f8889b015e 0x784225409f8a9a 0x274c456854d0622 0x11c44c8833071e) (w 0x17b204fc09f032a 0x227c7218ab109f6 0x27c43a86070b82 0x22bc44d87f10aaa)) (q (w 0x3c61998188813f 0x27e31b8631013d 0x24a0c4cdab113d 0x622049c1d50622) (w 0x1a2a04fc8af013e 0x27a09cc68d0272 0x2d920c4c38916ca 0x27c0c4851d071a))) (q (q (w 0x22b417a8cc68313 0xf3c19285e30cd2 0x2d41a7819d079a 0x22c4303809f0666) (w 0x2bc44a83710d8a 0x9fa0cac7f1115e 0x73c17a819d0786 0x1ae43588251064a)) (q (w 0x228400c8209115a 0x1f2c0ca85ed17ee 0x125c30585fd0fb6 0x1564000809f03ee) (w 0x22541b888b10c0e 0x1fc444d88af015e 0x1f6c3e58194832f 0x125c30585fd0d52)))) (q (q (q (w 0x173466d8c130046 0x226c3f881970dd2 0x15342aa809f0a12 0x65645786070a8a) (w 0x228437280f10bd9 0x6540cbc5b30b8a 0x14242aa80470c0e 0x226c3f888990002)) (q (w 0x62443a809f0d8a 0x2be45780af112a 0x36e20cac555032d 0x8c12641978666) (w 0x3b5c2f640198032 0x354066829e8333 0x22b442a80931066 0x51c2aa854d0ab2))) (q (q (w 0x27c3f88e430a8a 0x62443a8607015e 0x374c4194093915e 0x15642f68855019a) (w 0x2bc44d87f10aaa 0x22bc0c488750c0e 0x142404f80930046 0x16cc3344093813e)) (q (w 0x1f6a04fc5c519b6 0x472057c669092e 0xbf20a3c16502c6 0x22920c4c68b056e) (w 0x7409140938126 0x64a012c467004a 0x61e07581870ad2 0xd3a0c9ce3f1571))))))) (q (q (q (q (q (q (w 0xf346e3419b879e 0x37f20cec985043a 0x187431041a7879a 0x7462fb8580839f) (w 0x77e31b85ff1935 0x5aa0f2ca1d0b45 0xb0c1008351081a 0x1e8c0a5871f102a)) (q (w 0x36145bd8b7508de 0x181c1b986c50432 0x6bc1f181868297 0x7ae00688ca830f) (w 0x82110c2f31469 0xb0c73540218396 0x21140148886845b 0x181432185c48463))) (q (q (w 0x1db409342558b66 0xeec51c81710406 0xb0471386430d22 0x11b46bd85d90ac2) (w 0x16cc30286c1161e 0x49e12a845d089e 0xeec2a181f700d9 0x7042e741719a6a)) (q (w 0x14c42cd42618362 0x113c22e817084db 0x87a0b8cb3904aa 0x2cd20f9c1f3102a) (w 0x182a138c2e906ee 0x18d213ac5350daa 0x18cc3118a390512 0x1af4299860b04f7)))) (q (q (q (w 0x9c42ed846103e6 0x5c42ec827508f6 0x2c3c12a844f08ba 0x7ce36086050b66) (w 0x16b213dc5b304f5 0x17f413681b10382 0x7cc3b6877104f6 0x11742278b0f04ea)) (q (w 0x16cc0b885d908f2 0x6c6360860504aa 0x29643488203043d 0x98413686430776) (w 0x11ec13881b10ed6 0x5c42ec85db08f2 0x16cc30286c1161e 0x5c612a845d089e))) (q (q (w 0x31cc118836d1181 0x16cc1168429037e 0x117c093817105be 0x49e360860504aa) (w 0x81c1bb82170491 0x18140b882df024e 0x5c60e7860a824f 0x4320d8c6430145)) (q (w 0x2acc064886108be 0x1a320e0c87110ce 0x7b4106409f813e 0x2d5c271848883db) (w 0x24a0f9c0490c02 0x18dc5694217862e 0x3342aa8688843f 0x151417780d50463))))) (q (q (q (q (w 0x2e4a12ac45f150a 0x1a22130c0490c12 0x1c22138c0d5019a 0xac4135427589c2) (w 0x33412d818484f7 0x15542ac85450d52 0xb9c224428392fe 0x7d412c428783c2)) (q (w 0x211c000895483eb 0x5400984588547 0x563038e908027 0xaa634a82b70d15) (w 0x18ba158c3bf05fd 0xf4c0db42bb8a62 0x383a0dbc6d31a7e 0x1c1a163cae1080a))) (q (q (w 0x24a165c32507da 0xecc07642cf89e2 0x3b619783c506da 0x2f92034c0c100d1) (w 0x11c41c40c185da 0x1a6173806885a3 0xb7e12e801b15d5 0x2dc20abc52302ad)) (q (w 0x1e9c38f85e30032 0x1dc63e42f98f46 0xc1e6e9886e85f7 0x16b2184c5770b35) (w 0xc444d8430b8e6a 0x41e0838092861b 0x58218bc1e10716 0xf1450643218716)))) (q (q (q (w 0xc9c6e98872864f 0xdc452f82190e8a 0x1af2194c559065e 0x157c27b8c4d0ba6) (w 0xc94165870711ea 0x1d442fe43398c9e 0x1af219dc4f91c9a 0x19442aa833b0b66)) (q (w 0x8641a8833911f6 0x1b645e483290222 0xcfc52f83c307b2 0xdc46c2832f194a) (w 0x26c437433b8d8a 0xa1c20e809309a6 0xe2c6e987070642 0xca419d81e105ce))) (q (q (w 0x297c1e18d850c9e 0xa1e2ac832f06e2 0x155431a854500d9 0x3bc434406d876a) (w 0x10742908721105e 0xca6173870707da 0x1b14194833911f5 0x76c18643398c9e)) (q (w 0xce4193887312f6 0xf0c197806d0126 0x32f2036c5590db2 0xdc442881670a8a) (w 0x361432882190bf6 0x216c005833c861b 0xc3419483910673 0x1b42aa809b0126)))))) (q (q (q (q (q (w 0x193c11e8559050e 0x1d145368ca51b0a 0xf641e1821906a2 0x2f24197837114be) (w 0x1b6362833f0db2 0x1a143c74512bd 0x1b414388f305ce 0x1b61b88219194a)) (q (w 0x6c0b542878aa6 0x59c2cd8c570d0a 0x14040e741678432 0xf6419783e70c72) (w 0x10c2a58cb8861b 0x36142a1830c8653 0x2dd419f8a5b14da 0x1b1410c835101de))) (q (q (w 0x297c0368329065a 0xc362fd832f06e2 0xcee22884550bb9 0xe4c058854d0619) (w 0x1b1410c85fb0676 0x157c38440b180da 0xf0c6c2864f0162 0x2c61b8832f14be)) (q (w 0x50c0248267073d 0x1254370861f09d2 0x19c3bf87b50eaa 0x59c03b85bd0b9e) (w 0xcbc2cd832d0652 0x19e10c833b07b2 0x2c40b3c54d1089 0x47c22340b180da)))) (q (q (q (w 0x9343bf82db0536 0x45c03b85cf049e 0x17ec1b881a9037a 0x2f40b840778432) (w 0x1f343e585510a9a 0x164c077830904da 0xc9c5ba807700ce 0x361414380b110a2)) (q (w 0xd443a28a6d194a 0xf641e1833f14b6 0x1b4197837114be 0x1b142fd82190676) (w 0xdc46528e3480cf 0x19c143802d00da 0x32a2016c06d0a9a 0x36c55940778db6))) (q (q (w 0x2f613980928163 0x19207ec0fd026d 0x256a032c69b0322 0x2e7c42681178002) (w 0x24a08fc38911f6 0x15344ad4137854e 0x23ec2a6806882e3 0x2e7c426895b0002)) (q (w 0x2a44bd4267823e 0xcbc0fa40a984ce 0x37413c88c906e6 0x24c4e98ab31cea) (w 0x2e7c42688e30152 0x105c4bd86bf023e 0x39d2054c97904ce 0x24ca0facab3051e))))) (q (q (q (q (w 0x25e44ad80c91b56 0x2a40fa80930c86 0x153408f833d03b6 0x45c47d40a992b6) (w 0x2a65cf884d0152 0x21bc08bc55912b5 0x27ec04940a98152 0x7d62008476823f)) (q (w 0x2ada133c45f0bd9 0x190c262426d819a 0x24cc054888f04e7 0x76c00184cb0126) (w 0x44408b886f02e2 0x447d80a9111e 0x1cc2d6411792b6 0x377417582dd0e4a))) (q (q (w 0x1c9c12e8b3b040a 0x1ce10c804907aa 0x21fc378819107c9 0x1ae419785dd08de) (w 0xb0c3c887a30002 0x161c175866a82e3 0xb0c0b8835101d6 0x8645ba82050e3e)) (q (w 0x3bc237427983fe 0x9e46e3834b0bba 0x8140ff871f0f46 0x5c20ffc21916ea) (w 0x5ac6ee8351102a 0x9342068b77007a 0x2dd46c2807303fe 0xdec36282190bf6)))) (q (q (q (w 0x5c622f819480e7 0xc1a021c0431851 0x132a0ffc84d0ab2 0x238c2ac886f03aa) (w 0x24c76888c90176 0x2a4447891b00fe 0xa2c051826e840b 0x7fc10288fa84f3)) (q (w 0xd1a0ffc54d109a 0x297c6ee80e316aa 0x256c08b81fe840b 0x24a0ffc979022f) (w 0xc4c0494287862a 0xa6e32480928517 0x24a153c6470125 0x18404942ad855a))) (q (q (w 0xaae155809280c3 0x24a175c30f0125 0xc14049427784ee 0xc1e18c8092860b) (w 0x24a02dc05b0125 0x27dc049430993aa 0xc3e26a8092861b 0x24a189c51b0125)) (q (w 0x2bec04943158a42 0x5860b080928633 0x24a193c7230125 0xa3c049432d9aee) (w 0x46608c8092851f 0xb120d0c1a10125 0x9940494285850a 0xb1620a809284cb)))))))) (q (q (q (q (q (q (w 0x24a1a0c4110125 0xc0c04943438ce2 0x4600880928607 0x24a0fdc1fb0125) (w 0x115c04940a5814a 0xd1e7478092868b 0x24a04cc0990125 0x97c04943498e9e)) (q (w 0xfe01f809284bf 0x24a082c1050125 0xb1c049434b9362 0x24e1908092858f) (w 0x216a0f9c45f03e5 0x20d2005c5590016 0xc8645a88c10002 0x45a133c60704cd))) (q (q (w 0xd362f885ff014a 0xab21abc0a9111d 0x4495435b8c56 0xa6c5da4361907e) (w 0xf3c1e681e686c7 0x66a1b4c3691b8e 0x11434c40f581ea 0xad42d0812304b6)) (q (w 0x3a4065811c808b 0x52c10c81ee8197 0x14aa074c60706f6 0x52e2bc812f0aba) (w 0x15544bf826d0bd9 0x257c49b845f0092 0x248c41586c9119a 0x23fc188860706f6)))) (q (q (q (w 0x25f40568893024a 0x21cc2ac895e8337 0x1df20cdce590336 0xf4180816b196a) (w 0x93420682490056 0x1b1419d836f16ee 0x8ea015c5fb0432 0x3bc28a8ddd0322)) (q (w 0x2dd419d824505be 0x177419886bb06de 0x365201ec2190d72 0xbe417d846f01de) (w 0xf4659824f056e 0xcec35c83310bba 0xf61b7821916ea 0x19bc0d4855f0651))) (q (q (w 0x63416184470e0e 0xf452f83510786 0x193c10c841706de 0xc60188b7a807b) (w 0x66c386867f0079 0xb42fd8d85042e 0x13d201ec6c50062 0xbec3528a49011a)) (q (w 0x12412e8cb3056e 0x193c10c836f0cfe 0x5ac01e802a82d7 0x105c33f8d850062) (w 0xae10b819b0e1a 0xc638683c30c4d 0xfa201ec70d0c4d 0x5ae019870d001e))))) (q (q (q (q (w 0x216442e832f0c79 0x2340b585530412 0x444018803d09ba 0xcc386800f0d8a) (w 0x310453682fa8063 0x218442c87e91cf6 0x1b1433f808d0aa6 0x152c17d418d86de)) (q (w 0x1fa473d8c4114da 0x157c2a9886110b2 0x19fc0c684dd0e0e 0x3c20b836f0d8a) (w 0x13720c6c0330e1a 0xc40c6803d02d6 0xae0cd81110056 0xc61478cf91db1))) (q (q (w 0x1af201ec3bb05fd 0x16cc32185c50a06 0x1bf20b5c6c10be2 0x85c6d08ae7017a) (w 0x20bc033807310b2 0xdf41c5885310ae 0x21c442e87e90712 0x63609d806785ce)) (q (w 0x1b64083832f02d5 0xfdc42c81e310ae 0x19c0c683f109ba 0xfc4222406790e2) (w 0x58431f80a310b2 0x19c43782e703c2 0x2164082826480cf 0x21743f4806d00e6)))) (q (q (q (w 0x21c4033882f05ce 0x19c034885280cf 0x19c2c4885680cf 0x193c007406785ce) (w 0x215c0368d8510b2 0x19c1c4837d10a6 0x21cc2a6887105ce 0x19e2a68106801f)) (q (w 0x19c0fd854d0275 0x19e3158643042e 0x3a54033863710dd 0x2240b880e880cf) (w 0x214c42b882f0bf6 0x19c1c4837d0716 0x1b0442e87e9001e 0x1994333400f90e2))) (q (q (w 0x182c3ea8637032a 0x36142aa85450c2a 0xdb41b286c10bf6 0x1f7c145811e80cf) (w 0xcf431b80db10de 0x1fa40338853071a 0x216c000882f10ba 0x19e3158871001e)) (q (w 0x2dcc19389f502ad 0x1b62008381074e 0x4417806710ae 0x3c42d836510e6) (w 0x21a43b1885680cf 0x186427b83c3078a 0x1b0442e80050d7a 0x216c000882f10e2)))))) (q (q (q (q (w 0x18c43544005801e 0x15142aa885d0fd2 0x142c01189ea80e7 0x1aec19a807308ca) (w 0x15142aa8bbd000a 0x1b04372806710b2 0x2682002c5b310e2 0x352c4fa808b0606)) (q (w 0xddc1b6885310ae 0x4417800506ce 0x216c1b2887310e2 0x163748643001e) (w 0xf0c1e8870910e5 0xfb43e28872801f 0x1474a40678abe 0x12c02080f6800b))) (q (q (w 0x10ac51781810386 0x1ccc1998ddd0002 0x297c40a875f0e9a 0x17ec00d824f06ee) (w 0xc4a00dc21906ee 0x291c2bd404183c2 0xb2c27983ed0786 0x9fc60f8869064a)) (q (w 0x109417182f50d36 0x1fa42a681290786 0x21cc0198001105e 0x21c4437800506ca) (w 0xfcc1678b4480e7 0xcc19285e9048e 0x1cc00b854d058a 0xd944398607007a)))) (q (q (w 0x21bc42d8871000a 0x6a4149882e802f 0x1fa409d84470716 0x21c4188860710ba) (w 0x376c430407390c2 0x85c07bc2070c86 0x3ca039c87100e6 0x10bc28282ff076a)) (q (w 0x21c43038417042e 0x3de07b887081e7 0x41624881591581 0x1b1457384cd10e6) (w 0x14dc1c588570006 0x3cc1e180f7020e 0x79c8710622 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,5704785945),(1,837757501822672937),(2,85768819875868),(3,2097236),(4,4464503913094113058841),(5,864773047776182316),(6,12281905192),(7,71939277324036443161944092),(8,119859318120492),(9,128657491853511),(10,860201),(11,58034195230103089034108956),(12,3837174991453258162181),(13,164713781124348191151046815471914577002502),(15,9445881516150118727776),(16,95668317429856),(18,802210535703367721661233365017),(20,100616656592982),(21,4888538597420844595763458714443801),(22,544992183720534057),(24,6899802945829683003436),(25,140203907735654),(26,15973531750),(27,15973269606),(28,130855172620390),(30,57178967089193),(31,9371815286987409047596),(32,7121285486197787590700),(33,31434137548001139648307217),(34,164715276262447103576785315858615822876678),(35,8523358232),(37,9740205143287027277828),(38,9740205152083120300036),(40,8523808833),(41,11275468937),(42,12886147192),(44,9408663729242681507942),(45,86321394720812),(46,2292169802130687591892926069055494),(47,36574175439894938367926313),(48,112710479093804),(50,94294077146403618075245661887953696197493309923590150),(51,67405547246081594387521564),(52,1148524020200972384),(54,9408681751337973784620),(55,100616656707686),(57,4888538616764948977195579030708252),(58,106115624263846),(59,572022031446270014),(60,140203773485158),(62,139650258903166),(63,66524815925289),(64,9445818463003671142496),(65,132507191599206),(66,164713947298147406842863006143512188231696),(67,164713615153442403996075804781166853144580),(68,5755956174676348559388),(69,11678236816),(71,572023679639806007),(72,531476438915145747),(73,9445881489757880655916),(76,9408681737044121247788),(77,7583785005),(79,906210194089666828642445295662),(81,7248240685),(82,1085468126852464684),(83,968374535467466848),(84,16107511920),(86,17047036030),(87,311994441502579295505718198318),(88,106114214731923),(92,4501537032622733172755),(93,544971843158106167),(94,102816082649132),(96,508967238012084265),(98,824251101457096769),(99,7099157834924654560267689219768375),(101,3209985687998727135251),(103,36573990922908558728339462),(104,69825297080375),(105,4685981932270135926825),(107,18611443550928945522320186194438463527),(108,77077876279861736574697575),(112,36574175385835799182647302),(114,508963937866588201),(116,2454426603684506659763202784698374),(118,36574138406781458537840646),(120,4501537032622934777875),(121,4888538617067328276273852903137308),(122,35666521704865151911870495),(124,38085627938879597787324457),(125,106115691372561),(126,65289927187891973176590483),(127,869295345208991846),(128,72844901930778955745706080),(129,311996557048981146762899693574),(130,633898143798357677516060885054),(131,8892199939421894344748),(132,864783497633407033),(133,864783491727204389),(134,544997683023609876),(135,117659959255191),(137,57178631544868),(138,38385830035738723671547910),(139,16107118704),(140,55617339971801877559967788),(141,508937547238678566),(143,1062952328209129516),(146,139646432976921),(147,4464575989930544078893),(148,1148550408882143328),(149,4685981960860727042121),(150,1157531215160279136),(151,1153043564357484640),(152,279808000554946388500798734382),(153,6752269531131862171752),(155,129754184630316),(156,18777576772944821306855459870476582918),(157,1085473625820561504),(158,4464440851153048338457),(160,95668317380752),(163,274750365541539862),(165,9445719368417632518240),(167,102816082632867),(169,9445602264933326971031),(170,36574175304776504119107590),(175,3006729),(179,10201341976),(182,1153027620231143593),(183,79328117703574070455550205060370549084094341744631814),(188,36573806401415279517442084),(191,9445818455306016006240),(194,15952034162296812335571735329168850950),(195,4685909874676097867801),(196,153825576535775970380410001822637191462918),(201,359358286334117062773442377127857651646480),(203,4353683833213707001875),(204,2109613260719656379889405426450436),(205,139654150995993),(206,34155991790787105277796399),(207,6161757512805328281673),(208,106115422871596),(209,3578961117264740810783),(211,35667407148580689970348079),(216,483373),(217,7047187691703095410710),(219,4685770268035787456559),(220,292768064397877273),(224,869287647284961308),(226,60814736670577055082626301544540536878),(227,1153054011597127761),(229,88521357631584),(230,1153054008711504025),(231,531485786106380338),(232,20106865615958247120998914458816593926),(234,88521223381088),(236,88521223315552),(237,106113677893728),(238,314473646569853317361921368084),(239,66528037339196),(240,106113677860960),(241,106113677795424),(242,10967266916350668926103701793443880980),(243,25692108907269868046385158),(245,8053506088),(246,10773096721072167100420),(248,89070441758748),(249,2292164850975694372477241013813273),(250,9408681751889541668966),(251,876604),(252,869297544702009446),(255,1966192),(258,36890458415855688275671040478159495209),(265,100059920670745),(267,132504104607788),(269,869295895366516764),(271,508963939007668272),(272,4169450606599229251601),(273,10847144912193109418018),(274,9408681751889541537939),(276,92919941062758),(278,4353900032388126728239),(279,100616522457190),(280,29924234832215053424443396),(281,100617059360870),(282,140203907399782),(283,819750800968704162),(284,1416257952161174027081361868947387289784737842),(288,869297544702009507),(297,720659511383646249),(298,4169356020560083230726),(302,31132533331939433006809113),(303,102814873976876),(304,382849953690886169),(307,2454382034820814730517182773510148),(308,4686022489955818209335),(312,29924234832243091239510022),(313,544982289055326249),(314,1148548761762881680),(315,102815814148140),(316,90068884478223824697204770),(317,10994736876432382058530),(318,16108069083),(320,3578997143860454539281),(321,79328117692416890547370932501444059417224064520077318),(322,9445881488110425178157),(323,106114751537196),(325,132503030800428),(327,102815277228076),(328,4169459613796068073509),(329,2109581070651783669146080352870406),(330,9445881516147971702928),(332,3800281511003225923606),(333,132507057627180),(334,69826370822199),(335,257518731806511790106379075588),(336,101709120864280),(337,117657945423937),(338,16107167841),(339,132507057872940),(340,508966138500743215),(341,129753781731372),(342,129754184384556),(344,57177624879133),(345,1315897791292779582473076245224882171302584340),(348,207996898847158481117142654980),(349,32040076422537974553002012),(351,4169450606599229218833),(354,1085496715362746412),(355,631405943737798524025370206252),(356,17281911217476197968755377474262761496),(358,7121280983698141814825),(359,9445818464105128927276),(360,105563317854232),(361,10884146518071693852718),(362,4464472393944773500953),(364,102261829828637),(368,508967238012100653),(371,141304358510688),(373,106114751733804),(375,62128984236100),(381,277317913421027124641863434246),(382,158471136067117589551607054342),(383,57178631544873),(385,97318121750572),(386,106114751782956),(387,132503030603820),(388,869287647956238380),(389,1193479192034017286),(390,1085468676608557100),(391,132503030710316),(392,141303418986592),(394,106114751643692),(395,1085473623336812588),(396,7121298989300558536748),(399,1153061708513927270),(400,105565331324982),(401,4464548945240216772628),(402,141304358903904),(403,104466155331628),(405,4464598511778985164805),(406,76773689348474781941350444),(412,7084378433369443500060),(416,842266049990410284),(417,1153027620230996012),(418,6899802945829347164204),(419,842259451980972076),(420,77380144857966262831267884),(421,9445818439365110792236),(422,824251648662380588),(425,6715348961458999623708),(426,9408663733092046102681),(427,16107044904),(428,66524480380969),(429,96766419378220),(432,10201137217),(433,72846525442434516950286376),(434,8523522113),(436,16450920616082376763266591265292156934),(462,4464535452037144829977),(468,57179168579629),(502,140202699579488),(505,140202699612256),(511,7121285486749087547536),(517,633902376219525147458331271326),(518,3837174991453258285073),(521,14757683522882790326300),(526,140202699120736),(527,3210012724441710518297),(528,1148520721666203814),(537,819716709127995420),(541,69826236489757),(542,77680605191223622079815721),(543,122609573568608),(556,13355991186),(569,179227241136199),(570,1753287),(574,104465886945382),(577,98531918798011668768522248),(582,8523194397),(584,132505178087520),(585,4685936897923196837929),(587,1824016129241743426),(588,140203907137638),(589,1148550408412930150),(593,1153027619291472032),(595,4169459615997977010217),(597,89070643593281),(605,16107020372),(610,4464598501331611000873),(614,106115691405456),(617,132504104607902),(622,140200686117008),(624,140200551866512),(627,12396644407632368042000),(629,12396716473473078755344),(630,122610110832736),(633,119311441272928),(638,2693517399526719430681),(652,106115691372688),(662,14563868769),(667,1153054008711504032),(669,131949918855233),(677,53332622581777),(694,869299743725199456),(697,12913153249393756520478),(701,1153043564894355552),(703,141303351869537),(705,141304291393633),(706,106114751733918),(707,163424709612943488351884935172),(725,2066179466288630497299),(727,1783483732595408962),(728,163424709428498565612926271492),(733,130855172096039),(741,7248306212),(743,1765436344710070278),(751,508953492036362281),(752,106115422699664),(753,1841997538375368710),(754,1416236166279726078438691394427333651801882628),(756,1153061708514443366),(757,486435493899477028),(758,2109581071558551865869342406131716),(759,7971279148033941498494484494729220),(761,56630553681956),(762,59380540481577),(766,1837526928123854914),(773,1769972933713297474),(775,1806001730732261442),(779,1751958535203815490),(786,118781131209721819748122660),(787,1153061708514181222),(790,62129588469796),(794,7181140013),(796,262470491963644309505084358662),(798,2393487760056462351299445629517828),(802,4371118938472626196593694367759398139850702852),(806,237703832053155936910962720774),(812,4169256927622238281753),(815,153824911901540234764920378877012189773828),(816,1085473624411103334),(820,13503584176538450182190),(823,311980235037580650697946431494),(828,163424709428498568361369796612),(836,3652860692343604428804),(841,144295842289531851777725878786444186984454),(844,277313379838514095941922979846),(846,1153054011731837073),(848,34155475200892646835036166),(852,262470491963644302907209203716),(854,14499519186090680950788),(855,1463728159052103746),(858,262470492258837264976979705860),(878,572022030372397118),(892,69827109068857),(894,106114550341728),(904,633902378027450193965175087200),(914,14647012050793696116740),(919,66527366062116),(923,842259451779645484),(925,4464548950739855573017),(930,571989592027619366),(933,58830851776553),(938,3219739),(947,3252517),(954,3285291),(956,57181181681705),(967,3350845),(978,3285329),(981,277332120402588647808542720046),(990,237708971094869580593655521284),(1007,89070912028700),(1013,10872832084),(1017,105563989098560),(1027,10872832120),(1054,89070643593240),(1057,49516217559421186162194378247150780442),(1074,983137),(1104,468428243020881925),(1141,1053962173263904832),(1160,131952670515240),(1162,549504031228649507),(1164,100067035119783),(1215,468421093242380293),(1218,4169432591651031146543),(1238,8892159398779313922193),(1253,101715094208552),(1254,101715093749800),(1257,797230050293841964),(1265,62129319551017),(1272,8523317293),(1279,869297544769233046),(1288,11409842215),(1293,4501298320950218383386),(1297,571989592027619350),(1302,61030076842052),(1304,8523710524),(1308,66527702081572),(1312,702628069907439644),(1315,725115278295793720),(1318,8188207164),(1321,106115422937242),(1323,3800281511003091705892),(1324,59380607713316),(1325,819720007125975047),(1330,67627213717540),(1331,4464440851152175808532),(1334,4353697344563485990953),(1337,31434137561514137889218565),(1338,855785096552456355),(1344,2693476858882863341588),(1347,468421095054409748),(1348,508966137225617444),(1350,59380540809289),(1365,7248289851),(1369,12953395348),(1373,3209985700642842378248),(1376,69826907979838),(1391,855785096552505513),(1393,9445602257235738886297),(1395,9445881489759692783776),(1396,16107118697),(1399,117659958976631),(1403,92367097765928),(1407,539807145985594446414204797064),(1413,968378385838825631),(1415,531481937547378695),(1455,508953492036362276),(1456,102266796204086),(1458,1507349),(1459,4685725226541284450345),(1460,382836206641291283),(1466,4353683833213707034643),(1467,4095645589514247020580),(1468,531481385778069542),(1472,572024230469492798),(1479,1053962173263822902),(1484,30788003463175),(1485,104465886920727),(1487,11342684313),(1491,6979952676),(1493,572022027821768727),(1494,572019282264522800),(1495,572024230469492830),(1496,869295894964731967),(1498,1053962173263708200),(1502,4501537032622934810643),(1505,572022031445876783),(1506,572022030372134943),(1508,819722210310119483),(1510,1926992330709070757955680631570436),(1512,572024230804463647),(1515,38387748470109038172119060),(1517,2398346977999235440681),(1519,6530899560409315221540),(1522,508967238012108845),(1531,62128111558661),(1532,18777536198219676280431294076728623120),(1537,153826074712310752356334116195437035700228),(1540,3578961116714783662109),(1545,59380607557667),(1548,3578961117264539418649),(1549,104465954168855),(1550,57430765657737620217323602),(1551,544987237797502998),(1553,4686022466316049661978),(1557,3468379733113595944985),(1562,382851052866838547),(1564,4169450608248966471721),(1567,3136198711704023146515),(1568,4353697344563485859865),(1572,12953510036),(1573,172883050800909704340255580229150282219526),(1576,3837174995301750218757),(1584,31434137593040984816820259),(1585,65965048824849939653355528919397318662),(1592,7583834171),(1593,292768064398032941),(1599,2576145827663652890332513010057222),(1601,7584178236),(1614,405637685338925512727152368892453115469858),(1615,3578961117264539361297),(1618,3800322045599298281513),(1624,101166882299943),(1625,3578920582117436104712),(1627,292766963879583761),(1633,38387896044061079367925786),(1637,105558821085248),(1645,59380809400388),(1652,2576145827663652930864909656391686),(1659,508966138500227081),(1666,96768365756455),(1668,59380607639588),(1677,8523751484),(1681,2693476853934591213573),(1683,69826572509222),(1690,8523358253),(1693,69826572509246),(1706,101167352037535),(1707,1053962173263577112),(1714,842274297670394025),(1715,1085497816954896428),(1716,869297544769233062),(1717,508967238280421393),(1725,56630687899686),(1730,60480052191273),(1738,3578920574420452032529),(1739,21103969179244888091607775611196112962),(1740,1212473),(1744,140200686084266),(1745,4464404833902377959449),(1747,486445940065509396),(1749,544994934244581396),(1752,1157494381520748640),(1755,105565330546729),(1759,16107110509),(1763,445890451728687142),(1764,11275149396),(1767,486445940065509412),(1769,12953297049),(1771,12282175636),(1773,544994934244581412),(1775,12349317273),(1781,828762947891437715),(1787,117655663714311),(1796,1278049),(1804,11275083816),(1805,34088619008007),(1811,6912581673),(1817,62128111820836),(1826,544992185465511972),(1839,10404346509172259651611),(1855,12282306708),(1858,842255051987976220),(1859,828762948562657443),(1860,89070442053660),(1861,83567246254121),(1869,468414498118631429),(1870,508967238012248109),(1874,819738699427684376),(1875,69826908110910),(1876,6198651006448090677255),(1882,7248609347),(1883,55617081717365047772512311),(1892,7950996749310622204602201426690070)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2288098 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20bc07bc29310c1 0x1cc07981a903c2 0x21bc42e87e90a9a 0x5e4388607002e) (w 0x215c0e6854d0621 0xdec1b8885b105e 0x21bc438801706ee 0xc7400280fe802f)) (q (w 0x1ce00b885310de 0xdcc00286d304d1 0x133409d40f390e2 0x3fe18886a50922) (w 0x20c37a83c30201 0x20e35f86d30c9e 0x20c07f80f310b1 0x5c429831d000a))) (q (q (w 0x21bc039885710e2 0x153400b88530712 0x1f7c06d80fc8107 0x784279838f0cc2) (w 0x21a4041882f0a9a 0x21c403988570112 0x5c429886f000a 0x13742a6849080e7)) (q (w 0xcc38686a50c4e 0x214c18e807310e6 0x1ce002886f002e 0x20e03789ad00b1) (w 0x189c14a84910e21 0x2ec42c85e9063e 0x20c2a68857064a 0x21741c6836510e6)))) (q (q (q (w 0x21bc00b885310e2 0x216c000882f000a 0x107418a401780e6 0x17fc5b28da680e7) (w 0xe2c079c8610107 0x18fc33f853b10b6 0xb9a07ec871002e 0x21641f882850a9a)) (q (w 0x35aa07fc0170136 0x1f6c0e1806b0cd2 0x183c24b81830ec2 0x320c639842d0a9a) (w 0xeec17885450aaa 0x3fc42d41018c7e 0x20bc07e88730202 0x3f600b800510ba))) (q (q (w 0x3fe1f882e70509 0xccc07382830471 0x194c2aa85450d52 0x3fc439808901a6) (w 0x1b146308be514e6 0x214c42b860d05da 0x21743f4838906fa 0x3f4000885b10b2)) (q (w 0x153443880170136 0x21c400b863f01e6 0x5c520887081fb 0x1c140398ae681ff) (w 0x15341f882e70dfa 0x1ce07e8da1017a 0x24e17381e10125 0x214c00181a901ed))))) (q (q (q (q (w 0x20bc42e87e90382 0x1cc07e854d0126 0x1a2039c871002e 0x1cc30688530712) (w 0x1a600b88710a9a 0x1a442d8c71002d 0x19c043886880e7 0x21c442e87e90abe)) (q (w 0x18dc0794087800a 0x9d2049c871002e 0x99c2738087011a 0x1fa439285550f72) (w 0x1a545fb8c1310ba 0x183431b868d0c9e 0x21e00b887105ee 0x10ac1a781810bc5))) (q (q (w 0x1fa413a800f011a 0x21a2007c8710d8a 0x3c2af80670122 0x69c0e786690fba) (w 0x193c043833309f6 0x1b1400286370d1a 0x1cc42c806d10ae 0xbdc438860d01fa)) (q (w 0x20bc049838d10a6 0x1a442d80170002 0x139a002c54d10e6 0x2eb422f868b013a) (w 0x1e943078cdb0ca6 0x15341e085450f16 0x3fc2aa86371a36 0x1429d885d0726)))) (q (q (q (w 0x3e07e80170cfe 0x22419783db0471 0x15342aa86bf10ba 0x142a2800f10b2) (w 0x3ca007c871002e 0x18dc007885706fa 0x19fc002853b10b6 0x24a002c871002e)) (q (w 0x1a4a002c00506ce 0x327c31c400f8aa2 0xeec31a40178a86 0x7f2033c4b70d6a) (w 0x14433406984ee 0x304c1698222800b 0x81c08d8b770e96 0x33dc273406d8c76))) (q (q (w 0x374c00240738496 0x2260ed8004810f 0x2b444980030ab2 0x12048c97d12be) (w 0x24401f80938ab2 0x146e9895f0a9a 0x257c491882b019e 0xc5a01fc93712fa)) (q (w 0x25ec0cd88510a9a 0x257c139803f0c6e 0x25f40568893126e 0x37c0ea832c807f) (w 0x21442a68559000a 0x2ec473803d0002 0x224c303803f11fe 0x257c491897d015a)))))) (q (q (q (q (q (w 0xfc09288fe807b 0x1f401e88cc807f 0x48a01ec03f10a2 0x4e201fc1bd19ee) (w 0x1203ec22d0322 0x125c3bb409183aa 0x2b600f803c813b 0x3662079c559110d)) (q (w 0x3cc07bc00501be 0x1712079c4170212 0x156c10586b10d6a 0x18d432181130dd6) (w 0x8d401e40fd8a92 0x21ec000888681ff 0x50c30f8cc28203 0x15cc3e587550c16))) (q (q (w 0x14447e4113865e 0x16d431985c6824b 0x5660f08ae282af 0x5020b0c60715ed) (w 0x5061ae835f0466 0x220b5cddb11d9 0x2a34440400987b6 0x4946d841718bea)) (q (w 0xc20c0c67f0622 0xe2c222403183aa 0x6361da88e48307 0x4ea0c8c9190c51) (w 0xdf418885370ada 0x24e6ef80928277 0x120cac95d0702 0x15644ae417b82f6)))) (q (q (q (w 0x12620d3c0050337 0x105c094831f0816 0x4a6028803d0302 0x69a0e0cddf0009) (w 0x36fc55541a79bbe 0x69c1c588fd11ca 0x70c2a681288387 0x69c1c588fd032a)) (q (w 0x65446588e5194a 0xe2c47e89cb06ce 0xc40024129834e 0xc6094854d0ab2) (w 0x2064bc8db10101 0x25e46d8801f1acd 0xc44ae401f807a 0x4a627e88fc8063))) (q (q (w 0x236a0cac3ed0079 0xc9401e41a7868a 0x39fc08a88868387 0x230449580450192) (w 0x204c0dc842d07a2 0x1c192803d1216 0x140da83bd06f2 0xf4023811704be)) (q (w 0x11608b8007064a 0x6ec0d686991b45 0x242c4098427036e 0x19fc46d83b30796) (w 0x105c00386ed0e2a 0x291c0014115808e 0x1be40238111022a 0x11e46d83cb0766))))) (q (q (q (q (w 0x45625784b30b99 0x11a0d6c5950575 0x1c5433f8583008a 0x105c02886ed000e) (w 0x32473f40459a6a 0x32dc04a88870246 0x7dc2a185510c72 0xf141e388c11832)) (q (w 0x6fc48588130792 0x1c022803d064a 0xecc39d83b306f2 0x1c022803d064a) (w 0x11c12f88da808f 0xf41928553000a 0x1faa023c007008a 0xd1c14781d9058e))) (q (q (w 0x100c4608155000a 0x242c40984e10802 0x36204ac045007a 0xe9c73f847d0186) (w 0x36432c888681b3 0x141de81551182 0x11401e890b1026 0x45c04a825f022e)) (q (w 0x25600384170afe 0x45c04a8c7111b5 0x1faa023c95d008e 0x37ac03d804f0232) (w 0x1661c3806f00b2 0x204c5cf81550009 0x164460806f9216 0xc9202cc045007a)))) (q (q (q (w 0x45c0038b9f1c12 0x2114022803d00b2 0xcf202cc95d008e 0xc0a03dc38d01b6) (w 0xe1c11383551aaa 0x1bc46080958fd6 0x257403d8045007a 0x9d2037c047108a)) (q (w 0xc9206cc08b0b16 0xf446d80071812 0x13c06c4119808a 0x13e022803d061a) (w 0x13c3278cb10bb5 0x28446bd404f8516 0x25540a7804e81b3 0x1408c827701b2))) (q (q (w 0x1b043f5892b173e 0x254460836d0b66 0x17c4022803d00f6 0x164037838d022e) (w 0x13e4ae8047108a 0x5a02cc0990e6d 0x19043188bdb0346 0x16446d8aab0766)) (q (w 0x242c4098007064a 0x11c4228045007a 0x2574027888706ee 0x1c2a98324802f) (w 0x11401e8017000a 0x89419387ea802f 0xe0455588db0802 0x204c25d81551182))))))) (q (q (q (q (q (q (w 0x2114022803d1216 0x257400b8117008e 0x75455581a6809f 0x12ec00380df0afe) (w 0x211400b804f000a 0x1b200bc417008e 0x38474e82071472 0x17fc022881306ee)) (q (w 0x172023c0170c76 0x13e178890b1026 0x3f4210819f03e9 0x293435886d911b6) (w 0x1401483bb1216 0x23041bc88451bbe 0x17fc027836706da 0xf400b8047110e))) (q (q (w 0xc940034029808a 0xa408b8045007a 0x150c0138066808f 0xeec32183a914b2) (w 0x242c2f88047024e 0x11401e849b002e 0x3a023c029022e 0xc9437585430daa)) (q (w 0x204c1dd8643000e 0x5c022803d1216 0x23041b68029022e 0x1fc443400f808e) (w 0x3e4ae8017001e 0xd7a00bcab31121 0xa61be807502a6 0x1afc5bb83dd0de9)))) (q (q (q (w 0xfcc01e40458dbe 0x860108004808f 0x224443e80bb10f1 0x22d41b988fc809f) (w 0x17600788f280b3 0x3ca007c365001d 0x84c02c406786ee 0x1be0338ea880b3)) (q (w 0x30203ac01d0571 0x180c072407b8c06 0x266300821e812b 0x3d2060c44f0d69) (w 0x183425340d98da2 0x3d670d85ee81e7 0x5e207ec5b30655 0x1b34081411986e2))) (q (q (w 0x31e36580c68207 0x212093c27904d5 0x2e640c240858c22 0x5e6306819282a7) (w 0xf20c2c6cf0409 0x100401e41938e1a 0x68e37f803c833f 0xf2019c0330079)) (q (w 0xfdc01e41a78cea 0x6de1f8803c836b 0xf20dcc4090079 0xfe401e41bb880e) (w 0x7361fd803c837f 0xf20e7c4050079 0x1e401e41d58806 0x76e173803c80f3))))) (q (q (q (q (w 0xf20f7c41d0079 0x1c0c01e41f58e0e 0x816382803c83f7 0x1201ec7010079) (w 0x524002414d829a 0x5460a880048293 0x12030c0610009 0x37400240df81be)) (q (w 0x74e0e9800481bb 0x120ebc1d70009 0x16c002416982d2 0x7260e4800480b7) (w 0x120ecc1d90009 0x5d400241cb8396 0x5ce0b9800482eb 0x18a002c1770009))) (q (q (w 0x11541b4406382ba 0x5de153834882bb 0x792109c0dd0fe5 0x193c0fa41e581a6) (w 0x8960a687f2843f 0x9dc00881510755 0x8b60cf81fa844f 0x84c119c05b02f5)) (q (w 0x2f4461f8724846b 0x4542738bf90f72 0x46c04a8a651826 0x25fc31d8b5f05da) (w 0x181c1bd86bf0086 0x190c0b5411b840e 0x8e602d800482d7 0xf5c11f8a23013d)))) (q (q (q (w 0x42c1a781970782 0xe041c689cd116a 0x1a8405a88390106 0x1a243c787d503be) (w 0x17f430586b90d56 0x336c2e280cf0046 0x4342aa85450b9a 0x18dc30288e90ffa)) (q (w 0x20a0cbc45f11fa 0x65c1b388fd0c6e 0xe845e686f6832f 0x28b43d5423b8dbe) (w 0x984427423f8582 0x20c2122c9351122 0x21da123c37106e6 0x91c084837b0276))) (q (q (w 0x16475288388497 0x7340df808a80b3 0x96e044844a849f 0x97e44481031101) (w 0xf2009c0130071 0x7bc2694261832a 0x2f41d2426583ea 0x6d40ed844884d3)) (q (w 0xcc0c981fa84db 0x1e40c8803884eb 0x21474d867880f3 0x3ac0778373049a) (w 0x9d2042c04901ce 0x16c0454191849e 0x9d60a483a6849b 0x9d20eac1d504d1)))))) (q (q (q (q (q (w 0x6ec1ae4269839e 0x111418286fc84eb 0x6d401442798886 0x1a9424881908053) (w 0x3bc1a841918066 0x96213fc3730d8a 0x52404542858452 0x75c220428f8bc2)) (q (w 0x17dc32b8be48527 0x33a43e980c6852b 0x472063c6d30bc6 0x111a0a9c15317a2) (w 0x9a418a808b03ae 0x361401942b583aa 0x10fc35142b78c9e 0x2dd463142b9888e))) (q (q (w 0x16bc0b782dd042a 0x734269416f8d8a 0xe2c0e984450896 0x93c22341d38326) (w 0xaee0db81fa842b 0xd6a163c1ef0629 0x22c375830f00b6 0x7ec10281a703de)) (q (w 0x2ac57f81728597 0x11c0dd808b00b6 0x1102055c1a50122 0xc520b9c2eb0706) (w 0x112c0d2c445039a 0x6460ed819085a7 0x1bf216ec1490b09 0xb7e0da838315be)))) (q (q (q (w 0xfac0b98d650df9 0x73c04542e78706 0x180c17f41cf85ae 0x24d216bc3bb12f2) (w 0xbc610386430bd6 0x1c01882f99122 0x23f444882d70302 0x65c47641818062)) (q (w 0x7ea17fc05d05af 0x1ae434480b50366 0x376c6d585c50412 0x6ce362845f0c0e) (w 0x1adc27d88a10331 0x155437481b28603 0x22d2182c2b70a8a 0x15540d9430d9bae))) (q (q (w 0xc340d9c2b70a8a 0x43a187c1c30ffa 0x43e2bd8135032a 0x46403c80ad11d5) (w 0x1e619f81c310f6 0x16fc10480f10331 0x43c279847500f2 0x5d402d806100a6)) (q (w 0xcfc36286e502f6 0x181c47487fd0122 0x23b422f81c310f6 0x23b4187830d0c56) (w 0xbfc47d80df10f6 0x172029c18100ba 0x604029810b02d6 0x186126817a80a7))))) (q (q (q (q (w 0x1e60ea82690115 0x2aac02d8e3311aa 0xd4a087c63702f6 0xdc22c820f06a2) (w 0x2cc05a864f006a 0x99c34686b90d56 0xbbc75a8a8d1556 0x117c086855500de)) (q (w 0xd631b82f70c0e 0x6c0bc83cf0615 0x23401b8219033a 0x1a3411b808b0c9e) (w 0x23540ea8269044e 0x202448088bb1556 0x82419e8381006a 0x181c08880df021e))) (q (q (w 0x24408b863705ee 0x4a00dc18100a6 0x1e411b80ad059e 0x754113822d058a) (w 0x373a009c0330386 0x2aac46a40358c0e 0xd651c8013006a 0xde0e1869d00f1)) (q (w 0x13ac06c82430905 0xb8c17a81e702ba 0x1e8c3db83050592 0x1ae422a860b14b6) (w 0x19fc22f85c90a8a 0x181c362833f0386 0x240405d88d480df 0xadc01b806f015b)))) (q (q (q (w 0x124418386a6806f 0x307a037c1c300f2 0xa7c2398065016a 0xe7c00c84810ff2) (w 0xbd413d822309d6 0x5d4164813f05c6 0x1e8c3b587b70eee 0x16dc30584970dd2)) (q (w 0x172435c86b108aa 0x117c7228a870a8a 0x37c30380910222 0x18200cc6410c62) (w 0x1b641d982cb0376 0x6445d88d5018a 0x18c4320803700de 0x24408880350c56))) (q (q (w 0x6606f81c30cfe 0x1e424883070d49 0x1fe40d940358386 0xadc555803511aa) (w 0x4c45940358386 0xd445d8a8d1556 0x99c50d88d08027 0x1b940ba80f1027e)) (q (w 0x1b143208df70dd2 0x70c15b8261015a 0x2f6c09f8842806b 0x1aa40ba8777066e) (w 0x2d841d98545092e 0xd43fa88b71166 0x18c432085bf00de 0xcf41c080130c56)))))))) (q (q (q (q (q (q (q (w 0x37c00c82090402 0x14c0c0801b0122 0x185c3b2820c8027 0x6666d80230b6e) (w 0x244454482ef021a 0x1514302887d022e 0x642e2401b88be 0x117c3028dab0b9a)) (q (w 0xd2427680aa8033 0x97c01981fb007a 0x13c43b80c5014e 0x6431580df00de) (w 0x15542a2801b0386 0x60402988810c0a 0x17400987ed10fa 0x81c17482c88027))) (q (q (w 0x117c1d4401b8776 0x58400d88810047 0x44402981810026 0x4427401380ba) (w 0xd600980548037 0xc113823500f1 0x376c3208266806f 0x117c54380cd01aa)) (q (w 0x181c41c88e90ffa 0x2d4133403d91da 0x6a40908a810aaa 0x23a43fe8049006e) (w 0x23b401e82091072 0xde01a801300ba 0x8e40bd80c30955 0xc113807900b6)))) (q (q (q (w 0xf2417a81e6807b 0x20dc1d98427085a 0x76404582af03aa 0x1f9401e81a90396) (w 0xdc02e80011076 0x24d201ac013006a 0xd4009884f0252 0x18f42d88282806f)) (q (w 0x31841248b770e96 0x1b44bf86c50086 0x2f943218a391a12 0x23b201ec607040e) (w 0x4f2027c05d04e6 0x13c01a40538b76 0xd401b807f006e 0xd40808830806b))) (q (q (w 0xc474540138026 0x37c6eb403591fa 0x4c01a81091b6e 0xd4178805c806b) (w 0xdc1398034806f 0x4c01b806711da 0x19c448403580ba 0x4e009803510f6)) (q (w 0x4c01ac55900b9 0x1ac04b81c48027 0xde39987d50096 0x12e06f89cd0679) (w 0x662a285550031 0x23f411e88e90dd2 0x30d40a1404f80ba 0xcbc620839f1cbe))))) (q (q (q (q (w 0x2c73f40558d8a 0x233c36c8055116a 0x1d64131805b00f2 0x19043078137055a) (w 0x642a2862b0c62 0x20e4474845f009e 0x17447e823d0096 0x4c17f89d311da)) (q (w 0x13e1b383388017 0x1712005c05d0016 0x17fc31b810d04e2 0x70c16b80a880ab) (w 0x1742ac800a80c3 0x19611582748017 0x2440ca84f30af5 0x11d454680fe80cf))) (q (q (w 0x23ec005864300ce 0x156402e88ed032e 0x73c102406780ba 0x19a035c19504c2) (w 0x18602e801300c2 0x36ac2e2820b0461 0x181432185451bb6 0x23f43fe806788be)) (q (w 0x18441c805d11da 0x6e4585400b8016 0x1be1c681c080c3 0x8f4006407f8ab2) (w 0x25e03f805c801b 0x29e31b801906c1 0x2ae000883b047a 0xab41b0862b0031)))) (q (q (q (w 0xa2c41b807900b6 0x8f405580a901da 0x441d87e5106a 0x17400d85590157) (w 0x4cc5cd8c1e815b 0x8b4102864f0abe 0x18dc5558837033e 0x2ce36180010bfe)) (q (w 0xd34052810306c1 0x2b400680b30152 0x404b87e50546 0x554055400d80ba) (w 0x43f2883b106a 0x20ec053884e814b 0x340e180a900fe 0x3602e8001047a))) (q (q (w 0x17203fc0970025 0x6ac0f340a78036 0x87405583bd084e 0xf0c2f885b30bb6) (w 0x814046864f0066 0x70c41b806b04c2 0x1b1405280a901da 0x65411e883500b2)) (q (w 0x405387e51076 0x56c11c405980ba 0x37413e883d044e 0x8402d8e7f055a) (w 0x194181808b0ab2 0x16433f837f00c2 0x1740008013001a 0x4ba035c07f0016)))))) (q (q (q (q (q (w 0x22c24885590042 0x70c1bf806100ca 0x1fc02c806b0152 0x174009800d032a) (w 0x1814011400d8016 0x3403f801b06c2 0x213a005c00b00ba 0x95449a400d8062)) (q (w 0xad2009c967104e 0x20410a401b836e 0x4c4bc801f042e 0x76c4b380ef0532) (w 0x22441b7800b0112 0x56c13e82ac803f 0x5ec11c80dd0047 0x734127831500b6))) (q (q (w 0x2c0ed801b0112 0x7c0ca82050cfe 0x1c00d88e5065e 0x166006800b03b6) (w 0x85c223817f049d 0x7c0ca805912f2 0x1c00d88e5065e 0x34005808903b6)) (q (w 0x3401488ca801b 0x1a006c00b03b6 0x3400581db05f2 0x6e0db8182801b) (w 0x1bf422382c70409 0x7e0ed81b703aa 0x3202cc1c70489 0x7bc10f400d8336)))) (q (q (q (w 0x18616d83150d1a 0x5dc09780471aad 0x96a032c491059e 0x2240e68315059a) (w 0x9e2035c01f03b6 0x76c044806b059a 0x69412d406b803e 0x105c044806b0542)) (q (w 0x1ae006800b03b6 0x76c0f0838b05a5 0x734032824e80ff 0x19610b81db088e) (w 0x11c153829b1aad 0x1bf40df81f50572 0x213415b821700ca 0x1b6441881db149a))) (q (q (w 0x7c03f8837076e 0x2a00fc00b00d6 0x28c41b4065810e 0x2c32181b700ca) (w 0x1d2c5fb803680d7 0x190c2a2862504a2 0x99201bc2070c0e 0x295c01b884d056e)) (q (w 0x2114262844705b6 0x81c1b8864303b6 0x1ac032883b0112 0xde00f800d0016) (w 0x76c035c559000d 0xde01b800b0103 0x7342698a4d06ad 0x21e4222844b0db2))))) (q (q (q (q (w 0x21c00d838b077e 0x76c01b883103c2 0x2a00dc01f0016 0x224223401f80fe) (w 0x7c0148834806f 0x7e00d800b03b6 0x3403286070561 0xe14222401f803e)) (q (w 0x78400f8877036a 0x7e00d800b03b6 0x7c41a81db0051 0xa00dc01b0016) (w 0x2c12781e3036e 0x65461588dc803f 0x44400f40658abe 0x1fe1db8a4c803f))) (q (q (w 0x7e006801f0035 0x2c0ed8061006d 0x76c00f806b0c0e 0x7e31b800d0016) (w 0xbec6288bc90c79 0xcbc36c8c4114da 0xdec3038e1b00ca 0x18f2030c6c50786)) (q (w 0x29b417d8c511236 0x5fc471832f1882 0x105c36280611c36 0xf0c1bd860703b6) (w 0x93c0f1808d036e 0xb3c0bb8b8e80c3 0x4bc24880470346 0x78c03088c90922)))) (q (q (q (w 0x2c0ed81cd049e 0x196040803680c3 0x8140ed81ef062a 0xa400581db00c2) (w 0x3400581db003e 0x64440401f8036 0x18dc43e81db000e 0x5dc5da40618016)) (q (w 0x93c0d18491059e 0x20602381ef03b6 0x69c1a4817706c5 0x7bc0ed86fd087e) (w 0x76c0408447008e 0x2c0308357042e 0x93c0f1817e808f 0x111a040c00b03b6))) (q (q (w 0x2040fa81a70dfa 0x1841ab8217008e 0x3400581db003e 0x22cc01e80e0803f) (w 0x6dc0da88d10ff2 0xdec05182ed082e 0x1ec32781fb0c86 0x371c45d403d83b6)) (q (w 0x11d401c820f027a 0x181c32185f50ef2 0x68c1e1837b040e 0x45a023c1b5032a) (w 0x93c0f1804702fe 0x1de2023c03d03b6 0x259407785150d6e 0x18657786071192))))))) (q (q (q (q (q (q (w 0x83c09e827f1259 0x17d468484750072 0x81c3038643056e 0x11d402988ba8073) (w 0x18401c85f50066 0x81c321855f032a 0x11c102800b007a 0xca01cc00b03b6)) (q (w 0xdf460e40538bea 0x259436187790d6e 0x17d40c840618c0e 0x7bc0ca806109a6) (w 0x11c01e86430abe 0x6c00f80390016 0xf408b4039801a 0x11c01c81f500a6))) (q (q (w 0x6c006800b03b6 0x221a01cc01f0c86 0x157c0ca8889073a 0x21e40db8204807b) (w 0x76c01e86430146 0xa443b403d8016 0x76c00f8039007a 0x3600d800d0016)) (q (w 0x76c427858502b1 0x6e005800d03de 0x8f44b3841f03d5 0xf0c00d8195001a) (w 0x6e00581b711ca 0x6c1b3819b04b5 0x34005858503b6 0x76c01b401b83de)))) (q (q (q (w 0x2c00681ef0b0a 0x96a00dc01b0336 0x96a00fc1cd0b0a 0x16141c4819b03b6) (w 0xde006800b039a 0xe600583890019 0x2c00d81db0409 0xe400f401b806e)) (q (w 0x1ac00581db001a 0x111200fc00b03b6 0xde0ed80890712 0x2f9201cc1db02d9) (w 0x16140f781f50c9e 0x2c0ed844905b6 0x6c2ff801f001a 0x1aa41b980ca807b))) (q (q (w 0x23443fc883711ba 0x2d842ad82030416 0x299436b86d90daa 0x18dc2ff8195149a) (w 0x8140f081a9077e 0xe41c48343007a 0x3400581db006e 0x19200dc01f0036)) (q (w 0x76c00d80a9063a 0x6e00f800d0016 0xbac18e803d0151 0x6c1c182df04da) (w 0x172005c00d0016 0x6e005800d8a9a 0x15442da86af0049 0x7e2a185cd0b8e))))) (q (q (q (q (w 0x181c02480850241 0xe62f988ec806f 0x74201ec1890d29 0x11e4c2832305fa) (w 0x14e3fe806711d9 0x13604f815f0099 0x6c005855303a5 0x19620b804a80c3)) (q (w 0x2c2a9806b8036 0x154403a407b9c4e 0x3d42e740818242 0x34145bc40858cde) (w 0x1614040803b08f6 0x2140be81af1966 0x105c4c2865f0a9a 0x171400586c10036))) (q (q (w 0x2061ab85f10b66 0x52414785850525 0x6dc1c18d6514a6 0x112c0eb824e813f) (w 0xc740cd80a58886 0x6c44881930712 0x72422240a79c4e 0x29418d8585049e)) (q (w 0x5a422040a58712 0xe9c0a48585002e 0xe2404d88e5036e 0x389c1ab85531122) (w 0x5e00d800b014e 0x154c053c0a51c31 0x20444340a98326 0x16cc58783730a9a)))) (q (q (q (w 0x2c36081671d6a 0x27c46d40818be2 0x38641c4854d0436 0x80c10582210102) (w 0x18ec2f8872f0362 0x6c03d80a906ae 0x2c2a9800b002e 0x166400f40179c4e)) (q (w 0x77c0fb80c080f7 0x136c03d820b0522 0x20632185430d16 0x182c0d782a90b9d) (w 0x55c00f807b0aa2 0x153432182210a86 0x7dc2a880c0813f 0x1d402640a983be))) (q (q (w 0x136c2c380851966 0x2dd4601404d8d2a 0x136c02680710582 0x82c054828d0d2a) (w 0x26c040809f0406 0x153432182210a86 0x3cc07c806c809b 0x1b630386430a9a)) (q (w 0x11f2038c8650015 0x55c0574075836a 0x1a2c0988551051a 0x13426f80990552) (w 0xdcc75a85431026 0x86c362854d02ce 0xd5c574863b00d6 0x105c00580a50326)))))) (q (q (q (q (q (w 0x5c03a838900e2 0x154c005404d8036 0x1360058e19009a 0x10c0b781af006d) (w 0x154441b87f911aa 0x3ad43a580a30a86 0x190c303820706e2 0x105c0148432806f)) (q (w 0x18401b85530053 0x6c0c980330576 0x2c038804d002e 0x6a019c071022e) (w 0xdec01bc167010e 0x2c00b803300da 0x2c2a9804d00e2 0x1aac52d8688802f))) (q (q (w 0x29d2019cd090b8e 0x75c1194043836a 0x6f41548638809b 0x150c00f807b0c5a) (w 0xf200fc6370bfe 0xf60d781bd0b32 0x18e42e786ad19b5 0x6f42cc82a900c3)) (q (w 0xe8405b85aa80d7 0x1aa415e82c3066e 0x1841728c390d1a 0x153400f820900d6) (w 0x154415f85431826 0x17fc1bd86370db2 0x154c01b800a803f 0x64c05340378016)))) (q (q (q (w 0x1ae1c48e1880c3 0xc2411485b3008d 0xdcc091803f0076 0x3743f580430436) (w 0x221c01e8ab30192 0x3ad42a184171026 0x2ba41ab86370a9a 0x1ac038801700c2)) (q (w 0x154c005801b006e 0x13403c403b8016 0x5c0158116807b 0x2c038803b0036) (w 0x64c08b402b806e 0x1c400d802b0052 0x12455d82b28053 0x89c46d802d003e))) (q (q (w 0xc8c5cc854d0fd6 0x18dc75a80c901ba 0xae362860706f6 0x1534003843d0679) (w 0x236a016c1110726 0xac2a6802d007a 0x4740d7801e8057 0x89c07188db14ce)) (q (w 0x1fac0da837d06be 0x32406e8b991182 0xdec31b854d1d6a 0x230200fc02b0c0e) (w 0x1534015801f1892 0xec00d80170052 0x154c01b800b00e2 0x1974311400b8016))))) (q (q (q (q (w 0x8741408644802f 0x1d645ba80e7028a 0x183c30580c10d52 0x17141018289002e) (w 0x15342d9872f01fa 0x150c35f80a30da6 0x190c0058a310aa2 0xa7436e87aa8037)) (q (w 0x2da200fc3db14da 0x183c3548759028a 0x81c035833c8053 0x2c00788ec8057) (w 0xde0438844805b 0x6a01dc54d001a 0x9042198373030e 0x19842f881b111b6))) (q (q (w 0x37448588130fd6 0xec20b854d0016 0x34559800d10ca 0xdf41178d688037) (w 0x7743a5816f0866 0x154439780a311b6 0x1fac103837b0a86 0x37244858813110e)) (q (w 0x190c35f80c901ba 0x219420b800b0da6 0x11cc16a8024807b 0x1e6c2b281ad0b26) (w 0x182c30b8d970f46 0x150c2a8874b0b9a 0x3724485888706f6 0x2c36986430d7e)))) (q (q (q (w 0xf401588650e5e 0x1534006803b0036 0x34d4005400d8aa6 0x219400681168037) (w 0x23b46e7805c801b 0x25c0b0801b0216 0x190c005812505a2 0x25741c580928037)) (q (w 0x2a012c01b109e 0xc7412d802b891a 0x6c00683890622 0xe2c01581c08077) (w 0x373c003402b8036 0x20c41038607107e 0x190c012803b0056 0x6e006801b0622))) (q (q (w 0x49400d800100a5 0x96a000c05d0016 0x961888389063a 0x224410380150b99) (w 0x24d422f8643004a 0x25742ac800d0002 0x22043f68066802b 0x2da40c580288057)) (q (w 0x1d2c01988091b2e 0x9cc609897f0b96 0x155401582070c0e 0x1afc36981710a8a) (w 0x105c09d84330362 0x4012824b0c86 0x540058111001a 0x418880070036))))))))) (q (q (q (q (q (q (q (w 0x190c005843b001a 0xb741d3400183fe 0x23945c083c31762 0xe2400086d30136) (w 0x36005805111fa 0x2c028838911f9 0xe8c0508004802b 0xa3c18d844104ae)) (q (w 0x3a24114814f03fa 0x34518818d067a 0x14447e863b0112 0x44ae800b0a9a) (w 0x25742ac8891002a 0x24d4000895d0bbe 0x33dc00e87bc800b 0x25412885cd022a))) (q (q (w 0x18ec07083710236 0x2c002867f15d2 0x3600082ed040e 0x46a00ac65b05c1) (w 0x18ec095401b805e 0x2c002867f15d2 0x2ba400a401d8002 0x400580050cfe)) (q (w 0xae0678064802b 0x2c02e800f032d 0x2a016c02d0002 0xefc025402f93e2) (w 0xbe0168417005e 0xa52014cbad0051 0x2e041e1844105b6 0x2c3698001000a)))) (q (q (q (w 0xbcc10180288077 0x3ac07380c70066 0x22ec1b9815301de 0x2d9400a846503f2) (w 0xed401d805511aa 0x293404485450aaa 0x2024480883f0ab2 0xa9420b86d30d7e)) (q (w 0x19fc31d800515d2 0x24ac1c4800b0002 0xa6016802f1102 0x2343268d230b0d) (w 0x3ac0f4814f051e 0x32406e81530fd6 0x1944228373067a 0x5446d81f91182))) (q (q (w 0xefc04188131d6a 0xa9404d8a4d003a 0x19fc57486bf0c76 0x2c3698001000a) (w 0xb41c48029082e 0x155402a8830803b 0x21f422f802b0a8a 0xa400e88870fda)) (q (w 0x4002863b005a 0xa6043805c803b 0x9bc3bb84970a8a 0x2440bd8057052e) (w 0xed41df82ed01be 0x1d2c6098eb506b2 0x7400a8207174e 0x18ec0028ae9054a))))) (q (q (q (q (w 0xae00580010cfe 0x1dac3db822300e5 0x1f942a2800d0c4a 0x3ad44f182ed108a) (w 0x3941038ba71826 0x2ba4152801d002a 0x433f863b000a 0x922006c02b0016)) (q (w 0x81c1bd805f0036 0x2c00e8eb505da 0x18ec002867f15d2 0x373c00640158002) (w 0xa940158015108a 0x1433f8ae90c76 0x7410380010016 0x2eba002c0310003))) (q (q (w 0x16cc32b8d3b00fa 0x17fc31b86d30002 0x5d2006c00b0d7e 0x9f40084015844a) (w 0xa1c031401b8002 0x9dc00d82ab026e 0x13341a5401b8002 0xae00782d6803b)) (q (w 0xb61f584370005 0x31fc305818f1d91 0x3a9c56080770cb6 0xffc220808d0786) (w 0xb9c0d088c10dfa 0xedc2ad854911b6 0xc444ad8a4d001a 0x1afc00780070712)))) (q (q (q (w 0x221c175890b1026 0x156436980350002 0x1fc46d402f8016 0x41b988c105ce) (w 0xbc00586d3110e 0xd4003831112b6 0xd0446d402f8ab2 0x45268b81076e)) (q (w 0x1fac1e1800b0da6 0x21140f080b10632 0x1c188895b005e 0x156444380350002) (w 0x23041be89fe805f 0x242c0a380e303ca 0x304c422816302ca 0x236c25d802f0c0e))) (q (q (w 0x2c3698a4d076e 0xd4003831112b6 0x127400840338ab2 0xcf406d87eb0036) (w 0xedc46d80330716 0xc444ad8001149a 0x156401a80070da6 0x10416c401b8016)) (q (w 0xdec1b888451182 0x1c18884bb0036 0xbc2ac80350002 0x2f0c48a85e48037) (w 0x2c75a86d30d7e 0x140c46a86370bfe 0x2e64086800d08ca 0x20fc5b286370106)))))) (q (q (q (q (q (w 0x7b2017c6370106 0x336c3298623004e 0x1d9c30785b50c5a 0x400587890f16) (w 0xbc10d40279d6a 0x155401383c10726 0x42ff86370a8a 0xbe00586d3149a)) (q (w 0x34414e80e70225 0x260048c411446 0xbc1c482a110ee 0x155401383c11d6a) (w 0x6c2ff86370a8a 0x1b4c35f8a4d0002 0xd7a017c00b001e 0x4e40718ce901f6))) (q (q (w 0x45cc8bd702a6 0x3ad4369801b001e 0x17fc35f8bc30c6e 0x20c5b2883f0016) (w 0x9c1e0802f06fa 0x17fc31b85450aaa 0x1b4c52680010036 0x3c025800b001e)) (q (w 0x8a2017c01b0016 0x964005820f1a4e 0x2acc06e883d0067 0x86c1b9824705d6) (w 0x8e201ac3670002 0x14641fa805b0046 0xbac559817301ba 0xf041c988810002)))) (q (q (q (w 0x15142aa8083004e 0x17fc33f800f149a 0xbc01a83670c6e 0x224000800b0da6) (w 0x6c007804b0036 0x175c11f40238016 0x21e42a284810e8a 0x220400e860508be)) (q (w 0x157c09784d70922 0xf0c2aa8ea71582 0x111c219887d06ce 0xc4409d8025020e) (w 0x2240118357042e 0x400586bf001e 0x2c01580238036 0x2635f8008804f))) (q (q (w 0x84c05e80210029 0x23b2010c11f026e 0x233c010862b0032 0x274c47485450012) (w 0xb4401385550da6 0x3c43d806f0642 0x8c00d80010016 0x443d833906fe)) (q (w 0x2c00780230036 0x3c0008023009e 0x21a004c01b0016 0x2eac11d40198036) (w 0x183a010ca2307b6 0x40058775193a 0x94a011c0010826 0x304c2a280230032))))) (q (q (q (q (w 0x3c31b8a4d1d6a 0x181c2aa801b0112 0x6600586d30012 0x6c013c0890005) (w 0x41c08b402b8012 0x22400c802b0716 0x412015c0010036 0xc44223801d0786)) (q (w 0x22435f8001042e 0x6408b800b0036 0x30d42f640198056 0x76303897f0602) (w 0x1a200ac2130029 0x72015c11f17be 0x2416885551996 0x3c00c87fd11d2))) (q (q (w 0x2ef40cc401d8016 0xbe10485bf0b86 0x1d1414e80d71845 0x3c18680010016) (w 0x18c400580090da6 0x5d409f80190c6e 0x6c00e809101be 0x3c46780450072)) (q (w 0x24303800b0032 0x1ff44748607005e 0x233c36986bf0012 0xbe00c800b001e) (w 0xc042f680b90a15 0x181c10485bf0b86 0xd40158014806b 0x2443fe88e90c0e)))) (q (q (q (w 0x1b4c35f80090aaa 0x7400d80010c56 0x64005800f005e 0x187c04e81268057) (w 0x22d4536829d1846 0x1b4c47481c10702 0x28e4111402f8016 0x178c135840d0042)) (q (w 0x17f45d587770ede 0x16d434480bf092e 0x342423285090a06 0xbc02285cd0b8e) (w 0x15543fe88e90002 0x1afc30385451826 0x544008402f8016 0xbc4674015802a))) (q (q (w 0x37c0ba813f002a 0x2400780010056 0x6c00e80910032 0x6c00e80f70016) (w 0x3414287ea8013 0x2acc1c4895b01ba 0x204c005800f004a 0x17400082eb0036)) (q (w 0x1faa006c009110e 0x17200ac175029a 0x3400d8009004e 0x89c0f88014801b) (w 0x224000800d002b 0x3600d800900ba 0x3400d80090051 0x3611e80588013))))))) (q (q (q (q (q (w 0x444882eb0945 0x2447e85590112 0x7ca00cc00b001e 0x24d4009850d1882) (w 0x124c3658009109e 0xcbc005801916ce 0x8f4122401383fe 0x85c00680188037)) (q (w 0x3c00488fd0002 0x135c00d400d8016 0x23f42ac80890296 0x359c00c800b001e) (w 0x23940098001001a 0x44403400d8012 0x3a140ba814d02a2 0x15640448001001a))) (q (q (w 0x2c007800911fa 0x24d42a286a0801b 0x46413891f109e 0x3c47e800d025a) (w 0x25e2006c0090016 0x3c47e813b0022 0x4646580090016 0xa3a006c009001a)) (q (w 0xc400640138342 0x12006c0090002 0xdbc00840058012 0x240068005109e) (w 0x3a24019812c800b 0x2acc175836704b6 0x34005800f11fa 0x2400288910002)))) (q (q (q (w 0x16004895d0ab2 0xf6c62540098a9a 0x150c15f8023178a 0x293406985511826) (w 0x1b4c30386bf0c6e 0x36002800b06e2 0x2572007c009006d 0x75c00940118012)) (q (w 0x4e0048001002a 0x84430f84610041 0x1d1400f823f1256 0x4c46d832f053a) (w 0x2c35f85430aa2 0x204c1b9800d0c0e 0x105c00780050012 0x157c3788184802b))) (q (q (w 0x198c17d854b0a5a 0x8640748d8504ba 0x4303800d002a 0x23c4aa8813082e) (w 0x141b9800b030e 0x36004800f0222 0x1ac0098eb711b5 0xdcc006888705d6)) (q (w 0x2c00080091182 0x3600780050022 0x197400b83951d4d 0x1b4c35f863103ee) (w 0x1faa00ac5b30016 0x2455980dd1d0e 0x34000838305d6 0x18e460d8d948003))))) (q (q (w 0x22c0a082af002a 0x236c0e481d7178a 0x15440098003005a 0xdec40981110a86) (w 0x2c35f800f000a 0x34004837d000e 0x440048001110e 0x2402e80091216)) (w 0x50aa6 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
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
  intro h44 h46 h50 h58 h62 h64 h66 h82 h90 h94 h100 h113 h116 h122 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u122 (R u121 (R u90 Z2976 90) 121) 122)
  have u126 := (R u122 (R u121 (R u90 Z2979 90) 121) 122)
  have u106 := (R u122 (R u121 (R u90 Z2982 90) 121) 122)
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
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2288098 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3911,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u50 Z868 50),Z1592,(R u50 Z2659 50)⟩,⟨⟨(R u71 Z327 71),(R Z3987 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,(R Z1072 u69 69),(R (R Z1839 u44 44) u164 164),Z2862⟩,⟨⟨Z529,(R Z4079 u100 100),Z529,Z529⟩,Z1206,Z2086,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z710 7),(R u90 Z1423 90),Z2415,Z3551⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3930,(R u1 Z41 1),(R u1 Z41 1)⟩,Z940,Z1614,(R u37 Z2719 37)⟩,⟨⟨(R u71 Z361 71),Z4006,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1106,(R u101 Z1895 101),(R Z2908 u116 116)⟩,⟨⟨(R (R Z571 u44 44) u140 140),(R Z4098 u124 124),(R (R Z571 u44 44) u140 140),(R (R Z571 u44 44) u140 140)⟩,Z1228,(R (R Z2219 u105 105) u123 123),Z3320⟩,⟨(R u71 Z748 71),(R Z1473 u157 157),Z2468,Z3639⟩⟩,⟨⟨⟨Z157,Z3949,Z157,Z157⟩,Z973,(R Z1653 u94 94),(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨(R u65 Z415 65),(R Z4041 u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u7 Z1148 7),(R u101 Z1941 101),(R u57 Z3001 57)⟩,⟨⟨Z611,Z4118,Z611,Z611⟩,Z1347,(R u46 Z2330 46),Z3385⟩,⟨Z778,(R Z1521 u26 26),(R u50 Z2551 50),Z3703⟩⟩,⟨⟨⟨Z293,(R Z3968 u100 100),Z293,Z293⟩,(R (R Z1022 u82 82) u116 116),(R u50 Z1728 50),Z2821⟩,⟨⟨(R (R Z488 u66 66) u106 106),Z4060,(R (R Z488 u66 66) u106 106),(R (R Z488 u66 66) u106 106)⟩,Z1186,Z2029,(R u57 Z3123 57)⟩,⟨⟨(R u46 Z659 46),Z4140,(R u46 Z659 46),(R u46 Z659 46)⟩,(R (R Z1391 u89 89) u123 123),Z2383,Z3472⟩,⟨Z803,Z1571,(R Z2620 u179 179),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z3915 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u50 Z880 50),Z1598,(R u50 Z2663 50)⟩,⟨⟨(R u71 Z332 71),Z3991,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1081,(R (R Z1844 u44 44) u164 164),Z2875⟩,⟨⟨Z540,Z4084,Z540,Z540⟩,Z1213,(R u46 Z2135 46),(R (R Z3263 u123 123) u125 125)⟩,⟨(R u7 Z719 7),(R u90 Z1431 90),Z2424,Z3601⟩⟩,⟨⟨⟨Z88,(R Z3934 u124 124),Z88,Z88⟩,Z947,(R (R Z1630 u64 64) u160 160),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u71 Z366 71),Z4010,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1126 u94 94),(R u101 Z1901 101),(R u57 Z2919 57)⟩,⟨⟨Z577,(R Z4104 u100 100),Z577,Z577⟩,Z1232,(R (R (R Z2270 u100 100) u106 106) u124 124),Z3324⟩,⟨Z758,(R (R Z1497 u94 94) u125 125),Z2480,Z3661⟩⟩,⟨⟨⟨Z161,Z3953,Z161,Z161⟩,(R Z992 u148 148),Z1657,Z2795⟩,⟨⟨Z440,Z4046,Z440,Z440⟩,(R u71 Z1163 71),(R u37 (R u7 Z1971 7) 37),(R u57 Z3011 57)⟩,⟨⟨Z628,Z4124,Z628,Z628⟩,Z1358,(R u62 (R u46 Z2339 46) 62),Z3415⟩,⟨Z787,Z1556,(R (R (R u50 Z2565 50) u58 58) u178 178),Z3749⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3972,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1044 u5 5),(R (R (R (R Z1762 u66 66) u100 100) u106 106) u114 114),Z2832⟩,⟨⟨Z497,Z4065,Z497,Z497⟩,Z1193,Z2034,(R u62 (R u46 Z3178 46) 62)⟩,⟨⟨Z679,Z4146,Z679,Z679⟩,Z1399,Z2392,Z3495⟩,⟨Z811,Z1579,(R (R Z2643 u113 113) u116 116),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3920,(R u65 Z31 65),(R u65 Z31 65)⟩,Z919,Z1603,Z2667⟩,⟨⟨(R u7 Z338 7),(R Z3996 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1094,(R u37 Z1880 37),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z546,Z4088,Z546,Z546⟩,Z1220,Z2188,Z3310⟩,⟨(R u7 Z725 7),(R Z1445 u124 124),Z2435,Z3608⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3940,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z954,Z1638,(R u62 (R u50 Z2758 50) 62)⟩,⟨⟨Z386,Z4016,Z386,Z386⟩,(R u7 Z1132 7),(R u46 (R u37 Z1907 37) 46),(R u57 Z2923 57)⟩,⟨⟨Z588,(R Z4109 u100 100),Z588,Z588⟩,(R u57 Z1250 57),(R u46 (R u37 Z2278 37) 46),Z3351⟩,⟨Z768,Z1503,(R Z2487 u110 110),Z3668⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u100 100),Z3959,(R (R Z189 u66 66) u100 100),(R (R Z189 u66 66) u100 100)⟩,(R Z996 u148 148),(R u37 (R u1 Z1672 1) 37),Z2807⟩,⟨⟨Z451,Z4051,Z451,Z451⟩,(R u71 Z1171 71),(R u101 (R u71 Z1997 71) 101),(R u57 Z3015 57)⟩,⟨⟨Z635,Z4130,Z635,Z635⟩,(R Z1365 u155 155),(R u62 (R u46 Z2343 46) 62),Z3430⟩,⟨Z795,Z1560,Z2600,Z3756⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z3977 u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1050,Z1788,Z2837⟩,⟨⟨Z505,Z4069,Z505,Z505⟩,Z1197,Z2053,Z3231⟩,⟨⟨(R Z699 u94 94),Z4152,(R Z699 u94 94),(R Z699 u94 94)⟩,Z1403,Z2401,Z3506⟩,⟨(R u1 Z823 1),Z1583,(R u50 Z2649 50),Z3901⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3924,(R u1 Z37 1),(R u1 Z37 1)⟩,Z926,Z1607,(R u37 Z2710 37)⟩,⟨⟨(R u7 Z342 7),Z4002,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1100 u150 150),(R u101 Z1889 101),Z2894⟩,⟨⟨Z557,Z4094,Z557,Z557⟩,Z1224,(R (R Z2195 u44 44) u171 171),(R (R Z3316 u124 124) u126 126)⟩,⟨(R u71 Z739 71),(R Z1469 u157 157),(R u46 Z2450 46),Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3945,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z966,Z1649,(R u50 Z2765 50)⟩,⟨⟨(R u1 Z395 1),Z4037,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1141 7),(R u46 (R u37 Z1913 37) 46),(R u57 Z2927 57)⟩,⟨⟨Z596,(R Z4114 u106 106),Z596,Z596⟩,(R Z1256 u26 26),(R u37 Z2287 37),Z3372⟩,⟨Z774,Z1514,(R u57 Z2499 57),Z3691⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3964,(R Z269 u5 5),(R Z269 u5 5)⟩,(R (R Z1018 u82 82) u116 116),(R u101 (R u65 Z1698 65) 101),Z2813⟩,⟨⟨Z467,Z4055,Z467,Z467⟩,Z1177,Z2022,(R u62 (R u57 Z3112 57) 62)⟩,⟨⟨(R Z649 u69 69),(R Z4135 u106 106),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1384,(R u62 (R u46 Z2348 46) 62),Z3446⟩,⟨Z799,Z1565,(R Z2615 u179 179),Z3823⟩⟩,⟨⟨⟨(R u71 Z319 71),Z3983,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1056,Z1819,Z2847⟩,⟨⟨Z519,Z4074,Z519,Z519⟩,Z1201,(R u57 Z2070 57),(R (R Z3235 u64 64) u191 191)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4162 u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1413,Z2409,Z3525⟩,⟨(R Z833 u145 145),Z1588,Z2655,Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3912,(R u1 Z10 1),(R u1 Z10 1)⟩,(R u50 Z871 50),Z1594,(R u50 Z2660 50)⟩,⟨⟨(R u71 Z328 71),Z3988,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1075 u69 69),(R (R Z1840 u44 44) u164 164),Z2863⟩,⟨⟨Z531,(R Z4080 u100 100),Z531,Z531⟩,Z1209,(R u46 Z2122 46),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z713 7),Z1425,Z2418,Z3555⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3931,(R u1 Z43 1),(R u1 Z43 1)⟩,Z943,Z1620,(R Z2722 u181 181)⟩,⟨⟨(R u71 Z362 71),Z4007,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1112,(R u101 Z1896 101),Z2909⟩,⟨⟨(R (R Z572 u44 44) u140 140),Z4101,(R (R Z572 u44 44) u140 140),(R (R Z572 u44 44) u140 140)⟩,Z1229,(R (R Z2220 u105 105) u123 123),Z3321⟩,⟨(R u71 Z749 71),Z1487,Z2470,Z3644⟩⟩,⟨⟨⟨Z158,Z3950,Z158,Z158⟩,Z976,(R Z1654 u94 94),(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨(R u65 Z418 65),Z4042,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1149 7),(R Z1957 u110 110),(R u57 Z3002 57)⟩,⟨⟨(R Z621 u5 5),Z4119,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1352,(R u62 (R u46 Z2332 46) 62),Z3386⟩,⟨Z780,Z1553,(R u50 Z2560 50),Z3742⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z3969,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,Z1023,(R u50 Z1729 50),Z2824⟩,⟨⟨Z493,Z4061,Z493,Z493⟩,Z1187,Z2030,(R u57 Z3124 57)⟩,⟨⟨(R u46 Z668 46),Z4142,(R u46 Z668 46),(R u46 Z668 46)⟩,(R Z1392 u123 123),Z2385,Z3475⟩,⟨Z804,Z1572,Z2639,Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3916 u100 100),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u50 Z883 50),Z1600,Z2664⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3992,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1083,(R u37 Z1873 37),(R (R Z2880 u64 64) u184 184)⟩,⟨⟨Z541,(R Z4085 u106 106),Z541,Z541⟩,Z1215,(R (R (R Z2141 u44 44) u58 58) u170 170),Z3298⟩,⟨(R u7 Z720 7),(R u90 Z1432 90),Z2427,Z3602⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3937,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z948,(R (R Z1631 u64 64) u160 160),Z2753⟩,⟨⟨(R u71 Z367 71),Z4012,(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1127 u82 82) u94 94),(R u101 (R Z1904 u69 69) 101),(R u57 Z2920 57)⟩,⟨⟨Z578,(R (R Z4105 u100 100) u106 106),Z578,Z578⟩,Z1233,(R (R (R Z2273 u100 100) u106 106) u124 124),Z3325⟩,⟨Z761,(R (R (R Z1498 u89 89) u94 94) u125 125),(R Z2483 u110 110),Z3663⟩⟩,⟨⟨⟨Z163,Z3955,Z163,Z163⟩,(R Z993 u148 148),(R Z1658 u94 94),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z441,(R Z4047 u124 124),Z441,Z441⟩,(R u71 Z1165 71),(R u37 (R u7 Z1973 7) 37),(R u57 Z3012 57)⟩,⟨⟨Z629,Z4125,Z629,Z629⟩,(R Z1362 u155 155),(R u46 Z2340 46),Z3420⟩,⟨Z788,Z1557,(R (R (R u50 Z2566 50) u58 58) u178 178),Z3752⟩⟩,⟨⟨⟨(R u7 Z305 7),Z3973,(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1046 u5 5),Z1765,Z2833⟩,⟨⟨Z499,Z4066,Z499,Z499⟩,Z1194,Z2035,(R (R (R u62 (R Z3180 u58 58) 62) u64 64) u190 190)⟩,⟨⟨Z680,Z4148,Z680,Z680⟩,Z1400,Z2394,Z3500⟩,⟨(R u1 Z814 1),Z1580,(R (R (R Z2644 u113 113) u116 116) u123 123),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3921 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,Z921,Z1604,Z2700⟩,⟨⟨(R u7 Z339 7),Z3998,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1097 u150 150),(R u37 Z1883 37),(R (R Z2884 u64 64) u184 184)⟩,⟨⟨Z547,Z4089,Z547,Z547⟩,Z1221,(R (R Z2191 u44 44) u171 171),(R (R Z3311 u124 124) u126 126)⟩,⟨(R Z728 u143 143),Z1447,(R u46 Z2437 46),Z3610⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3941,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z958,Z1639,(R u50 Z2760 50)⟩,⟨⟨Z387,Z4034,Z387,Z387⟩,(R u7 Z1135 7),(R u37 Z1908 37),(R u57 Z2924 57)⟩,⟨⟨Z593,(R Z4110 u100 100),Z593,Z593⟩,(R u57 Z1251 57),(R u46 (R u37 Z2281 37) 46),Z3352⟩,⟨Z769,(R u62 Z1504 62),(R u57 (R u50 Z2490 50) 57),Z3670⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u100 100),Z3960,(R (R Z190 u66 66) u100 100),(R (R Z190 u66 66) u100 100)⟩,Z1001,(R u37 (R u1 Z1677 1) 37),Z2808⟩,⟨⟨Z453,Z4052,Z453,Z453⟩,(R u71 Z1172 71),(R u101 (R u71 Z1999 71) 101),(R u62 (R u57 Z3106 57) 62)⟩,⟨⟨Z637,Z4131,Z637,Z637⟩,(R Z1366 u155 155),(R u62 (R u46 Z2345 46) 62),Z3441⟩,⟨Z796,Z1562,Z2606,Z3757⟩⟩,⟨⟨⟨(R u7 Z315 7),Z3979,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1051,Z1791,Z2839⟩,⟨⟨Z509,(R Z4070 u106 106),Z509,Z509⟩,Z1198,Z2057,(R (R Z3232 u64 64) u191 191)⟩,⟨⟨(R Z700 u110 110),Z4158,(R Z700 u110 110),(R Z700 u110 110)⟩,Z1404,Z2404,Z3519⟩,⟨(R u1 Z825 1),Z1584,(R u50 Z2650 50),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3925,(R u1 Z38 1),(R u1 Z38 1)⟩,Z932,Z1608,(R u37 Z2712 37)⟩,⟨⟨(R u7 Z343 7),Z4003,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1101 u150 150),(R u101 Z1890 101),Z2895⟩,⟨⟨(R (R Z568 u44 44) u140 140),Z4095,(R (R Z568 u44 44) u140 140),(R (R Z568 u44 44) u140 140)⟩,Z1225,Z2201,Z3317⟩,⟨(R u71 Z742 71),(R Z1470 u157 157),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3632⟩⟩,⟨⟨⟨Z141,Z3946,Z141,Z141⟩,Z968,Z1650,(R u50 Z2766 50)⟩,⟨⟨(R u1 Z398 1),(R Z4038 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u7 Z1143 7),(R u46 (R u37 Z1914 37) 46),(R u57 Z2928 57)⟩,⟨⟨Z597,(R Z4115 u106 106),Z597,Z597⟩,(R u122 (R u90 Z1330 90) 122),(R u37 Z2291 37),Z3380⟩,⟨Z775,(R u62 Z1515 62),(R u57 Z2503 57),Z3692⟩⟩,⟨⟨⟨Z287,Z3965,Z287,Z287⟩,(R (R Z1019 u82 82) u116 116),Z1723,Z2815⟩,⟨⟨(R u90 Z469 90),(R Z4056 u106 106),(R u90 Z469 90),(R u90 Z469 90)⟩,Z1182,Z2025,(R u57 Z3116 57)⟩,⟨⟨(R Z651 u69 69),(R Z4136 u106 106),(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1388 u89 89),(R u62 (R u46 Z2349 46) 62),Z3449⟩,⟨Z800,Z1566,(R Z2616 u179 179),Z3824⟩⟩,⟨⟨⟨(R u71 Z320 71),Z3984,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1058,Z1822,Z2850⟩,⟨⟨Z522,Z4075,Z522,Z522⟩,Z1202,(R u57 Z2074 57),(R (R Z3236 u64 64) u191 191)⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4164,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1414,Z2411,Z3545⟩,⟨(R u65 Z849 65),Z1589,Z2656,Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3913,(R u1 Z15 1),(R u1 Z15 1)⟩,Z876,Z1595,(R u50 Z2661 50)⟩,⟨⟨(R u71 Z330 71),Z3989,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1076,(R (R Z1842 u44 44) u164 164),Z2869⟩,⟨⟨Z535,Z4082,Z535,Z535⟩,Z1210,(R u46 Z2124 46),(R (R Z3260 u123 123) u125 125)⟩,⟨(R u7 Z714 7),Z1426,Z2420,Z3560⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3932,(R u1 Z44 1),(R u1 Z44 1)⟩,Z944,(R (R Z1628 u64 64) u160 160),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z364 71),(R Z4008 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R Z1123 u82 82) u94 94),(R u101 Z1898 101),(R Z2910 u116 116)⟩,⟨⟨Z573,Z4102,Z573,Z573⟩,Z1230,(R (R Z2222 u105 105) u123 123),Z3322⟩,⟨(R u71 Z751 71),(R (R (R Z1495 u89 89) u94 94) u125 125),Z2471,Z3645⟩⟩,⟨⟨⟨Z159,(R Z3951 u106 106),Z159,Z159⟩,Z982,(R Z1655 u94 94),(R u62 Z2773 62)⟩,⟨⟨(R u65 Z424 65),Z4043,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1158 71),Z1958,(R u57 Z3003 57)⟩,⟨⟨(R Z623 u5 5),Z4122,(R Z623 u5 5),(R Z623 u5 5)⟩,Z1353,(R u62 (R u46 Z2335 46) 62),Z3388⟩,⟨Z782,Z1554,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3745⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z3970,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,Z1025,(R u50 Z1732 50),Z2829⟩,⟨⟨Z494,(R Z4062 u124 124),Z494,Z494⟩,Z1189,Z2031,(R u62 (R u46 Z3166 46) 62)⟩,⟨⟨(R u46 Z671 46),Z4143,(R u46 Z671 46),(R u46 Z671 46)⟩,(R (R Z1393 u89 89) u123 123),Z2388,Z3488⟩,⟨Z806,Z1577,(R (R (R Z2641 u113 113) u116 116) u123 123),Z3895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3918,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z885 u26 26),Z1601,Z2665⟩,⟨⟨Z334,Z3994,Z334,Z334⟩,Z1087,(R u37 Z1876 37),(R (R Z2881 u64 64) u184 184)⟩,⟨⟨Z544,(R Z4086 u106 106),Z544,Z544⟩,Z1217,Z2170,Z3299⟩,⟨(R u7 Z722 7),(R u90 Z1434 90),Z2430,Z3603⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3938,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z950,(R (R Z1632 u64 64) u160 160),(R u50 Z2754 50)⟩,⟨⟨(R u71 Z368 71),Z4013,(R u71 Z368 71),(R u71 Z368 71)⟩,(R (R Z1128 u82 82) u94 94),Z1905,(R u57 Z2921 57)⟩,⟨⟨Z581,(R Z4106 u100 100),Z581,Z581⟩,Z1234,(R (R (R Z2275 u100 100) u106 106) u124 124),Z3327⟩,⟨Z764,(R (R Z1499 u89 89) u125 125),(R Z2484 u110 110),Z3665⟩⟩,⟨⟨⟨Z164,Z3956,Z164,Z164⟩,(R Z994 u148 148),Z1659,(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z444,Z4049,Z444,Z444⟩,(R u71 Z1167 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z3013 57)⟩,⟨⟨Z631,(R Z4126 u124 124),Z631,Z631⟩,(R Z1363 u155 155),(R u62 (R u46 Z2341 46) 62),Z3424⟩,⟨Z790,Z1558,(R (R (R u50 Z2567 50) u58 58) u178 178),Z3753⟩⟩,⟨⟨⟨(R u7 Z306 7),Z3975,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1047 u5 5),Z1773,Z2834⟩,⟨⟨Z500,(R Z4067 u100 100),Z500,Z500⟩,Z1195,Z2051,Z3211⟩,⟨⟨Z683,Z4149,Z683,Z683⟩,Z1401,Z2395,Z3501⟩,⟨(R u1 Z817 1),Z1581,(R (R Z2646 u113 113) u123 123),Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3922 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,Z922,Z1605,(R u37 Z2703 37)⟩,⟨⟨(R u7 Z340 7),Z4000,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1098 u150 150),(R u37 Z1885 37),(R (R Z2885 u64 64) u184 184)⟩,⟨⟨Z548,Z4090,Z548,Z548⟩,Z1222,(R (R Z2193 u44 44) u171 171),(R (R Z3312 u124 124) u126 126)⟩,⟨(R u71 Z733 71),Z1449,(R u46 Z2439 46),Z3611⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3943,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z961,Z1641,(R u62 Z2762 62)⟩,⟨⟨(R u1 Z389 1),Z4035,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1137 7),(R u37 Z1909 37),(R u57 Z2925 57)⟩,⟨⟨Z594,(R (R Z4111 u100 100) u124 124),Z594,Z594⟩,(R u57 Z1253 57),(R u46 (R u37 Z2284 37) 46),Z3353⟩,⟨Z770,(R u62 Z1509 62),(R u57 (R u50 Z2493 50) 57),Z3689⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z3961,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1004,(R u37 (R u1 Z1678 1) 37),Z2810⟩,⟨⟨Z455,(R Z4053 u100 100),Z455,Z455⟩,(R u71 Z1174 71),(R u101 (R u71 Z2000 71) 101),(R u62 (R u57 Z3110 57) 62)⟩,⟨⟨Z644,(R Z4132 u106 106),Z644,Z644⟩,Z1372,(R u62 (R u46 Z2346 46) 62),Z3443⟩,⟨Z797,Z1563,Z2610,Z3820⟩⟩,⟨⟨⟨(R u7 Z316 7),Z3980,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1053,(R Z1813 u100 100),Z2841⟩,⟨⟨Z512,Z4071,Z512,Z512⟩,Z1199,(R Z2059 u100 100),(R (R Z3233 u64 64) u191 191)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4159 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1411,Z2406,Z3522⟩,⟨(R u1 Z827 1),Z1585,(R u50 Z2651 50),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3926,(R u1 Z39 1),(R u1 Z39 1)⟩,Z935,Z1609,(R u37 Z2714 37)⟩,⟨⟨(R u7 Z344 7),Z4004,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1102 u150 150),(R u101 Z1891 101),(R Z2906 u116 116)⟩,⟨⟨(R (R Z569 u44 44) u140 140),Z4096,(R (R Z569 u44 44) u140 140),(R (R Z569 u44 44) u140 140)⟩,Z1226,(R (R Z2217 u105 105) u123 123),Z3318⟩,⟨(R u71 Z745 71),(R Z1471 u157 157),Z2466,Z3633⟩⟩,⟨⟨⟨Z155,Z3947,Z155,Z155⟩,Z970,Z1651,(R u62 Z2767 62)⟩,⟨⟨(R u1 Z402 1),Z4039,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u7 Z1145 7),(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z598,Z4116,Z598,Z598⟩,(R (R u90 (R (R Z1335 u82 82) u89 89) 90) u94 94),(R u101 Z2317 101),Z3382⟩,⟨Z776,(R u62 Z1516 62),(R u50 Z2547 50),Z3696⟩⟩,⟨⟨⟨Z288,Z3966,Z288,Z288⟩,(R (R Z1020 u82 82) u116 116),(R u50 Z1724 50),Z2817⟩,⟨⟨(R u90 Z472 90),Z4057,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1183,Z2026,(R u57 Z3117 57)⟩,⟨⟨Z652,(R (R Z4137 u106 106) u124 124),Z652,Z652⟩,(R (R Z1389 u89 89) u123 123),(R u46 Z2351 46),Z3469⟩,⟨Z801,Z1568,(R Z2618 u179 179),Z3825⟩⟩,⟨⟨⟨(R u71 Z321 71),Z3985,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1060,Z1828,Z2855⟩,⟨⟨Z523,(R Z4076 u124 124),Z523,Z523⟩,Z1203,(R u57 Z2076 57),Z3245⟩,⟨⟨Z705,(R Z4166 u124 124),Z705,Z705⟩,(R u90 Z1421 90),Z2412,Z3546⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z1590,Z2657,Z3909⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3914,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u50 Z877 50),Z1597,(R u50 Z2662 50)⟩,⟨⟨(R u71 Z331 71),(R Z3990 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1080,(R (R Z1843 u44 44) u164 164),Z2872⟩,⟨⟨Z538,Z4083,Z538,Z538⟩,Z1212,Z2126,(R Z3262 u123 123)⟩,⟨(R u7 Z716 7),Z1428,Z2421,Z3599⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3933 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,Z945,(R (R Z1629 u64 64) u160 160),(R u101 Z2742 101)⟩,⟨⟨(R u71 Z365 71),Z4009,(R u71 Z365 71),(R u71 Z365 71)⟩,(R (R Z1124 u82 82) u94 94),(R u101 Z1899 101),(R Z2911 u116 116)⟩,⟨⟨Z574,(R Z4103 u100 100),Z574,Z574⟩,Z1231,Z2256,Z3323⟩,⟨Z754,(R (R (R Z1496 u89 89) u94 94) u125 125),Z2478,Z3651⟩⟩,⟨⟨⟨Z160,Z3952,Z160,Z160⟩,Z989,(R Z1656 u94 94),Z2783⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4045,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,(R u71 Z1161 71),(R u37 (R u7 Z1962 7) 37),(R u57 Z3010 57)⟩,⟨⟨Z626,Z4123,Z626,Z626⟩,Z1355,(R u46 Z2336 46),Z3390⟩,⟨Z785,Z1555,(R (R (R u50 Z2563 50) u58 58) u178 178),Z3746⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z3971 u106 106),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1032,Z1734,Z2830⟩,⟨⟨Z496,Z4064,Z496,Z496⟩,Z1191,Z2033,(R u62 (R u46 Z3168 46) 62)⟩,⟨⟨(R Z673 u142 142),(R Z4144 u124 124),(R Z673 u142 142),(R Z673 u142 142)⟩,Z1394,Z2389,Z3491⟩,⟨Z809,Z1578,(R (R (R Z2642 u113 113) u116 116) u123 123),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3919,(R u65 Z26 65),(R u65 Z26 65)⟩,Z917,Z1602,Z2666⟩,⟨⟨(R u7 Z336 7),Z3995,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1091,(R u37 Z1879 37),(R Z2882 u184 184)⟩,⟨⟨Z545,Z4087,Z545,Z545⟩,Z1219,Z2185,Z3300⟩,⟨(R u7 Z723 7),Z1437,Z2432,Z3604⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3939,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z952,Z1637,(R u62 Z2755 62)⟩,⟨⟨(R u71 Z370 71),(R Z4014 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1129,(R u37 Z1906 37),(R u57 Z2922 57)⟩,⟨⟨Z582,(R Z4107 u100 100),Z582,Z582⟩,(R u57 Z1248 57),Z2276,Z3328⟩,⟨Z765,Z1502,(R Z2485 u110 110),Z3666⟩⟩,⟨⟨⟨Z184,(R Z3957 u124 124),Z184,Z184⟩,(R Z995 u148 148),(R u37 (R u1 Z1666 1) 37),Z2806⟩,⟨⟨Z447,Z4050,Z447,Z447⟩,(R u71 Z1169 71),(R u101 (R u71 Z1988 71) 101),(R u57 Z3014 57)⟩,⟨⟨Z632,(R Z4127 u124 124),Z632,Z632⟩,(R Z1364 u155 155),(R u46 Z2342 46),Z3427⟩,⟨Z794,Z1559,Z2594,Z3754⟩⟩,⟨⟨⟨(R u7 Z311 7),Z3976,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1049 u5 5),Z1787,Z2836⟩,⟨⟨Z503,Z4068,Z503,Z503⟩,Z1196,Z2052,Z3226⟩,⟨⟨Z689,(R Z4150 u124 124),Z689,Z689⟩,Z1402,Z2398,Z3505⟩,⟨(R u1 Z819 1),Z1582,(R u50 Z2648 50),Z3900⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),Z3923,(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,Z924,Z1606,(R u37 Z2706 37)⟩,⟨⟨(R u7 Z341 7),Z4001,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1099 u150 150),(R u37 (R Z1888 u5 5) 37),Z2888⟩,⟨⟨Z551,Z4093,Z551,Z551⟩,Z1223,(R (R Z2194 u44 44) u171 171),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u71 Z736 71),Z1452,Z2444,Z3612⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3944,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z964,Z1642,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨(R u1 Z392 1),Z4036,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1139 7),(R u46 (R u37 Z1910 37) 46),(R u57 Z2926 57)⟩,⟨⟨Z595,(R Z4113 u100 100),Z595,Z595⟩,(R u57 Z1254 57),(R u46 (R u37 Z2285 37) 46),Z3359⟩,⟨Z772,(R u62 Z1510 62),(R u57 (R u50 Z2497 50) 57),Z3690⟩⟩,⟨⟨⟨Z247,Z3963,Z247,Z247⟩,(R Z1017 u82 82),(R u101 (R u65 Z1692 65) 101),Z2811⟩,⟨⟨(R Z465 u26 26),Z4054,(R Z465 u26 26),(R Z465 u26 26)⟩,(R u71 Z1175 71),Z2011,(R u62 (R u57 Z3111 57) 62)⟩,⟨⟨(R Z647 u69 69),(R Z4133 u106 106),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1373,(R u46 Z2347 46),Z3445⟩,⟨Z798,Z1564,Z2613,Z3822⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z3982,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1054,(R Z1814 u100 100),Z2843⟩,⟨⟨Z515,Z4072,Z515,Z515⟩,Z1200,(R u57 Z2067 57),(R (R Z3234 u64 64) u191 191)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z4161,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1412,Z2408,Z3524⟩,⟨(R u1 Z830 1),Z1586,Z2652,Z3906⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3929,(R u1 Z40 1),(R u1 Z40 1)⟩,Z938,Z1612,(R u37 Z2716 37)⟩,⟨⟨(R Z360 u136 136),(R Z4005 u100 100),(R Z360 u136 136),(R Z360 u136 136)⟩,Z1105,(R u101 Z1892 101),(R Z2907 u116 116)⟩,⟨⟨(R (R Z570 u44 44) u140 140),(R Z4097 u124 124),(R (R Z570 u44 44) u140 140),(R (R Z570 u44 44) u140 140)⟩,Z1227,(R Z2218 u105 105),Z3319⟩,⟨(R u71 Z746 71),(R Z1472 u157 157),Z2467,Z3635⟩⟩,⟨⟨⟨Z156,(R Z3948 u100 100),Z156,Z156⟩,Z971,Z1652,(R u62 Z2768 62)⟩,⟨⟨(R Z410 u137 137),Z4040,(R Z410 u137 137),(R Z410 u137 137)⟩,(R u7 Z1146 7),(R u101 Z1935 101),(R u57 Z3000 57)⟩,⟨⟨Z599,Z4117,Z599,Z599⟩,Z1341,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3384⟩,⟨Z777,(R u62 Z1520 62),(R u50 Z2548 50),Z3701⟩⟩,⟨⟨⟨Z289,Z3967,Z289,Z289⟩,(R Z1021 u116 116),(R u50 Z1726 50),Z2819⟩,⟨⟨(R u90 Z478 90),Z4058,(R u90 Z478 90),(R u90 Z478 90)⟩,Z1184,Z2028,(R u57 Z3118 57)⟩,⟨⟨(R u46 Z656 46),(R Z4139 u106 106),(R u46 Z656 46),(R u46 Z656 46)⟩,(R (R Z1390 u89 89) u123 123),Z2382,Z3470⟩,⟨Z802,Z1569,(R Z2619 u179 179),Z3854⟩⟩,⟨⟨⟨(R u71 Z322 71),Z3986,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1067,Z1831,Z2859⟩,⟨⟨Z525,Z4078,Z525,Z525⟩,Z1205,(R u57 Z2080 57),Z3257⟩,⟨(R u7 Z707 7),(R u90 Z1422 90),Z2414,Z3550⟩,⟨Z865,Z1591,(R u50 Z2658 50),Z3910⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
