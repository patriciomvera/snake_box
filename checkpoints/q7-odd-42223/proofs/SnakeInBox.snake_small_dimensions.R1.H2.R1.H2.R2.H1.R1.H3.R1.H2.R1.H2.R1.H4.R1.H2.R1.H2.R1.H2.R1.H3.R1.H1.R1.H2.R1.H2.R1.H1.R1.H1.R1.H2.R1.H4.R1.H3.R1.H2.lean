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
private def s2251494 : Store4 := (node (node (node (node (node (lf 548869) (lf 66524816023607) (lf 811091) (lf 15436734566)) (node (lf 47830433718291) (lf 581699) (lf 3326241) (lf 47830433718291)) (node (lf 53330676293661) (lf 123709622509721) (lf 1106040) (lf 53330676293661)) (node (lf 486415151055323148) (lf 66527500755017) (lf 12214362166) (lf 486415151055323148))) (node (node (lf 73735) (lf 12550774941) (lf 1007707) (lf 14362280022)) (node (lf 144128933447761928) (lf 40136939708425) (lf 3227975) (lf 144128933447761928)) (node (lf 123708011454617) (lf 794653) (lf 123155503644696) (lf 123708011454617)) (node (lf 12819226791) (lf 7584194667) (lf 13893058618) (lf 12819226791))) (node (node (lf 385041) (lf 34638576148511) (lf 140754603065534) (lf 385041)) (node (lf 981871590655615122) (lf 1695823) (lf 3342703) (lf 981871590655615122)) (node (lf 3020201989) (lf 140202833862815) (lf 123155772080156) (lf 3020201989)) (node (lf 132503030849709) (lf 69826438291503) (lf 126456722931776) (lf 132503030849709))) (node (node (lf 9731940489) (lf 140200551866527) (lf 3178761) (lf 9731940489)) (node (lf 6375858207) (lf 5839167571) (lf 548871) (lf 6375858207)) (node (lf 3837174995301750308872) (lf 59380607778852) (lf 139649252048936) (lf 3837174995301750308872)) (node (lf 3959840803) (lf 508967238281003088) (lf 17046683715) (lf 3959840803)))) (node (node (node (lf 1335431) (lf 66524816023593) (lf 8523817079) (lf 1695864)) (node (lf 84023517546408279781031942) (lf 5167980613) (lf 3195179) (lf 84023517546408279781031942)) (node (lf 87046200935750735069642768) (lf 778331) (lf 92369177608216) (lf 87046200935750735069642768)) (node (lf 3288719403) (lf 7584161833) (lf 13893025846) (lf 3288719403))) (node (node (lf 1122439) (lf 105565599924380) (lf 8255135803) (lf 15033368672)) (node (lf 252219172996677640) (lf 876623) (lf 3260747) (lf 252219172996677640)) (node (lf 3422855203) (lf 12839366270349736509468) (lf 92369446043676) (lf 3422855203)) (node (lf 35737416622125) (lf 925805) (lf 126456320278586) (lf 35737416622125))) (node (node (lf 1433745) (lf 69823216672815) (lf 141304358904033) (lf 1433745)) (node (lf 1946378261) (lf 909391) (lf 10200743943) (lf 1946378261)) (node (lf 56628540153895) (lf 6510338081) (lf 139648446742556) (lf 56628540153895)) (node (lf 97318390276241) (lf 140203907735787) (lf 1597512) (lf 97318390276241))) (node (node (lf 1812127763) (lf 9371810785588751483038) (lf 3211535) (lf 1812127763)) (node (lf 12819095707) (lf 46734814781461) (lf 1695751) (lf 12819095707)) (node (lf 11342758024) (lf 4353900032388126785574) (lf 11543273516) (lf 11342758024)) (node (lf 4353710855362368127014) (lf 141303419363505) (lf 688200) (lf 4353710855362368127014)))) (node (node (node (lf 106663500726406) (lf 549473243359494186) (lf 8523800679) (lf 15033172052)) (node (lf 100615985488019) (lf 97926090784102505085681668) (lf 3178801) (lf 100615985488019)) (node (lf 123708011454623) (lf 14967070875) (lf 105563317338136) (lf 123708011454623)) (node (lf 3154468903) (lf 66527500509225) (lf 126456051843126) (lf 3154468903))) (node (node (lf 1122313) (lf 35738356244511) (lf 69826438225983) (lf 139654083887216)) (node (lf 87971199107208) (lf 1925327) (lf 3244369) (lf 87971199107208)) (node (lf 11476983971) (lf 53332690001951) (lf 105563585773596) (lf 11476983971)) (node (lf 62125695672361) (lf 892973) (lf 12885450816) (lf 62125695672361))) (node (node (lf 1695919) (lf 106115691372703) (lf 141304291786944) (lf 1695919)) (node (lf 2214846487) (lf 1958095) (lf 11274616839) (lf 2214846487)) (node (lf 88859811120685952352403462) (lf 1153045214564843680) (lf 105564391079976) (lf 88859811120685952352403462)) (node (lf 106114751733905) (lf 140203773485287) (lf 14362001475) (lf 106114751733905))) (node (node (lf 15944596496403) (lf 35738289111072) (lf 3326223) (lf 15944596496403)) (node (lf 14966841503) (lf 531476438915366982) (lf 14362001415) (lf 14966841503)) (node (lf 32438613270563) (lf 130857387475110) (lf 11543412780) (lf 32438613270563)) (node (lf 105015642742935) (lf 9445818464107209818288) (lf 16107044936) (lf 105015642742935)))) (node (node (node (lf 2483200005) (lf 104466155389082) (lf 7986798647) (lf 17046683732)) (node (lf 7895918115861830975622) (lf 98531217821735768159698950) (lf 3350935) (lf 7895918115861830975622)) (node (lf 123705863938193) (lf 745501) (lf 10201194520) (lf 123705863938193)) (node (lf 7449600047) (lf 4501501009324950700074) (lf 12482797626) (lf 7449600047))) (node (node (lf 79791760605864921497911300) (lf 69823350956087) (lf 572024230268092478) (lf 79791760605864921497911300)) (node (lf 118757994471560) (lf 663629) (lf 3342687) (lf 118757994471560)) (node (lf 3020202019) (lf 105784551419033653416149022) (lf 10469629980) (lf 3020202019)) (node (lf 62126769446953) (lf 1957999) (lf 13893107776) (lf 62126769446953))) (node (node (lf 3288473609) (lf 105015911309487) (lf 3252619) (lf 3288473609)) (node (lf 4228112411) (lf 101553310987325458780586000) (lf 12482723847) (lf 4228112411)) (node (lf 127005875364007) (lf 811043) (lf 11274977320) (lf 127005875364007)) (node (lf 7084346957107568115856) (lf 62129856946257) (lf 15436636262) (lf 7084346957107568115856))) (node (node (lf 46730922074117) (lf 12953575601) (lf 3277083) (lf 46730922074117)) (node (lf 53330676293663) (lf 122060287959238) (lf 15436144742) (lf 53330676293663)) (node (lf 1053937981860438178) (lf 8121032807) (lf 131952938975276) (lf 1053937981860438178)) (node (lf 12282282134) (lf 974899) (lf 1695828) (lf 12282282134))))) (node (node (node (node (lf 548883) (lf 66524279136297) (lf 811059) (lf 16107044943)) (node (lf 30238650343447) (lf 680003) (lf 3211559) (lf 30238650343447)) (node (lf 35736342700049) (lf 15034163414) (lf 17046683655) (lf 35736342700049)) (node (lf 486415151055273996) (lf 66527500754985) (lf 13087719478) (lf 486415151055273996))) (node (node (lf 188423) (lf 1581229) (lf 1007675) (lf 139652339056726)) (node (lf 252219172996694036) (lf 44535120437257) (lf 3162443) (lf 252219172996694036)) (node (lf 123708011454609) (lf 696397) (lf 131951596797976) (lf 123708011454609)) (node (lf 16040583343) (lf 893035) (lf 12482936890) (lf 16040583343))) (node (node (lf 9961593105864873607174) (lf 69823216705591) (lf 140754602934462) (lf 9961593105864873607174)) (node (lf 981886983952629915) (lf 663631) (lf 3252619) (lf 981886983952629915)) (node (lf 1368103) (lf 140202699612375) (lf 126454307012636) (lf 1368103)) (node (lf 106114751783081) (lf 110620845065368920025317422) (lf 131954281152576) (lf 106114751783081))) (node (node (lf 10805715081) (lf 140200551833775) (lf 3178765) (lf 10805715081)) (node (lf 10805829783) (lf 5704933395) (lf 1105987) (lf 10805829783)) (node (lf 96768366002312) (lf 1892455) (lf 100067101294636) (lf 96768366002312)) (node (lf 3959840787) (lf 508967238281003056) (lf 17047249022) (lf 3959840787)))) (node (node (node (lf 1335443) (lf 66524816023577) (lf 8121147495) (lf 17046683727)) (node (lf 100615582834835) (lf 5704851525) (lf 3260715) (lf 100615582834835)) (node (lf 87046201075363972919820304) (lf 745555) (lf 94568200896536) (lf 87046201075363972919820304)) (node (lf 3288719399) (lf 8121032777) (lf 12214501430) (lf 3288719399))) (node (node (lf 1237127) (lf 1564735) (lf 1007725) (lf 139653010145376)) (node (lf 88520954929289) (lf 12175328519692063703106) (lf 3293515) (lf 88520954929289)) (node (lf 2886000675) (lf 1826911) (lf 94568469331996) (lf 2886000675)) (node (lf 35737416622121) (lf 7584194605) (lf 131953878499386) (lf 35737416622121))) (node (node (lf 1695889) (lf 69823216672799) (lf 141304358904001) (lf 1695889)) (node (lf 1946378253) (lf 1712335) (lf 10201653272) (lf 1946378253)) (node (lf 56628540137507) (lf 6510223393) (lf 94569274638376) (lf 56628540137507)) (node (lf 132503030833321) (lf 140203907735783) (lf 1695811) (lf 132503030833321))) (node (node (lf 5570224147) (lf 1581121) (lf 3244303) (lf 5570224147)) (node (lf 14966579355) (lf 5704818709) (lf 1105999) (lf 14966579355)) (node (lf 96768366002312) (lf 4353927053985891008550) (lf 11543314476) (lf 96768366002312)) (node (lf 4353710855362368126998) (lf 1153054011731837136) (lf 14362001480) (lf 4353710855362368126998)))) (node (node (node (lf 1409359877) (lf 549473243359494170) (lf 8523800663) (lf 15435874388)) (node (lf 118209782145171) (lf 1630279) (lf 3326257) (lf 118209782145171)) (node (lf 88521223381137) (lf 14899962010) (lf 10201096216) (lf 88521223381137)) (node (lf 4228243499) (lf 7449976939) (lf 131953610063926) (lf 4228243499))) (node (node (lf 22541666164741) (lf 69823350956091) (lf 572024230805094494) (lf 17046683768)) (node (lf 118757994471574) (lf 1794243) (lf 3277149) (lf 118757994471574)) (node (lf 11409866915) (lf 69825498701855) (lf 10469531676) (lf 11409866915)) (node (lf 35737416605713) (lf 7315497005) (lf 13087801408) (lf 35737416605713))) (node (node (lf 927837191354318982) (lf 140200686117047) (lf 3187075) (lf 927837191354318982)) (node (lf 4228128799) (lf 62128917192781) (lf 11543085063) (lf 4228128799)) (node (lf 100616656707747) (lf 1153045214162190496) (lf 11274838056) (lf 100616656707747)) (node (lf 132504104607913) (lf 8855513644349823500462) (lf 14362894422) (lf 132504104607913))) (node (node (lf 46730922074131) (lf 35738289045536) (lf 3227925) (lf 46730922074131)) (node (lf 1318945) (lf 531476438915366934) (lf 14362402902) (lf 1318945)) (node (lf 58827831877675) (lf 15503769766) (lf 117659287601196) (lf 58827831877675)) (node (lf 104465886920854) (lf 1153054011731607728) (lf 983112) (lf 104465886920854)))) (node (node (node (lf 4630683653) (lf 1581243) (lf 7986667575) (lf 123159664394326)) (node (lf 1253401) (lf 963883583311200390) (lf 3195205) (lf 1253401)) (node (lf 123708011454621) (lf 794709) (lf 13892780056) (lf 123708011454621)) (node (lf 11745452199) (lf 16040960235) (lf 13087752250) (lf 11745452199))) (node (node (lf 92919001391241) (lf 69823350956079) (lf 572022031244836926) (lf 92919001391241)) (node (lf 32437539397651) (lf 630853) (lf 3211631) (lf 32437539397651)) (node (lf 24741763391493) (lf 105785658228184424664121374) (lf 13892812828) (lf 24741763391493)) (node (lf 62126769446929) (lf 69826572574823) (lf 12885590080) (lf 62126769446929))) (node (node (lf 5435957257) (lf 105015911309471) (lf 3285391) (lf 5435957257)) (node (lf 6375596059) (lf 101553901350691461298487312) (lf 12483354682) (lf 6375596059)) (node (lf 1384489) (lf 59380608024644) (lf 117659019165736) (lf 1384489)) (node (lf 3959873587) (lf 62129856946225) (lf 16107044931) (lf 3959873587))) (node (node (lf 10182981046450943836164) (lf 141300197744817) (lf 3326235) (lf 10182981046450943836164)) (node (lf 18143888220177) (lf 999917878962077846) (lf 16107044871) (lf 18143888220177)) (node (lf 59926672416811) (lf 7047274569) (lf 11543707692) (lf 59926672416811)) (node (lf 104465886920854) (lf 1007715) (lf 14362001487) (lf 104465886920854))))) (node (node (node (node (lf 9518817198302440767492) (lf 66524279136281) (lf 679987) (lf 16107823216)) (node (lf 47832447000599) (lf 811075) (lf 3227943) (lf 47832447000599)) (node (lf 53330676293657) (lf 14564376728) (lf 17046757502) (lf 53330676293657)) (node (lf 1062946280693907596) (lf 8121098345) (lf 12214403126) (lf 1062946280693907596))) (node (node (lf 319495) (lf 1581213) (lf 8523833403) (lf 126458870415456)) (node (lf 252215324504653832) (lf 468418346611163204) (lf 3195211) (lf 252215324504653832)) (node (lf 2617548835) (lf 696349) (lf 10201530392) (lf 2617548835)) (node (lf 1450033) (lf 7315742765) (lf 117660227125306) (lf 1450033))) (node (node (lf 1187975) (lf 69823216705583) (lf 1153061708313116862) (lf 1187975)) (node (lf 1286173) (lf 647239) (lf 3187075) (lf 1286173)) (node (lf 30239724216359) (lf 9371954918371161129118) (lf 131951865233436) (lf 30239724216359)) (node (lf 132503030849705) (lf 110621361578709332567638062) (lf 12885884992) (lf 132503030849705))) (node (node (lf 14026940553) (lf 140200551833759) (lf 3326221) (lf 14026940553)) (node (lf 12819112095) (lf 6107619411) (lf 589831) (lf 12819112095)) (node (lf 11812544678) (lf 4353927054535982596166) (lf 102266124582956) (lf 11812544678)) (node (lf 1499191) (lf 508967238280806448) (lf 647240) (lf 1499191)))) (node (node (node (lf 1597587) (lf 66524279021593) (lf 8121147479) (lf 17047347326)) (node (lf 100615985504407) (lf 4899512325) (lf 3309867) (lf 100615985504407)) (node (lf 123705863954589) (lf 1007707) (lf 100065759117336) (lf 123705863954589)) (node (lf 4228259887) (lf 8121032745) (lf 117659958689846) (lf 4228259887))) (node (node (lf 1368199) (lf 35738356244535) (lf 999532) (lf 15436021862)) (node (lf 119307817394327) (lf 1695949) (lf 3342667) (lf 119307817394327)) (node (lf 3422871587) (lf 53332690034775) (lf 100066027552796) (lf 3422871587)) (node (lf 62126769446959) (lf 7584194605) (lf 12483231802) (lf 62126769446959))) (node (node (lf 1302663) (lf 96114251522628260181950494) (lf 141304358772929) (lf 1302663)) (node (lf 1302559) (lf 1695943) (lf 10469212167) (lf 1302559)) (node (lf 56628540203047) (lf 53332622835744) (lf 100066832859176) (lf 56628540203047)) (node (lf 132504104607917) (lf 132507192058031) (lf 688195) (lf 132504104607917))) (node (node (lf 10403111059) (lf 35738356162593) (lf 3260687) (lf 10403111059)) (node (lf 12819095703) (lf 46734747664404) (lf 688135) (lf 12819095703)) (node (lf 11812544648) (lf 15973802182) (lf 11543371820) (lf 11812544648)) (node (lf 4353683833214512447510) (lf 1153054011731837104) (lf 15033172040) (lf 4353683833214512447510)))) (node (node (node (lf 4630585349) (lf 549473243359428634) (lf 8523800631) (lf 16107044948)) (node (lf 118209782210711) (lf 56630687899719) (lf 3211583) (lf 118209782210711)) (node (lf 106113677893785) (lf 794715) (lf 13087473688) (lf 106113677893785)) (node (lf 4228243495) (lf 7315742763) (lf 12214796342) (lf 4228243495))) (node (node (lf 22541666230281) (lf 35738356211759) (lf 572024230805094462) (lf 22541666230281)) (node (lf 118757524684936) (lf 1053962173398220994) (lf 3211615) (lf 118757524684936)) (node (lf 24741763391523) (lf 69825364451415) (lf 13087506460) (lf 24741763391523)) (node (lf 62126769446957) (lf 132507057873069) (lf 12885491776) (lf 62126769446957))) (node (node (lf 1187857) (lf 140200686117039) (lf 3195139) (lf 1187857)) (node (lf 6375612447) (lf 62128917192777) (lf 12214255623) (lf 6375612447)) (node (lf 100617059377319) (lf 843875) (lf 11274879016) (lf 100617059377319)) (node (lf 132503030800529) (lf 9372026984762365821102) (lf 15033172035) (lf 132503030800529))) (node (node (lf 15944596496389) (lf 292768064398032928) (lf 3277079) (lf 15944596496389)) (node (lf 35736342749213) (lf 531472590289027094) (lf 15033171975) (lf 35736342749213)) (node (lf 10994736874783114616866) (lf 130857387475110) (lf 123156845821996) (lf 10994736874783114616866)) (node (lf 12752183462) (lf 1153054011597390000) (lf 17046683720) (lf 12752183462)))) (node (node (node (lf 4630814725) (lf 1532077) (lf 1040507) (lf 126458199326806)) (node (lf 18143619768341) (lf 1035941177349128326) (lf 3227973) (lf 18143619768341)) (node (lf 106113677861009) (lf 6510256157) (lf 10201235480) (lf 106113677861009)) (node (lf 12819226795) (lf 16040943787) (lf 12482838586) (lf 12819226795))) (node (node (lf 92368641532038) (lf 69823350956063) (lf 140203773386943) (lf 92368641532038)) (node (lf 10404368998033204142098) (lf 893005) (lf 3285391) (lf 10404368998033204142098)) (node (lf 3020234789) (lf 140202833862875) (lf 10469670940) (lf 3020234789)) (node (lf 91882494582086001678942224) (lf 69826572574767) (lf 117660629778496) (lf 91882494582086001678942224))) (node (node (lf 3288604689) (lf 140200551866551) (lf 3326211) (lf 3288604689)) (node (lf 4228112407) (lf 132506252353741) (lf 12885426183) (lf 4228112407)) (node (lf 3837174995301750325284) (lf 59380608024612) (lf 123156577386536) (lf 3837174995301750325284)) (node (lf 3691405347) (lf 62129722695729) (lf 983107) (lf 3691405347))) (node (node (lf 1237015) (lf 1153027620231053472) (lf 3178785) (lf 1237015)) (node (lf 35736342732825) (lf 118761685827734) (lf 16107233392) (lf 35736342732825)) (node (lf 216197523944275980) (lf 7047274537) (lf 139649520484396) (lf 216197523944275980)) (node (lf 104465886920854) (lf 1007699) (lf 15033172047) (lf 104465886920854))))) (node (node (node (node (lf 1204359) (lf 35737953443865) (lf 549504032302579762) (lf 983119)) (node (lf 47832446984211) (lf 1630403) (lf 3326247) (lf 47832446984211)) (node (lf 53330676293649) (lf 1794139) (lf 85772107743256) (lf 53330676293649)) (node (lf 1433647) (lf 7584161865) (lf 12214460470) (lf 1433647))) (node (node (lf 581639) (lf 1417373) (lf 8255266875) (lf 131956428636256)) (node (lf 252219172996694024) (lf 468414498119122952) (lf 3244363) (lf 252219172996694024)) (node (lf 2885984291) (lf 630813) (lf 139648178307096) (lf 2885984291)) (node (lf 26941189365801) (lf 7315742765) (lf 123157785346106) (lf 26941189365801))) (node (node (lf 1302673) (lf 69823216705567) (lf 140203706269886) (lf 1302673)) (node (lf 2214830107) (lf 778319) (lf 3219847) (lf 2214830107)) (node (lf 56628003282983) (lf 1843297) (lf 10469965852) (lf 56628003282983)) (node (lf 132504104607919) (lf 110621361574202983892762670) (lf 139650862661696) (lf 132504104607919))) (node (node (lf 14027202705) (lf 7084410014100092207262) (lf 3162383) (lf 14027202705)) (node (lf 10671579287) (lf 5704933397) (lf 1105992) (lf 10671579287)) (node (lf 96768366002312) (lf 4353927054535982596134) (lf 105564659515436) (lf 96768366002312)) (node (lf 2287648496959042666518) (lf 508966138500743216) (lf 1695816) (lf 2287648496959042666518)))) (node (node (node (lf 1597603) (lf 1531963) (lf 8121147447) (lf 14362001492)) (node (lf 118209782161559) (lf 5704818693) (lf 3326251) (lf 118209782161559)) (node (lf 106113677910169) (lf 745499) (lf 102264782405656) (lf 106113677910169)) (node (lf 7449485359) (lf 7047028777) (lf 123157516910646) (lf 7449485359))) (node (node (lf 1630343) (lf 35738356244527) (lf 2089087) (lf 16107110512)) (node (lf 119307280507017) (lf 1794255) (lf 3178833) (lf 119307280507017)) (node (lf 6644129827) (lf 69825498701911) (lf 102265050841116) (lf 6644129827)) (node (lf 35737416605737) (lf 893005) (lf 139650460008506) (lf 35737416605737))) (node (node (lf 1433735) (lf 106115691372719) (lf 141303419248833) (lf 1433735)) (node (lf 2214846491) (lf 1827023) (lf 10470088732) (lf 2214846491)) (node (lf 88858040197222780681601030) (lf 1153045214564909216) (lf 102265856147496) (lf 88858040197222780681601030)) (node (lf 132503030833297) (lf 140203907735727) (lf 1597524) (lf 132503030833297))) (node (node (lf 10335994003) (lf 35738289111088) (lf 3293455) (lf 10335994003)) (node (lf 14966579351) (lf 1761367) (lf 1106004) (lf 14966579351)) (node (lf 32438747504683) (lf 15973802150) (lf 13892943916) (lf 32438747504683)) (node (lf 4353710855362368028694) (lf 1085498367919390896) (lf 15435874376) (lf 4353710855362368028694)))) (node (node (node (lf 2483134469) (lf 549471593488007194) (lf 7986798679) (lf 983124)) (node (lf 6715326495144419672198) (lf 98531217785703672605851654) (lf 3277119) (lf 6715326495144419672198)) (node (lf 123705863938201) (lf 745557) (lf 10201137176) (lf 123705863938201)) (node (lf 7449468967) (lf 7449960547) (lf 105565599039546) (lf 7449468967))) (node (node (lf 40134926082057) (lf 35738356211743) (lf 572024230804963390) (lf 40134926082057)) (node (lf 972865490711134344) (lf 5436448837) (lf 3318163) (lf 972865490711134344)) (node (lf 2751766563) (lf 69825364418591) (lf 10469572636) (lf 2751766563)) (node (lf 35737416572945) (lf 132507057627309) (lf 12885549120) (lf 35737416572945))) (node (node (lf 2214731785) (lf 140200686117023) (lf 3227907) (lf 2214731785)) (node (lf 2080595991) (lf 62128917192721) (lf 12214919222) (lf 2080595991)) (node (lf 127005875314855) (lf 876643) (lf 13892911144) (lf 127005875314855)) (node (lf 132504104607889) (lf 1974385) (lf 15033983072) (lf 132504104607889))) (node (node (lf 46731190542357) (lf 35737886392352) (lf 3195163) (lf 46731190542357)) (node (lf 35736342749209) (lf 531476438915268630) (lf 15033491552) (lf 35736342749209)) (node (lf 10994736881380318601250) (lf 7584161895) (lf 126455380754476) (lf 10994736881380318601250)) (node (lf 12752183446) (lf 1007735) (lf 688207) (lf 12752183446)))) (node (node (node (lf 1105927) (lf 1532061) (lf 1007723) (lf 131955757547606)) (node (lf 18143619768329) (lf 44535120453701) (lf 3293509) (lf 18143619768329)) (node (lf 123705863905425) (lf 794701) (lf 117657945423896) (lf 123705863905425)) (node (lf 16040452267) (lf 1941613) (lf 12482895930) (lf 16040452267))) (node (node (lf 9887797112474236461060) (lf 34638576148527) (lf 140754603065566) (lf 9887797112474236461060)) (node (lf 87421711769747) (lf 630797) (lf 3309935) (lf 87421711769747)) (node (lf 2751766533) (lf 140202833862871) (lf 117658213859356) (lf 2751766533)) (node (lf 97318524526761) (lf 69826438324327) (lf 123158187999296) (lf 97318524526761))) (node (node (lf 5436088337) (lf 140200551866543) (lf 3350935) (lf 5436088337)) (node (lf 6375596055) (lf 132506252353681) (lf 12886007872) (lf 6375596055)) (node (lf 3837174995301750325256) (lf 57181181870116) (lf 11275272232) (lf 3837174995301750325256)) (node (lf 3691405331) (lf 62129722499121) (lf 1597560) (lf 3691405331))) (node (node (lf 30238247673875) (lf 565315) (lf 3277089) (lf 30238247673875)) (node (lf 35736342732817) (lf 122060220711062) (lf 983047) (lf 35736342732817)) (node (lf 486415151055323172) (lf 62129454243913) (lf 102266795671606) (lf 486415151055323172)) (node (lf 35737953558553) (lf 1007667) (lf 15034081376) (lf 35737953558553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x43608c810d00a5 0x6f423384c50921 0x18de02e86358086 0x1176002845f08b9) (w 0x18e616f81d507e5 0x129a31dc4230859 0x1415584570986 0x11c02482668c7b)) (q (w 0x1422c84568c7f 0x1154263846888af 0xfd222cc0050086 0x19060ea816d00ca) (w 0xd42321c03b02d9 0x414138464585be 0x19260d283f48c8f 0x117e021845f08e1))) (q (q (w 0xe423384c508c1 0x55c1b944718086 0x192e07e827686e7 0x25e073806d012d) (w 0x7d40fc80ed0131 0x193e26384a48c9b 0x194602182ab08d2 0x122a075c0eb0181)) (q (w 0x4223cc479097a 0x14a245c59b09b6 0x422cdc4ef0bf2 0x131c24445cf8b9e) (w 0x11de26384768913 0x14a329c2e105d9 0x93c0f941c38386 0x39607280528cab)))) (q (q (q (w 0xd7a32ac1550ca9 0x7e232bc35506f2 0xec4216465982a6 0x14a32ec41d0cb7) (w 0x55c0b4465f879e 0x198e13281f68cc3 0x14a332c15500a5 0x7da12ac25504ae)) (q (w 0xcbc21b425784ba 0x19a619f84428ccf 0x19ae12f826100a5 0xaaa336c20104ed) (w 0xfdc21c466f894a 0x16c15244398876 0xb84179443b854e 0xe4c1cb835a8ce3))) (q (q (w 0x19ce20e842c872f 0xaaa33ac35506b9 0x14a229c4530946 0xdba0e3c1d7038e) (w 0x19de1e584a382ae 0x9ba0e2c1c500a5 0x3cc13846798472 0x19f604680528cf7)) (q (w 0x125a33fc3a90859 0x10c126846d097a 0x4740e8827c892f 0xdf40a4815c8d03) (w 0xd741fd842c8d07 0x8c01281ec8d0b 0x1a261d6863a8d0f 0x7a2345c08f03f1))))) (q (q (q (q (w 0x12a211fc145047e 0x12cc22dc2ab08b6 0x4ee09d81608953 0x58a259c15303e9) (w 0x23c0fb40ab8156 0x194e14586528d1b 0xd6a347c08f05f9 0x3f4138469186aa)) (q (w 0x129e25382aa8d27 0x7d234ac09303f1 0xd541b2469782ae 0x11a623480428d33) (w 0x1a6e042841b03d5 0xbfa326c1530c99 0xa2c348469d8656 0x1a7e0a181f88d23))) (q (q (w 0x1166041807f08b1 0x7e40fb81a101c9 0x12b625682aa81cb 0xbd2350c3cb06d9) (w 0x130c24e46a380fa 0x1a9620e8436893b 0xb96172832d05e1 0x14a196c39d02f1)) (q (w 0xf2c1b744db89b6 0x1aa617082f48d4f 0x1aae131826500a5 0x14a0e1c1d10385) (w 0x19920e8c251049e 0x93e0fb81f5011a 0x94620082e906bd 0xba6206840f0b19)))) (q (q (q (w 0x1102236c4bd08d9 0x131423e43d187a2 0xe2c2aa447d88ce 0x11f623e8042897b) (w 0x136a332c3c90881 0xb40f944db8b42 0x23c17d46ad8056 0x1ac604a81f68d5f)) (q (w 0xf0c25284c70975 0x70402943c38556 0x24c0fb41c1839e 0x129614582a6839f) (w 0x12d2002c4550009 0x115619c82ab0c9e 0xbca236c46d0085 0xd9a327c2e1010a))) (q (q (w 0x112c13e46b386aa 0xac04b425384a6 0xcb60cf832c812f 0xa6a14ec2870539) (w 0xb441ea429b850e 0xd16167834487ab 0x2621e9c2d107a5 0xa401e40998056)) (q (w 0x111e12e8446807b 0xb6a044c0230111 0xb0c16c42db8586 0xa5e013829685b3) (w 0xe214cc0270531 0x9fc14840398042 0xcee163833a8523 0xf1a19cc2c70671)))))) (q (q (q (q (q (w 0xb241e243c78592 0x53e012814e878b 0x19d20a8c02502a1 0x84238467586f2) (w 0xf0e16483c288e3 0x10a22cc02308b1 0x119c021446b88d6 0x10e237804288cf)) (q (w 0x119a155c4ab0555 0x131c24d4467898a 0x16263800488df 0x128224dc4c70cdd) (w 0x130c23944a18986 0x1216261848488e7 0x10a24fc4b7093d 0x12dc1554043896e))) (q (q (w 0x119624c84648557 0x120223dc49908f5 0x126424344818932 0x123e24c848e890f) (w 0x42249c4990925 0xacc0084287850e 0x12662e480108567 0x42255c5e30021)) (q (w 0x176400844b78a6a 0x13162e980108987 0x42263c5b30021 0x177c00845358b06) (w 0x145628a80108b07 0xad2008c5d70021 0x3c15a400d801a 0xa5e1408296801f)))) (q (q (q (w 0xa5a14cc2810531 0xb1414c4297858a 0xa76166829c8533 0xa1a14dc2cd0535) (w 0x139c24c4287805e 0x126628284aa856b 0x130a255c4cf096d 0x13cc26244b789f2)) (q (w 0x131627785ce8987 0x14d2263c4df098d 0x14042c144cf89ae 0x1456265851489f3) (w 0x193a008c4f70021 0x3426244f78836 0x160e1ac84068a6b 0x12e210cc25d0431))) (q (q (w 0xce402e85b388be 0x9c413780d50612 0xe8432845c98d4a 0x11241a945cf835a) (w 0x4f40b045d385be 0x17660da83e68baf 0x177e007800d09f1 0x12aa29ac00f0a69)) (q (w 0x122a2f1c00f001a 0x9ba327c00f001a 0x11e40ba466f835e 0xd541b44479817a) (w 0x1ade25082968d6b 0x1ae620883bb0869 0x1094333c4130ccd 0x3c00684ce8d77))))) (q (q (q (q (w 0x4f41ae400d8b12 0x10941198666801f 0x8c01080a4899f 0xbce19582f2814b) (w 0x10da35ec2330d25 0x9442034247848e 0x9460f0813706b2 0x1afe1418285080d)) (q (w 0x1b0616482c70865 0x10da361c47d0215 0x91a362c0d301aa 0x1b14051842501be) (w 0x8bc1374247884a 0x8c413846c78356 0x9fc17646c981ee 0xc2419c46cb8506))) (q (q (w 0x1094121869b086e 0x90e24184b502a2 0x160a212c2bb05d9 0x12b422e858383c2) (w 0x8c01080a68d9b 0x1afc0ed85808d9f 0x4de09b835c8d7f 0x92e125824908d1)) (q (w 0x19c2368c10504ed 0x50c1b346d3881a 0xd407d80a88dab 0x1b5e16e835081f7) (w 0x115a29ac5f90a69 0x9040f546d983c6 0x91e20482468483 0x4960b0812502bd)))) (q (q (q (w 0x109c21484250959 0x4fc0b0442787fa 0x1aac222413f8066 0x7aa214c33f0c8a) (w 0xcc09d46db83b6 0x1b660f086d88277 0x15b426985690ca1 0x29436586508adb)) (q (w 0x1b7e211867e8dbb 0xf8209bc359026d 0x13521f0c2c30592 0x17c1f346878d0e) (w 0x35e06b82128dc3 0x1b8e11282230a55 0x117a194c4a90651 0x12a610680fb048e))) (q (q (w 0x1b9620482330869 0x1b9e2a082270ae9 0x1ba62a282270af1 0x1bae2be82270a91) (w 0x180c37284490c15 0x9da376c2c90bfa 0x1bc60db86ef8206 0x1bce27a85d50ca1)) (q (w 0x1bd627d85db0ca1 0x1bde28185e10ca1 0x19442e4828105e9 0x138417a84548df3) (w 0x10dc04e86f9004e 0x1bdc204823304e2 0xb9c37986f50892 0x1b2437686f10dba))))))) (q (q (q (q (q (q (w 0xc6c15e83170746 0x83421186c7085a 0xb8404086cc88ab 0x2a421b80330672) (w 0x1b7408582450146 0x120410682470812 0x20624d84b5095a 0xb8c20383550485)) (q (w 0x57c09f845703c6 0xd4054805d024a 0xd612380810082 0x129c24d8409041a) (w 0x84406c80bc8103 0x784203812f042e 0x1cc03c82e708ba 0xe8c256847b0102))) (q (q (w 0x16fc22485c70812 0xc9418d82bd062e 0x16dc2d884dd085a 0x20621184550b86) (w 0x18ac01ac4090069 0x189c24d84a70896 0x1b2c052826b0bfa 0xd425340d9841a)) (q (w 0x113430186310936 0x29436580d9089e 0x152201ac26b041a 0x944052c409044a) (w 0x189c256844d08ba 0x36627d85db0c06 0x294256825108b9 0x112c27a85fd0baa)))) (q (q (q (w 0x1cc03c80d9089e 0x5c410b4035806a 0xe8c01a40a583c2 0xc9418d82bd062e) (w 0xd621180810c76 0x108c040c3a30859 0x102411986a481b3 0xc2430884490c32)) (q (w 0xaf406c84ad062a 0x1b24378842d08be 0x13b421185bb0d8e 0x36610685f70b9a) (w 0x42e05480370bd1 0x49619082250a79 0x185406c844f0c22 0x194201ac6df006a))) (q (q (w 0x9bc1c986c5036e 0x102411986e504e2 0x1b7c29184490a4e 0xc6c15e83170a42) (w 0x144c21186c7085a 0x144410485190992 0x113c1d4852281b3 0x108c216831b0a42)) (q (w 0xd601a851d01b2 0xc8c07b81990ca1 0x9dc137841f0842 0x6e41f186f1085a) (w 0x8342cf859909b2 0x169a06cc5970a1e 0x19cc2d7831b0892 0xd42d180d90b56))))) (q (q (q (q (w 0x6ac11d826e81b3 0x3dc11e8270825f 0x11242d7812f0ca2 0x136418d83170b4e) (w 0x16ac378859f0b32 0x8341d483a3075e 0xd42cb850f0b46 0xc6c2d340d981b2)) (q (w 0x169a121c44f02e3 0x19cc2d7831b089a 0x90c2d542458752 0xd42d180d9048a) (w 0x36613680a8806b 0x1942121c3cb0851 0x15b2122c4cd0a66 0x91e19183170746))) (q (q (w 0x89c29c83a30489 0x1bc436386c9048e 0xc8c18b8325041a 0x129c1ac8456848f) (w 0x14c4113856684a3 0xec4192863b048e 0xf2421f42478c76 0x76c04182408673)) (q (w 0x8fe0ed823e8107 0x84a120c18f0785 0xec43714359819e 0x63c0ae43c38c76) (w 0xc941e14455832e 0x78c17184068787 0x91e1e1824685c7 0x183c2c582430c25)))) (q (q (q (w 0x1034207840b0c32 0x90e27785f90812 0x115c01980d9027d 0x5d410a821703c6) (w 0x6c00c835e8067 0x85c20181e300f6 0x90c2c181750066 0xc54185830f0c22)) (q (w 0xe8c1d886510632 0xaf42e6820d0846 0x10c246846b08e6 0x108c21684ed0bee) (w 0x185436486f10d8e 0xd436f820d0b76 0xc64361401b848e 0x1734276810b0ca2))) (q (q (w 0xce11f80830bee 0x32c22b813502f9 0x69c10b813b0176 0x71c129407b82de) (w 0x12a422f8619019a 0x17dc27785f909da 0x1b6205dc20d01f6 0x2ec0d3807b0276)) (q (w 0xcc25684a70b16 0xaf407d8319074e 0x894111853d0ae2 0x108c09286110486) (w 0x9ac2fb85cd09da 0xce31d820d0c2a 0xe9c25680a508b9 0x1d403883190192)))))) (q (q (q (q (q (w 0x88c29e8571057a 0x108c31d8033044a 0x1b7c2fb85cd09da 0x6e01a82470036) (w 0xce118835904e1 0x147c21480950cbd 0x132c0fe807d0da6 0x8b428640718a36)) (q (w 0x149c19d814300e2 0x15c115823302be 0x1540db827704de 0x82436384c90ca2) (w 0x144c24d84b50a42 0x33c10a40718a32 0x19bc13881e102ea 0x123c03882310066))) (q (q (w 0x1b1c28c8513095a 0x1b7c29183a30412 0xc8c18b831b085a 0x1c628e85110846) (w 0x147419282250a0d 0x6e01a801b00e2 0x3a01ac3250a5d 0xec42b2407186ae)) (q (w 0x10b4192852f044e 0x60203ac01b0b46 0xfc328807b8326 0x9dc137813b01ee) (w 0x89c2318565035e 0xc94191852f08a6 0x1bc42cf859909b2 0x107c210842b041a)))) (q (q (q (w 0x143c2d1859700ea 0x89401a40758036 0xe3400d85a300ea 0x1d62fe86f28037) (w 0xe5405e847b0959 0x1a4052c2110426 0xec400740bb8426 0x32e112852e8193)) (q (w 0x336224825d0cc9 0x160ee81df0009 0x33e09e81b10d05 0x19f2038c3a500e1) (w 0x7440fa81f702b2 0x3ee1ff843481b3 0x5e2085c1d50389 0x9c2098c19b0262))) (q (q (w 0x4ee11b813581f2 0xf8a09fc2950b39 0x10041b2415f8756 0x5d617082f082df) (w 0x10e20bec15703f1 0xdd20cdc1f50456 0xcc424b41a78796 0x107c21641c5865e)) (q (w 0x6b42e78651038f 0x71e1d081c683bb 0xd6a0f1c0e303ed 0x41c13b41fd87f6) (w 0x41c3284215836e 0x9dc09d8235042f 0xc5c328423f84de 0x91e1d483e28487))))) (q (q (q (q (w 0x126a198c40505e9 0x10b21acc315063e 0x6f41afc41f074e 0xc5418f81dd095a) (w 0x8dc22f84670922 0x72c1f64375846a 0x10fc0788440872b 0x112421f43a18796)) (q (w 0x7f421643a5867e 0x16402d83e683fb 0x16b41c5859c80b7 0x63c0c583668787) (w 0x2d4071810a8807 0x38e0ab816b0172 0x7ea214c08d016d 0xd5c12841fb811a))) (q (q (w 0xbb4200835a84a3 0x20620f808086af 0x115e2048239086d 0xcbc1b283fb0865) (w 0x19fa239c2950826 0x14ec2f1447b883a 0x123605786608903 0x262247c33d0885)) (q (w 0xddc1b3409981ce 0xccc21b40e786aa 0x92e20a824b08d2 0x12b2199c3cf0881) (w 0x104c07343778926 0x6d42b840e78776 0x50c0cd44138b76 0x39e19780e70776)))) (q (q (q (w 0x1ae20cdc32d0431 0xf0421a4491883a 0x53a1e0c4110476 0x12141b584938256) (w 0x11ac1d183bf0732 0xd54208841d0ca2 0x266036809886d7 0x7d21ccc3ad0ce5)) (q (w 0x7e2131c15504c6 0x1102016c02b005a 0x1074219441184ba 0x12a607882fe8867) (w 0x13be0fc80ed03e9 0xa54286c37b0d69 0xa24146863c8a37 0x148e04982fe8a3f))) (q (q (w 0x55c1b883e902c9 0xdfc1dd847286e3 0x55412c81f486ff 0xa6e017829a8777) (w 0xf920b7c16f05e9 0xd7202fc05f00ba 0xa721aec35506f6 0x18242ef429d805e)) (q (w 0xfa62d0864e87cb 0x1bc21bdc37b0d21 0x9940f14473840e 0x39601680e483c7) (w 0x1bd2122c5390489 0x182c37b42658c06 0x2e005864c8a4f 0x7120b7c41702dd)))))))) (q (q (q (q (q (q (q (w 0x9fc28f41c5858e 0x7760dd81dc8a3f 0x146a005c0090015 0xe3c2eb451b882e) (w 0x11f623e81088a77 0x7d4099819d04d1 0x11d4044413389de 0x10c25f408988da)) (q (w 0xe2c14583568087 0x11b611586a4833b 0x18ba23ac29d05fd 0x15b631986290892) (w 0x18ba2c1c41d0ccd 0xfe40f345b18752 0xc6c31541e783de 0x14a1fcc61903df))) (q (q (w 0xdb21ddc4ef0776 0xb3630082d1059a 0x17e41cf837b0bcd 0x6cc23442cd859a) (w 0x9ba1b6c49b0352 0x82c32545b78416 0x175e0d986508b9f 0x10741f484470c19)) (q (w 0xb3c15682d10846 0xd82167c2af0562 0x3cc1a844478516 0x17fc18d85f886a3) (w 0x72c32e856e8bbf 0xb2c166860507de 0x8841f445e385a2 0x9bc19282330902)))) (q (q (q (w 0x69415782b1055a 0x1440ec84490c1a 0x155c104804b07de 0x18141f5844f0b72) (w 0x178c16882cb059a 0x177c224860d0bf2 0xb3430283eb0c12 0x1292025c2d10596)) (q (w 0x1f417b4051852a 0xab61d6842c83b3 0x12a157c1b904dd 0x15ba158c2cf0cfe) (w 0x86c11185a10d12 0xa5417842cb8096 0x6b415d8650859b 0x9c40fe80d10376))) (q (q (w 0x8041c281eb04de 0x16242e584e90582 0xb3e02583a90562 0x77432886e104ed) (w 0xb3c15d8235046e 0xfec20f842106b6 0x103c100842d07fe 0x172c27482c1070a)) (q (w 0xac42c4804b0752 0xb2c2dc404b8c12 0x8b4137404b8096 0x19c0b542b18402) (w 0xc5424d406580ca 0x436025810c80cf 0x392029c04b00a5 0x12c0e040e58096))))) (q (q (q (q (w 0x706025824e82d7 0x19aa127c04b04a9 0x12c35542558096 0x74602581d08583) (w 0x362085c04b0215 0x12c07140d98096 0x70e02581c281c7 0x163a025c04b0775)) (q (w 0x7ca165c6250832 0x19fa0f9c1430456 0xf3c02942cf87ee 0x6e60dc827685a3) (w 0x17c21ddc3cb0749 0x18b21f5c3850716 0x18721f7c621082e 0xfbe1f7840b081a))) (q (q (w 0x9021fbc25d0cd1 0x23402942418726 0xb040fa81f702b2 0x54c0b44481805a) (w 0xb416081c082d3 0x14c16086b089d3 0x8d40d6826e8aaf 0x16261a1843e8adf)) (q (w 0x43e08e810f00a5 0x4ca2d0c08d0cc5 0x35c05d413382ae 0x2b408980e48177) (w 0x35e18d8628815b 0x12340fc45b98c2e 0x11c01e448d82ae 0x7dc058815904d2)))) (q (q (q (w 0x133c2b2403d83f2 0x6bc0ae41598ae6 0x9c35484f084d3 0x8f409a45cb8046) (w 0xf610f803c826b 0x183a0acc65d02b1 0xf22c1c5830636 0xf618180ad011e)) (q (w 0x14f22efc3210a51 0x82413881010636 0x23c0fb822b0bbe 0x150419286108bbf) (w 0xf42dc85df0bc7 0x8240d782768b73 0x16e62dc83028bbf 0x16fc01e83210a61))) (q (q (w 0x68c1b7403d8b72 0xf6246803c8b73 0x1236011802705ed 0x177a02bc05708f9) (w 0xbc210bc35f042e 0xa0414185d1065e 0x9c40db847c8507 0xd2413845df84de)) (q (w 0x7dc11586a50693 0xc6c104860f011e 0x19422f3c31b0c2e 0xefc18f8315042a) (w 0x82430985f70866 0xa0c246812f026a 0x185c19782ef0412 0x85601e831b0bce)))))) (q (q (q (q (q (w 0x854219c31b0ab1 0x8ac09785c8842b 0x17f430d808f03ee 0x8542ae820909ea) (w 0x179c17783028bcf 0x16fa10ac2150c52 0x8542dd82150636 0x4040d786ea842b)) (q (w 0x7dc115827104de 0x171c3158209011e 0x18cc18182150ac2 0x12a40294101842a) (w 0x2b40d080b10076 0x23c01681f703f2 0xec08980b0815b 0x10dc0f983688227))) (q (q (w 0x68617883fd0802 0x7dc14e869d08d9 0x5620f9c303007a 0x14fa0acc21f044e) (w 0xc0a10ac60f063a 0x15220f9c1f3011e 0x186414e80ad063a 0x12ec1e240ad8c56)) (q (w 0x404056830285e3 0xbf201ec1f3007a 0x392056c08f053a 0x23c05a80b300c6) (w 0x40618d861680c7 0x7ce1aa837d0191 0x15c217ec21f0a7d 0xc5418f8221042e)))) (q (q (q (w 0x4bc09a853d0bee 0x1234141831b0412 0xc8403182fd065e 0x8cc2d14135807a) (w 0xf4031831b0b06 0x184a09ac433026a 0x4d408042178636 0x40418d85ba8203)) (q (w 0x31432e86e68203 0x4d61928540818b 0x3160808611018a 0x322080c1d90341) (w 0x14a42a1852b06aa 0x76626785ac8343 0xa0e17b82950bd1 0x4061c082950201))) (q (q (w 0x852141c6710505 0x394214421582b2 0xbde08581d5011a 0x5b205ac08b0169) (w 0x40431742f785ee 0x17c21bfc32f06fe 0x85410b837f01ce 0xa74347802d05ee)) (q (w 0x42073c03d018a 0xa54354807d0cb2 0x189430885ed0c36 0x31405a868f01ce) (w 0x14da073c29d007a 0xa6c1b94217863a 0x39c1bfc06305ef 0x14da073c0c5007a))))) (q (q (q (q (w 0xcbc080831d02b2 0x12c35d85a882b3 0x8ac0ac84b702a6 0x4042f441598382) (w 0x56619781590c26 0x76427c81530095 0xec014821502b2 0x186c1bc805082a7)) (q (w 0x18a431286110bda 0xa74347803102a6 0x14601e80c501ce 0x14404580e50165) (w 0x314073803b007a 0x13bc2dc805280a3 0xec02881570382 0x14606280e70052))) (q (q (w 0x16f419781010b69 0x17042e285bf015a 0xf41bf803d00a2 0x1460f7803d818a) (w 0x1862056c1b504ed 0x11a201ec03d00a2 0x9a2028c35f06b2 0x8cc2bf40c58292)) (q (w 0x89c2b840e58472 0x8c01281e681cf 0x6dc07f82748203 0x3ee07d81e882a7) (w 0x1aca0acc18b031e 0xd2422b41c18292 0x10e20ecc41d0472 0x17620f7c2c9058e)))) (q (q (q (w 0x8561c383ab05aa 0x7620d2c1a504dd 0xf42c586170402 0x9c20ecc31b0b76) (w 0x11f2134c5470402 0x9c402e818f0d8a 0x26c19284350cf2 0x107411c84f50bfa)) (q (w 0x163c31486110402 0xfe40ec85bf007a 0xd7c2eb823e807b 0x8fa0ecc2010276) (w 0x175a09dc13b06da 0x6541b3423f86be 0xcbe0d7853a84eb 0x4d2011c0230111))) (q (q (w 0x89c09a4089843e 0xd6608184688693 0xdb6290820b0c51 0x22611980890b4d) (w 0x1b241bfc1a9047d 0x169c191831704de 0x13d42fe8135043e 0x2241a485750baa)) (q (w 0x10bc01e852106da 0x142a044c31b04d6 0x14aa09ac50f043a 0xd2610e821f064a) (w 0xd242b282270069 0xc9428340358466 0xfe6192854686db 0xdec29b44018412))))))) (q (q (q (q (q (q (w 0x55c1d885430853 0x1004192852903ea 0x10061158035043e 0xec42d4837b0b39) (w 0x8242a781f502ae 0xd411984010b5a 0x87c29440358456 0x14b2219c54f0803)) (q (w 0x39410f8439864a 0xdb201ac0350472 0xdb632e850b044e 0x126a166c2e10599) (w 0xc0435744578646 0x151c113857a88db 0x152c1138528891b 0x197424684a98412))) (q (q (w 0x197424644b7864a 0x10ec1b5448d864a 0xa5419a8337075e 0x14cc29f828b06f6) (w 0x1974113857286d7 0x2c401884a48977 0xb8414a82f500fa 0x172c1b581170976)) (q (w 0xf04192832b08da 0x12341c081ef0d4a 0xdb40f280350112 0xa7425b815b083a) (w 0x89c2b5403586c6 0xc94236c5370cba 0xc040314035806a 0xc9432e84a8894b)))) (q (q (q (w 0x197411385768953 0xdcc25bc3250a86 0x12a404484a50536 0xd61b68035091a) (w 0x57a1b6c69f0a19 0xec05c415f836a 0x161410085f28173 0x158c11384388953)) (q (w 0x80424644398cba 0xbda01ac0350872 0x82c24642f78602 0x2fc03744cf806a) (w 0x3542ef40918122 0xd6a05fc12f04e2 0x9ba277c27f050a 0x34423e44f987b6))) (q (q (w 0x35606a847c81a3 0x9421acc0f706b1 0xd5c1ad807300f2 0xdb21abc28b070e) (w 0x90a1b6c2950d46 0x8402b424388e6 0xe601c80a68043 0x1ba202bc0bf086d)) (q (w 0x2fe23d83250cba 0x107421a84f90859 0x11ce0ee86ee886f 0x18da23ec2270ac9) (w 0x9c419b818f047e 0x133c352843504de 0x8fe18b8323083a 0x8fc137818f0b91))))) (q (q (q (q (w 0x10d42678089068e 0x3fc13b423f883a 0xac04a805289f3 0xb3620b82cc812b) (w 0x12a0e0c37d0381 0xa14128404b805a 0xa0e20b828284a3 0x6e20e0c4190381)) (q (w 0xe2c22341b98412 0x9bc02e80d4850b 0x51407d40d584e2 0xf5c05f40fb877a) (w 0xd5e1918356828b 0x87c2a3437d8752 0x1302223c325077b 0x884285450d890e))) (q (q (w 0x15c119850f03e6 0x13240448347099e 0x107419285070a32 0x8cc09a450f8812) (w 0x514216823f0762 0x1464264848d0812 0x1234287841d0a26 0x87410f81a0826b)) (q (w 0x9c01283688343 0x56c1b181a0804b 0x11f2013c3250706 0x15c119852f0192) (w 0x6863608355004a 0x68223ec23300ad 0xe0c0448347004e 0x10741928409099e)))) (q (q (q (w 0x14fc1b582cc804f 0xdae119823e8343 0xa5406a84310d31 0x172c0d084bb059a) (w 0x133c36083c108da 0xde42048089068e 0x22420e8325094a 0x123409a80270812)) (q (w 0x4d610e852a804f 0x686192821f0cba 0x1b042b284d308f9 0x133423e852e8863) (w 0x10c4113841d0d82 0x68420e84090cba 0xc940448347099e 0xec02544318812))) (q (q (w 0x100417b815701c6 0xdac21940e3805a 0x1b040a284d10aa6 0xa1a17bc41d0812) (w 0x5f409983730116 0x4ce135842f05ee 0x292143c48d0c2d 0xf0424942f7857a)) (q (w 0x13e21b5c2110a36 0xcc434d4373836e 0x18e40294331810a 0xecc1d384ac8803) (w 0xaf41848240874f 0x25c18942418ce6 0xdc197409785fe 0x4d610f8134806f)))))) (q (q (q (q (q (w 0x7ac0a6814b08b1 0xbf42d2414d83d2 0x16a434b854e85fb 0x8ac01384310692) (w 0xcbe14382390466 0xcbc2d1821d0ae1 0x14b2197c65d0466 0x3942b183250442)) (q (w 0x8e432e832f0b16 0xcbe21882868473 0x9ac01e80890a39 0xf61438409085e) (w 0x1452044c0e3096d 0x15c11f40e3800e 0xa1c2048035028a 0x8e401e8347083a))) (q (q (w 0xc9428c85130992 0xcbc04480be80af 0x15c0f2803d004e 0x4cc25b4089864a) (w 0x7941978027050e 0x2fe0c780d4804f 0xc9402b8089004d 0x56431a40278872)) (q (w 0x9bc13880ff01ea 0xa1c0f781010812 0x10d405f826e80af 0x102408081ef0d4a) (w 0x102401a841d050e 0xf41928347050e 0x1942013c0270472 0x4bc18c83af01ea)))) (q (q (q (w 0x1074216808104e2 0x8e4143820902a6 0x9c2e684ed0bee 0x146c0f0814e806b) (w 0xe52044c3c106d6 0x15402540bf86e2 0x22422f81430b46 0x2fc30983c10a36)) (q (w 0x13b42fb85e90536 0xee430785590b16 0x121c1438409086a 0xcdc1cf83af095a) (w 0x1a9433980810632 0x183c23d86150097 0x1024100858b094a 0x107414385cd0bee))) (q (q (w 0xa1c20484368113 0xa1c204804a817f 0x185420e85cd0bee 0x162c252860f017e) (w 0x15c404480bf00ae 0x8e401e80350cba 0x39a01ac0270a3a 0x9c01a853d0cba)) (q (w 0xd6270849a804f 0x8f418b80810db9 0x9dc05480590476 0xf6143820b0646) (w 0x912025c41d0d81 0x195c2d44057843e 0x153c22e81290d2e 0x94412184ad080e))))) (q (q (q (q (w 0x1e417582e70102 0x8ac204804b00e6 0x166426c823b047a 0x3941918317083a) (w 0x1e60d08233050e 0xf408180810ca1 0x8f4204804b00f2 0xc5c2cc84d90476)) (q (w 0x68411982870646 0x6f42708376807b 0xe4c00d865d0c6a 0x10d418b8323031e) (w 0x51404d841d0ce6 0x9bc02e81a10096 0xf413880f701e6 0xf614384090416))) (q (q (w 0x1942025c4490cd1 0x17618b80810646 0x174203cc18d04ed 0xdfc13284f70096) (w 0xc8c03a833b0a4e 0x12e40da803d0636 0xc5c1af81b308be 0x1d611582370d9e)) (q (w 0x93424b80350929 0x15140258540806b 0x83c10f82fd0a92 0x384369831b0097) (w 0x8ac191803501ba 0x1d41af8317041e 0xd2401e81b50366 0xd61de807904ee)))) (q (q (q (w 0x1aa425a828108ad 0x19a431040758676 0x126a044c56d00f3 0xcec35484b50502) (w 0xf411b84f7010a 0xd619280348153 0x2fe10581ff0b29 0x1102072c39d0261)) (q (w 0x82c22340e7865a 0x5c01f4035806a 0x118c00bc18102fe 0xc5c1af832308a6) (w 0xd407e83bc807f 0xd7c191805681ff 0x3dc07e8235062e 0x5a02bc0350206))) (q (q (w 0x5e25684650762 0xeb424b8193007d 0x87c0258533099a 0x83c115803d00ae) (w 0x41408180f701fa 0x5a01fc03504da 0x125c0c9821f0a66 0xc5c1af83230152)) (q (w 0xfc177840d0b96 0x3dc07e820f007a 0xd413681050206 0xd407e813501fe) (w 0xd618880ea802f 0x14e201fc40d02e9 0x5e00b821f064a 0xd1c17782ad0111))))))))) (q (q (q (q (q (q (q (q (w 0xc141a9404b8af6 0xf2408683e505ba 0x18bc220848f079e 0xab41a385010ada) (w 0xf404d857b0096 0x35c2d682270846 0x12e00b822b07f2 0x12e025803d0c65)) (q (w 0x77432881030cd9 0x91a02bc317038e 0xc8c02b40898786 0x8dc2cc859f09b2) (w 0x16ac2bf8017046a 0x11cc3284057802e 0xc5c0e383230153 0x13542c980eb8416))) (q (q (w 0x8c411685870b02 0x19a42248057045e 0x110a07fc04b0456 0x15c27b832b0892) (w 0x5c115857f0b4a 0x194202bc04b01fe 0x82c1af837f0dde 0x4a411385628253)) (q (w 0x1afc2c3852d0646 0x8c41168325062e 0x172c02b8423045e 0x15e02580ff05d2) (w 0x3fe02b801702e1 0x3fc116831b0b1d 0xd04168405780ae 0x3fe22484430882)))) (q (q (q (w 0x16642cf84d901d5 0x125c02a80ff0b56 0xf435681e50096 0x167c26c80570456) (w 0x24c245412f802e 0x6e42a784b303ee 0x169433484490b56 0x34c06e80e10da6)) (q (w 0x15c02580170456 0xfc09f85a88127 0x11042d2832b0796 0x37622486690886) (w 0x63406e80890b55 0x5c049812f0332 0x5c0b8822b0096 0xb7c22486488113))) (q (q (w 0xb140ba85fa8127 0x38618285d281bb 0xe7c049827701e6 0x112407f8669085a) (w 0x108c356820b0136 0x176c1bf86e88127 0xe2098c317025f 0x9fc2308023054a)) (q (w 0x119c14080010006 0x3ac0dc83dd07be 0x79410581310376 0x19fc301400185de) (w 0x10b419186cf0002 0x24c211820b064a 0x1a5c0dc855a8003 0xe20683ef0c3e))))) (q (q (q (q (w 0x19fc18b8603025d 0xc2e583250646 0x9dc04984230002 0xe9c37440018416) (w 0x176c22f8317085a 0x108c33f860309f6 0x408180fd0126 0x13d409486e68003)) (q (w 0xc6c19185fd0baa 0x8c40008325062e 0x8ac02b8089045e 0x89c2be40018096) (w 0x152419181290007 0x182c2818325062e 0x8bc118803d0bc2 0xf402580010b5e))) (q (q (w 0x4343224001802e 0x108420f80a8802f 0xe616380dc8047 0x12e1c4813d02b9) (w 0x9da02bc32b09ed 0xf4a044c1030376 0x11c2049c39d033e 0xdfa02cc059035e)) (q (w 0x9bc054c323062e 0xc8c18b81dc81bb 0xd7c0d482648253 0x4be18b81b50646) (w 0x191a098c1b504dd 0xc4c1f441338002 0xcfc21f83c90dae 0x3a431f84da827f)))) (q (q (q (w 0xe9409f86690346 0x3dc09485ab0892 0x169c138826f01e6 0x166426c859f0266) (w 0x4fe000826b0b4a 0xc5c21682bd0175 0x163417481db03d6 0x19a42fd85d10c42)) (q (w 0x11e205dc4230002 0xc4c1f2415382f6 0x99c08680e90dae 0x5661d283c90346) (w 0x109c109830f0179 0x40c1ac845f08ee 0x9bc03f809d0316 0x7ac0f4808304e2))) (q (q (w 0x2f60ed840f0002 0x64409582a902a5 0x9bc18b842d00fe 0x20c1098211017a) (w 0x1afc08081eb03d2 0x108c00081db081e 0x9bc07b812880ff 0x62c2d9408384e2)) (q (w 0x13dc0f382c50676 0xbbc2e580850662 0x4a6182834e8203 0x2ea070c0e100a5) (w 0x191c314803d0ada 0x14040ac40bb8002 0x9ac31080bb067e 0x1a242b6862f0a8e)))))) (q (q (q (q (q (w 0x16b43238629007a 0x15ec0ed869b0002 0x165410f82270b5a 0xbf205dc0010a8e) (w 0x17ec2e8858d017a 0xc4c00640bd89e2 0x99c08680e90dae 0x1fc1e483cf09ae)) (q (w 0xcfc135813f074a 0x4c42d5400d8cd2 0x4c42c9410d8aca 0x4086807f0ac6) (w 0x36224800c821b 0x4cc2c7807f0b4d 0x43400680bc8257 0x3610f812b044e))) (q (q (w 0x16042c380a90ac5 0xc5c07b81030202 0x10342e5827104de 0xf4113800d05de) (w 0x4d2006c1330002 0x1fc07b852f01ba 0x14cc266853904d2 0x2ec000800d0a5a)) (q (w 0x40c0548634801b 0x4138826f01ee 0x2ee04286da8153 0x2ea05ec25d03e9) (w 0x6b407540bb8836 0x17cc2f284e50be2 0x413880f704de 0x20e000808281d7)))) (q (q (q (w 0x38204bc343012d 0x38628081290682 0x3f4086c00104e1 0x3fe16080fe8257) (w 0xfca0a9c37b0be5 0x1961e5810b00ca 0x9a20acc1330c49 0x5c16f852d06a2)) (q (w 0xbfc01580ed00a6 0xf3c19f8449053a 0x3b622483a50cd2 0xde413784030151) (w 0x17f427a82cb06aa 0x56400086290baa 0x27c15340a98266 0xe2c145810d03ce))) (q (q (w 0x27e00086290b1e 0x41dd812b01d9 0x17b40a1809e81db 0xf2c350836f0526) (w 0x4cc0ad80ed0152 0x6ac137409f87ae 0x43407b810300ba 0x15742ea85fd09ea)) (q (w 0x4cc000809f01da 0x16c40a9862c813f 0x13bc34380828153 0xea416783ff07c2) (w 0xc5c1ab40ed8cfe 0x17742d8862f0be6 0x4fa0a9c4ff0c0e 0x164c2bc807f0442))))) (q (q (q (q (w 0x9bc097812b0a8a 0x4138810301ee 0xbbc0a983eb01da 0x140400b407f813e) (w 0x4340798644813f 0xe941e7833f012a 0xcfc1dd84750892 0x191c314407f80fe)) (q (w 0x3b603f80958002 0x40c137840300b9 0xd541bc810d01ee 0xa92097c0010816) (w 0x1284257829905b6 0x20408184a708a6 0xe2c18b832304e2 0x4fe09980010516))) (q (q (w 0x17f427a812f0bda 0x1fc07681330baa 0x19fa03fc2ef07ae 0x3b61c3835b07f6) (w 0x16c431785f30516 0x4ba0acc07f02a7 0xd5401285db0c06 0x7720b8c40b06f2)) (q (w 0xea419183e109de 0x94137831702e2 0xd541bc810d01ee 0x17c20b8c0010816) (w 0x5d62ed8603027e 0x13bc1ad828b01d5 0x5d433f83a907f6 0xbbc0ac817107d6)))) (q (q (q (w 0x954199407f80fe 0x27c12a40eb80a6 0x112421f8443079e 0x151c2d680570a02) (w 0x188400083250176 0x194c2f9405780fe 0x38205dc07f0c42 0x26c08c80490892)) (q (w 0x140402b859501fe 0x2ec03b854700fe 0x15e0548049812a 0x25634b82af0abd) (w 0x25412e86df0b59 0x18bc1928057001a 0x17aa006c0490002 0x20c0978049827e))) (q (q (w 0x15e006807f0ba2 0x11241e583a10801 0x6ac2c985910a9a 0x174041812f030e) (w 0x15c08084d70b02 0xe42e5826f062e 0xf408680f70206 0x1fc17481330002)) (q (w 0x62c1374057801a 0x3dc081805d03ce 0x13d42c78085021a 0x430d85d50bfa) (w 0x15e03f80570266 0x13c409783d70091 0x1fc2e8800d0bf6 0x124041861e8093))))))) (q (q (q (q (q (q (w 0x1fc27885fb0ba2 0x20e19581288093 0x194c09786b7094d 0xfc04e8281084a) (w 0xc5c04080830da6 0x43407980390b96 0x112420682e10136 0x20e006804900fe)) (q (w 0x9bc0d584a30ab9 0x40c312805d0796 0x13d4086812f01ee 0x404185d50bfa) (w 0x15e006813300ae 0x12d414b833b007d 0x1b2c253849b0942 0xfe17084250ca6))) (q (q (w 0xfc04e80750da5 0x3dc01c83170102 0x4cc01e8171021a 0x1fc0248057081a) (w 0x112403c400d801a 0x58c01880a08073 0x7c42a380fd00ee 0xeec23a809f00fa)) (q (w 0x98c01c8621067e 0xb407f81d50892 0xdb42f940318abe 0x19201cc2e1082e) (w 0xc401c862d02ae 0xb422480ff008e 0x2fc103820b0abe 0xc6006820b01ae)))) (q (q (q (w 0xe610c821f0181 0xfe1de863b0b59 0x34105803102a5 0x43407b80dc801b) (w 0x178430585030002 0x1524001803d001a 0x6006803d0256 0x34000820b0c65)) (q (w 0xe30b8001807a 0x6040c1812702ed 0xeb42168023057e 0xae4194400d86be) (w 0xc604c819a8047 0x14f201ec157034d 0x166c02280170d26 0x19a4115825f04c2))) (q (q (w 0x191a00bc001067e 0x41433681b306ea 0xa541c0816e8093 0xa6c0a181a70c26) (w 0x1426081ed078a 0x4c234845f00b2 0x29c0d981a9046e 0x10bc33682710146)) (q (w 0x18542e684ed0bee 0x103c000860f010a 0xff417981288027 0x4c07983b1085a) (w 0x5c307808506be 0x162c20785710136 0x4e00086150c22 0x1b5c29a829d012d))))) (q (q (q (q (w 0x1a9c19c827101e6 0x7a43078143067e 0x168c0ed822d0d36 0x103c04d86150026) (w 0x4e00086110b16 0x361ac84890019 0x2b407b8131046a 0x12400984130d12)) (q (w 0x13b42fb826b0b16 0xc00085710b9a 0x8a408c86448027 0x98c19f855707ee) (w 0x3340bc8218802f 0x196a02bc2570132 0x1762d180598846 0x26c00b800b00ae))) (q (q (w 0x98c000857104d6 0xd0c0728038802f 0x110c22081cf03ea 0xe7c320403984ba) (w 0x108c21683ad0c2a 0x155c02380390b46 0x42b8802d04c6 0x39c10c40398026)) (q (w 0x168c3648050808f 0x6cc0fb8099008e 0x191c368822b031a 0x173427685f70136) (w 0x168a023c0010ae2 0x108c0fb84410062 0xeb4098842d0456 0x11c30880170c2a)))) (q (q (q (w 0x15c404d802d0016 0x2e00080390026 0x19b411a82370019 0x185420986890262) (w 0x9ac02486110892 0x15c42e684ed0bee 0x1ea006c0030002 0x108c1948497057e)) (q (w 0x3dc1af842d0842 0x173c05680890262 0x112430a8413075a 0x17dc217826b068e) (w 0xc2b885cd09da 0x1312001c001001a 0x17412e81cf0966 0x71414140138002))) (q (q (w 0x11a41d98066802f 0x5c21186c9085a 0x1a5c0fb861300fa 0x6cc0d486470456) (w 0x4c1af860f04ee 0x162c0018611020a 0x17342b8800b001a 0xe00085f709da)) (q (w 0x2e11a81a904dd 0x3616480430789 0x103414a838106d1 0x6240bd86348027) (w 0x10b4108803304de 0x4f42a840178846 0xe61d886848063 0x772021c1b10095)))))) (q (q (q (q (q (w 0xc64137827101ea 0x12618f84a6808f 0x9bc33983db0481 0xa1c20486a5086a) (w 0x146119804b883a 0x14c202bc49d0961 0x77427c4065843e 0x71c18c83270ca2)) (q (w 0x19c11b804680cf 0x1a12023c56f064e 0x8203ac3b1027a 0x5740b080d3032a) (w 0xd2c011402184de 0x71c21683e70842 0x31c17b4023875a 0x9c42168069061e))) (q (q (w 0x103c0f582130066 0x108c11681db0402 0x22c08984e880d3 0x1e61c6807480ef) (w 0x7f203dc001004d 0x89c2bb807f8762 0xe2c14583250a86 0x20e31686130bde)) (q (w 0x9da042c24901f5 0x14341e340218042 0x1c03d84c48113 0xb426b40958012) (w 0x4418d84c4805b 0x2c2008c009000e 0x25e08a80290056 0xcac17781290021)))) (q (q (q (w 0xb400480e309ee 0x13f41be84e68133 0x7c19a8099089e 0x13dc08d84e309d6) (w 0x12ac016809701c6 0x440038009064a 0x12642268128803f 0x38c27b832b003e)) (q (w 0xc94255811b012e 0x440168009000e 0x45c058401f85de 0x12ac014802b0022) (w 0x131c00084cb064a 0x7e0048007003e 0x137c19282250955 0x1412003c009000e))) (q (q (w 0xc0417d833f012a 0x13cc00380010996 0x44017802b003e 0x13c02680450b36) (w 0x261b1829c800f 0x20a008c3cb0105 0x55c041401f86de 0xae1e680828053)) (q (w 0x20a016c6a10105 0xe84041402f81b2 0x1360be8082808b 0x20a027c3d10105) (w 0x1a5c04140958902 0xf601e8082812f 0x24a041c6770105 0xe0c062409386c6))))) (q (q (q (q (w 0x2761d486148133 0x14a04fc13d0509 0x1c0b54053800e 0x28e003824e8143) (w 0x742053c0070581 0x1c15940a9800e 0x2ee003810a815b 0x70a017c007005d)) (q (w 0x1c08740bf800e 0x31600385568183 0x14a003c00701d5 0x7ec05f40c7811a) (w 0x2a413e40cd84f6 0x8c407a827081af 0x376008843e81b3 0x386145838f06c1))) (q (q (w 0xf2071c0110881 0x87c2f1403d8536 0x39621684230b4e 0x39205cc11d0171) (w 0x1d2072c5750762 0x15c16c40e7870a 0x178a02bc2b70522 0x1952072c0e5044e)) (q (w 0x2ae06081550156 0x3ae0e481bf00a5 0x9bc13881ab01a1 0x126040804881a3) (w 0x392079c28b0549 0x113c07240f5889a 0x3f608b80e481f7 0x39207fc44901c9)))) (q (q (q (w 0xcfc072410185ba 0x43619e80e48217 0x392087c34101c9 0xc04072411585be) (w 0x46609080e4822f 0x392088c11101c9 0x47c072411b8246 0x3961a780e4823f)) (q (w 0xc0a090c3470689 0x10540424123868e 0xe0ad8002810b 0x3ca093c4190299) (w 0xb1416185e50716 0xbe2079c6070bee 0x159a094c10b022e 0x11aa095c50b0002))) (q (q (w 0x3cc253412f81e6 0x4ce07984688263 0x126a09fc0f30959 0x3cc22d414d81e6) (w 0x55e07982aa82a7 0x2920acc0f30ca1 0x3cc12540a581e6 0x5be079851e82d7)) (q (w 0x7620b8c0f304a1 0x3cc09d417581e6 0x5de07986348277 0x49a06ac0f301a9) (w 0x3cc31e412781e6 0x19e079806682f3 0x8200bc0f3002d 0x3cc011402181e6)))))))) (q (q (q (q (q (q (q (w 0x1a607980688047 0x342023c0f3008d 0x3cc02440d181e6 0x8c0cc80668093) (w 0x9dc06983ad07c6 0xa4424e81308047 0x3ce188812080cf 0x4c61438209055d)) (q (w 0x5ee20e86b9012d 0x15620bec20b004d 0x612098c13102f6 0xf541ce839b00c2) (w 0x1244014801f02ce 0x10bc1cc857101d6 0x4c412c825b00a6 0x1244025401f8c2a))) (q (q (w 0x173400f85590412 0xfca00fc615050e 0x186087843d0176 0x14d2098c10b0885) (w 0x7b20b3c3b7076a 0x5bc0ef840700d6 0x162430c841d077e 0x59c09b835b060e)) (q (w 0x15c40e683ed073e 0x13b40e080c90772 0x80c0a483830816 0x1ae1aa86170bd2) (w 0x14a064c6a50c31 0xfc2088c1110236 0x18ec2d140a18142 0x1734034411b843a)))) (q (q (q (w 0x168c2c582230b76 0x46a0a4c617043a 0x1b540b141678752 0xd5430c84e90076) (w 0x102c1f880270772 0x5ee1c081cb0a3a 0x45427480270c31 0x5ec190817f8a3a)) (q (w 0x82410585590bd2 0x185c0a4811b073e 0x59c30a82270a7a 0x78c07780e482f7) (w 0x3140fb8053060a 0x1a4c30c822b04c6 0x168c0bf809b0d7a 0x562062c115043a))) (q (q (w 0x3be36383730102 0x13b42e680c50ab2 0xc840b386150292 0x89c29e831901b2) (w 0x8742d1817b057a 0x173407740c58236 0xaf418c80d909da 0x15640e583f481b3)) (q (w 0x8742d180c501b2 0x89c29e811b073e 0x3160bd81670c2a 0x36601481cb02c9) (w 0x8242e680510c31 0x29c02740518ab2 0x28408a81010a6a 0x10fc190810d021e))))) (q (q (q (q (w 0xe7c06c80510022 0x8742d186170236 0x46c04e80c50292 0x88c2dd82270a7a) (w 0x13c3448570809f 0xa8c02b40518c2a 0xd841f3805b002a 0xeac09e81b102c2)) (q (w 0x1b401a4057870a 0x95c22180930432 0x25c23d86190822 0x7c30c40358c2a) (w 0x156401a822b04ba 0x87c10d85bb01ce 0x168c30a804f0ae2 0x11bc0b5401f80a2))) (q (q (w 0xb5c00a83fb0522 0x3c1b082d505a6 0x15c04283e702c2 0x6c409e83850756) (w 0x127c25f400f8406 0xb4c00a83c70522 0x1154038836105aa 0x15c1f383e302c2)) (q (w 0x6c409e83850756 0x3e0078203019e 0x14f42dd8201008d 0x13b42e6821f0436) (w 0x168c00f86150b16 0x4a00ac61700a2 0xbd200fc61706aa 0xff4210816f010e)))) (q (q (q (w 0xec41ad842d0102 0xa541bc83550816 0x15c4276801f0296 0x7e30b858b009e) (w 0xd6027865d0ae1 0x84406d81730019 0x65c20283fd0426 0xd9414182f500aa)) (q (w 0x168c03e822b014e 0x50c05e81f903ea 0xd5420584ed0a36 0x11e30c829506f2) (w 0x15c2009c1430025 0x541eb804f008e 0x7e00f80350c2e 0x4c4190821f0a79))) (q (q (w 0x186421185a304ba 0x15c41d8865d085a 0xd600f860f009e 0x15c432e80030c31) (w 0x80409e8098808f 0xa240ba812880a3 0x2c216835b0842 0x26c01386190762)) (q (w 0x15c41aa84ed0b9a 0x2400f860f009e 0xde401a858b0402 0x11c28e400b8c2e) (w 0x80402885590016 0x162c30b804f0ae2 0x154093400b806a 0x76c09880a30456)))))) (q (q (q (q (q (w 0x86c32e85a30c32 0x16ec00f860f0b9a 0xec41ae81410016 0x162c30b851d040a) (w 0x4940278571006a 0x16ea023c00b0b76 0x322028c00b024a 0x102c072832b0216)) (q (w 0x45c08c827d0456 0x15640e9804700a2 0x162c00585bb00d6 0x5400f860f006a) (w 0xf2005c5e90c2e 0x186400fc04d011e 0x156428e80270b16 0xd6104820b0402))) (q (q (w 0x1562023c65b0ae1 0x108c023405180f2 0x11e027821b0b46 0x97c05d864300a5) (w 0x108c07180450b46 0xec403c8559085a 0x15c400a865d0c32 0x15e0058617009e)) (q (w 0x15c28e800300a1 0x16ec01a865d0c32 0x5430b800b008e 0x9ba001c04f0ae2) (w 0x244029400b8046 0xbc200ac08b0226 0x1fc2be4023829a 0xa2c1928549044e)))) (q (q (q (w 0x17d431986190716 0xe5c1ec800c806b 0x10ec15280df032e 0x1aa428d836506f6) (w 0xa541aa828b059a 0x11e0658596801b 0x11e023821b00c9 0x11a027c09b004d)) (q (w 0xec06b40478002 0x5b202bc1630156 0x7dc04680af017e 0x2a413d864280b7) (w 0x3340b2405b80b6 0x2e406380b280cb 0x16c03281550182 0x7c4340805280b7))) (q (q (w 0x9e40fd4065811a 0x15e02d8057017e 0x15c0aa805b00c9 0x9e4321405783ee) (w 0xad202bc0570152 0x9c2fa405b82d2 0x16c032c03b09d2 0x16e02b85b50136)) (q (w 0x2c403b8217023d 0x17d427485e90116 0x15c2da809b004e 0x16d404d806500b6) (w 0x13c311405b80ae 0x5a2027c0570b7a 0x15e02784e90076 0x2d40588123023d))))) (q (q (q (q (w 0x13a401d84c30116 0x30a027c057009e 0x3a418880f304ae 0x23c00a806f0a46) (w 0x13a00ac063022e 0x47c05b40578d1a 0x24357403b8076 0xa401d805301e2)) (q (w 0x23c08b868b02aa 0xc74014c057009e 0x12ac08980a68077 0x1314056803b0242) (w 0xbfc07880290cb2 0xa602b804f011e 0xa434a81550029 0x13200ac04f00ae))) (q (q (w 0x13c04780150012 0x5608b80628013 0xa607d811104f9 0xf42bc83a901d9) (w 0x3201dc00905de 0x134c145803b0716 0x15f42bd8009081a 0x15ac2b3807b0256)) (q (w 0x8c40d283f08077 0x4cc07f81150022 0x10b402a8579073e 0x108c36380950cfe) (w 0x15940a6840d001a 0x5409a80810ae6 0xc5c18d83250646 0xe44104856909a6)))) (q (q (q (w 0x1ec2be857b0ad6 0xec2a5812b0ace 0x5607f80e2801b 0x53a006c00d0ae1) (w 0xee1b28369032e 0x15c400683250dc5 0xc94112852a801b 0x4d40348564807b)) (q (w 0x15ec00685630ad2 0x15c401e83250ace 0xea41c281fc801b 0x1360cc8274807b) (w 0x13e28e80090ab1 0xd541c583b106b5 0x4e4242803a80ab 0xec40ba86750092))) (q (q (w 0xd94172819703e6 0x102c01282950a36 0xa2413f83550716 0x204011403b80aa) (w 0x4ca011c65d062a 0xd32024c0f9020e 0xa2401140578612 0x8e10a805504fe)) (q (w 0x160968005029d 0x18e0d782090a75 0x196186841f0299 0x101c185835f0299) (w 0x18c1b3828d000a 0x8c1b280650542 0x9402a827f0512 0x16205838b06aa))))))) (q (q (q (q (q (w 0x15c07c8107025d 0x1214243835f027e 0xa2413f8025000a 0xd540118365053e) (w 0x16205838b00aa 0x1a140ba8139029d 0x120c02480570762 0xa7c1508063000a)) (q (w 0x94011836506ce 0x9fc1aa838b0816 0x162a002c0550512 0x414137804f0402) (w 0x6a41aa804d04e6 0x154145803b000a 0x572011c40b0716 0x8c09e8209028e))) (q (q (w 0x161c580050352 0x8e039832302e1 0x12a00bc1b3002d 0x9620e83c10476) (w 0xee07f810b0889 0x16aa024c2230019 0x3410f83b10c76 0xc9430a404b844e)) (q (w 0x32025c04b0a8a 0x97404b404d843a 0x1561d8809e809f 0x3202bc2270019) (w 0x42f4400d81d6 0xec402440638a2e 0x1a3429640658852 0xb84115822d0a7e)))) (q (q (q (w 0x14cc0198407014a 0x428385470816 0x5e2019c0650a62 0xc8c29984cd0746) (w 0x6432b406b862e 0x784035828f05da 0xc8c1718033080a 0x10ac09a852f062e)) (q (w 0x661aa85470816 0x1684029800d0c85 0x804294852d04c6 0x428380190412) (w 0x14c403d85490a8e 0x3621483b100ca 0x42c115867b01c9 0x14fc07f803b022e))) (q (q (w 0x6dc06a80d10da6 0x54115826f0356 0x428384cd0636 0x3403d85490022) (w 0x5629885470a8a 0x14dc2a380550091 0x19740244015802a 0x75c08e82530a92)) (q (w 0x141c296800d005e 0x82410682030a62 0x562a28547002a 0x3ec1f6839f0ce5) (w 0x10d411580288033 0x102420e83b90056 0x14a40e9800d0032 0xc6c2a28547002a))))) (q (q (q (q (w 0x28c18d81148033 0x4422583f301c6 0x14a40e980190a92 0x460068545002a) (w 0x38c003811500c1 0x1a429780dd008a 0x7c18d852d01fe 0x151c299807b0a92)) (q (w 0x342a280150a52 0x4429880010a0e 0x14ba008c145000f 0x5600386890436) (w 0x42402083c700bd 0x55c069847f097e 0x9bc13b831b02a6 0x6d418b8323038e))) (q (q (w 0x542984019875a 0x3429980110032 0x1a240234011800e 0x1a008c011000e) (w 0x13429740198dbe 0x122008c0110032 0x13c2964015802a 0x82410085490a52)) (q (w 0x14bc00a8531028a 0x3400380110032 0xc7c09d40078a8e 0xaec1af8066801b) (w 0x1e003853c8023 0x1c409b808902a1 0xeac09e804308aa 0x661128006802b)))) (q (w 0x156200fc0fd000d 0x16402b4029864a 0xa42198029000e 0x1a2400b82b08053) (w 0xd6a00bc1db045a 0xc9c0a083fb00ce 0xd7c1d88039085a 0x2b8632)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5704785945),(1,2097236),(2,4464575989930544078893),(3,1277980),(4,100616656592982),(5,2292169802130687591892926069055494),(6,2150175605557964633023390954135558),(7,36574175385835799182647302),(8,27203930318630650386948100),(9,6161757512805328281673),(10,2555863418060517845830723990560809),(11,299601136728598796766126866438),(12,1581084),(13,837757501822672937),(15,88520954478620),(16,2109608302914427337372598842654744),(17,29924234832215053424443396),(18,571993440922304559),(19,8523358232),(20,1376296),(21,3837301109287134011421),(22,140203907399782),(24,864783491727204389),(26,2080894),(27,2693517399526719430681),(30,8121098308),(31,8053948444),(36,1581100),(37,1966192),(38,1531948),(39,1148520721598980198),(40,92367097593901),(42,544982289055326249),(43,1286188),(45,100616656592968),(46,12482936877),(49,10201137217),(58,6979690537),(60,8120541225),(63,6979878957),(65,1148550408412930150),(94,140200283398310),(112,486435493899477028),(114,1153043564894355552),(122,141304358510688),(127,141304358903904),(133,140202699579488),(139,119311441272928),(175,508967238012248109),(187,277313379838514095941922979846),(190,69827109068857),(206,544994934244581396),(322,544994934244581412),(323,1040504),(333,1753287),(445,59380540809289),(596,100060390498361),(606,92367097765928),(694,1157494381520748640),(731,544971293200875545),(814,1040429),(826,66527702081572),(829,88515048620088),(831,999537),(834,7248609316),(879,925755)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2251494,get4 s2251494 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2251494 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (w 0x1562016c02d0069 0x12f2017c5510002 0xa142da4033871a 0xf5c143856c8073) (w 0x1c19286168077 0x10e02b80068083 0x1712020c0570081 0x42c01a4037806e)) (q (w 0x11e07f8034808b 0x40c07b81770b6d 0x17342768271004a 0x11441eb85a30466) (w 0x9c1358003085e 0x9433d801a804b 0x8cc0be80270136 0x1974143804d0b46))) (q (q (w 0x3fc19080428037 0x96001801b006a 0x12c02686df0b45 0x19d400a4025804a) (w 0x824007815f027a 0xeac1c2801b09da 0x13b4005400f804a 0x172005c1b50b9a)) (q (w 0x4c0274015843e 0x108c2d1802b017a 0x242e6867f07f6 0x82c28e8015000e) (w 0xe1400582010b16 0xd4012800f0ab2 0x3fc00140098036 0x24025801b006a)))) (q (q (q (w 0xc5400e80108017 0x141d8807f0d0a 0x942e683790016 0x12c00d80350106) (w 0x107c00640058012 0xc07f842d062a 0xd42e684ed0762 0x2402580250036)) (q (w 0x144002858b0402 0x1a002c617004a 0x142dd4007843e 0x261048028800b) (w 0xe2005c0f50069 0xf42e2400d8762 0xe2403a400f8516 0x3842f940118c5e))) (q (q (w 0x157c009c13d0762 0x4401d80030082 0x16d2008c0410abe 0x340024015801e) (w 0x3600880430062 0x6e09e81af0041 0x155400ec28b00fd 0x4402180330036)) (q (w 0x36002809b001a 0x17ca000c0010a49 0x10c0068525006e 0x1422008c04300f2) (w 0x360068011005e 0x4602180130009 0x16d400880550085 0x1400680110012))))) (q (q (q (q (w 0x1544004855e8023 0x12004c00d0022 0x26004800d864a 0x4602380150095) (w 0x4e00283250085 0x7c022811701c9 0xa6c1bd802c802b 0x170c00983b1002a)) (q (w 0xc9400285b5001e 0x3e0028011000a 0x6741ad81410045 0xe2c1d88317050a) (w 0x16d42e284dd0516 0x4c0078511000a 0xc941d8803e801f 0x561c5801c8023))) (q (q (w 0xc9400b80070b39 0x542c284e50952 0x5402d400782b6 0x440078009000e) (w 0x18a003c0050026 0x4c0038001002a 0x64000c00f000a 0x2c1928002800f)) (q (w 0x12000c0070002 0x62001c0010636 0x197400180010642 0xe00680490003) (w 0x180010085 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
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
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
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
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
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
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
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
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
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
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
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
  have u92 := (R u122 (R u94 (R u90 Z1327 90) 94) 122)
  have u74 := (R u122 (R u94 (R u90 Z1333 90) 94) 122)
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u110 := (R u46 Z2329 46)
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
  have u140 := (R Z3437 u213 213)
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
  have good : Claims4 f s2251494 := ⟨⟨⟨⟨⟨(R u1 Z7 1),Z1401,(R u57 Z2926 57),Z4123⟩,⟨Z497,(R u37 (R u1 Z1672 1) 37),Z3475,Z497⟩,⟨Z774,Z2256,(R Z3934 u124 124),Z774⟩,⟨(R (R Z1100 u30 30) u150 150),Z2655,Z4036,(R (R Z1100 u30 30) u150 150)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u94 Z1534 94),(R u62 (R u57 Z3111 57) 62),(R Z4144 u124 124)⟩,⟨(R (R Z568 u44 44) u140 140),Z1822,Z3645,(R (R Z568 u44 44) u140 140)⟩,⟨Z803,(R u62 (R u46 Z2345 46) 62),Z3953,Z803⟩,⟨(R u71 Z1172 71),(R u62 Z2755 62),Z4055,(R u71 Z1172 71)⟩⟩,⟨⟨(R u7 Z305 7),Z1565,(R (R Z3259 u123 123) u125 125),(R u7 Z305 7)⟩,⟨(R Z647 u69 69),Z1958,Z3825,(R Z647 u69 69)⟩,⟨(R u50 Z883 50),Z2418,Z3973,(R u50 Z883 50)⟩,⟨Z1212,Z2824,Z4074,Z1212⟩⟩,⟨⟨(R u71 Z361 71),Z1595,Z3351,(R u71 Z361 71)⟩,⟨(R u7 Z725 7),(R u57 Z2067 57),Z3911,(R u7 Z725 7)⟩,⟨(R Z996 u148 148),(R (R (R u50 Z2567 50) u58 58) u178 178),Z3998,(R Z996 u148 148)⟩,⟨(R u57 Z1253 57),(R (R Z2880 u64 64) u184 184),Z4101,(R u57 Z1253 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1412,(R u57 Z3000 57),(R Z4127 u124 124)⟩,⟨Z519,(R u50 Z1724 50),Z3519,Z519⟩,⟨Z780,(R u46 (R u37 Z2278 37) 46),Z3940,Z780⟩,⟨(R u7 Z1132 7),(R u50 Z2660 50),Z4040,(R u7 Z1132 7)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R u94 Z1550 94) u126 126),(R u57 Z3124 57),(R Z4150 u124 124)⟩,⟨(R (R Z572 u44 44) u140 140),(R u37 Z1880 37),Z3666,(R (R Z572 u44 44) u140 140)⟩,⟨(R u1 Z819 1),(R u46 Z2351 46),Z3960,(R u1 Z819 1)⟩,⟨Z1184,(R u62 (R u50 Z2764 50) 62),Z4060,Z1184⟩⟩,⟨⟨(R u71 Z321 71),Z1571,Z3298,(R u71 Z321 71)⟩,⟨(R u46 Z659 46),(R u37 (R u7 Z1974 7) 37),Z3895,(R u46 Z659 46)⟩,⟨Z926,(R u46 Z2439 46),Z3979,Z926⟩,⟨Z1220,Z2834,(R Z4080 u100 100),Z1220⟩⟩,⟨⟨(R u1 Z398 1),Z1603,Z3384,(R u1 Z398 1)⟩,⟨(R u71 Z745 71),Z2126,Z3918,(R u71 Z745 71)⟩,⟨(R (R (R Z1020 u82 82) u92 92) u116 116),(R Z2618 u179 179),Z4003,(R (R (R Z1020 u82 82) u92 92) u116 116)⟩,⟨(R Z1363 u155 155),Z2894,(R (R Z4105 u100 100) u106 106),(R Z1363 u155 155)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z1469 u30 30) u157 157),(R u57 Z3010 57),(R Z4133 u106 106)⟩,⟨Z531,Z1734,Z3545,Z531⟩,⟨Z794,(R u101 Z2317 101),Z3945,Z794⟩,⟨(R u7 Z1141 7),Z2667,Z4045,(R u7 Z1141 7)⟩⟩,⟨⟨Z141,Z1556,Z3231,Z4164⟩,⟨(R (R Z593 u74 74) u92 92),(R u101 Z1896 101),Z3691,(R (R Z593 u74 74) u92 92)⟩,⟨(R u65 Z849 65),Z2389,Z3965,(R u65 Z849 65)⟩,⟨Z1195,(R u62 (R u50 Z2771 50) 62),Z4065,Z1195⟩⟩,⟨⟨(R u71 Z332 71),Z1585,(R (R Z3312 u124 124) u126 126),(R u71 Z332 71)⟩,⟨(R u7 Z710 7),(R u101 (R u71 Z2000 71) 101),Z3899,(R u7 Z710 7)⟩,⟨Z943,(R Z2485 u110 110),Z3984,Z943⟩,⟨Z1225,Z2843,Z4087,Z1225⟩⟩,⟨⟨Z441,(R (R (R Z1629 u30 30) u64 64) u160 160),Z3390,Z441⟩,⟨(R u71 Z751 71),(R (R Z2191 u44 44) u171 171),Z3923,(R u71 Z751 71)⟩,⟨Z1028,(R (R Z2643 u113 113) u116 116),(R Z4008 u106 106),Z1028⟩,⟨Z1384,Z2909,(R Z4110 u100 100),Z1384⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z1499 u89 89) u125 125),(R u57 Z3014 57),(R Z4139 u106 106)⟩,⟨Z541,Z1791,Z3613,Z541⟩,⟨Z799,(R u62 (R u46 Z2339 46) 62),Z3949,Z799⟩,⟨(R u7 Z1149 7),(R Z2722 u181 181),Z4051,(R u7 Z1149 7)⟩⟩,⟨⟨Z164,Z1560,(R (R Z3235 u64 64) u191 191),Z164⟩,⟨(R (R Z598 u74 74) u92 92),(R u46 (R u37 Z1907 37) 46),Z3757,(R (R Z598 u74 74) u92 92)⟩,⟨(R u50 Z871 50),Z2404,Z3969,(R u50 Z871 50)⟩,⟨Z1200,Z2806,Z4069,Z1200⟩⟩,⟨⟨(R u7 Z340 7),Z1590,Z3322,(R u7 Z340 7)⟩,⟨(R u7 Z719 7),Z2033,Z3907,(R u7 Z719 7)⟩,⟨Z961,(R u57 (R u50 Z2497 50) 57),(R Z3990 u106 106),Z961⟩,⟨Z1229,Z2862,Z4094,Z1229⟩⟩,⟨⟨Z455,(R u94 Z1634 94),Z3446,Z455⟩,⟨Z768,(R (R Z2217 u105 105) u123 123),Z3930,Z768⟩,⟨(R Z1072 u69 69),(R u50 Z2649 50),Z4013,(R Z1072 u69 69)⟩,⟨(R (R (R Z1391 u89 89) u92 92) u123 123),(R u57 Z2922 57),(R Z4115 u106 106),(R (R (R Z1391 u89 89) u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1403,(R u57 Z2927 57),Z4124⟩,⟨Z499,(R u37 (R u1 Z1677 1) 37),Z3500,Z499⟩,⟨Z775,(R (R (R Z2270 u100 100) u106 106) u124 124),Z3937,Z775⟩,⟨(R (R Z1102 u30 30) u150 150),Z2656,Z4037,(R (R Z1102 u30 30) u150 150)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u94 (R u90 Z1537 90) 94),(R u62 (R u57 Z3112 57) 62),Z4146⟩,⟨(R (R Z569 u44 44) u140 140),Z1831,Z3661,(R (R Z569 u44 44) u140 140)⟩,⟨Z804,(R u62 (R u46 Z2346 46) 62),Z3956,Z804⟩,⟨(R u71 Z1175 71),(R u62 (R u50 Z2758 50) 62),(R Z4056 u106 106),(R u71 Z1175 71)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1566,(R (R Z3260 u123 123) u125 125),(R u7 (R Z317 u5 5) 7)⟩,⟨(R Z649 u69 69),(R u37 (R u7 Z1962 7) 37),Z3854,(R Z649 u69 69)⟩,⟨Z917,Z2420,Z3975,Z917⟩,⟨Z1213,Z2829,Z4075,Z1213⟩⟩,⟨⟨(R u71 Z365 71),Z1597,Z3372,(R u71 Z365 71)⟩,⟨(R u71 Z736 71),(R u57 Z2074 57),Z3913,(R u71 Z736 71)⟩,⟨(R (R Z1017 u82 82) u92 92),Z2594,Z4000,(R (R Z1017 u82 82) u92 92)⟩,⟨(R u57 Z1254 57),(R (R Z2881 u64 64) u184 184),Z4102,(R u57 Z1254 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1413,(R u57 Z3001 57),Z4130⟩,⟨Z522,(R u50 Z1726 50),Z3522,Z522⟩,⟨Z782,(R u46 (R u37 Z2281 37) 46),Z3941,Z782⟩,⟨(R u7 Z1135 7),(R u50 Z2661 50),(R Z4041 u106 106),(R u7 Z1135 7)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1553,(R u62 (R u46 Z3166 46) 62),Z4152⟩,⟨Z577,(R u37 (R Z1888 u5 5) 37),Z3668,Z577⟩,⟨(R u1 Z823 1),Z2382,Z3961,(R u1 Z823 1)⟩,⟨Z1187,(R u50 Z2766 50),Z4061,Z1187⟩⟩,⟨⟨(R u71 Z322 71),Z1572,Z3299,(R u71 Z322 71)⟩,⟨(R u46 Z661 46),(R u101 (R u71 Z1988 71) 101),Z3896,(R u46 Z661 46)⟩,⟨Z932,(R u46 Z2450 46),Z3980,Z932⟩,⟨Z1221,Z2837,Z4082,Z1221⟩⟩,⟨⟨(R u1 Z402 1),Z1606,Z3385,(R u1 Z402 1)⟩,⟨(R u71 Z746 71),(R u46 Z2135 46),Z3919,(R u71 Z746 71)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z2620 u179 179),(R Z4005 u100 100),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1364 u155 155),(R Z2906 u116 116),(R Z4106 u100 100),(R Z1364 u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z1470 u30 30) u157 157),(R u57 Z3011 57),(R Z4135 u106 106)⟩,⟨Z535,Z1765,Z3551,Z535⟩,⟨Z795,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3946,Z795⟩,⟨(R u7 Z1143 7),(R u37 Z2703 37),Z4046,(R u7 Z1143 7)⟩⟩,⟨⟨Z155,Z1557,(R (R Z3232 u64 64) u191 191),(R Z4166 u124 124)⟩,⟨(R (R Z595 u74 74) u92 92),(R u101 Z1898 101),Z3746,(R (R Z595 u74 74) u92 92)⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),Z2392,Z3966,(R (R (R Z859 u82 82) u89 89) u113 113)⟩,⟨Z1196,(R u62 Z2773 62),Z4066,Z1196⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1586,Z3318,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z713 7),Z2025,Z3901,(R u7 Z713 7)⟩,⟨Z945,(R Z2487 u110 110),Z3985,Z945⟩,⟨Z1226,Z2855,Z4088,Z1226⟩⟩,⟨⟨Z444,(R (R (R Z1630 u30 30) u64 64) u160 160),Z3415,Z444⟩,⟨Z758,(R (R Z2193 u44 44) u171 171),Z3924,Z758⟩,⟨Z1032,(R (R (R Z2644 u113 113) u116 116) u123 123),Z4009,Z1032⟩,⟨(R (R Z1388 u89 89) u92 92),(R Z2910 u116 116),(R (R Z4111 u100 100) u124 124),(R (R Z1388 u89 89) u92 92)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u94 (R u90 Z1527 90) 94),(R u57 Z3015 57),Z4140⟩,⟨Z546,(R Z1813 u100 100),Z3633,Z546⟩,⟨Z800,(R u62 (R u46 Z2341 46) 62),Z3950,Z800⟩,⟨(R u71 Z1167 71),(R u101 Z2729 101),Z4052,(R u71 Z1167 71)⟩⟩,⟨⟨Z184,Z1562,(R (R Z3236 u64 64) u191 191),Z184⟩,⟨Z605,(R u46 (R u37 Z1910 37) 46),Z3820,Z605⟩,⟨Z876,Z2406,Z3970,Z876⟩,⟨Z1202,Z2811,(R Z4070 u106 106),Z1202⟩⟩,⟨⟨(R u7 Z341 7),Z1591,Z3324,(R u7 Z341 7)⟩,⟨(R u7 Z720 7),Z2035,Z3908,(R u7 Z720 7)⟩,⟨Z970,(R (R (R u50 Z2562 50) u58 58) u178 178),Z3991,Z970⟩,⟨(R u57 Z1248 57),Z2863,Z4095,(R u57 Z1248 57)⟩⟩,⟨⟨(R Z465 u26 26),Z1641,Z3449,(R Z465 u26 26)⟩,⟨Z769,(R Z2218 u105 105),Z3931,Z769⟩,⟨Z1080,(R u50 Z2650 50),(R Z4014 u124 124),Z1080⟩,⟨(R (R Z1392 u92 92) u123 123),(R u57 Z2923 57),Z4116,(R (R Z1392 u92 92) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1404,(R u57 Z2928 57),Z4125⟩,⟨Z503,(R u37 (R u1 Z1678 1) 37),Z3501,Z503⟩,⟨Z777,(R (R (R Z2273 u100 100) u106 106) u124 124),Z3938,Z777⟩,⟨(R Z1125 u82 82),(R u50 Z2658 50),(R Z4038 u100 100),(R Z1125 u82 82)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u94 (R u90 Z1538 90) 94),(R u57 Z3118 57),Z4148⟩,⟨(R (R Z570 u44 44) u140 140),(R (R Z1839 u44 44) u164 164),Z3663,(R (R Z570 u44 44) u140 140)⟩,⟨(R u1 Z814 1),(R u62 (R u46 Z2348 46) 62),(R Z3957 u124 124),(R u1 Z814 1)⟩,⟨Z1182,(R u50 Z2760 50),Z4057,Z1182⟩⟩,⟨⟨(R u71 Z319 71),Z1568,(R Z3262 u123 123),(R u71 Z319 71)⟩,⟨Z652,(R u37 (R u7 Z1971 7) 37),Z3866,Z652⟩,⟨Z922,Z2432,Z3976,Z922⟩,⟨Z1215,Z2830,(R Z4076 u124 124),Z1215⟩⟩,⟨⟨(R u71 Z367 71),Z1598,Z3380,(R u71 Z367 71)⟩,⟨(R u71 Z739 71),(R u57 Z2076 57),(R Z3915 u100 100),(R u71 Z739 71)⟩,⟨(R (R (R Z1018 u82 82) u92 92) u116 116),(R Z2615 u179 179),Z4001,(R (R (R Z1018 u82 82) u92 92) u116 116)⟩,⟨Z1341,(R (R Z2883 u64 64) u184 184),(R Z4103 u100 100),Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1414,(R u57 Z3002 57),Z4131⟩,⟨Z525,(R u50 Z1728 50),Z3524,Z525⟩,⟨Z788,(R u46 (R u37 Z2284 37) 46),Z3943,Z788⟩,⟨(R u7 Z1137 7),(R u50 Z2662 50),Z4042,(R u7 Z1137 7)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1554,(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),(R Z4159 u124 124)⟩,⟨Z579,(R u101 Z1889 101),Z3670,Z579⟩,⟨(R u1 Z825 1),Z2383,Z3963,(R u1 Z825 1)⟩,⟨Z1191,(R u62 Z2768 62),(R Z4062 u124 124),Z1191⟩⟩,⟨⟨(R u71 Z327 71),Z1579,Z3300,(R u71 Z327 71)⟩,⟨Z705,(R u101 (R u71 Z1997 71) 101),Z3897,Z705⟩,⟨Z935,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3982,Z935⟩,⟨Z1223,Z2839,(R Z4085 u106 106),Z1223⟩⟩,⟨⟨(R u65 Z424 65),Z1614,Z3386,(R u65 Z424 65)⟩,⟨(R u71 Z748 71),(R (R (R Z2141 u44 44) u58 58) u170 170),(R Z3921 u106 106),(R u71 Z748 71)⟩,⟨(R (R (R Z1022 u82 82) u92 92) u116 116),(R (R (R Z2641 u113 113) u116 116) u123 123),Z4006,(R (R (R Z1022 u82 82) u92 92) u116 116)⟩,⟨(R Z1365 u155 155),(R Z2907 u116 116),(R Z4107 u100 100),(R Z1365 u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z1471 u30 30) u157 157),(R u57 Z3012 57),(R Z4136 u106 106)⟩,⟨Z538,Z1773,Z3608,Z538⟩,⟨Z796,(R u62 (R u46 Z2332 46) 62),Z3947,Z796⟩,⟨(R u7 Z1146 7),(R u37 Z2710 37),(R Z4047 u124 124),(R u7 Z1146 7)⟩⟩,⟨⟨Z158,Z1558,(R (R Z3233 u64 64) u191 191),Z158⟩,⟨(R (R Z596 u74 74) u92 92),(R u101 (R Z1904 u69 69) 101),Z3752,(R (R Z596 u74 74) u92 92)⟩,⟨Z865,Z2394,Z3967,Z865⟩,⟨Z1197,Z2783,(R Z4067 u100 100),Z1197⟩⟩,⟨⟨Z334,Z1588,Z3319,Z334⟩,⟨(R u7 Z714 7),Z2028,Z3905,(R u7 Z714 7)⟩,⟨Z948,(R u57 (R u50 Z2490 50) 57),(R Z3987 u100 100),Z948⟩,⟨Z1227,Z2856,Z4089,Z1227⟩⟩,⟨⟨Z451,(R (R Z1631 u64 64) u160 160),Z3427,Z451⟩,⟨Z761,(R (R Z2194 u44 44) u171 171),Z3925,Z761⟩,⟨(R Z1046 u5 5),(R (R Z2646 u113 113) u123 123),Z4010,(R Z1046 u5 5)⟩,⟨(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2911 u116 116),(R Z4113 u100 100),(R (R (R Z1389 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u94 (R u90 Z1531 90) 94),(R u62 (R u57 Z3106 57) 62),Z4142⟩,⟨Z547,(R Z1814 u100 100),Z3635,Z547⟩,⟨Z801,(R u46 Z2342 46),(R Z3951 u106 106),Z801⟩,⟨(R u71 Z1169 71),(R u101 Z2742 101),(R Z4053 u100 100),(R u71 Z1169 71)⟩⟩,⟨⟨(R (R Z190 u66 66) u100 100),Z1563,Z3257,(R (R Z190 u66 66) u100 100)⟩,⟨(R Z621 u5 5),(R u46 (R u37 Z1913 37) 46),Z3823,(R Z621 u5 5)⟩,⟨(R u50 Z877 50),Z2411,(R Z3971 u106 106),(R u50 Z877 50)⟩,⟨Z1205,Z2815,Z4071,Z1205⟩⟩,⟨⟨(R u7 Z342 7),Z1592,Z3327,(R u7 Z342 7)⟩,⟨(R u7 Z722 7),Z2051,Z3909,(R u7 Z722 7)⟩,⟨(R Z992 u148 148),(R (R (R u50 Z2563 50) u58 58) u178 178),Z3992,(R Z992 u148 148)⟩,⟨(R u57 Z1250 57),Z2872,(R Z4097 u124 124),(R u57 Z1250 57)⟩⟩,⟨⟨Z493,(R Z1657 u92 92),Z3469,Z493⟩,⟨Z770,(R (R Z2220 u105 105) u123 123),Z3932,Z770⟩,⟨(R (R Z1097 u30 30) u150 150),(R u50 Z2651 50),Z4016,(R (R Z1097 u30 30) u150 150)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u57 Z2924 57),Z4118,(R (R Z1393 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1411,(R (R (R u57 Z2929 57) u58 58) u185 185),(R Z4126 u124 124)⟩,⟨Z509,(R u101 (R u65 Z1698 65) 101),Z3506,Z509⟩,⟨Z778,Z2276,Z3939,Z778⟩,⟨Z1129,(R u50 Z2659 50),Z4039,Z1129⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u94 (R u90 Z1543 90) 94),(R u57 Z3123 57),Z4149⟩,⟨(R (R Z571 u44 44) u140 140),(R (R Z1842 u44 44) u164 164),Z3665,(R (R Z571 u44 44) u140 140)⟩,⟨(R u1 Z817 1),(R u62 (R u46 Z2349 46) 62),Z3959,(R u1 Z817 1)⟩,⟨Z1183,(R u62 Z2762 62),Z4058,Z1183⟩⟩,⟨⟨(R u71 Z320 71),Z1569,(R (R Z3263 u123 123) u125 125),(R u71 Z320 71)⟩,⟨(R u46 Z656 46),(R u37 (R u7 Z1973 7) 37),Z3868,(R u46 Z656 46)⟩,⟨Z924,Z2435,(R Z3977 u124 124),Z924⟩,⟨Z1217,Z2832,Z4078,Z1217⟩⟩,⟨⟨(R u71 Z370 71),Z1600,Z3382,(R u71 Z370 71)⟩,⟨(R u71 Z742 71),(R u46 Z2124 46),(R Z3916 u100 100),(R u71 Z742 71)⟩,⟨(R (R Z1019 u82 82) u116 116),(R Z2616 u179 179),Z4002,(R (R Z1019 u82 82) u116 116)⟩,⟨(R Z1362 u155 155),(R (R Z2885 u64 64) u184 184),(R Z4104 u100 100),(R Z1362 u155 155)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1447,(R u57 Z3003 57),(R Z4132 u106 106)⟩,⟨Z529,(R u50 Z1732 50),Z3525,Z529⟩,⟨Z790,(R u46 (R u37 Z2285 37) 46),Z3944,Z790⟩,⟨(R u7 Z1139 7),(R u50 Z2663 50),Z4043,(R u7 Z1139 7)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1555,Z3211,(R Z4162 u124 124)⟩,⟨Z581,(R u101 Z1895 101),Z3689,Z581⟩,⟨(R u1 Z830 1),Z2388,Z3964,(R u1 Z830 1)⟩,⟨Z1193,(R u62 (R u50 Z2770 50) 62),Z4064,Z1193⟩⟩,⟨⟨(R u71 Z328 71),Z1584,Z3310,(R u71 Z328 71)⟩,⟨(R u7 Z707 7),(R u101 (R u71 Z1999 71) 101),Z3898,(R u7 Z707 7)⟩,⟨Z938,(R Z2484 u110 110),Z3983,Z938⟩,⟨Z1224,Z2841,(R Z4086 u106 106),Z1224⟩⟩,⟨⟨(R (R (R Z436 u74 74) u89 89) u105 105),(R (R (R Z1628 u30 30) u64 64) u160 160),Z3388,(R (R (R Z436 u74 74) u89 89) u105 105)⟩,⟨(R u71 Z749 71),Z2170,(R Z3922 u106 106),(R u71 Z749 71)⟩,⟨Z1025,(R (R (R Z2642 u113 113) u116 116) u123 123),Z4007,Z1025⟩,⟨(R Z1366 u155 155),(R Z2908 u116 116),(R Z4109 u100 100),(R Z1366 u155 155)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z1472 u30 30) u157 157),(R u57 Z3013 57),(R (R Z4137 u106 106) u124 124)⟩,⟨Z540,Z1788,Z3610,Z540⟩,⟨Z797,(R u62 (R u46 Z2335 46) 62),(R Z3948 u100 100),Z797⟩,⟨(R u7 Z1148 7),(R u37 Z2712 37),Z4050,(R u7 Z1148 7)⟩⟩,⟨⟨Z161,Z1559,(R (R Z3234 u64 64) u191 191),Z161⟩,⟨(R Z597 u92 92),(R u37 Z1906 37),Z3756,(R Z597 u92 92)⟩,⟨(R u50 Z868 50),Z2401,(R Z3968 u100 100),(R u50 Z868 50)⟩,⟨Z1199,Z2795,Z4068,Z1199⟩⟩,⟨⟨(R u7 Z339 7),Z1589,Z3321,(R u7 Z339 7)⟩,⟨(R u7 Z716 7),Z2031,Z3906,(R u7 Z716 7)⟩,⟨Z952,(R u57 (R u50 Z2493 50) 57),Z3989,Z952⟩,⟨Z1228,Z2859,Z4090,Z1228⟩⟩,⟨⟨Z453,(R (R (R Z1632 u30 30) u64 64) u160 160),Z3443,Z453⟩,⟨Z764,(R (R Z2195 u44 44) u171 171),Z3926,Z764⟩,⟨(R Z1049 u5 5),(R u50 Z2648 50),Z4012,(R Z1049 u5 5)⟩,⟨(R (R (R Z1390 u89 89) u92 92) u123 123),(R u57 Z2919 57),(R Z4114 u106 106),(R (R (R Z1390 u89 89) u92 92) u123 123)⟩⟩⟩,⟨⟨⟨Z88,(R u94 (R u90 Z1532 90) 94),(R u62 (R u57 Z3110 57) 62),Z4143⟩,⟨Z551,Z1819,Z3639,Z551⟩,⟨Z802,(R u62 (R u46 Z2343 46) 62),Z3952,Z802⟩,⟨(R u71 Z1171 71),Z2753,Z4054,(R u71 Z1171 71)⟩⟩,⟨⟨(R Z269 u5 5),Z1564,(R (R Z3258 u123 123) u125 125),(R Z269 u5 5)⟩,⟨Z626,(R u46 (R u37 Z1914 37) 46),Z3824,Z626⟩,⟨(R u50 Z880 50),Z2414,Z3972,(R u50 Z880 50)⟩,⟨Z1209,Z2817,Z4072,Z1209⟩⟩,⟨⟨(R u7 Z343 7),Z1594,Z3328,(R u7 Z343 7)⟩,⟨(R u7 Z723 7),Z2057,Z3910,(R u7 Z723 7)⟩,⟨(R Z995 u148 148),(R (R (R u50 Z2565 50) u58 58) u178 178),(R Z3996 u124 124),(R Z995 u148 148)⟩,⟨(R u57 Z1251 57),Z2875,(R Z4098 u124 124),(R u57 Z1251 57)⟩⟩,⟨⟨Z496,(R u37 (R u1 Z1666 1) 37),Z3472,Z496⟩,⟨Z772,(R (R Z2222 u105 105) u123 123),(R Z3933 u124 124),Z772⟩,⟨(R (R Z1098 u30 30) u150 150),Z2653,Z4034,(R (R Z1098 u30 30) u150 150)⟩,⟨Z1400,(R u57 Z2925 57),Z4119,Z1400⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
