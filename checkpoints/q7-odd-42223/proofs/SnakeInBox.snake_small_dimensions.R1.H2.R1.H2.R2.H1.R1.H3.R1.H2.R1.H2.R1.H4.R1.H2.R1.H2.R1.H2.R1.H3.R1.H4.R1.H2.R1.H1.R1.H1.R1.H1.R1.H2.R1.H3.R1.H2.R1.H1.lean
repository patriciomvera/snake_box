import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s2481044 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211609) (lf 57349) (lf 57349)) (lf 15235080355) (lf 69823350956079) (lf 1099008066820260036)) (node (node (lf 112711552966797) (lf 14362402902) (lf 112711552966797) (lf 112711552966797)) (lf 32438613270563) (lf 14027382921) (lf 16040943791)) (node (node (lf 14295408773) (lf 13893009460) (lf 14295408773) (lf 14295408773)) (lf 35737416605713) (lf 14698602707) (lf 17114816731)) (node (node (lf 121508719730843) (lf 15033172047) (lf 121508719730843) (lf 121508719730843)) (lf 1531963) (lf 105181121517887267174711324) (lf 3440925))) (node (node (node (lf 872488965) (lf 3424613) (lf 872488965) (lf 872488965)) (lf 99517413499043) (lf 140200551866543) (lf 1108016365720846534)) (node (node (lf 1302663) (lf 105563585773596) (lf 1302663) (lf 1302663)) (lf 26941055131685) (lf 1794253) (lf 17248690353)) (node (node (lf 14429708439) (lf 123157516910646) (lf 14429708439) (lf 14429708439)) (lf 7084346957107568115856) (lf 1098995421161226388) (lf 141304358756543)) (node (node (lf 2080595991) (lf 123159664394326) (lf 2080595991) (lf 2080595991)) (lf 102816351084699) (lf 69825364418591) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3375485) (lf 11074183301) (lf 11074183301)) (lf 8412526040113556504708) (lf 11806208975238779502624) (lf 7181459499)) (node (node (lf 11879587985) (lf 11274838056) (lf 11879587985) (lf 11879587985)) (lf 130303739076749) (lf 13758931085) (lf 2007251)) (node (node (lf 10404224882845128286226) (lf 139650460008506) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550824099) (lf 712789) (lf 3195139)) (node (lf 53330676293663) (lf 33539064438813) (lf 6510338081) (lf 3522869))) (node (node (node (lf 11342520453) (lf 11543085063) (lf 11342520453) (lf 11342520453)) (lf 8486285992611741450374) (lf 14295867589) (lf 13429720636300764741676)) (node (node (lf 46732801122323) (lf 13087637548) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 1712333) (lf 134705476960436)) (node (node (lf 51129237069837) (lf 14362001475) (lf 51129237069837) (lf 51129237069837)) (lf 34638307581975) (lf 14967070875) (lf 3244303)) (node (lf 123708011454621) (lf 103916399665309) (lf 15504023779) (lf 3522881)))) (node (node (node (node (lf 9518817198302440767492) (lf 3244381) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29140078338083) (lf 69823216705583) (lf 9003074083391570215076)) (node (node (lf 918828892453707908) (lf 15301927012) (lf 918828892453707908) (lf 918828892453707908)) (lf 10994736881380318601250) (lf 13960265864) (lf 140203773485287)) (node (node (lf 117110136348821) (lf 125356405981236) (lf 117110136348821) (lf 117110136348821)) (lf 106114751783085) (lf 6241820755) (lf 68727732019293)) (node (node (lf 121508719730829) (lf 15435874383) (lf 121508719730829) (lf 121508719730829)) (lf 67623924883483) (lf 123709890928845) (lf 3277089))) (node (node (node (lf 2483134469) (lf 3211631) (lf 2483134469) (lf 2483134469)) (lf 95119098552453) (lf 7084410014100092207262) (lf 1108016365720617126)) (node (node (lf 1187857) (lf 116558702215196) (lf 1187857) (lf 1187857)) (lf 90671650296583557193433100) (lf 1925315) (lf 1153052362329948336)) (node (node (lf 118209782210711) (lf 139650191573046) (lf 118209782210711) (lf 118209782210711)) (lf 3557187619) (lf 5839151127) (lf 9445881521099734106302)) (node (node (lf 10805829787) (lf 139652339056726) (lf 10805829787) (lf 10805829787)) (lf 9224227824150620029082) (lf 140202833862875) (lf 3391789))) (node (node (node (lf 1105927) (lf 3506557) (lf 1105927) (lf 1105927)) (lf 56628540137507) (lf 141300197630113) (lf 15906726059)) (node (node (lf 1543675923) (lf 116559507521576) (lf 1543675923) (lf 1543675923)) (lf 8707709976289488486540) (lf 8707854109071898083468) (lf 2023635)) (node (node (lf 102814874558611) (lf 13893107776) (lf 102814874558611) (lf 102814874558611)) (lf 1387141674136125476) (lf 1794139) (lf 3285391)) (node (lf 10625756950164884652048) (lf 35738221977629) (lf 141302345490653) (lf 3473719))) (node (node (node (lf 1187977) (lf 12214255623) (lf 1187977) (lf 1187977)) (lf 2751782949) (lf 14295801989) (lf 130307900350637)) (node (node (lf 46732801122309) (lf 117659287601196) (lf 46732801122309) (lf 46732801122309)) (lf 11745452199) (lf 1843409) (lf 16577781975)) (node (node (lf 85837127663781805736280084) (lf 15301640259) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 1396149973036613654) (lf 1810525) (lf 3490065)) (node (lf 123708011454609) (lf 103915996946589) (lf 15504007331) (lf 3162443)))) (node (node (node (node (lf 1597573) (lf 3277151) (lf 1597573) (lf 1597573)) (lf 55528894308389) (lf 106115691405471) (lf 6913024039)) (node (node (lf 385031) (lf 1106044) (lf 385031) (lf 385031)) (lf 129204227498147) (lf 876621) (lf 17248936173)) (node (node (lf 47832446984211) (lf 102266795671606) (lf 47832446984211) (lf 47832446984211)) (lf 97318390276241) (lf 5704818709) (lf 14020088513050138345532)) (node (node (lf 8117414157133615939724) (lf 17046683727) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 94905178115550791936065562) (lf 1008927827197329612) (lf 3227943))) (node (node (node (lf 4630814725) (lf 3482023) (lf 4630814725) (lf 4630814725)) (lf 125905424130181) (lf 9371810785588483047582) (lf 843817)) (node (node (lf 3288604689) (lf 126454307012636) (lf 3288604689) (lf 3288604689)) (lf 103915728511147) (lf 6241755205) (lf 1007699)) (node (node (lf 1319063) (lf 12482895930) (lf 1319063) (lf 1319063)) (lf 3691405331) (lf 122609976533143) (lf 9408965512754617893054)) (node (node (lf 12819095707) (lf 139653010145376) (lf 12819095707) (lf 12819095707)) (lf 1548349) (lf 140202833862815) (lf 3244337))) (node (node (node (lf 1122439) (lf 3408255) (lf 1122439) (lf 1122439)) (lf 96218610196643) (lf 811075) (lf 9224444023324234498218)) (node (node (lf 10403094675) (lf 126455112319016) (lf 10403094675) (lf 10403094675)) (lf 3288719403) (lf 909391) (lf 2056371)) (node (node (lf 120409073901723) (lf 125357211287616) (lf 120409073901723) (lf 120409073901723)) (lf 1387141674136010772) (lf 6107586587) (lf 3416479)) (node (lf 12953329823) (lf 68723839311901) (lf 1153045214564942032) (lf 3391803))) (node (node (node (lf 24740957888517) (lf 12885426183) (lf 24740957888517) (lf 24740957888517)) (lf 11342766245) (lf 125907840311429) (lf 130307497500845)) (node (node (lf 14295408787) (lf 11543740460) (lf 14295408787) (lf 14295408787)) (lf 16040452263) (lf 1728595) (lf 8523849851)) (node (node (lf 88521223397525) (lf 1015875) (lf 88521223397525) (lf 88521223397525)) (lf 12282405033) (lf 68725987057749) (lf 3227927)) (node (lf 2885984291) (lf 1564735) (lf 6778806309) (lf 3342667)))) (node (node (node (node (lf 1597587) (lf 3490145) (lf 1597587) (lf 1597587)) (lf 88255274378863047984037892) (lf 140200686117023) (lf 127008828350631)) (node (node (lf 9961593105864873607174) (lf 94568469331996) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 129205167022243) (lf 876635) (lf 17248936113)) (node (node (lf 10671546515) (lf 12214460470) (lf 10671546515) (lf 10671546515)) (lf 11879686289) (lf 121510330671253) (lf 1720444884832075838)) (node (node (lf 2214846491) (lf 125358553464916) (lf 2214846491) (lf 2214846491)) (lf 103916399648923) (lf 1008927826794610844) (lf 3408169))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (lf 125906229436549) (lf 35738356162593) (lf 7315742819)) (node (node (lf 10805715085) (lf 98967321215016) (lf 10805715085) (lf 10805715085)) (lf 130303739125925) (lf 14832771277) (lf 1666398938913718322)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (lf 12148170899) (lf 1108007568553951382) (lf 17248821441)) (node (node (lf 14966841503) (lf 15436054630) (lf 14966841503) (lf 14966841503)) (lf 68723839311931) (lf 9371954918371161129118) (lf 3391797))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (lf 127005338427555) (lf 1859779) (lf 68726792429645)) (node (node (lf 14161207443) (lf 100067101294636) (lf 14161207443) (lf 14161207443)) (lf 3154468903) (lf 1958095) (lf 9224480056518695862450)) (node (node (lf 1286173) (lf 1597519) (lf 1286173) (lf 1286173)) (lf 12148056213) (lf 16846135515) (lf 3547567)) (node (lf 12953329821) (lf 68723570745373) (lf 1153045214564843680) (lf 3375425))) (node (node (node (lf 95118293082253) (lf 1695879) (lf 95118293082253) (lf 95118293082253)) (lf 11879653541) (lf 15503909063) (lf 69826438291503)) (node (node (lf 10537312389) (lf 105565196386356) (lf 10537312389) (lf 10537312389)) (lf 35737416622125) (lf 102157552558725185994768402) (lf 8523833451)) (node (node (lf 103914386186389) (lf 14227767375) (lf 103914386186389) (lf 103914386186389)) (lf 1581237) (lf 51132995575837) (lf 3244315)) (node (lf 11476967587) (lf 69823350956091) (lf 13134568224772871192612) (lf 3424597))))) (node (node (node (node (node (lf 155653) (lf 3227993) (lf 155653) (lf 155653)) (lf 8338730055520019054755) (lf 69823350956063) (lf 1099008066820260004)) (node (node (lf 774704907479523460) (lf 15033171975) (lf 774704907479523460) (lf 774704907479523460)) (lf 58827831877675) (lf 13960265924) (lf 17114718439)) (node (node (lf 14295670933) (lf 116560312827956) (lf 14295670933) (lf 14295670933)) (lf 35737416572945) (lf 14430134419) (lf 17114816699)) (node (node (lf 121508719763613) (lf 15034081376) (lf 121508719763613) (lf 121508719763613)) (lf 34638710399003) (lf 123709890978005) (lf 3490077))) (node (node (node (lf 1409359877) (lf 3457381) (lf 1409359877) (lf 1409359877)) (lf 125905692565667) (lf 140200551866527) (lf 1108016365720846502)) (node (node (lf 1433759) (lf 13087506460) (lf 1433759) (lf 1433759)) (lf 59926672416811) (lf 1925325) (lf 140753462198480)) (node (node (lf 14429905047) (lf 125356540198966) (lf 14429905047) (lf 14429905047)) (lf 1466419) (lf 9003002017000365523092) (lf 140204578824415)) (node (node (lf 6375596059) (lf 125358687682646) (lf 6375596059) (lf 6375596059)) (lf 138001260044443) (lf 105784551419033653416149022) (lf 3260715))) (node (node (node (lf 13221666949) (lf 3391869) (lf 13221666949) (lf 13221666949)) (lf 1368103) (lf 1441187619047604256) (lf 16040960235)) (node (node (lf 14027202705) (lf 13087604776) (lf 14027202705) (lf 14027202705)) (lf 6936768500368374268044) (lf 15906611405) (lf 2007219)) (node (node (lf 10404368998033204142098) (lf 12885450816) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 12550824083) (lf 794711) (lf 3219847)) (node (lf 35736342732817) (lf 68723570860077) (lf 6510321697) (lf 3359031))) (node (node (node (lf 1122437) (lf 11543830572) (lf 1122437) (lf 1122437)) (lf 8486322024707295297670) (lf 15369609413) (lf 13429788191944845393964)) (node (node (lf 29139004465157) (lf 11543371820) (lf 29139004465157) (lf 29139004465157)) (lf 11879702695) (lf 14027432081) (lf 17114783975)) (node (node (lf 51131384569883) (lf 14362894422) (lf 51131384569883) (lf 51131384569883)) (lf 1396149973036711974) (lf 14698569883) (lf 3260687)) (node (lf 12953329809) (lf 103916399599773) (lf 15772459235) (lf 3547567)))) (node (node (node (node (lf 1106053) (lf 3277149) (lf 1106053) (lf 1106053)) (lf 55528894275619) (lf 69823216672815) (lf 1099008066820014244)) (node (node (lf 253969) (lf 15435874311) (lf 253969) (lf 253969)) (lf 102816082665643) (lf 13960249480) (lf 131407411994799)) (node (node (lf 117110136283269) (lf 126455917625396) (lf 117110136283269) (lf 117110136283269)) (lf 11879702701) (lf 5704933397) (lf 1711436586065690716)) (node (node (lf 6936696433977169445004) (lf 15436734566) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 94902964506261946789871642) (lf 123709890928797) (lf 3293473))) (node (node (node (lf 4630618117) (lf 3285391) (lf 4630618117) (lf 4630618117)) (lf 125905692598437) (lf 9371810785588751548590) (lf 9076870067985174806694)) (node (node (lf 3288473613) (lf 117658213859356) (lf 3288473613) (lf 3288473613)) (lf 90673421238059478307651620) (lf 1925339) (lf 140753461969072)) (node (node (lf 7896026205551422750854) (lf 105565599039546) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 3557187603) (lf 6376054807) (lf 9445881521099733975230)) (node (node (lf 12819112095) (lf 125359358771296) (lf 12819112095) (lf 12819112095)) (lf 9224227824150619963546) (lf 123710025195679) (lf 3440941))) (node (node (node (lf 73735) (lf 3539325) (lf 73735) (lf 73735)) (lf 56628540203047) (lf 9445602264933595480224) (lf 16040943843)) (node (node (lf 1812111379) (lf 117659019165736) (lf 1812111379) (lf 1812111379)) (lf 8707709974640019669132) (lf 663631) (lf 2023603)) (node (node (lf 120409073885339) (lf 116561118134336) (lf 120409073885339) (lf 120409073885339)) (lf 1387141674136125460) (lf 6376104027) (lf 3293443)) (node (lf 10805829789) (lf 68723839311925) (lf 141302345490593) (lf 3506487))) (node (node (node (lf 11342585993) (lf 12214919222) (lf 11342585993) (lf 11342585993)) (lf 3288670247) (lf 15369543813) (lf 15906676941)) (node (node (lf 10182981046450943836164) (lf 123156845821996) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12819226795) (lf 15101206673) (lf 16577781943)) (node (node (lf 85837127663781805736280076) (lf 15302418532) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 12282388647) (lf 68725987057755) (lf 3178773)) (node (lf 8265006124671624773776) (lf 864795044787683484) (lf 15772442787) (lf 3195211)))) (node (node (node (node (lf 1204359) (lf 3318163) (lf 1204359) (lf 1204359)) (lf 29140078338053) (lf 140200686117051) (lf 7449927719)) (node (node (lf 385055) (lf 17046683655) (lf 385055) (lf 385055)) (lf 129205167038635) (lf 745551) (lf 16040960209)) (node (node (lf 47832447049751) (lf 105565330604086) (lf 47832447049751) (lf 47832447049751)) (lf 11879686313) (lf 12544200348022960848916) (lf 1711436585126035516)) (node (node (lf 8117414155484147122316) (lf 17047347326) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 105016045559987) (lf 1008927827197329564) (lf 3260711))) (node (node (node (lf 9463472261) (lf 3359091) (lf 9463472261) (lf 9463472261)) (lf 99517413499013) (lf 9371806279240076607646) (lf 827433)) (node (node (lf 5436219409) (lf 10469998620) (lf 5436219409) (lf 5436219409)) (lf 97318390292621) (lf 7315497029) (lf 1007667)) (node (node (lf 1237129) (lf 13893058618) (lf 1237129) (lf 1237129)) (lf 3959840803) (lf 135804116066455) (lf 17249067233)) (node (node (lf 14966579355) (lf 126459138850916) (lf 14966579355) (lf 14966579355)) (lf 35738222026805) (lf 140202699612375) (lf 3260721))) (node (node (node (lf 1237127) (lf 3441023) (lf 1237127) (lf 1237127)) (lf 127004935774371) (lf 1614019) (lf 1941613)) (node (node (lf 12013707411) (lf 11275305000) (lf 12013707411) (lf 12013707411)) (lf 3288719399) (lf 1712335) (lf 1859795)) (node (node (lf 120409073868947) (lf 126456722931776) (lf 120409073868947) (lf 120409073868947)) (lf 12148170901) (lf 104576584825608357357961242) (lf 3449251)) (node (lf 15100813471) (lf 33538661785629) (lf 1013431976714698912) (lf 3440955))) (node (node (node (lf 42334217805837) (lf 12886007872) (lf 42334217805837) (lf 42334217805837)) (lf 11879653543) (lf 125908377182341) (lf 1067481769849749676)) (node (node (lf 99516339626131) (lf 139649520484396) (lf 99516339626131) (lf 99516339626131)) (lf 16040583343) (lf 5839167571) (lf 8389615723)) (node (node (lf 88521223397517) (lf 1597564) (lf 88521223397517) (lf 88521223397517)) (lf 1499317) (lf 68725987057741) (lf 3277079)) (node (lf 2886000675) (lf 35738356244535) (lf 7315693637) (lf 3211601)))) (node (node (node (node (lf 1597603) (lf 3514795) (lf 1597603) (lf 1597603)) (lf 95119098552483) (lf 105015911309487) (lf 135805726941383)) (node (node (lf 1302673) (lf 98966515908636) (lf 1302673) (lf 1302673)) (lf 1053937981860438178) (lf 12175328519692063703106) (lf 16040730801)) (node (node (lf 12282159251) (lf 13893025846) (lf 12282159251) (lf 12282159251)) (lf 12953460905) (lf 1098999269653364932) (lf 1720444884831944766)) (node (node (lf 2214846487) (lf 126458065109076) (lf 2214846487) (lf 2214846487)) (lf 105015911276699) (lf 1826911) (lf 3457321))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (lf 6641602578041397330052) (lf 11806208975238779502624) (lf 7315742763)) (node (node (lf 11879456909) (lf 100066832859176) (lf 11879456909) (lf 11879456909)) (lf 103915460059277) (lf 15906513101) (lf 2023669)) (node (node (lf 32437673631771) (lf 125356808634426) (lf 32437673631771) (lf 32437673631771)) (lf 12550856883) (lf 1108003719927611542) (lf 141304291655872)) (node (node (lf 8191210140627843104918) (lf 139653412798566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 33539064504365) (lf 9371950412022486253726) (lf 3424565))) (node (node (node (lf 22541129293829) (lf 10470088732) (lf 22541129293829) (lf 22541129293829)) (lf 127005875298467) (lf 1613893) (lf 68726792429613)) (node (node (lf 7748434236364146507923) (lf 102266124582956) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7449468971) (lf 1712209) (lf 16443547861)) (node (node (lf 51129505521691) (lf 1695939) (lf 51129505521691) (lf 51129505521691)) (lf 9002857884217955877012) (lf 14832853147) (lf 3383707)) (node (lf 15100813469) (lf 106115557187757) (lf 1153045214430625952) (lf 3408193))) (node (node (node (lf 112710479126669) (lf 14227767303) (lf 112710479126669) (lf 112710479126669)) (lf 792726454291169416) (lf 8486466157489704943750) (lf 13503516619794991923246)) (node (node (lf 12147990677) (lf 12080144436) (lf 12147990677) (lf 12147990677)) (lf 35737416622121) (lf 14430150867) (lf 8523833435)) (node (node (lf 121506572230805) (lf 14228774996) (lf 121506572230805) (lf 121506572230805)) (lf 1482921) (lf 68725718556701) (lf 3277083)) (node (lf 15235063971) (lf 35738356211759) (lf 130307497681093) (lf 3473749))))) (node (node (node (node (node (lf 286725) (lf 3342681) (lf 286725) (lf 286725)) (lf 1351717) (lf 34638576148527) (lf 1062975421309026468)) (node (node (lf 918820095555379332) (lf 15033491552) (lf 918820095555379332) (lf 918820095555379332)) (lf 10994520702001000833058) (lf 114362498449544) (lf 16040911023)) (node (node (lf 99516339626117) (lf 117659824472116) (lf 99516339626117) (lf 99516339626117)) (lf 11215841098488869093392) (lf 14698569875) (lf 16846250171)) (node (node (lf 103914386137229) (lf 15301640271) (lf 103914386137229) (lf 103914386137229)) (lf 33539064422427) (lf 123709890977949) (lf 3522845))) (node (node (node (lf 2483101701) (lf 3457383) (lf 2483101701) (lf 2483101701)) (lf 125906229436579) (lf 140200551833775) (lf 1071983720075411622)) (node (node (lf 1695919) (lf 10469629980) (lf 1695919) (lf 1695919)) (lf 59926403964965) (lf 1794255) (lf 140753462198448)) (node (node (lf 100615985488019) (lf 126456051843126) (lf 100615985488019) (lf 100615985488019)) (lf 3691421747) (lf 1098999269653250196) (lf 140203773386943)) (node (node (lf 4228112407) (lf 126458199326806) (lf 4228112407) (lf 4228112407)) (lf 7010609527555859234970) (lf 105785658223678075989245982) (lf 3309867))) (node (node (node (lf 13221798021) (lf 3416479) (lf 13221798021) (lf 13221798021)) (lf 30239724216359) (lf 1441187618913386528) (lf 15906726115)) (node (node (lf 7674638256168252833928) (lf 11274936360) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486564) (lf 14832738445) (lf 2056439)) (node (node (lf 10404369013426501148690) (lf 13087801408) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 1482805) (lf 794709) (lf 3227907)) (node (lf 53330676293661) (lf 68723570860061) (lf 12986944728738600452128) (lf 3408183))) (node (node (node (lf 11342520453) (lf 12080021511) (lf 11342520453) (lf 11342520453)) (lf 1384489) (lf 13758931077) (lf 15906726117)) (node (node (lf 46731190509573) (lf 13892943916) (lf 46731190509573) (lf 46731190509573)) (lf 12819243183) (lf 123709085556881) (lf 17114783959)) (node (node (lf 51129505521685) (lf 15033172035) (lf 51129505521685) (lf 51129505521685)) (lf 1396149973036711958) (lf 16846119067) (lf 3293455)) (node (lf 15100813457) (lf 106115557138589) (lf 15369789603) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3211615) (lf 1204357) (lf 1204357)) (lf 29140078370853) (lf 69823216672799) (lf 1892455)) (node (node (lf 385041) (lf 15436144742) (lf 385041) (lf 385041)) (lf 129204361732267) (lf 647245) (lf 140203773452463)) (node (node (lf 7822230220957683957892) (lf 12080611380) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 11879702697) (lf 6241820741) (lf 1711436586065690684)) (node (node (lf 8117288054694580748428) (lf 1015887) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 94905178124558541550665770) (lf 123709890863261) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3309935) (lf 2483200005) (lf 2483200005)) (lf 99517145063557) (lf 9371810785588751548574) (lf 843877)) (node (node (lf 2214731785) (lf 123155772080156) (lf 2214731785) (lf 2214731785)) (lf 90673421238059478307602444) (lf 1053962173398220994) (lf 140753327751344)) (node (node (lf 10134659209) (lf 12482797626) (lf 10134659209) (lf 10134659209)) (lf 3959873587) (lf 12617996332616565440534) (lf 9445881521099197104318)) (node (node (lf 14966595743) (lf 126458870415456) (lf 14966595743) (lf 14966595743)) (lf 9224218816401005428890) (lf 140202833862871) (lf 3522861))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (lf 88858040197222780681601030) (lf 565315) (lf 16846282987)) (node (node (lf 1812127763) (lf 123156577386536) (lf 1812127763) (lf 1812127763)) (lf 8707709976289488437388) (lf 647239) (lf 2056419)) (node (node (lf 102815008776339) (lf 117660629778496) (lf 102815008776339) (lf 102815008776339)) (lf 1387137825643986964) (lf 6241869851) (lf 3326211)) (node (lf 106113677910173) (lf 35738221912093) (lf 141302345474257) (lf 3522871))) (node (node (node (lf 1384585) (lf 12482723847) (lf 1384585) (lf 1384585)) (lf 3288670245) (lf 125908377247941) (lf 15906676909)) (node (node (lf 10537312403) (lf 125355869110316) (lf 10537312403) (lf 10537312403)) (lf 16040452267) (lf 1712273) (lf 16577650871)) (node (node (lf 85837127663780156267462668) (lf 15435874371) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 12282290327) (lf 68725718605909) (lf 3162391)) (node (lf 1335331) (lf 864795044787617948) (lf 1876069) (lf 3244363)))) (node (node (node (node (lf 1335431) (lf 3342687) (lf 1335431) (lf 1335431)) (lf 55528894341157) (lf 140200686117047) (lf 13208364209366475784230)) (node (node (lf 647199) (lf 17046757502) (lf 647199) (lf 647199)) (lf 102816082649251) (lf 876623) (lf 16040960177)) (node (node (lf 10256632915856606773254) (lf 12214362166) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 106114751766673) (lf 121510330785989) (lf 2089087)) (node (node (lf 8117414157133615890572) (lf 117661971955796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 138001528627387) (lf 1008927827197264028) (lf 3309863))) (node (node (node (lf 10000343173) (lf 3391859) (lf 10000343173) (lf 10000343173)) (lf 125906229502117) (lf 1581121) (lf 1925227)) (node (node (lf 82209907429036952849055752) (lf 139648446742556) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 103915460059301) (lf 7315628109) (lf 811059)) (node (node (lf 1220745) (lf 116560715481146) (lf 1220745) (lf 1220745)) (lf 12550840499) (lf 1108007568553951430) (lf 17249067201)) (node (node (lf 12819095703) (lf 15301836900) (lf 12819095703) (lf 12819095703)) (lf 35738222026797) (lf 140202699579551) (lf 3309873))) (node (node (node (lf 1368199) (lf 3473791) (lf 1368199) (lf 1368199)) (lf 127005338443943) (lf 1630403) (lf 68726792478821)) (node (node (lf 14161191059) (lf 139649252048936) (lf 14161191059) (lf 14161191059)) (lf 4228259887) (lf 1695943) (lf 1859763)) (node (node (lf 981871590655615122) (lf 12885917760) (lf 981871590655615122) (lf 981871590655615122)) (lf 12685058213) (lf 14967087323) (lf 3482023)) (node (lf 123708011454623) (lf 68723570810925) (lf 1153045214564941984) (lf 3522875))) (node (node (node (lf 86321394720901) (lf 1597575) (lf 86321394720901) (lf 86321394720901)) (lf 97318121824393) (lf 8412670172895966150788) (lf 1957999)) (node (node (lf 117108525670547) (lf 100067638165556) (lf 117108525670547) (lf 117108525670547)) (lf 8781505959783715651750) (lf 6107603027) (lf 8389615707)) (node (node (lf 121506840682651) (lf 17046683715) (lf 121506840682651) (lf 121506840682651)) (lf 1581239) (lf 68725987057693) (lf 3326231)) (node (lf 6644097059) (lf 35738356244527) (lf 7315693605) (lf 3195219)))) (node (node (node (node (lf 873787397950718084) (lf 3539297) (lf 873787397950718084) (lf 873787397950718084)) (lf 99517145063587) (lf 105015911309471) (lf 131407143297191)) (node (node (lf 1433745) (lf 100066027552796) (lf 1433745) (lf 1433745)) (lf 1053944579064422562) (lf 1695949) (lf 17248919761)) (node (node (lf 14429642899) (lf 116560447045686) (lf 14429642899) (lf 14429642899)) (lf 11879653521) (lf 990909030104334484) (lf 1720444884026638398)) (node (node (lf 4228128799) (lf 14228095060) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 69825498701855) (lf 3522857))) (node (node (node (lf 11074117765) (lf 3187075) (lf 11074117765) (lf 11074117765)) (lf 8412490009117514285188) (lf 1441187619047702576) (lf 7449960547)) (node (node (lf 11879456905) (lf 102265856147496) (lf 11879456905) (lf 11879456905)) (lf 130303739125901) (lf 14832738501) (lf 2056437)) (node (node (lf 32437539397651) (lf 126456320278586) (lf 32437539397651) (lf 32437539397651)) (lf 12282388643) (lf 1108007568553853078) (lf 3162371)) (node (node (lf 1318945) (lf 17046683772) (lf 1318945) (lf 1318945)) (lf 33539064504349) (lf 1843297) (lf 3473717))) (node (node (node (lf 9731907717) (lf 11274616839) (lf 9731907717) (lf 9731907717)) (lf 127005875364007) (lf 46734412128261) (lf 68726792233005)) (node (node (lf 1220629) (lf 105564659515436) (lf 1220629) (lf 1220629)) (lf 4228243495) (lf 1513262256791076940) (lf 16443547829)) (node (node (lf 15944730714125) (lf 14227767363) (lf 15944730714125) (lf 15944730714125)) (lf 1499191) (lf 14967070931) (lf 3162383)) (node (lf 106113677893777) (lf 106115557187741) (lf 6913040483) (lf 3440961))) (node (node (node (lf 95118293049477) (lf 14228185172) (lf 95118293049477) (lf 95118293049477)) (lf 1400875) (lf 14027382981) (lf 16040943847)) (node (node (lf 14295474325) (lf 13087703092) (lf 14295474325) (lf 14295474325)) (lf 35737416605737) (lf 14698586323) (lf 8523833403)) (node (node (lf 103914386186381) (lf 14362001487) (lf 103914386186381) (lf 103914386186381)) (lf 1581225) (lf 68725718491165) (lf 3326235)) (node (lf 11476983971) (lf 35738356211743) (lf 134706081079493) (lf 3490133))))) (node (node (node (node (node (lf 548869) (lf 3359067) (lf 548869) (lf 548869)) (lf 29139809902627) (lf 69823216705591) (lf 1099004218327990436)) (node (node (lf 918828891648401540) (lf 15301640199) (lf 918828891648401540) (lf 918828891648401540)) (lf 10994736874783114616866) (lf 13289160840) (lf 17114718383)) (node (node (lf 117108525670533) (lf 123157382692916) (lf 117108525670533) (lf 117108525670533)) (lf 97318524526761) (lf 1744981) (lf 16846119099)) (node (node (lf 121506572181645) (lf 15302516836) (lf 121506572181645) (lf 121506572181645)) (lf 34638576050203) (lf 121510733455517) (lf 3178785))) (node (node (node (lf 4630585349) (lf 3178861) (lf 4630585349) (lf 4630585349)) (lf 99517413531813) (lf 140200551833759) (lf 1108012517094375590)) (node (node (lf 927837191354318982) (lf 13892812828) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926672416805) (lf 1794243) (lf 130857723101360)) (node (node (lf 118209782145171) (lf 12214829110) (lf 118209782145171) (lf 118209782145171)) (lf 3959857203) (lf 1761367) (lf 9445881521099734106334)) (node (node (lf 6375596055) (lf 14362312790) (lf 6375596055) (lf 6375596055)) (lf 9224227824150620029098) (lf 123710025195735) (lf 3375405))) (node (node (node (lf 7231862348606289805445) (lf 3441021) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 56628540153895) (lf 141300197744801) (lf 16846266603)) (node (node (lf 1204243) (lf 13892911144) (lf 1204243) (lf 1204243)) (lf 8707655931444491223180) (lf 15906480269) (lf 2023651)) (node (node (lf 102815008792731) (lf 12885549120) (lf 102815008792731) (lf 102815008792731)) (lf 11363464594523139899412) (lf 189122443133012) (lf 3252619)) (node (lf 53330676293649) (lf 35738221977645) (lf 123710025212113) (lf 3424567))) (node (node (node (lf 11342585993) (lf 12080701492) (lf 11342585993) (lf 11342585993)) (lf 26940786663461) (lf 15369674949) (lf 15906726061)) (node (node (lf 46732801187861) (lf 116559775957036) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 14027432081) (lf 17114783927)) (node (node (lf 85835946946058649289785356) (lf 15033983072) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (lf 1396146124410372118) (lf 9224371956933029675162) (lf 3326223)) (node (lf 15101075617) (lf 106115557073053) (lf 15772475619) (lf 3227973)))) (node (node (node (node (lf 1335429) (lf 3244383) (lf 1335429) (lf 1335429)) (lf 29139809902597) (lf 106115691405487) (lf 7449927779)) (node (node (lf 647185) (lf 1015815) (lf 647185) (lf 647185)) (lf 102815948431523) (lf 745549) (lf 9372022478413690945710)) (node (node (lf 1237015) (lf 139650057355316) (lf 1237015) (lf 1237015)) (lf 12953460911) (lf 6241820693) (lf 1711436586065559612)) (node (node (lf 8117414157133615939732) (lf 1695868) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 94905178124558541550665754) (lf 121510330736797) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3342703) (lf 4630683653) (lf 4630683653)) (lf 125906229469349) (lf 9371810785588751483038) (lf 6913040425)) (node (node (lf 3288473609) (lf 125354795368476) (lf 3288473609) (lf 3288473609)) (lf 97318390292645) (lf 1679437) (lf 1007715)) (node (node (lf 1237141) (lf 13087752250) (lf 1237141) (lf 1237141)) (lf 3691405347) (lf 135804653068487) (lf 9445881518900173848766)) (node (node (lf 10671579287) (lf 15033401440) (lf 10671579287) (lf 10671579287)) (lf 9224227823600260169882) (lf 123710025162911) (lf 3178801))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (lf 88859811084653856798556166) (lf 680003) (lf 16040943787)) (node (node (lf 10134659219) (lf 125355600674856) (lf 10134659219) (lf 10134659219)) (lf 1433647) (lf 778319) (lf 2056403)) (node (node (lf 120407194820755) (lf 123158187999296) (lf 120407194820755) (lf 120407194820755)) (lf 11363464594523139899412) (lf 6376087579) (lf 3350935)) (node (lf 123705863954589) (lf 68723839311917) (lf 141302345474209) (lf 3359035))) (node (node (node (lf 24740957921293) (lf 12483354682) (lf 24740957921293) (lf 24740957921293)) (lf 10920688686960707141640) (lf 117111747289221) (lf 15906480301)) (node (node (lf 12147925139) (lf 126455380754476) (lf 12147925139) (lf 12147925139)) (lf 12819226791) (lf 15101206673) (lf 2056315)) (node (node (lf 85837127663781805736230924) (lf 15436636262) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 9076653868811560468630) (lf 68725718605853) (lf 3211543)) (node (lf 2617548835) (lf 864795044384964764) (lf 7315693667) (lf 3260747)))) (node (node (node (node (lf 1335443) (lf 3408225) (lf 1335443) (lf 1335443)) (lf 55528894275589) (lf 140200686117039) (lf 131407143526599)) (node (node (lf 647215) (lf 92369446043676) (lf 647215) (lf 647215)) (lf 129205167055019) (lf 745539) (lf 17248936145)) (node (node (lf 10256777031044682629126) (lf 13087719478) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 12953460909) (lf 134705007206597) (lf 1720444884832075870)) (node (node (lf 1302559) (lf 123159530176596) (lf 1302559) (lf 1302559)) (lf 103916399648939) (lf 995415378645057692) (lf 3326247))) (node (node (node (lf 11074084997) (lf 3424627) (lf 11074084997) (lf 11074084997)) (lf 125905692565637) (lf 35738356260913) (lf 7449976939)) (node (node (lf 9731940489) (lf 94569274638376) (lf 9731940489) (lf 9731940489)) (lf 95119232770189) (lf 14027432133) (lf 679987)) (node (node (lf 87970997764232) (lf 117660227125306) (lf 87970997764232) (lf 87970997764232)) (lf 12148170915) (lf 999917328870719638) (lf 141304358772929)) (node (node (lf 14966579351) (lf 139653278580836) (lf 14966579351) (lf 14966579351)) (lf 35738222026781) (lf 8265145767599913156766) (lf 3375413))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (lf 127005875314855) (lf 1728707) (lf 68726792478765)) (node (node (lf 10403111059) (lf 98967589650476) (lf 10403111059) (lf 10403111059)) (lf 7449485359) (lf 1827023) (lf 1728691)) (node (node (lf 981886983952621714) (lf 139650862661696) (lf 981886983952621714) (lf 981886983952621714)) (lf 12685058197) (lf 14832853203) (lf 3514795)) (node (lf 10805813393) (lf 68723570810909) (lf 9445746397716005126304) (lf 3350935))) (node (node (node (lf 95117487743109) (lf 1105999) (lf 95117487743109) (lf 95117487743109)) (lf 11342766217) (lf 1630279) (lf 69826438324327)) (node (node (lf 117110136283283) (lf 102266661453876) (lf 117110136283283) (lf 117110136283283)) (lf 1450033) (lf 5704933395) (lf 8389615675)) (node (node (lf 86322065875085) (lf 17047249022) (lf 86322065875085) (lf 86322065875085)) (lf 1499305) (lf 68725718556749) (lf 3195163)) (node (lf 11208532131) (lf 35738356244511) (lf 6778560549) (lf 3391829)))) (node (node (node (node (lf 1089541) (lf 3391845) (lf 1089541) (lf 1089541)) (lf 125905424130211) (lf 140200551866551) (lf 135805189808295)) (node (node (lf 1695889) (lf 102265050841116) (lf 1695889) (lf 1695889)) (lf 1417261) (lf 1679555) (lf 17248919729)) (node (node (lf 12282224791) (lf 117659958689846) (lf 12282224791) (lf 12282224791)) (lf 12953460881) (lf 1098999269653364884) (lf 141304358887647)) (node (node (lf 6375612447) (lf 139652204838996) (lf 6375612447) (lf 6375612447)) (lf 138001528610971) (lf 69825364451415) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3219847) (lf 13221601413) (lf 13221601413)) (lf 8412526037914533249156) (lf 1441187619047702560) (lf 7449960491)) (node (node (lf 14026940553) (lf 105564391079976) (lf 14026940553) (lf 14026940553)) (lf 103915728511117) (lf 15906480325) (lf 2007267)) (node (node (lf 50031738724379) (lf 12483264570) (lf 50031738724379) (lf 50031738724379)) (lf 12282388627) (lf 9076798001593970114710) (lf 3187075)) (node (lf 35736342749213) (lf 68723570860085) (lf 6510338141) (lf 3506485))) (node (node (node (lf 9731907717) (lf 11275395112) (lf 9731907717) (lf 9731907717)) (lf 6715398561535624495238) (lf 11953868503918561476612) (lf 13429788191944845590604)) (node (node (lf 29139004465171) (lf 11543273516) (lf 29139004465171) (lf 29139004465171)) (lf 7449468967) (lf 15101206733) (lf 16443416757)) (node (node (lf 51129237069845) (lf 14228676692) (lf 51129237069845) (lf 51129237069845)) (lf 30239992635415) (lf 16846151899) (lf 3211535)) (node (lf 123705863938193) (lf 103916399665325) (lf 7181475939) (lf 3506497))) (node (node (node (lf 112710479093893) (lf 14362001415) (lf 112710479093893) (lf 112710479093893)) (lf 32438747504683) (lf 13356277897) (lf 17114718443)) (node (node (lf 12147925125) (lf 12080242740) (lf 12147925125) (lf 12147925125)) (lf 26941055115281) (lf 14295916691) (lf 17114816747)) (node (node (lf 121506572230797) (lf 14362992726) (lf 121506572230797) (lf 121506572230797)) (lf 105565331554472) (lf 105180088500219139439820828) (lf 3391773)) (node (lf 12013854883) (lf 69823350956087) (lf 130307497435301) (lf 3490135))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26fe48f85431241 0x26544e0c4670a35 0x150c4cb49c38a86 0x12a400e49c5932a) (w 0x271e0fc829b0953 0x272610e822d0039 0x272e37f87010959 0x27361f1839d0591)) (q (w 0xc143ae883d0f5d 0x21143dc49cf8132 0x243a7874c93a3 0x13bc18e86aa93a7) (w 0x275e37b870c93ab 0x165a4ecc7530f75 0x277633989db8956 0x126c3a288390fd9))) (q (q (w 0x1d643f049df8012 0x2786192834a8fc3 0x208a4f1c3270691 0x1d1c3a249e59062) (w 0x20fc3af47458012 0x279e00480990e82 0x8f600680170479 0x1f644f4c84f0f85)) (q (w 0x1b624f6c36313d7 0x13bc2eb49ef8a0a 0x27ce422884293e3 0x21143ed49f58fb6) (w 0x27e64fa843e93ef 0x27ee2c185890959 0xb3416481f90539 0x27f6193834a853b)))) (q (q (q (w 0x211a4ffc7570ff9 0x8441a44a0193b2 0x281633686029407 0x281e33682350c05) (w 0xe3438682a30879 0x282e0fe82629413 0xf54506c2150691 0x284603c80c4941f)) (q (w 0x1d9a509c20d0691 0xb3250ac0990e9e 0x15a43894a1780f2 0x286e101801c9433) (w 0xd6a50ec3e106b5 0x20cc35c4a1f8212 0x288e0f280a69443 0x147a512c57b0e1d))) (q (q (w 0x2102513c0f109fe 0x1c3c4198a29909e 0x13ec29a4a2b8d72 0x28be3ac87c0945b) (w 0x28c62c685850959 0x1f1a519c84f0fb1 0x28d642987c79076 0x188a51bc4fb0a71)) (q (w 0x166c38b4a398bc2 0xce419b801c9477 0x28fe41d8852947b 0x1f32520c84f1099) (w 0x28cc42647cd8eb2 0x290e1ff843e9467 0x205a522c4fb0a75 0x2062523c843108a))))) (q (q (q (q (w 0x27d422248199036 0x292e2ff85209493 0xd92526c58b0a3d 0x12ac2ca4a4f93d6) (w 0x1d7c41f87ea94a3 0x1c6a529c0990936 0x6cc0aa4a55880e 0x1db641e876c94af)) (q (w 0x9343b9882b0f25 0x140018001022a 0x153431d849a849b 0x1eac0b782ad096a) (w 0xd1c3dd87530f02 0xa0c24d4a5987a6 0x22c0038003028a 0x296e3f58777011e))) (q (q (w 0x4fe24c813f0511 0x242252ec6110d71 0x147c28d810308ce 0x298618d86aa94bf) (w 0x20cc52e852909f1 0x15e415687a70eb6 0x840038003096a 0x9341af80af004a)) (q (w 0x13e6045808d00b6 0xde4294c37b117d 0x29761be88b88f4f 0x79c4664a6391f2) (w 0x1e9c5314a65917e 0x299e309871894c7 0x1a92534c52b0e35 0x10ec5314a6b8636)))) (q (q (q (w 0x5bc3bf87510fb6 0x2b4011802109f2 0x16c1268361015e 0xe241e0808b011a) (w 0x296409f814514b6 0x1fac3fa8793049e 0x1d0c3a487770f42 0xc000876f0ee6)) (q (w 0x8c0108007000a 0x2bc056808f004a 0x23402d824d06be 0x12d415643898116) (w 0x1dfc3d484f982de 0x1e043d584f88feb 0x298c1a387bb0ea6 0x1fd43a887db0876))) (q (q (w 0x1dec41587a289f3 0x13e41e081450512 0x14001848f0922 0x22c01280230042) (w 0x2bc056805b011a 0x24bc437801c891f 0x13e641d88208923 0x36a3d1c05b14c5)) (q (w 0x3c400e482189fe 0x13a423d8488925f 0x25144a4887314db 0x176a537c37d129e) (w 0x29ce39c8a7189d2 0x29bc45f88cd14ca 0x29be2b4865f0aea 0x29ba53ac6d30a35)))))) (q (q (q (q (q (w 0x18ec31685270c1a 0x1e3c0b782ad049e 0x1d0c3c087ab104e 0x1fa43f587530e7e) (w 0x1e8c1a38a590f76 0x8402c8007000a 0x2b404780250046 0xe2408b848f015e)) (q (w 0xd841af80010006 0x22c046805b049a 0x29be274848894b3 0x24044338a6d120d) (w 0x233253bc37b11fa 0x230c463885f14da 0x149c32f857514ee 0x13cc35c465f8c1a))) (q (q (w 0x257e4af801c94db 0x93c413862d0cbd 0x1d0c3f4878f0e7e 0x153431d8a5b0936) (w 0x1ee40b782ad068e 0x1f6c3a8877f0f52 0x1c0028a590876 0x94011802100b2)) (q (w 0x123c05780ad011e 0x40018389022e 0x16c126836106be 0x23e21c4c08b011a) (w 0x4fc52d448f86fa 0x4fe04680050f42 0xe241e983cd0f45 0x197e1bd848e8713)))) (q (q (q (w 0x235a3d1c22711d9 0x29661bd89090456 0x9ec1bd831311ad 0x27de4fb877e94b7) (w 0x243253bc16f0876 0x29ee1e88a7986f6 0x16452dca5914b5 0x234a53ec3890486)) (q (w 0xf444694a7f8af6 0x2a0e53f8a771503 0x8453e88b90f4e 0xd8405780ad0046) (w 0x22c046805b049a 0x297c369860694fb 0x242448186db08ce 0x29dc2b48a5906f6))) (q (q (w 0x286a52cc65f14f6 0x148436986d709fe 0x1b7c2338103046a 0x22dc46488cf1172) (w 0x29f452c88c310be 0x2b40118021003e 0x9341b08243015e 0x9f4045808d00b6)) (q (w 0xdf44a84a1b8712 0x297e2d5856694b3 0x1e8253dc57b12a9 0xdf446e4a7d907e) (w 0x296652c822b150b 0x2372543c3c90875 0x9ec544c37d0626 0x1f6a52cca591517))))) (q (q (q (q (w 0x2a1c1a38a8d93a2 0x16452c4a878792 0x2a1c1c4824314b3 0x9341b0835f1436) (w 0x2bc045808d00b6 0x2a3e0118025015a 0x234a548c22b04f5 0x29fc0b78a9387ae)) (q (w 0xd343dd87530f02 0x74111820294ff 0x146c36986d709fe 0x1e04549816f0ad2) (w 0x119c1a687bb0ea6 0x233c53f88c90db6 0x2a3c461885f116e 0x8c010801f1436))) (q (q (w 0xd7c12180ad004a 0x22c046805b049a 0x1e3a50dc38904fa 0x177c127828714fa) (w 0x177600280010bba 0x144c38485790cc5 0x1dbc08b84f314da 0x1e8439f8743104e)) (q (w 0x17e431d82870f3e 0x1d5c41988230ffa 0x1ef43df875b0eaa 0x1400180010f6e) (w 0xd7c0128023004e 0x16c2ee808b049a 0x1dbc08b45df811a 0x1e8427986638e86)))) (q (q (q (w 0xedc0b182850a26 0x1d543ed87fb0876 0x440f88230ea2 0x8c01380050006) (w 0x9341b080af015a 0xe24045808d00b6 0x1e3c316824e82c7 0x18ec14387a10e86)) (q (w 0x58e0b182858bf2 0x42ef834d0cbe 0x940118027000a 0x1774045824d06be) (w 0x23402d83891436 0x1d5441182848bbf 0x197c142c34d0f7a 0x8c01380050002))) (q (q (w 0x23402d85dd004a 0x15a41c28a768e13 0x1b0c1a1851f11ee 0x7427f80f101b6) (w 0x240c189827b0436 0xdec47e886711ae 0x7c2ef8709150e 0x94011802100b2)) (q (w 0x4e408780af015a 0x9341af83610486 0x16c1c48a1b0116 0xa1445c4385811a) (w 0x9c00280010f4e 0x9341af80250046 0x16c04685dd0116 0x40b188c8850b))))))) (q (q (q (q (q (q (w 0x17740128027000a 0xe14142805b011a 0x80a0b1c3891436 0x1b5c27f801d0442) (w 0x29dc2b4851f0da6 0x58c36f81031502 0x22dc1428a871172 0x286c1c288c310be)) (q (w 0x8400f827d0712 0x2bc05680250046 0x9341af83610486 0x58e045808d00b6) (w 0xaa43dd883b0f55 0x1ea2142c3d3068e 0x10ec15487db108a 0xa145318385879a))) (q (q (w 0x1dbc41f87768713 0x58c1c48a588877 0x934057836106be 0x2b4121808b011a) (w 0x84011802500b6 0xef61de816e8bbb 0x1a142efc62d12a5 0x122c23a84bf0d4e)) (q (w 0x255a384c9450bda 0x19d4399859b0e3a 0x74c35386ad0ba6 0x11d405384bf097a) (w 0x17b4274848b0e12 0x2a244398949128a 0x1cfe2838545129e 0x147c49585690779)))) (q (q (q (w 0x3c406d86c30686 0x86c54543bd89fe 0x1cfc4a583bd003a 0xdf446e8873128a) (w 0x1d6c3a9884d0f02 0x17741a687b70f76 0xd7c0b183890cbe 0x93400f80af06c2)) (q (w 0x4e4121808b011a 0x2a402d80ad021e 0x1640108023004a 0x1dcc2a181168bbb) (w 0x18b412787930e92 0x1cfe00280030002 0xd841af8a8714b5 0x22c046805b049a))) (q (q (w 0x8c01280ad015e 0x14e23c9c0590486 0x11e4244479f8dca 0x13a448589050ff7) (w 0x1514483862d0a82 0x15a41db8a76903f 0x1b0c1a1851f11ee 0x240c07884ff01b6)) (q (w 0x9ec10d801d103e 0x23f443388d70626 0x7c3c9881f86f6 0x90c087802100b2) (w 0x9341b0835f150e 0x2bc045808d00b6 0x17740118025015a 0x9401180210712))))) (q (q (q (q (w 0xd8409c80af015a 0x23402d824d06be 0x22e21c4c1630116 0xa1614285dd8f4e) (w 0x1ab23c9c5451191 0x19b418b84e90e72 0x22fc2a288cd1047 0x24bc2904a1b80b6)) (q (w 0x24be36d86d30bca 0x119c497866d0c01 0x7c50d88c90db6 0x286e02d885f1186) (w 0x296e1eb857502dd 0x19bc23a4a6391a6 0x13a439c848b0d5a 0x230c2838a6d862e))) (q (q (w 0x122c28c85da94fb 0x232453fc4e90e72 0x2334532813714fa 0x1e0445c88bf14c6) (w 0x286c1a687bb0ea6 0xa1445b87a71172 0x8c0108059003e 0x43c05780ad004a)) (q (w 0x22c046824d06be 0x3bc06d428580b6 0x1b4c36a85e5003a 0x298e2bd8a769437) (w 0x181c2338a831191 0x230c36e82351436 0x12dc23a4a1b90be 0x298a53ec489090e)))) (q (q (q (w 0xa3c45e88d3076e 0xd5c07782cb003a 0xd5e42f88c306b2 0xbb41648355058d) (w 0x74c053830b0d4e 0x12fc2608357026e 0x2334274848b08ea 0x231c46188c90a8a)) (q (w 0x13ec23d435590be 0x1a9c2e786850a3e 0x13f428f43578d5a 0x199c4fd84ad06b3) (w 0x29c230830b06ae 0x13a40e984890916 0x40c09b873f119a 0x16400f83550dbe))) (q (q (w 0x230c08780a90042 0x2a1c45c885f118e 0x234126836106be 0x9405680af0116) (w 0x286c02d88cf0046 0x2a1c45c8385116e 0xd7c0b18389050a 0x8400f824d06c2)) (q (w 0x23404580250046 0x43c05780ad00b6 0xe1c1b141638272 0x1dec08a8145065a) (w 0x1fbc3a187490ede 0x12d431d849b027e 0x5bc15682a90a9a 0x1d4c3e187810f56)))))) (q (q (q (q (q (w 0xd443db87bb0eb6 0x1c001800107a6 0x22c01280230042 0x58c05780ad011e) (w 0x181a142c65f049b 0xd5636d8467125e 0x29a142c2851509 0x1d643c2435784aa)) (q (w 0xd3c35b851286bf 0x1e043a987bb0ff2 0x1354244436182de 0x6ac053438589a6) (w 0x1044053438785ca 0x1d6621d81168713 0x2123c2c251014d 0x131e16182c5098e))) (q (q (w 0x121a50dc32506c5 0x74531c45308aa 0x2a0e192834c9503 0x1c22542c3d712a9) (w 0x141c14f8a5909d2 0x7c02c8545129e 0x1c26142830706fa 0x131c1d88a7b06c1)) (q (w 0xc1c384827105d2 0xa141be865f02b2 0x8c01280a9015a 0xd8600f8021004e) (w 0x16bc263c5411299 0xd8405381d30376 0x21cc4a48545129e 0x1d6c3e1836307e2)))) (q (q (q (w 0x197c1928a830f6e 0xdf40b183771226 0x94054810f0272 0x94413d41638046) (w 0x1c2610d830706c3 0x29660e985b10375 0x1b6c53dc4670c0d 0x254c3168951150f)) (q (w 0x86c545820104a6 0x58c4a583bd003a 0x1e044398945053e 0x197c54187bb0ea6) (w 0xa141be83771226 0x94056810f0272 0x7c02c80210046 0x806336860a82c7))) (q (q (w 0xa1628986b10e1d 0x198a1dec6f70e1d 0x1fd4154813f0a86 0x11143ed87510f52) (w 0x2a2e18680a68cc7 0x20fc3b78541022d 0x1fd4154813f151f 0x11143ed87510f52)) (q (w 0x8c01080030002 0x2bc056808b004a 0x13fc290413f879a 0x87c00e87f581e2) (w 0x2a4e23386db06aa 0x58c00f813f1206 0x2a561bd88fd11ae 0x235c0b1813f1205))))) (q (q (q (q (w 0x4331413f86f6 0x9401180210006 0xf3405780ad0116 0x1bc432d870c8cc7) (w 0x243c4868843152f 0x176c3ed87330ea2 0x74c09b8519088a 0x242c34286a69533)) (q (w 0x1ea4156862d0ca6 0x1d443ed84449537 0x2a6e1868a9b153b 0x122c0538a99027d) (w 0x198c48384e91536 0x24041e68a951212 0x8402c837b11ae 0x2bc05680a9004a))) (q (q (w 0xb1a09fc163021e 0x18742318a0b010a 0x1a9c245848905e2 0x14ea331c66d09d2) (w 0x2a4254ac4790dd2 0x2432331c22b0cc6 0xc4c3314a9987a2 0x2a4c4818545120e)) (q (w 0xddc47e81591212 0xbc430e868e8cc7 0x12fc35686a70e66 0x13a424584750946) (w 0x29644874a7d94fa 0x29661f883ff014e 0x240447e8a7d04f5 0xad41d44a7d8bda)))) (q (q (q (w 0x243c1a18703075e 0xfc41f983ff11ee 0x86c138801d103e 0xddc47a88fd053e) (w 0xc1c52c881e9537 0x15144838a7d04e6 0x2a6c480829f1206 0x29661bb88f50cc6)) (q (w 0x94c53ec62d1215 0xedc1f98a76953f 0xd0c28f88f70ad2 0x3c427f80db0d86) (w 0x29de54f827a876f 0xa3c1a08703075d 0xfcc1ff88f7121e 0x29dc139881f07e2))) (q (q (w 0x2a6c52c83b7003a 0x23f41bb88f50cc6 0x7c09f829f06f6 0x2a4011802100b2) (w 0x4e408780af015a 0xdec433413f82c6 0x27dc222413f827e 0x10ee21d8114876f)) (q (w 0x198e1a88a9d0f71 0xf240568023004a 0x4fe0b180af027e 0x1a9a0b1c3c90cc5) (w 0x2a341a8481f8ca6 0x29de422877e94b3 0x15ec22289f702dd 0xd6a4fbc8d307a2)))))))) (q (q (q (q (q (q (q (w 0x58c45c4a9b8442 0x8c01280ad015e 0x23220b1c13f00b6 0x2b4057813f13ee) (w 0x27de010802300b6 0x11ec34082590c45 0x74c2568489014e 0x1b4c27d84fd09d2)) (q (w 0x147c46684610d92 0x5bc2b485750a4a 0x11143ed87510efe 0x208400e88d307a2) (w 0x27dc08186df026e 0x217c4618a3d118e 0x43c09c813f02c6 0x2a402d80ad015e))) (q (q (w 0x7c02c80210046 0x1a062f0860082c7 0x93445b882314d9 0x230c02c801f119a) (w 0x16c45c8163117e 0x4fc4648545027e 0x29fc09b424d80b6 0x1e0452d88cd14ca)) (q (w 0xf5c1a887bb0ea6 0x22fc45c824d11a6 0x2b4087813f02c6 0x84011802500b6) (w 0x16c0b187a700b2 0x58e17580a6827f 0x9361a183410039 0x1dfe1e383cb11e1)))) (q (q (q (w 0x502411c3cb0cc5 0xd341d983250876 0x8c001800106a2 0x10ee09f808b004a) (w 0x27de20b8419014d 0x236a52dca411081 0x144a532c3c70766 0x1ddc0a185510a9a)) (q (w 0x150408b876f0e86 0x8c01380030002 0x26ba2a8c13f0116 0x22cc07e813703b6) (w 0x1dbc08b8543133a 0xecc0a087770e86 0xc00086630796 0x22c012802300b2))) (q (q (w 0x4fc08780af015a 0x1efc3ab87fd0aa2 0x1d640a0443b8876 0x110c1f985410eb3) (w 0x1d443ed80030002 0x2b404585510fee 0x1d62536c13f015e 0x1f6c22183f30a86)) (q (w 0x29f23acc0030002 0x2a4c27d8909152a 0x23f453ec543120a 0x3f409b81db120e) (w 0x43c02c8a6d1206 0x23d409f889b10ce 0x29fe00f83770876 0x1dc40a087470ef1))))) (q (q (q (q (w 0x2a0c1a68115064e 0x9401180030002 0x2a521a6c13f0116 0x254c4a6877989f6) (w 0x25444a7862d0a86 0x3f409b8a9303b6 0x251443988a11296 0x1ff42a88a9d86fa)) (q (w 0x7c1a687bf0eae 0x197c09f810f00b2 0x137c2ed4a7f94fe 0x29fe1bd8a7e953f) (w 0x110c3bb83830281 0x1dbc3ed8743088a 0x29b43fb81150ea2 0x22c00180010aa2))) (q (q (w 0x45609f80af015a 0xa220a0c6d30a3d 0xa2615482ad0c76 0x2324154c0fd026d) (w 0x1efc3ab87fd0aa2 0x7640878059069a 0x4fc44b843b117e 0x21a1a6c05b14fe)) (q (w 0xe0e0c9852508c2 0x10ee1e7865b0e25 0x210c1c1856911a6 0x22dc46787590ea2) (w 0x1b7c1ad8221044a 0x3ec51e8821003a 0x217c0878139112e 0xd8a1c1c8c3003e)))) (q (q (q (w 0x1d6c46787c30e7e 0x1f641f9832d08ce 0x60c22288bd0a4a 0x23341c183b107c2) (w 0xaa41b981db1176 0x22c08a88c90dbe 0x2bc05680a9011a 0x22e409f889701f6)) (q (w 0x16c0878a7f069a 0xd3445c87a700b2 0x59a08ac05b14fe 0x27643c0413f876e) (w 0xd1e0b38347069b 0xe0e3ad884d0e35 0xeba1dbc21b0585 0xd0414a83a702f2))) (q (q (w 0xd422a8c0ed003a 0x59e1e48167069a 0x4fa1a6c307014d 0x58a39fc1671532) (w 0x58e1d483ad0356 0x226c33183cb1165 0x103c1c4473f8e7e 0xc9454283468713)) (q (w 0xddc1be865f1226 0x2b405781150e7e 0x1d660108023004a 0x1dd424d874f0fe1) (w 0x1dd61be88a08e9f 0xa2454e8a8f0f41 0x2a0c3dd87530f56 0x7c00280030002)))))) (q (q (q (q (q (w 0x94011802100b2 0x43c057808d0116 0x1cfc3ac87748eef 0x2b401280230042) (w 0xb0a39fc115015e 0x1c0c4de4759860e 0x1e060a584ac8eeb 0x147a3fbc1db026d)) (q (w 0xf2c49f4a3d89f6 0x52400e4a6d8766 0x1dd41d383a9052a 0x93422183f107fe) (w 0x1ee43a88a630fb6 0xedc00e4a7f9506 0x29c53f8926876f 0xffc3ba83a894ff))) (q (q (w 0x1f6c126844307e2 0x2a0c3dc875114c6 0x1dd614783ac8887 0x29fc0a38443124d) (w 0xec41bb8a6d070a 0x198c1e588910796 0x1d6c3e7838e8887 0x23d43ec832d07e6)) (q (w 0x243437b8377088a 0x2b40578443022a 0x16401180250152 0x14e2331c73f003e) (w 0xeb43628a6d8d9e 0xa3c05381470b5e 0xa2446b83e30e12 0x24143b787430f42)))) (q (q (q (w 0x1d443d48541022e 0x3b4222801d0fb6 0x76c15481371206 0x22c00280030002) (w 0x23dc1268901011a 0x110c47e88670cc6 0x2b4057810f0e7e 0x8401180250152)) (q (w 0x240a144c01f00b2 0xa24483854514fa 0x43c221886711fa 0x9405480ad015e) (w 0x1cfc00f80590046 0x110c1dc890c8513 0x9405480ad015e 0x1cfc00f80590046))) (q (q (w 0x51c05346638512 0x9342a883a90f53 0x1cfc221890c8aa3 0x9405480ad015e) (w 0x29f600f80590046 0x51c0bb8759014d 0x9cc04082c28eb3 0x1c143838203095a)) (q (w 0xa3c3ac83ad0d9a 0x29f41e788d70436 0x76c09b80ed003a 0x93414483b11202) (w 0x23f4433866311ee 0x2bc087873f0886 0x8c01280a9015a 0xeda53ec01f00b2))))) (q (q (q (q (w 0x80a1dbc14902e6 0x1b3400e82ef0436 0xedc0b18821074a 0x72c05383070516) (w 0x235c48180fd0552 0x241c48683cf0a8a 0x198c47b824d14fa 0x110c433890111fa)) (q (w 0x2a405680af021e 0x7c02c8023004a 0xa2614483b10e7e 0xede2d686e50e55) (w 0x45a221c37d12a9 0x151454e46638e9e 0x16400f837d129e 0x198a3a7c159021e))) (q (q (w 0x150431d85770ada 0x211c1c8870d0e1e 0x1bdc3ad87530f9e 0x24ac3db87bb064a) (w 0xdf44a583511226 0x76c22182a906ee 0x1c00180010e9e 0x22c012802300b2)) (q (w 0x110e08a810f011e 0x1b341b182430405 0x1d641d283ad07e2 0x3b400e821b051e) (w 0x253a331c3e3049a 0x4dc0ed874f8a8a 0x1ddc54e88dd0cc6 0x110c3ad83810f86)))) (q (q (q (w 0x244c4a487b7064a 0x7c1bb837d06a2 0x298c0ac80250046 0x110e02c80a9021e) (w 0x25523acc3bf12a9 0x198c3bbc8dd07aa 0x76c09b87591256 0x1f0c192894914c6)) (q (w 0x244c54187b70eb6 0x2a41be802506ee 0x1d3c00f80590046 0x7c221837d153a) (w 0x110e0ac810f00b2 0x198e2108423014d 0x21ca3acc9730039 0xa2432f844306fa))) (q (q (w 0x642144c37b0e7e 0x1d5c3c142bd857a 0x197e20d83a68887 0x126a39fc3df0751) (w 0x179430147838fd6 0x298e0a4882092e7 0x13d627a856d0a25 0x1b6c233822b0401)) (q (w 0x29f623386008403 0x197a3d4c28b0f51 0x10741d4465f8516 0x29fe32f80a7028e) (w 0x1c3a542c5af014d 0xc9445d4a8f8d66 0xf5c45f834706ea 0x13c429c416782ce))))))) (q (q (q (q (q (q (w 0x235435c86e50b5a 0xe3c14384070c82 0xb221a3c6f70722 0x29c184870d0ca6) (w 0xe94377814702ee 0x9341c4828f0aa2 0x1414f8347117a 0x230c076801d118e)) (q (w 0x126a002c85f003e 0x5de15686570cba 0x5dc45b83e70009 0x2a4047808d000e) (w 0x1d6c41987cf064a 0x1d4c42387ab0f6e 0x151446681370f76 0x1d0c3f587a11196))) (q (q (w 0x22c2a081170ede 0x1ff427a80010006 0x22ec54187bf0eae 0x76415488c906ea) (w 0x225c0578823117e 0x94056811502ce 0x234c02c810f0042 0x8c144805b1172)) (q (w 0x19dc38b4005804e 0x235446884af0936 0x1c1c3818a95095a 0xe9c36786ef0e0a) (w 0x22f41268389051e 0xec41ea83bf116e 0x203c27a85a3000a 0x1dc43a187470fd6)))) (q (q (q (w 0x45c465801d0ede 0x1ff409b854101da 0x1efc3ad8757109a 0x232454185450f6e) (w 0x7641ba82a91176 0x59c44b8823117e 0xc00088b911a6 0x8402c801f000e)) (q (w 0x22c0128023004e 0x2bc05680a9011e 0x231c4618115021e 0x602d828910be) (w 0x233a001c3d1027d 0x234423380058c5a 0x1b7c27d8a950a42 0x15142a188c91196))) (q (q (w 0x3ec09b81db119a 0x234c3d38003112e 0x43c08a82890002 0x16c011802100b2) (w 0xd92000c0af015a 0x1ff41424003880e 0x1efc3a98757108e 0x20ec3fc40078f76)) (q (w 0x1c3c28988470043 0x1c1a786b30d6e 0x7640ed894e8047 0x1a1c18686aa804b) (w 0x1af403c8a7e804f 0x1acc38d405b8d86 0x23637e838c8117 0x2be0d985610b71))))) (q (q (q (q (w 0x11e454a86d30c4d 0x4fe41d8846822b 0x1c320b3ca010e19 0x1bc445a41778de2) (w 0x1d02142c7331166 0x9244f34289907e 0xd941b181110496 0xc9c1d983488223)) (q (w 0x30417380a68493 0xd1e23c853c85cf 0x29a27ac4ed014d 0x146a2a8c31f061e) (w 0x1b3c4e5858908c2 0x1b3439446418d7a 0x18c23484868e87 0xd5431988ae8e8f))) (q (q (w 0x189c12981f7112e 0x4743a3801d0bd2 0x216c23c86e9152a 0x14821aac4fb1146) (w 0x1b6c23387538202 0x225c4578a930eaf 0xd5445886310c5a 0x150c45488ab09f6)) (q (w 0xd56451885b0a8a 0x19943d0c5e30c01 0x119c28d89fb0ff3 0x36a3fec4fb0db6) (w 0x8c29c80dd0d96 0x165c1ea85550ab6 0x226c44c811d1166 0x87c117822b003a)))) (q (q (q (w 0x22a442d8603040a 0x116c45188a70ffa 0x1b4245846b08c6 0x8e2b488ad09d2) (w 0xc94407c0070695 0x374077889b07aa 0x1b2c37680db113a 0x2282411c11d0a72)) (q (w 0x4dc0de81e71486 0xdec44d810d07aa 0x1c2c42187510fb6 0x1b9444e88b50de2) (w 0x226441185390dda 0x229c3fe88a908b6 0x13a4036848b08d6 0x4c42ec4a439146))) (q (q (w 0x1b640ff827b0d3e 0x208c00e8a430a66 0x22642aa85590ab6 0x19b42ff88b30b2e) (w 0x216c2b480230ca6 0x228c45387fd1152 0x11ac231845b0912 0x22b4274806d0916)) (q (w 0x7943c2827a8047 0x17442e9869f03a6 0x180c33284ad0b4e 0x299c1b14533843e) (w 0x1f643ad87c3109a 0x226c19283cb087e 0x228444e837b07fe 0x6f437688b51166)))))) (q (q (q (q (q (w 0x14e43998739050a 0x1e1627485d10ba6 0x172c0f28a8b0d59 0x1a9c32686d88b97) (w 0x172c09b827901a6 0x14bc25686650c06 0x4743c285af0b4e 0x216c0118533003a)) (q (w 0x118c24488a71146 0x13a4036848b08d6 0x169c29c4023915a 0x178c00e84ad023a) (w 0x210213cc6c70bca 0x1c3c1b2852f93d2 0x22d445083cb07fe 0x1ccc39c82850ad2))) (q (q (w 0xc9409885d90ba6 0x14e40878123113a 0x213c3db453389d2 0x1c6c1a58785909a) (w 0x22741e583ff064a 0x1ce41bb80dd1142 0x165c37885db026e 0x169c29888b50b96)) (q (w 0x14cc2cd85ad0b5e 0x1b742fe88b31136 0x216c13c80230d76 0x122445188a70ffa) (w 0x1b4245846b08c6 0x180a011c8ad09d2 0x743328279843e 0x1b4c2808503095a)))) (q (q (q (w 0x118c23580230d82 0x228c42d806d0916 0x22bc3188897114e 0x8e45684e90c5a) (w 0x150424184671151 0x13a401188ab08f6 0x216c458862d115e 0x8e45688a71146)) (q (w 0x27ec25684fd0a35 0x119c300866b0cca 0x188a299c5e10db6 0x7425682530cfa) (w 0x1b2436984ff09fa 0x283c50081768b97 0x272444d832507aa 0x199c10188b31132))) (q (q (w 0x228c42d86530c92 0x208e51487ce8ffb 0xffc196808d02ee 0x226444f865b079e) (w 0x9f414c88b31142 0x1a9c32887390626 0x22d444e87fd0d46 0x1b1436586e30dd6)) (q (w 0x216c00e82530c46 0x29a3fec67d1146 0xc7418681370232 0x173e35186a70b9e) (w 0x90613d837b0481 0xf3c44fc3ff0879 0x90417b831b1142 0x226442187510fb6))))) (q (q (q (q (w 0x173c32986670e16 0x22742b488b30de2 0x1bac30f851f116a 0x229c42d86bb0dc6) (w 0x90607880170cfa 0x1f0c4268a6906d1 0x22641e7870c8b9f 0x194c33388b31082)) (q (w 0xffc2e786a70eb6 0x1ce414288b51142 0x227413986ab0e66 0x904311824304ae) (w 0x906457867d0ffa 0xf2c2e78a2902ed 0x194c45a88a107fe 0x226c3998739050a))) (q (q (w 0x1b7c35586a71166 0x74078851f04e6 0x95c129861d113a 0x9ce451885b0486) (w 0xf2c13d82050691 0x188c44d8699064a 0xd2a142c6bb0dbe 0x40c44d83250796)) (q (w 0xa16142851f01ba 0xc9428f81031135 0x14ac31183650d76 0x213438c871b0cea) (w 0xc4c44c45cf8f86 0x2a0c102821504f6 0x1d4606e81031136 0xf2c2ed81bd087d)))) (q (q (q (w 0x1b7c459889b050a 0x1edc3ec87510a3e 0x1d4637888b2850b 0x1d6e39c81e70bb5) (w 0xffc142884f0b9d 0x228413988af0ea2 0x172c12089fb0eb6 0x122c234885b08c2)) (q (w 0x228c299806d0912 0x13a445385411152 0x16a43934273915a 0x1b8c34186410e66) (w 0x173e1bb889c850b 0x12b414288b504e6 0x172c24485330482 0x1b4245846108d2))) (q (q (w 0x150445488ad09d2 0x90642d88a3114e 0x27ec00e80f10a3d 0x90435f85e70bd2) (w 0x122c23084690b96 0x22bc319889700da 0x228c42d84e90a66 0x22a401188ad114e)) (q (w 0x140429a42418a82 0x1b444b42738b4e 0xa1623188af0c66 0x14ce33e85e70c41) (w 0x12241398285095a 0x11e437484e90906 0x228c01182411156 0xd54011c8ad114e))))))))) (q (q (q (q (q (q (q (q (w 0x8c423986068483 0x178453d42858db6 0x8dc111801c86ab 0x1cf441e876a8b97) (w 0x29a075c00901d6 0x552320c1ad0182 0xf541a447518ab6 0x1dae357870c8eb7)) (q (w 0x1ff638d8a5b0e1d 0x210e4cd85411349 0xd9a42dc6eb0dda 0xd8a451c04d009e) (w 0x11e431349c9848e 0x288a4fdc5e10dd2 0xc9c5094a2383a6 0x11ac3034a298776))) (q (q (w 0x19b42e586049487 0x29ee0d7815694d3 0x1fba541c0810599 0x1d26405849b0e92) (w 0x2a523f7c3b50879 0x2040ca480b8246 0x1b3435e86029527 0x29ee06b8a7a9533)) (q (w 0x1b1454ec1230a75 0x1fb424d4aa18d9e 0x2a8e11a835a8fdb 0x1e6a552c11d01b5) (w 0x6cc0ab47558eaa 0x1d7e3af80988f37 0x29a553c7db087d 0x12b2554c3150612)))) (q (q (q (w 0x14fa555c7050e0e 0x27f229fc10f0b36 0xc943ad49fd877e 0x18842f384ac955b) (w 0x121a557c47904e6 0x3b400e4ab180da 0x1b042924ab381f2 0xfc41b7451d8a3a)) (q (w 0x2ad61dc89d68a4b 0x1b7c29086d706b5 0x2ae61df83bc956f 0x147255dc50301b5) (w 0xc941b34abd8b16 0xc9c1d9834a957f 0x2b0e121836e9583 0xd6a562c6530e25))) (q (q (w 0x1aaa563c33507be 0x27ac21f4ac98c86 0x2b362a189a89597 0x26f2567c7f10935) (w 0x1c3a568c9570796 0x2b5637b8ad38aea 0x14ec29e85010b71 0x1b8c341862095af)) (q (w 0x2b6e036848a95b3 0x223f3c8390fcd 0x65256ec83d0e7a 0x1c6a56fc07903ae) (w 0x1a0c3114ae18de2 0x2b9635d86bf15c7 0xd3e19383bf069d 0x954573c6850c45))))) (q (q (q (q (w 0x80a574c6bb0d7e 0xa3c1614aeb851e 0x193c14d4aed8436 0x8ac33682cc95df) (w 0xf5445088dd00f2 0x2bc618e83b107ae 0x166c3dd8a3f0e2d 0x15a428785d30696)) (q (w 0x43c2cd8538947f 0x21341b3871715e7 0x1c3c420884f0f86 0xddc4898325147e) (w 0x1bc42a0894d1446 0x1ccc33a824312ae 0x2bc435686a704f6 0x252404e806b063a))) (q (q (w 0x1b0435d84e910e6 0x2bc630186db1296 0x28fc09b80dd101d 0x29c51183250242) (w 0xddc178845b1226 0x2534036827b0916 0x1bc443989490a82 0xa4c347480f8cea)) (q (w 0x24ac33682c50516 0xec41ea83bf11ba 0x4fc3874a3f9292 0x21bc0534af58f76) (w 0x2be631888ca95ef 0xd2a57dc5e115b1 0x18c44d64afd95ea 0x1a8c18d8683119a)))) (q (q (q (w 0x12842c94aff8d5a 0x1a0c51c45938b32 0x196c37189ab0b33 0x27243888243135a) (w 0x20ec3e1884706c6 0x28a43db87bb109e 0x24e4490832d0dee 0xf541f88413082a)) (q (w 0x26b437185989603 0xd8c4e482430b33 0x1a6e34d8afe9607 0x4da582c5e10c41) (w 0xd9c02c8b07821e 0x28e2584c2f704de 0x90c12389ad0dc6 0x166234dc69b1612))) (q (q (w 0x26822ccc243048e 0x2c2e2da8b098a82 0x6040bd869b0895 0x164c0ec8b0b0376) (w 0x16641b3810f0a0e 0x1a1c352417b864a 0x12e457f469b814e 0x1fc424d85490b22)) (q (w 0x2a404c87670fae 0xf7449c84050d36 0x195c0bd85510896 0x259444186530cba) (w 0x1cd44c188851302 0x2c04283859303b2 0x1ee442287990ad2 0x2c0c2cc8367034a)))))) (q (q (q (q (q (w 0x2ab43db884f0f86 0xdd44908325041a 0xeaa0bdc37d119a 0x1544155814704fa) (w 0x24e41ee844b05ee 0x221438886ef0dee 0x5ec4d542ab9306 0x1cd41ea82ab0cb6)) (q (w 0x2c04283859303b2 0x20ec3d588470ad2 0xdd44908aad0f76 0x253c1be88cd041a) (w 0x954346862282f7 0x182c35f86048557 0x16661be88ce880b 0x182e26c84d30d55))) (q (q (w 0x5ea34dc8471589 0x13a4351417b8a8a 0x13a42d685d88ecf 0x1ee625189da8f57) (w 0x16b40138a230bb1 0x25243998541129a 0x1fc60bd84e910e6 0x1cb639786c50e59)) (q (w 0x1fc2397c0670189 0x1b43fd47f186fa 0x276e09080a68ff7 0x2bfe2128427014d) (w 0x1c4432d860112a1 0x28a43dd883b108e 0x272c49584bd0986 0x1b3435e86ef0e06)))) (q (q (q (w 0x25244a283d50ad2 0x131a3f8c7f1117e 0x288a580c72b0b5a 0x1cac2ec872705e6) (w 0x253427486e50b5a 0x1ccc43989490a82 0x1fc60bd87f11607 0x154402880570911)) (q (w 0x79c39b85d90b62 0x2c3639b86ab1617 0x1cdc58684d70bb1 0x120a586c4e903ce) (w 0x12b4587c45308aa 0x176435685550986 0x136433f84e91616 0x2c2e39b81e7161a))) (q (q (w 0x2c364618a31112d 0x233a588c3251425 0x1fc2589c215041a 0x28ea0bdc17b1616) (w 0x188429e87f18cea 0x28ee37484790bc2 0x2c2e25e84b90905 0x13ac34589db0a79)) (q (w 0x122455784ad0b8e 0x1ba423c82731616 0x155c2aa85348d17 0x11e4585859113b7) (w 0x79c2c94aaf8dd2 0x2a144654b1583b2 0xc6c187831f10be 0x190c2564a8589ae))))) (q (q (q (q (w 0x2c5e35586ad0986 0x223458cc5af0aa1 0x2bd258dc4d7134a 0x26a41a88af58de2) (w 0x2c2c011847901ce 0x15042a285690b1a 0x222458c89a28047 0x12b433e86a30cca)) (q (w 0x150458b8b1b0046 0x155426b84e90e72 0x2a1410686330c62 0x135c2aa8b0f162e) (w 0xf5439c84e90bb2 0xdf446640238a82 0x2c664d68631150b 0x150401189a1155e))) (q (q (w 0x8e2838b150a8a 0x181625e84c30c09 0x13cc4a681230a71 0x166c30786b909e2) (w 0x28ea278c71b0e32 0x25344a889530246 0x22fc2a086330c62 0x2104427884d06ee)) (q (w 0xf5458dc6f10e1e 0x5ec01189570ad2 0x254c3088366963b 0x22843fb868b021e) (w 0x253c4a6806d0d72 0x22fc06e850b01ce 0x284c1a585450a82 0x1f0458e8913064a)))) (q (q (q (w 0x213c3f187c31066 0x1bc438788411096 0x25144a4887312ae 0x15a41ea817b0046) (w 0x255c578880e8047 0x28fc178868f0c96 0x2a4435686a70e66 0x2544274822b0cda)) (q (w 0x1a2c4a9862d1512 0x15044a7894d00da 0x21cc4a489450a8a 0x14e20bdc02311ba) (w 0x9341d6450b823a 0x12b2308c07d02fe 0xa44328464b8e0a 0x11ac301801d0d7a))) (q (q (w 0x1a2e3368a690b96 0x1b1430182af0ca1 0x5c12f86230d76 0x19f4353830b0d16) (w 0x19b42c884ad09d2 0xc2c12f468b8bc2 0x131a3e1c6a70c46 0x1f0c342825f13f6)) (q (w 0x181430082230d76 0x19b443984bd0972 0x254c2f0802311ba 0x22fc31989510c62) (w 0x11e429a460582f6 0x15044a686e90f87 0x181434585570aaa 0x21cc4a489450a0e))))))) (q (q (q (q (q (q (w 0x18cc4a8863112a6 0x8c46e817b117e 0x16b4536872a8c0b 0xc24225468b8dca) (w 0x1aa2407c9f7014e 0x176251fc67f0cce 0x13a426b88a703c2 0x29a60ac8596914f)) (q (w 0x229e24e84a5114e 0x1aaa14ec4c50539 0x104c2254a6d8d06 0x23a258ec3db15e3) (w 0x154458b4b1f8a82 0x2c542ec85550b5e 0x218c472854111d2 0x13a439c850711c2))) (q (q (w 0x11d622984749643 0x1554587cb0f162d 0x13a439c8b150bb2 0x19bc3544b15862e) (w 0x1bc41928afc962f 0x2c844538b149647 0x2842453c5070e72 0x156c1d44a1189da)) (q (w 0x1f41264b158ab2 0x2c562ad8b150316 0x2ae23d4c7a90591 0x1514584413f827e) (w 0x2c8619289c89613 0x2c2455785451631 0xe92453c8a70a0e 0xa2c1d2c3ab0da2)))) (q (q (q (w 0x1a0c3a18ad88757 0x1d8e41587628e87 0xa3c1598ab30315 0x4da557c147074a) (w 0x12942cb405980b2 0x1ba41a344a5893a 0x2c66378870e868f 0x14de29b86c90a79)) (q (w 0x1f0412080e713f9 0x14f655c884b0fc6 0x2c9626b84d30bb1 0x2c9e09085af0a6d) (w 0x2bf61eb80e715f9 0x181601188a70c09 0x229e336822b0809 0x2ca63ae883d0f0d))) (q (q (w 0x262595c0dd026d 0x2bbc3944b299652 0xe941d486cb0682 0xc3c39a8551028e) (w 0x2cb6381841307ba 0x1c1416483e30c21 0x294a308ca310526 0x1c5c597c5a10b3e)) (q (w 0x2cce53d81369663 0xe9a59ac4ef147d 0x2cb45784b378d96 0x2cdc3944af187ba) (w 0x2cb638286430c92 0x254a59bc66d0809 0xa3c00e4b3988f2 0x12e426186a89677))))) (q (q (q (q (w 0x18141ba874e967b 0x1ccc59a8afe967f 0x9f410282c4966b 0x1f3c3e0838d0692) (w 0x2104425884f0fc6 0xc9c37b83bf1572 0x25142b486111256 0xb1a5a0c8731292)) (q (w 0xe341a4827d040a 0x213c3f187cf0f82 0x24ac420884b064e 0xec41f181890e1e) (w 0x2cd44ab8b410de2 0x28c443985690cce 0x18141f88949128a 0x171c3544b41967e))) (q (q (w 0x29c08f81bb0b92 0x1e40bf828d0c9e 0x81416682c503b6 0x24ac1df83270692) (w 0x28c433388730c22 0x1ca20ddc949128a 0x2d0e4e5828d8cfe 0x24ac09fc13f0f75)) (q (w 0x21cc2b486110376 0x25244a28a310cce 0x184627486a68377 0xd2410282c70c9e) (w 0x2ae442587e30f82 0xf8c0c4892b064e 0x15a433381bb0762 0x25244a28a310c0a)))) (q (q (q (w 0xe9a0ddcb41167e 0xcec5a0c7050526 0xcec1f18b40968b 0x1b9c3998b42968f) (w 0x13c459c4b4392ae 0x20cc42686ed0a6e 0x21042a0884f129a 0x1bc44958ab9064e)) (q (w 0x255c20e81b9036a 0x18142b48aff014e 0xc641f888731292 0x13c60dd81b585ca) (w 0x18c44a68a3b12a5 0x47c5a18b398a82 0x1f041a4821112a2 0x212c42787e3109a))) (q (q (w 0x22fc55c80a71082 0x15a454483190616 0x6ec439858d0046 0x24ac1df86f7064e) (w 0x251451884f1168e 0x6ee3028b3f1292 0x14da278c93315ed 0xdd40dd4a318246)) (q (w 0x19b44a841bb8c0a 0x22fa308c6330c22 0x1c6433a861102f6 0x1c3c420884f109a) (w 0x15a420f89570de2 0xf5c28385930c0a 0x5ee1f881bb1142 0x24ac19386f715f9)))))) (q (q (q (q (q (w 0x6ec450856902f6 0x18460118a8882f7 0x131a0bdc1b502f5 0xddc30241b58dda) (w 0x2c063998b0095ef 0x272c1f584c30539 0x18cc4a8429d8e06 0x48c4268b3907d7)) (q (w 0x1504420894d109e 0x1aa259cc6f10e1e 0xa7425c84c30d0e 0xd143998b011396) (w 0x141c25287b90b26 0x6ec0da817b128a 0xf5c59c89570c0a 0x15a430281bb1142))) (q (q (w 0x184414ecaf7117e 0x2bde18c829c8c23 0x272c2d884b90bb1 0x1ccc5808a23014e) (w 0x272e43989450616 0x272a580c5ad0e61 0x22fc59c895715ee 0x141c25285930c22)) (q (w 0x22841eb81b502f6 0xa742b486050376 0x130c26282c882f7 0x15642aa872a8377) (w 0x18141ba817a853b 0x12962cd853482f7 0x18140bd837511b9 0x9453840238046)))) (q (q (q (w 0x20ac3c4417b929e 0x15140bd46058f66 0xe74161417b8046 0x92308c3e30322) (w 0x1b4c31147898a8a 0x13a42e947b38a72 0x1fac41f88289057 0x2aca3f5c49b0cf6)) (q (w 0x14c405387f70e12 0x20ac50884890372 0x174a384c06d09d2 0x1c84331882989d6) (w 0x254c4fd89509397 0x10c4318863305de 0x20ac38481b9117e 0x8c2a0894d1396))) (q (q (w 0x5ec4398949128a 0x1c262b88025129e 0x10ae21680a30855 0x15c44a787090e66) (w 0x207c385442d82f6 0x2134179884f1082 0x166c0dc871b0862 0x255c37884e91056)) (q (w 0x1d3c39983f10046 0x1cea216c42d02f6 0x10b40ed81d70cc6 0x10b60bd88731292) (w 0x15144a780251055 0x5ec216842b0e42 0x13bc2ed417b8046 0x93455583ac885b))))) (q (q (q (q (w 0x64404082b300fa 0x1c261f181ab0362 0x25143848319014d 0x1c2617288731292) (w 0x15144a787330ba9 0x10ac21481ab0372 0x5ec17280230e12 0x6ae0348a1082f7)) (q (w 0x10ae08c850501b5 0x74256814701da 0xa3c149824d014e 0xb14541807d0516) (w 0xe9a384c3e3059a 0x1e4384474f8e0a 0xe92384c3e3059a 0x199c256814b057a))) (q (q (w 0x192a15ec3e30cde 0x9341d283a70296 0x3b407c8b3a849b 0xf8c03c8adf0592) (w 0xf8c3d481908c97 0x1f415b824c8f53 0x1c2432587a90102 0xa3c1d3470987c6)) (q (w 0xaf615e87088f53 0x21cc4a489450046 0x143c55c47098f12 0x213c3e0884113fa) (w 0x2b8442c884d0fc6 0x166c2d68957080e 0x8c2a0894d1056 0x15140128545129e)))) (q (q (q (w 0x1c2638489cb9256 0x284618c830b014d 0x1c244a283e3155e 0x932555c94910e6) (w 0xf8c04082b300fa 0x2aac0e58a10849b 0x1c264a488730e12 0x272a510c84f1441)) (q (w 0x5ee489817b0e12 0x644384c1471421 0x2aae27485d09397 0x1bc44a78b0312ad) (w 0x15ec57e85450dde 0x244c0bd88a1064a 0x19bc333878082f7 0x29c03c864b0322))) (q (q (w 0xf8c15e841b083a 0x1e061bb88be8c97 0x20ac2d68b1b12ad 0x15142a0894f129a) (w 0x22841eb857b0046 0x2514011864b155f 0x192e0bd88731292 0x2ce44ab87031601)) (q (w 0xdbc1bb82f1117e 0x253451181230836 0x6d42a28541129e 0x1e2445083d70af6) (w 0x5ec19d88731292 0x2c5c256464b8c96 0x1ccc4f885a90e4a 0x26c277842f166a)))))))) (q (q (q (q (q (q (w 0x166c1c14789813a 0x143c4fe882b0f6e 0x8c3c48aff12ae 0x5ec4398949128a) (w 0x24ac2a2894f0dee 0x168a1c1c3f10c96 0x2b842a0854f0346 0x1f5c57f881512ae)) (q (w 0x240c6874d00f2 0x7c406e80e901c2 0xe344fe83490272 0x1f3c42687c1071e) (w 0x2104425884f0fc6 0x8c1f883831572 0x25244a3894310e2 0x1bdc193817b10e6))) (q (q (w 0x192c4958545077e 0x20f441386608347 0x17bc1c1c49b0fd2 0x211c35c870d0c72) (w 0x1eec427883b1066 0x143c28489fd0f6e 0x251c4a1856d0aee 0x126e1df86f7064e)) (q (w 0x2ce44ab87330d15 0x25340918377117e 0xa7c0d1849b0a82 0x15144a783bf02f6) (w 0x14f20d1c64b1256 0x68c2a7c8a10af6 0x1e320d1c64b1256 0x2410c873d107a)))) (q (q (q (w 0x1514012854e8433 0x192c49581a30a9f 0x18e633782c88347 0x21cc4a4841d1421) (w 0x2842325c1a302f6 0x1a842e94661884e 0x8c21781b90baa 0x21cc4a4866105ca)) (q (w 0x253c32581a302f6 0x1794101464b8a8a 0x68c12689ca8cc3 0x25144a488730c96) (w 0x29c2126c02307c6 0x22fc59c89570e66 0x27f406e87f700da 0x25343f181230f82))) (q (q (w 0x126c38785411096 0x253c1df86f70046 0x24ac0bd829f0a8a 0x9360bd8aaf049a) (w 0xb8c362813106dd 0xcec1f18a7f0836 0x153c0e5892b014e 0x3040bd88731292)) (q (w 0xe1a24dc1a3049a 0xb8c1b743878182 0x253419d8a230246 0x15142a0892b129e) (w 0x252443983870a7a 0x126c450857b036a 0x5ee0d1817b049a 0x172c0d1c6331355))))) (q (q (q (q (w 0x10b20dac967119a 0xdf42a281b50e72 0x1e456f861101da 0x1f3a126c3e70712) (w 0x126e3db842d909e 0x1bdc1df89fd071e 0x153e4908939064a 0x15142a787370ba9)) (q (w 0x3b409c81570ac2 0x2b7c219819101ba 0xf9c04e809b00f2 0x68a219c24d07e2) (w 0x9f416241a38cda 0x3b43e781b5071a 0x4e43db818f109e 0x2484192854f13fa))) (q (q (w 0x1f520dac939077e 0x212c1c7854f8fc6 0x143c0c78ab90272 0x1c322e5c3bf01ba) (w 0x1eec329883b108e 0xefc2e589fd036a 0x26c449c83250de2 0xfc41f385451242)) (q (w 0xdf421989f7049a 0x8c539802302f6 0x15144b3424d82f6 0xaf61268023057a) (w 0x68e2a281a31199 0x6d2148c2910589 0xc9437884070b96 0x151449089b11272)))) (q (q (q (w 0xf9c1be82bd0346 0x112c39a802302f6 0x1ce40bd83e7049a 0x5ec1f3824d0896) (w 0x260a0d1c17b06ea 0x134c26b85450ba6 0x220d1c0230346 0x95417a41b58e82)) (q (w 0xaf639a8b1c849b 0xaf42a28a731361 0x2bf2219c17b0046 0xa243b745cb8af6) (w 0x262144c1170012 0x29cc45646118ec6 0x151437883250b96 0x1a2e23c8ab08c97))) (q (q (w 0x15143258a731241 0x68c0bd80230866 0x1882219c17b06ea 0x24e2325c6e908f2) (w 0x9042bd853d14e6 0x8c0d184330a8a 0x135c057417b82f6 0x68e1768aee815f)) (q (w 0x11ea219c4d90d1d 0x135c2db447b88aa 0x16de26b85ba8a7b 0x27122dcc4d70b71) (w 0x15413145bb9612 0x97e02a825e84c7 0x282a130c05504c1 0x14c095468f85d2)))))) (q (q (q (q (w 0x190626b86408257 0xb9a1aac6db06a9 0x1b7450342e789b2 0x45e02681168d43) (w 0x117a265c4cb09b9 0x133c2d1445f889a 0x168e26785a489bb 0x93a2d2c4d10cf5)) (q (w 0xcb4001424f809e 0x197e19d865e8007 0xaaa33dc1e714e5 0x231c58642ab8dc6) (w 0xaf618b82bc8d8b 0x270a08ac6e90229 0x1164497473d8a8a 0x16e1f1805a8e83))) (q (q (w 0x29fa3a6c4d10fd5 0x182c58747638676 0xaf615e8af08c17 0x223c4c4a71629) (w 0x1d8404c40098e96 0x1d763ae80988e97 0x2d204cc7650131 0x201c2a940b58ed2)) (q (w 0x1d8641a86b88aa7 0x154a35cc8370d71 0x20c44124553909e 0x1da640d87fe8ecb) (w 0x1f4205ac81b0169 0x21143b0478d908a 0x1ae641d86b88ec3 0x1e723d6c7e30f59)))) (w 0x20f43ae479d8fc6 0x6d641f81b48ebb 0x1dc23c1c83f0f05 0x7719072)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12645524643845),(1,1396185707433091094),(2,125355600699432),(3,93394131665626430660116500),(4,14831479491530791632900),(16,3449173),(17,995364242830393397),(18,88521222914112),(19,1153061706299465897),(44,87970997764105),(45,606652885829453025520542392454),(69,1720444882952634419),(70,94905362591999278646181930),(76,14831533541324195233798),(87,139653010940059),(90,129660245848911147956273160),(117,207993875130472236912331505668),(136,3456755716564354659121853755961995210138894340),(138,127008022773910),(139,1252047977422446610),(149,963870386419851410),(159,1391681010508718133),(160,1099003118413848724),(177,5071112489035516588560464538108038),(179,1391681012522385468),(187,1711437685778645052),(189,435807185773713844138603446325),(209,131403183644834),(213,792728652911714449),(218,14499438098204019703812),(221,8154384221869138354346),(256,125908376985769),(268,2028404381750012634529708617285636),(286,1026915284316102803),(288,1277980),(292,1387144423317872676),(294,71939609518613187676946601),(295,10847144907794660253730),(303,819750800968704162),(304,1035923583082487970),(305,1035927981531652258),(313,1108009218089869510),(316,9003074083391569993891),(322,1031448573777354885),(324,212945635287622766310694371332),(326,9445881521099734081726),(328,71335294173751263376998563),(334,9445881518899032973502),(340,959354692097458312),(341,1148544913740521641),(350,633902376736042989269732794502),(371,1076457628526428294),(419,127008492937366),(422,62266210636771150550663302),(423,11363757331797655191572),(426,127008962683044),(427,69823066902503360025460870),(428,1098999270056042644),(431,3547421),(432,6494042136800291741832),(449,269902968788186869195566759980),(450,1695880),(451,927846538478362758),(452,7600927858112328761478),(466,855787295844155546),(469,7010609527555657932954),(475,9445881521098324631742),(478,1711436584052031547),(501,125357210992681),(514,129757741613220),(533,8080475632439965941907),(534,3383611),(537,1144045712696983726),(541,14020088501504192290861),(545,3514653),(559,1459212463857246212),(570,1026937276964839556),(573,1035945575865442438),(583,98967388422196),(584,837758600931737658),(589,2580789),(594,1108003719927611487),(596,1058434982672908420),(611,117660629770304),(613,184724396580940),(622,12913153249393756520478),(632,837765198806908986),(634,941365583496331398),(636,3449189),(645,1108007568553951379),(654,120960574849172),(658,9076622340864584368191),(660,105565263495208),(663,3121463),(665,135255702692038),(667,122060220711062),(670,1008928926708973726),(671,9076766473646993301527),(679,3547451),(680,927847637989965958),(681,124826092304153396034289690),(713,123160135106716),(716,125357278396456),(721,12913288357382577635358),(722,1648378493627318318),(731,1144036915530088606),(732,1144037465621479582),(733,15034138836),(741,4612235504314728464413),(743,92919201972252),(750,92363272126504),(751,126456722923584),(770,2498849),(773,1153043015273152688),(776,14794640053176776130566),(796,7564011843719496286348),(800,1004400035360940166),(805,130857387704535),(815,9224218816401341014189),(816,8449410519962276364451),(817,9408767324131020636294),(829,15101296833),(832,1099008066954502340),(837,127008023019689),(839,1035927981330325638),(845,1891642144012861500),(848,125909249466541),(860,1896082519909613618),(866,8634089657919538003996),(900,62266579589669222207414406),(918,1153061708313116862),(919,7674638261117061832844),(926,9003042553245571104865),(927,75564874330934981116141722),(928,8449631219985530536068),(929,9445881518899703890110),(930,14647012050793696116740),(931,14295810181),(932,12876304794493026664514),(933,14610172612439680614406),(934,33551602663466231138893870),(935,8670825501939333480618),(936,995382389537726610),(937,1098995421161226373),(938,3481897),(939,125908377288837),(940,729663412976517244),(941,11363757328498919055396),(942,14351918195407746891782),(943,14462598659850004201478),(944,1878068121400131634),(945,5071112489035516611085059946053766),(946,3481959),(947,140753462198497),(948,3514711),(949,1711436585126092860),(950,3186967),(952,3252503),(954,75564800543957036674867354),(955,864785690750591029),(956,127008023158934),(959,94562362564661),(960,105565397712936),(961,14499618272979467206722),(962,3137845),(964,36724365701735542046618400795529478278),(966,3416379),(969,116559507628072),(973,1004422576154566802),(974,3547433),(975,1148539965200285846),(976,1099008067222937796),(977,8412530542063915925548),(979,12147228712),(980,75564874335441879278395555),(981,1153061707440644256),(982,3547437),(985,74357719596932354134032534),(988,129207449059484),(993,1108012516826079442),(995,3449143),(998,3547447),(1008,3547457),(1011,3252549),(1014,14610298737421724516418),(1015,11806208975238712393773),(1016,1720506464261365882),(1018,134154714382483),(1020,134156191047876),(1021,127008023117993),(1022,38388007008273741445054524),(1029,127008023134391),(1031,42540468389655872902007994016028819590),(1036,3514721),(1039,130855843790957),(1040,7859114700806403817619),(1041,3121467),(1044,1013431976714305681),(1045,123709958095008),(1057,126458200227942),(1069,135803914608742),(1103,11806488200064943972400),(1105,170427993702407),(1107,125907236135081),(1199,7822149150665826402388),(1209,1099008066819752099),(1247,123159665098806),(1248,1099004217925476562),(1251,52594619603403980974112900),(1252,11437445230550093021225),(1254,584365431650461100515561529484),(1255,193133457167108237248782532614),(1256,3416373),(1257,15089733908562725355524),(1258,1153052361591431313),(1259,1711436585125773371),(1260,3449141),(1261,1108007019066613958),(1262,71637267522876469729919132),(1263,2150158270771006118228631549427716),(1264,1387141674270367764),(1265,1387141674538803236),(1266,3481957),(1267,1582191371073917402547305542893572),(1268,3383607),(1269,2629943),(1270,1445689568937787430),(1271,75566940623001157109170323),(1273,3416445),(1274,3121473),(1275,9408767325230800699526),(1276,1715907196317302816),(1277,127008962699430),(1278,1387177408666705940),(1279,3514709),(1280,3121461),(1281,11363649245956354228265),(1282,1099004218327802020),(1284,517282373208643998530327267998798855946285),(1286,11363649245956354228269),(1287,11363757354887399489581),(1288,927838841628508294),(1289,11363464594523139973161),(1290,15089787958356128956422),(1291,71333560125763489279221905),(1292,1711489362825150524),(1293,1396149973036736550),(1294,73751374894025347125452948),(1295,73752334156244027620753565),(1296,1860053722890649650),(1297,1013423177534283910),(1298,14020088513048594579485),(1299,134155184283795),(1300,1387141124380270633),(1301,37783433309914493360767026),(1302,1108007568553976006),(1303,3547445),(1304,122060220711095),(1305,3137857),(1306,3137847),(1307,1108007568553975958),(1308,1108016365720871078),(1309,115460939200401662232486010),(1310,1098999269787607188),(1311,9445881512850846253229),(1312,3383679),(1313,1099004218327728261),(1314,1108003720128938134),(1315,3121505),(1316,1715907196182986784),(1317,73753219784624744734957716),(1318,9003024534998502056084),(1319,1445689568937787414),(1320,1058469072567107740),(1321,2150158270771006118235229424582662),(1322,14093884496543291498551),(1323,1004422574141300882),(1324,1445688469291827220),(1325,3137917),(1326,106114952101928),(1327,75566165751659821356277914),(1328,1153052360450777257),(1329,64382199778489626327679123),(1330,837764093053476917),(1331,14093884496543895502887),(1332,995415378645057565),(1333,1153052362329825449),(1334,1153061707843240112),(1335,15101116552),(1336,140752589652128),(1338,1099003118413848772),(1339,3416349),(1340,11342413876),(1341,119859250946199),(1342,1099008066820260053),(1344,729663413110751364),(1345,71334187369106840803901597),(1346,123158255108136),(1347,125909249728676),(1348,97318120980524),(1349,7600855788421716770950),(1350,2629941),(1351,1711436584052031539),(1352,8449401514412490408072),(1353,66498484090646673965162644),(1354,127008023134358),(1355,14020097521898190503981),(1356,138004548853924),(1357,73751411787513495148585108),(1358,1108003719927611575),(1359,1153045214430601376),(1360,138003139313847),(1361,73752924452054386326478996),(1362,7933045805483725848723),(1363,1873533183275270176),(1364,7600927850414807957638),(1365,140752589668572),(1366,11363757329598632009764),(1370,1711436585125814331),(1371,7859195784293474664596),(1372,1711436584052023349),(1373,7932901677101242024083),(1374,1013427027301343380),(1375,1396146124611698710),(1376,1387144423317872660),(1377,9076653868811560337447),(1378,1711498158918041660),(1379,9002853380617992962196),(1380,1153051812507025584),(1381,1400655222401368096),(1382,139652339056737),(1383,15053020595190753755202),(1384,1144019866924589109),(1385,14020088513049399885853),(1386,14020088499303021502493),(1387,628947897159989211547749826710),(1388,140203236540614),(1389,13960249513),(1390,14351864145614343290884),(1391,8117414164280441471121),(1392,1720444885033271358),(1393,1148553160413692070),(1394,140204176105638),(1395,1108012517094187174),(1396,134705677983913),(1397,68311208692245968312369315),(1398,56826413396899792099238028),(1401,1108003719926767639),(1402,1391682112235208764),(1404,117659019305046),(1405,140203236565190),(1407,9408767324130752200838),(1410,1108016365720871110),(1411,87970863448087),(1412,15034138709),(1413,14832738502),(1416,11363464595622852927529),(1417,1026913077574344741),(1419,9445804936813572653229),(1420,1711437685778513980),(1423,117659287593004),(1424,11437445230550093045801),(1425,38388006873147058443165716),(1426,140752589545632),(1427,123709488152735),(1428,10662569380665836568582),(1429,87970997665813),(1430,77380661362296176107815099),(1431,21103644603738431038246131263311314950),(1432,4259615216634703120018715673017726073315655686),(1433,8043618173639388725384),(1435,125907236135076),(1438,1153052361323290800),(1440,8670825501939333480621),(1442,8670825501939333521581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481044,get4 s2481044 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481044 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200a3c8c8390f21 0x204c3c547bb9072 0x2640980088f17 0x1df204cc8130131) (w 0x1f5c3cb477d8fae 0x116622c801c8f2f 0x72229c4530039 0x115c00e449f893e)) (q (w 0x115622a801c88af 0x72253c4a70039 0x256c00e47c192b2 0x1f46470801c8f9f) (w 0x723eac8c30039 0x25ac00e47d792ee 0x1fa64b7801c8fc7 0x723f5c9630039))) (q (q (w 0x251400e47f791fa 0x200e48b801c8fff 0x12b200ec9670039 0x4425640198032) (w 0x6e00d84ac8023 0x1f3a256c8750959 0x135423d47cf90f2 0x1a3e02a868e88f7)) (q (w 0x1f0222ac05708a9 0x21e425647c190ee 0x1f4643187d0895b 0x1f5a3eac85f0fa9) (w 0x22243f147d7912a 0x1fa644687e88fc7 0x257a3f5c8810fd5 0x219c3fb480790fa)))) (q (q (q (w 0x1ffe43987fe8fef 0x1d62401c86b1005 0x221400e47599122 0x1d8e1f18762803b) (w 0x1e2215ec7350579 0x4411f478987c6 0xb0c333866d0036 0xfc042423f8592)) (q (w 0x206e00c88069027 0x25ec14782930022 0x209e0a984a6904b 0x189631286c70c51) (w 0x129c41383430759 0xc941b248318e0e 0x1b0c36b85229067 0x1af43678520906b))) (q (q (w 0x20e61a083ac906f 0x20c62ad87071062 0x15bc2be86f30fd9 0xe9241dc7130e1a) (w 0x20f61c480a7028e 0x13fc08c814d01b5 0xd0c41041198686 0xc2418a883c829b)) (q (w 0x160c52f430987b6 0x20fe27e870702a2 0x21160a3841d0749 0x213638388270751) (w 0x148e26184bf0a45 0x213e194832b0e89 0x2702431c0f11549 0x13b406248758db6))))) (q (q (q (q (w 0xd04253487d80d2 0x178c36c48c38686 0x150c4bf48e18db6 0x245e56689b091fb) (w 0xea2497c7070acd 0x23f44c149458d7a 0xd0c5a0801891fb 0xa3c3a7801a92b3)) (q (w 0x176c39085d28e9f 0x257e0878b2a92b7 0x19420a0c6bf0281 0x285a4b1c6890bce) (w 0x9dc09b496787c6 0x90c1b3810f04ef 0x13bc39985da92d7 0x260444189e692df))) (q (q (w 0x25de4d5820b12ca 0x147a09ac13504f5 0xb0a4e0c6bd0d9e 0x4aa4e1c3e300f2) (w 0x279a0d7c1af01ae 0x23324e2c8c51182 0x18824e5c9ab0c66 0x279a4f8c6e30d12)) (q (w 0x6c40d427f84fe 0x6c00c84909037 0x279e52087188923 0x14d23f7c2fd0fdd) (w 0x11e43108a078da6 0x6400d87d09417 0x243d2828694bf 0x115a143c63f0013)))) (q (q (q (w 0x15c28085030036 0x18823d2c5370a72 0x20b42d24a738da6 0x2a9631f809914ff) (w 0x14dc29d871f14e5 0x1f6c4e88a128e3f 0x2abe51a871894e7 0x6c00c80110ffd)) (q (w 0x6400887f69563 0x4452f4ab38036 0xbfc03782ac94bf 0x1246008849085ff) (w 0x4a609485b90a69 0x6c00880191005 0x24045594aef9236 0x1004201874a9203))) (q (q (w 0x4a6094853a9567 0x10f2578ca8d087d 0xfe45784af7951a 0x25245584af19582) (w 0x206e008881a9563 0x159a57eca8d0691 0x18022b3c1390b36 0x1f6c21e4b0188c6)) (q (w 0x28ce519843e9607 0x4400d80190fa9 0x2c3e1fc871a961b 0x2c32578c3b315e1) (w 0x11445104b0d918e 0x133c38b4b15889e 0x67c38d4b1b89a2 0x203426e4b1d833a)))))) (q (q (q (q (q (w 0xbec1fa843c9657 0x115c22c86d8966b 0x1fbe1fc87ee9673 0x2b0a59dc1c5087d) (w 0x213c3f64ac387e2 0x2d061f88728967f 0x1d6240dc97b1035 0x263c00d80110032)) (q (w 0x25a44438a529687 0x17843014b47930a 0x15fe3a4857e9693 0x1d264d58733136d) (w 0x2d2e449897514a5 0x23e25a6c32d1391 0x188a5a7c3b9077e 0x2d4637585e904b6))) (q (q (w 0x2d4e17d84010879 0x1c9a5aac31702f5 0x1d325abc67f0dfe 0x6641c74b5985ae) (w 0x414079880696b7 0xfdc5ad843e96bb 0x2d7e2cd8ae096b7 0x2d2218ac315142d)) (q (w 0x285e36e866d046a 0x2d8645880f30fd1 0x26b45b1c47915f5 0x11e44d04b659342) (w 0x2da633a871696cf 0xd6a5b5c6c10c01 0x2a525b6c3e901e6 0x2d82093c1270a06)))) (q (q (q (w 0x1f425b0c8b1020a 0xf9c4564b6f8472 0x1df45674b7191d6 0xe341c7863b0286) (w 0x2dce2f286a08287 0xd225bac2f104bd 0x2de63868b779402 0x1482524ca490e25)) (q (w 0xa325bdc6bf0da6 0x1c14399841f0dce 0x119c5bd860696fb 0x40c5634b7f8db6) (w 0x139c58b4b818dbe 0xcc40da44e78632 0xa641014b17865e 0x1bb40918a449707))) (q (q (w 0x2e1e3598718970b 0x27025c4c3ff06ca 0x17525c5c837097a 0x2a7a5c6c5830b52) (w 0x13a42454a9f8b12 0xc941ff8364971f 0x2a2e18e8a8a9723 0x2e4e1a181490751)) (q (w 0x13223d4c3410f51 0x1b0429a4b9589c2 0x2e664fa870c972f 0x2e6e1e583b911ed) (w 0x2e761fe81c1087d 0x12a25cfc6d70a3d 0x10125d0c223046e 0xc945014ba3897a))))) (q (q (q (q (w 0x2e960e285c49407 0x1b623a9c4690ea5 0x1bec5294ba78bce 0x2ea627d851a8df7) (w 0x147a37dc6f90df5 0x11d25d5c4fb0206 0x11fc09b4bad897a 0x1bac12d836e975f)) (q (w 0xf3c21e4bb1867a 0x5dc1ff89f89767 0x1b4c3638a9c976b 0x2ee606e8350976f) (w 0x119c1aa851d040a 0x2ef632a87ec9777 0x2e741fd81c714a5 0xd225dfc43d088a))) (q (q (w 0x1c3a133c36304ce 0x2f0e2b58bc18dea 0x90c33a8aaf1435 0x10f2557c6270c42) (w 0x1f8451787cd04ce 0x152c1c14267864a 0x280c50984b50cee 0x1c34387871915c2)) (q (w 0x1f14425885913a2 0xc941e58a1b04ce 0x280e12383ff0de2 0xda2526c1091499) (w 0x97a5e2c719146a 0x2b6431485e905de 0x1c7a3a1c6830e86 0x196c49d471f88f2)))) (q (q (q (w 0x19741824bc791b6 0x1c4c37986f514a6 0x2f263ae87af0e1e 0x2f2e37986570e19) (w 0x15ac2b98acf060a 0x28543ae87af1792 0x1a923aec3fb07fa 0xc941a447af8626)) (q (w 0x16242c184909793 0x6e439444919266 0x2f3634186e30e4e 0x1c9a53ec6db14f9) (w 0x2e125e7c5ad0e66 0x2f3427a4bd188f2 0x2dd432544f594da 0x21a5e9c5e113f6))) (q (q (w 0x13160c7818b098a 0x24da5eac1cd014d 0x179c3114bd793f6 0x14fc38e4bd98cfa) (w 0x1b4c4a083ff1712 0x189431386750d06 0x179c325453f8dd2 0x7745ea4b898cfa)) (q (w 0x2f6e06f834a97ab 0x82c10b884f036a 0x28bc2f8834897bb 0x1c322f8c6b51096) (w 0x1abc1e485f10bde 0x150c3fd89368be3 0x17c62f8893e8ff7 0x22f25efc7910e95))))))) (q (q (q (q (q (q (w 0x24445f0c63306ee 0x2f8e1e48349064a 0x12442aa81b70a79 0x1b340a084790e62) (w 0x1b8c311862917b2 0xfc41ff89410d06 0x4dc4b5810f06ca 0x124603683771222)) (q (w 0x24dc23c86e91459 0x74c0d689390a86 0x7ac27687fa97cb 0x17e25f3c4351272) (w 0x288c22d8685103e 0x2a2c5f384e9171e 0x18b449e893310de 0x2f9431988bd00da))) (q (q (w 0x2b825f3c62d127a 0x16c44a0893f07fe 0x2e3c28c882b0b36 0x24dc090811497d3) (w 0x94c5f489390a86 0x124407881011502 0x21bc1bb8911064a 0x1b43db8a4113d2)) (q (w 0x244412a853e97d3 0x11e42768b8509e2 0x27a42a189370ff6 0x2cc2278c7b71482) (w 0x195438c84010152 0x250405386f10cb2 0x1ccc33a8685127e 0x24dc32986ad0d4e)))) (q (q (q (w 0x122422d84790bf2 0x13c449c84e9171e 0x1b45f38be91516 0x21bc436892d1262) (w 0x27943db8a411266 0x24f431988bd0f7a 0x2f8c2f881590c5a 0x17c65f28be88a7f)) (q (w 0x29c49c873313a9 0x250434185f109e2 0x90c12a8a1b07fe 0x1edc4f4831304f6) (w 0xddc488893310de 0x14bc24844f180da 0x95449f8a231076 0x24c42fa831304f6))) (q (q (w 0x814499886f125a 0x37c3a280dd00da 0x85446d84f10696 0x24f41bb8911064a) (w 0x81410888bd0c5a 0x85c436892d0792 0xd5a248c53f0416 0x28b4522827b036e)) (q (w 0x13b423c86e90626 0x24e42a187fb126e 0x18b449e806d0922 0x84410a88bd11b6) (w 0x24cc437853f040a 0x124623c8a6e86af 0x151449c8541126e 0xd5e0368357126a))))) (q (q (q (q (w 0xd5c278c6331179 0xd5c316893c86af 0x2b743f2845e86af 0x17c62a189368a7f) (w 0x1c342b7857d1779 0x1acc1948a8f0e8a 0xd441a480df01c6 0x15bc5e047e587ae)) (q (w 0xd5c1be892a8adf 0x1954386435789e2 0xfa450f47fb8de6 0x83445d486f8dbe) (w 0xbbc101493391b2 0x1c1c5a149d585d6 0x1ba423c862895bb 0x1cfe19a873e8c53))) (q (q (w 0x2552569c6f115a5 0x1152598c3d70792 0xe423a4b85867a 0x1ff62cd87fc88eb) (w 0x2ef62d487010e55 0x120a5e0c0fd0a39 0x127426984d508ea 0x2f8e3438728893b)) (q (w 0xbac14d4be5882e 0x146c07b845297cf 0x19645674be98a3e 0x2a5a5f5ca150caa) (w 0x19e438c4bed879e 0x1fc429a46798802 0x1d123f8c4790c96 0x1d40c54bef8412)))) (q (q (q (w 0x1c0c20f872897e3 0x2fd6378871697e7 0x2fde1f181490325 0x188a5fcc9f30e25) (w 0x14d25fdc5e904a6 0x33c22c4bfd8dae 0x2ffe28d851f0086 0x1e82600c5e908b1)) (q (w 0x1aec30147a188ce 0x2f9c1d64c038d8e 0x5c00684ab109a 0x16e2426c1530686) (w 0x5525f3c1b90aba 0xea406284c902ea 0xdc15a82af0572 0xad603b800d008a))) (q (q (w 0x264c00d80190fad 0x301650087128573 0x1482565cacb1435 0xa4c1d64c0788ce) (w 0x302e2aa85b69813 0xae2606c1fd04c1 0x1f5a15cc9930022 0x6540c7807d0292)) (q (w 0x88c1484c0f87c6 0x11ee02b847a8523 0x2b72409c4c11025 0x3c408c4add8e0a) (w 0x297e4728a5e8233 0x258a4f8c5e713e1 0x4245ae49638dfe 0x218e281886296bb)))))) (q (q (q (q (q (w 0x2c0218ac3e70629 0x17845804c118cd6 0x2db619c8b6c9603 0x2a725c1c3411705) (w 0x1b945e74a9d8dda 0x2f9639a8be4979f 0x1e8224ec49d0709 0x1c1c42647a18db6)) (q (w 0xa463348290909b 0x1d3a56ac3c515a9 0x21744e2474f8682 0x20f61ee883c938b) (w 0x2d2a094c6ed0251 0x1b8c38f4b4b9322 0x1d0e37187428e3f 0x2fa229fc44d0a7d))) (q (q (w 0x1b4c5ff4be98dbe 0x2cbe2678b2e97ff 0x1d723f8c6e90fe1 0x17ac5c14437886e) (w 0x2136009884c8ebb 0x2dea5c1c6bf17fd 0x18025ffca7d08ce 0x2daa609c6db16f6)) (q (w 0x52c4974b6b8da6 0x1c1432483ae925f 0x199c33e8650982b 0x52c0c94c178526) (w 0x19bc3338b429833 0x17a410d8aea9837 0x22c4e44aeb8682 0x2ca659481c8983b)))) (q (q (q (w 0x307e33586651685 0x81e10782070e89 0x248a107c5730e25 0x142a610c9b707fe) (w 0x308e2d6850b8a06 0xea2612c5451239 0x30a63838c278296 0x1c42615c28b0585)) (q (w 0xd3e37b834f1402 0x30b62c7858715dd 0x180a617cb891249 0x1c1441c4c318cca) (w 0x30ce14b83a49073 0x24923d0c6650f41 0x1bfc1464c358c62 0x1c6c1708716851b))) (q (q (w 0x30de03e82cc85c3 0x5da61cc22506b5 0x211c54b4c3b908e 0x30fe1a88c3d93b2) (w 0x5da620c6331245 0x12ec3524b7796ee 0x103c1d24c438d56 0x64403c880e988b)) (q (w 0x230c3ba480f87ce 0x1dd61f1814b0e0e 0x2942623c0e3109d 0x2a3c1a54a518946) (w 0xd8a624c9d113e6 0x2e40434c4b880e 0x146a626c18f0326 0x6a627c4610b1e))))) (q (q (q (q (w 0x8844374c518ce2 0xb24337823e90df 0x27540d880a6847f 0x20400d85eb1072) (w 0xd0410d8aed1386 0x54007877507c6 0xb0432849c3851e 0x1d8c21889d505e6)) (q (w 0x17ac41c87050362 0x1e400d83890cc6 0x1dd41f183410102 0xb061478015001e) (w 0x6a2f5c66918a1 0xf8c0c888390b1e 0xa3c00a800f0eea 0x270e4e1823e98a3))) (q (q (w 0x5400787751422 0xe9c1d681b10582 0x314e1a0828f07c6 0x17ae11185eb0595) (w 0xd0443783871385 0x3c3ba828f0582 0x314a4e1c3e3002a 0xb044e18c51073e)) (q (w 0xd324e1c34110de 0xd3600a8aed0622 0xd341a0886f047d 0x20414783a5028e) (w 0x3c3ba89c30e9e 0x51c50883e3002a 0x541f189c3074a 0x94c575486f851e)))) (q (q (q (w 0x204160874e9387 0x54007877507c6 0x1d3e1e589128583 0x26d2384c7090749) (w 0x86c4698aeb8c66 0xa3c16085eb0596 0xf8c00a800f0eea 0x5400787751836)) (q (w 0x2bce579871a98a3 0x64262ac6b506c5 0x88411f4c578986 0xc244e182c10586) (w 0x540078775051e 0x18cc4cc4c5987c6 0x22e262ec8c918b7 0x2ec262fc8c90046))) (q (q (w 0x2bdc1a84c61825e 0x8c4a54af78796 0x64406e8af718c7 0xfc41c382050316) (w 0x51c33783a50596 0x1c1417b8a110036 0x1dd41f18c53047e 0xb041478015001e)) (q (w 0x270c1a28c5110de 0x8444854af798b2 0x199c00d4c599366 0x319600a800f0eea) (w 0x51c6328a110591 0xa3c160801b1072 0xf8c00a800f0eea 0xf2c6248b029073)))))))) (q (q (q (q (q (q (q (w 0x242c31789089607 0x18bc4a94b039606 0x15a406e8b0312a2 0x314c1cf81910316) (w 0xa3c16085eb0442 0x31441f1800f0eea 0x541c382f707e2 0x2c0e33782ca8c5f)) (q (w 0xf8c14782c10c5e 0xb0431c462f9072 0x314e41c83e3051e 0x54629862f0e11) (w 0x18e2317c28f07c6 0xe940a387099422 0xf8c00a828f0582 0xa3c31c4c539072))) (q (q (w 0x319e54689e098cb 0x37445c83cb087a 0x51c165818b0442 0x22fc45d8a110cde) (w 0x31941c382f707e2 0xa3c62888390c5e 0x5462983e30582 0xb2c0a38c568c5f)) (q (w 0xe1c317821b069a 0xa3c1608c5318ca 0xd3641c83e3002a 0xb041a683090c71) (w 0x20e41f18015051e 0xd344228708869b 0x5414782c11072 0x884581434d87c6)))) (q (q (q (w 0x242431988b88c5f 0xb042f5862f0c73 0x540078775051e 0x2bdc4e1883907c6) (w 0x27d454b42c1869a 0x13122f5c3cf1766 0x5400780a7028e 0x18b44c544c58582)) (q (w 0x227c4fa81768c5f 0x2116036827a8eeb 0xe1257bc7150861 0x17845574b0380da) (w 0xc941ff836298a3 0x315e1808a5298a7 0xd9a463cb03118d 0xf2c0bb4c658192))) (q (q (w 0xbf41e7877498d3 0x23f40f38b2498d7 0x262c2f086210dd2 0x2c9626a84d90c62) (w 0x178431086e911f9 0x262a636c4d509b2 0x1ce46368c6f8c62 0x2bec6374b25964a)) (q (w 0x1bac5824c6d89aa 0x1dd4318891b1316 0xbf41e78c6d1326 0x23944c78b251292) (w 0x194c26a84d90cda 0x18cc4c348e5918e 0x239646388e51237 0x312a4a4c29f0ce5))))) (q (q (q (q (w 0x8a461b498b865a 0x264e1238368931f 0x18aa582c1c71429 0x8d4563462b940e) (w 0x88c3e74a078dba 0xf2459d47cf846e 0x1514516897a964b 0x260c26a84d711fa)) (q (w 0x2ffc31789869677 0x192c29b897b025a 0x1b1c47e8545070a 0x135426b89831676) (w 0x300a096c4d911ca 0x119c48d462f8f9e 0x231c26984d50906 0x18bc5cb8602918f))) (q (q (w 0x114c19087cf0bca 0x18c5818537023a 0x15044bf83850906 0x135c463897b093a) (w 0x21e426a80a5013e 0x239435187390d4e 0x27e09684d909a6 0x97a052ca4115c1)) (q (w 0x13fc22b412d83fa 0xe16112823904bf 0x148224ec32d06c5 0xd42269c4fb0206) (w 0x1b7c50f44d5988e 0x136636e8aa289af 0x2782317c57d0e25 0xfcc21e47cf87a6)))) (q (q (q (w 0x10fa463c3b510f3 0x15545c148e58766 0x2a54516812900a6 0x4a62f486d308f2) (w 0x2d0a472c3f911c9 0x23f6459858f0b0e 0x119c28e491b933a 0x25fe57e844492f7)) (q (w 0x120a4c1c66d11e1 0x1404497498789d2 0xdb43134a1f8b0a 0x4a60948479148a) (w 0xdb62f38705182d 0x1b62551caf50691 0x10c28f4af58abe 0xd428e4afd8a36))) (q (q (w 0xe6114827b0072 0x2cc445983cb1141 0x11be237851c9607 0x138c2454b3b820e) (w 0x1dda02fc05f08ca 0x1040ca44e38efe 0x6ee04082c30376 0x1dde47983d51379)) (q (w 0x254a3a7c74f124d 0x29f25cbc9b90796 0x29a60bc5e10cda 0x27c1c440a7813e) (w 0x1d8e04f87628713 0x288a0b1c09f02c5 0x27c02d4a23813e 0x154604f855080b7)))))) (q (q (q (q (q (w 0x284256bc09f15ad 0x27c15e4a11813e 0x27de04f89f6857b 0x2bfa331c09f0cc5) (w 0x27c1c34aff813e 0x6e04f801a870f 0xc2241ec09f1079 0x27c3d24309813e)) (q (w 0x2aa604f8aa88f4b 0x624acc09f12b1 0x27c0084019813e 0x2a2e04f8a8a8023) (w 0x13d25eac09f17a9 0x27c43744f5813e 0x203e04f880e90df 0x20e211fc09f047d))) (q (q (w 0x27c3844839813e 0xd3604f834c8e13 0x1312160c09f0581 0x13ec43a409f813e) (w 0x8ac2f08a04898b 0x129623c84a4940b 0x182261bc3430039 0x29a28ac6d30a2a)) (q (w 0x15c29d4c478d0e 0x194c5bc4c4b80a6 0x14725bcca7d040a 0x1b62636c469020e) (w 0x11a428e4c6f8676 0x266c5b1899498e3 0x31ce34186a296c7 0x1b6259dc58f1675)))) (q (q (q (w 0x443f44c758bca 0x114a63bc0190036 0x12b463cc0190036 0x1212236c47308da) (w 0x2c0425d8607006e 0x140c22b881b08d6 0x15423c85e10a02 0x4411d448593f6)) (q (w 0x4400d801c98f7 0x6c3f54c7d8032 0x29a63fc0110032 0xcfc5c24c8184ba) (w 0x2e1627d8c4e867f 0x181a627c5b3125d 0x19fc3984c8388da 0x59e32d8166990b))) (q (q (w 0x321e4a583b31269 0x32264a583cb1339 0x1fa2645c3b3127d 0x2552646c0130016) (w 0xf2c4954c8b9916 0x2d3e1a28c8b169e 0x2c62645c0ed0ffd 0x18dc5ac4c8f93e6)) (q (w 0x10f4561826e96b3 0x1874292871c9587 0x1a405345258cea 0x2386470846c9923) (w 0x1a92649c25b0c4d 0x6aa061c6a30186 0x17620d5c31903ae 0x6a64ac4e903ca))))) (q (q (q (q (w 0x1e244974c9788c6 0x258e14989628f13 0x4400c801b0fc5 0x326e06580ea9933) (w 0x29a64ec1d7014d 0x7440534c9f8242 0x1c0c5c941d183c6 0x1c042d987309943)) (q (w 0x1e7e367879e9947 0x423b1c1ab0ec5 0x16d422b80a700be 0x140402a825d04b6) (w 0x49c4fd834713e2 0x17e09184791016 0x652652c123068d 0x2f44464407b80f6))) (q (q (w 0x36e0a480da994f 0xd42649c5e91925 0x106c1b74ca98792 0x1fba655c6eb04ba) (w 0x11a3f7c249151a 0x8343f7447188e2 0xcec08d8a628fdf 0x3b407c880694c7)) (q (w 0x3b407c87ea995b 0x3b407c8758995f 0xb843a687169963 0x2e6c5a7890c9967) (w 0x23dc1da88d6996b 0xf2c4694a6594ca 0xf3c46b4cb79172 0x32b23bfc77f121a)))) (q (q (q (w 0x18dc6594cad81fa 0x135626a83489973 0x267a65dc00b0fd5 0x81c26a4cbd8a8a) (w 0x6fc0e1874a840f 0x33061818ab2997f 0x1112661c0f90fed 0x70c50a4cc585fa)) (q (w 0x331456781bf198f 0x33261e8856f1796 0xdbc1d382e904c1 0xf1c17e843c84c3) (w 0xdbc0fe83a69997 0x1a7c34e80c483fb 0x32460288c90999b 0x3312667c3010889))) (q (q (w 0x22ac47481c50792 0x7f41304cd1920a 0xfe4058843c83fb 0x239459a8b5b1652) (w 0x98637e83270766 0x62a056c0ad1651 0xc0c5944cd38396 0x303266ac43d087e)) (q (w 0x28441664c0d85d2 0x10b43f0826099af 0x2c3a130c8411096 0x72c64e4cd98dfa) (w 0x336e37889b8993b 0x337607c80ed0039 0x10f405882f91651 0xf1c6624cdf887e))))))) (q (q (q (q (q (q (w 0x338e56e816299c3 0xcfe36b833f1539 0x1d2a672c5c1087d 0x22c42786790b3a) (w 0xd2c1a880290d66 0x290453b89d102de 0x29c3ec87db0152 0xfc420e841b087e)) (q (w 0x7f2014c3c9038a 0x6f402c41fd8676 0xbf41068ce11586 0x16760de813680b3) (w 0x301a53bc469008d 0x18b44678ce78db6 0x23242a188cb09f6 0x12674c5450c62))) (q (q (w 0x2a1c4674ceb8bca 0xa41b7862d03ee 0x1bb467588d30aea 0x1f5400a85431196) (w 0x3f408080f1112e 0x232467480dd025e 0x18c446288c110ba 0x22e2014c33b0a8a)) (q (w 0xdcc014812f8c62 0x16e40d681368053 0x147c290855508fe 0x1bb452284fb0a72) (w 0x33a436d800499d3 0x23242a188cb0246 0x225a002c5450c62 0x232457880fd038a)))) (q (q (q (w 0x4bc06e8631117a 0x15141b98029000a 0xa60918ce8800b 0x14674c631117d) (w 0x33ae31888c8800b 0x22aa676c5431329 0x3312677c9a715a6 0x232a678c84b0fc2)) (q (w 0x119c2414cf38a86 0x33de2a1890499eb 0x2bc649b8af11209 0x32fc21f8cc10889) (w 0xcac5ed4cc196a6 0xf246608207840e 0x33e631888cc97b7 0x51c6694005800a))) (q (q (w 0x1e743f0805899a7 0x2bc5f383a880b3 0x48c19d880b068e 0x1661e3805897cf) (w 0x26cc4cd86db0051 0xa64d286330a8a 0x16437888591475 0x1bac473899d18ba)) (q (w 0x16637581290246 0xf8c23c8aa117cd 0x31fa02cc33b00b2 0x3044332851d0b0e) (w 0x178436d8bff08ce 0x151402c85bb1346 0x1401482410c66 0x1514094890280b3))))) (q (q (q (q (w 0xa43758059120a 0x2f6a02cc543000a 0x1f84445896d1312 0x25745ed4a3b945e) (w 0x28bc3f0897910f6 0x2f9e4258ad29543 0x2a861e4899d1542 0x3342094c6eb0251)) (q (w 0x268c4258c170fc2 0x18cc550812919de 0x15141e485430052 0x2f4467b412982b2) (w 0x2a8648585451206 0x16600280590252 0x4a66778cf111d1 0x121202cc37300b1))) (q (q (w 0x11e45c486c11926 0x12163768c5d152a 0x149c091802917a2 0x23a2668c545000a) (w 0x18cc3f789a3182e 0x150c49b8029120a 0x1640028cd10b76 0x148427f87ea8053)) (q (w 0x268c2338239044a 0x16636f85430c66 0x329a014c3730051 0xa400288d10a8a) (w 0x266a014c02919e6 0x48c2424ca78a8a 0x2f9a242c5bb1336 0x28ca51dc9b91476)))) (q (q (q (w 0x2d44630852507e2 0x13ec22a85390b36 0x4043768123148a 0x305c4d1452581e2) (w 0x2c0c51d85250252 0x2412094c1c501fa 0x904094890b17a2 0x150c319848501fa)) (q (w 0x242a51dc33b0a8a 0x2bc419f81290a4a 0x3f40808241038a 0x15142a18633090a) (w 0x3740028a3b196a 0x2a9a094c3730052 0x15d46308c4907e2 0x3c444b87d5038a))) (q (q (w 0x151446480fd0202 0x37445c88d3196e 0x1409488d10052 0x2964665402986e6) (w 0x2f6a094c3c7041a 0x212c242c7e1145e 0x252a292c3c915a6 0x29660148a3b8a8a)) (q (w 0x29642a18bd11299 0xa6014800512a6 0x18c09b8043090d 0x6e40d68bb108ae) (w 0x202c0918ad70a6e 0x2214584812708f2 0x2ee42904a598dd6 0x212c27e8a2f154f)))))) (q (q (q (q (q (w 0x194c3328c6918fa 0x119c53e8c11040a 0x272c2f086db06aa 0x26bc1e58a59132e) (w 0x253c00289ad120e 0x1222002c3730052 0x22c1a4402989da 0x1f643ed8a4113a2)) (q (w 0x178c3284a59887e 0x1b4233848695af 0x2c2608087fe95e3 0x25325d8c6750c45) (w 0x40400e4bdb8a86 0xddc0024be781e2 0x1676087859c800b 0x318600285451361))) (q (q (w 0x267a668c21506a1 0x26ea630c00518c2 0x33be00288d50c62 0x33c6194832b01d5) (w 0x146308bd1122d 0x36a002c37719de 0xfe448840db8a06 0x8943ea4c6187fe)) (q (w 0x290460e4cef8472 0xee44784c1d93d2 0xf3c49f4cfb91b6 0x33ee67d83b5876a) (w 0x188467ec1f716e9 0xbf45d94cff8c4e 0xf1c5398cca9a03 0xd0c08e80da94e7)))) (q (q (q (w 0x322e07c8c8a81b7 0xda2133c3cb04cd 0x2c62665c04d009e 0x7045824d0393f2) (w 0x341607389e0960b 0x10f2681c3d11a05 0x36a683c2fd079a 0x1b2c5fe4d0981da)) (q (w 0x30960028c2497fb 0x1c642cd86750c55 0xd9412186b30116 0x3142045c6e906d2) (w 0x266c37886e908f2 0xffc2a28903133a 0x151462e462b8c62 0x18ae3c98c250c56))) (q (q (w 0x16ea628c2df06c5 0x8e43f4462b8c56 0x43c0454d0b844a 0x343623c83470117) (w 0x3432687c6311335 0x239a686ca4113d2 0x21643f08d01142e 0x3402688c3ff15c2)) (q (w 0x285c68688e70fb2 0x2674688859b07fe 0x30942a28d0f18ba 0x33b2315c7930c56) (w 0x18ae3158c258a8a 0x39c633cc67087d 0x2e1c1b14d0f8792 0x344616982d7170f))))) (q (q (q (q (w 0x62315c62b1475 0x344e1a181491812 0xffc133885915c1 0x27be1a189ee9a2b) (w 0x1bf44c58a350e35 0x6c60d881549a2f 0x2884629824b0df5 0x45a125c32513d2)) (q (w 0x1eca27bc4f309ee 0x1c6408782430cea 0x1f1442888331436 0x1ece23584048df7) (w 0x3f4620cce71881 0x24644938525113a 0x902292c869122a 0x346e6738d1981fa))) (q (q (w 0x71459880dd18cd 0x2cc61ff8d1b19ce 0x99c42585bf1631 0x319e1ff83cb1a2a) (w 0x13ec2928b3115d6 0x27644238ad28a4b 0x37407e89e1112e 0x2abc08e8c009663)) (q (w 0x312c23c8a950e8e 0x233c31688d10dd2 0xffc3788b3119ce 0x149445d8cb711a6) (w 0x141a2862b09f6 0x2cc62a1891e8a4b 0x319c600c543134d 0x142928cf31662)))) (q (q (q (w 0x23d40818c408a4b 0x13ec6734b3189f6 0x226c31c80fd1883 0x13ec36f8c069897) (w 0x11e40454c678206 0x2e244d9408b952a 0x161c63386331932 0x147c29084bd0c62)) (q (w 0x90408184fb0dbe 0x15d46814c4b9896 0x15543e14c67838a 0x148452884bd1686) (w 0x40c36f86e90a3e 0x564633890d1372 0x2cc41ff86311896 0x18ac292800509f6))) (q (q (w 0x1ba431688d08f87 0x1143ea81fb0db2 0xcd41f0870509ae 0x294636f84fb1a12) (w 0x27a4520808b11a1 0xee458c88410c5a 0x339c4678a51117a 0x163c2c38569161a)) (q (w 0x1b7c44b851f0a42 0x22e41ff8c670206 0x13ec3e188bb11a6 0x1f0e292862b000a) (w 0x268a02cc05906a9 0x40c4d280590c66 0x16667b85430c62 0x29460e283d1087d))))))))) (q (q (q (q (q (q (q (q (w 0x14943e1805919e5 0x6c41d640598c56 0xa4c00841b1874e 0x13fc22b83a71676) (w 0xf8c36b86cf09fa 0x21bc3ff452590de 0x7dc4fd47c39a12 0x18cc4a88bd306aa)) (q (w 0x2f6c45f863112a6 0x16600280590c56 0x20ca045c08b0bbd 0x18ae4f48a4115e6) (w 0x2c22437c46712a1 0x2c0c5914af381e2 0x2282584c0dd01fa 0x255407e8b090aea))) (q (q (w 0x2c8e31983829613 0x152c38c85770c6e 0x2164539870f02ee 0xc941e58d151096) (w 0x2cc637883ff04ce 0x2904570859b1a19 0x23aa59dc3ff0fb2 0xffc59d8d01142e)) (q (w 0x26bc4668631135a 0x26bc59889070b76 0x26044b288cd132e 0x253c00289211396) (w 0x1abc38c4b3b80b2 0x346e1e38a129897 0x27643ee8b530e99 0x152c3f6857f040e)))) (q (q (q (w 0x2c6438c8637096a 0x99c425885918d2 0x1bc450183cb1a2a 0x220c4b28981135e) (w 0x2334002892107fe 0x2cec2838059129e 0x23ac50b89ca9407 0x34764668631135a)) (q (w 0x26ac68fc65317fd 0xf3c2f587751a43 0x23341ff8d1d05fa 0x280c48389af0206) (w 0x164490894f1676 0x87c4014059800a 0x2cee1838c2a9407 0x1c72501c2311405))) (q (q (w 0x1fda615c4d1099e 0x8c410f88f71a12 0x8145e44d1d845e 0x349603681369a47) (w 0x7aa693c21f100d 0x1dbc0608117032e 0x37409b81b504f6 0x324102802d03de)) (q (w 0x2e445e489e1021e 0x1f6c12189e913a2 0xf245928acb0fb2 0x3061ff8159038a) (w 0x34a668482c10fed 0x1aaa695c0fb0481 0xc942e54d2d85ee 0x34c63f889529a5f))))) (q (q (q (q (w 0x29043f08ce515c1 0x1ffa672c8411096 0x2b82699cd090582 0x1c3c2df85c31466) (w 0x1bc41ff8a3399ca 0x34de1bd89029a6b 0x252c4ce8d350796 0x1640028545123a)) (q (w 0x1d2c5ee84d49a6b 0x18b46174bdd8ebe 0x2962616c923185a 0x2c642fa85c30b7e) (w 0x249252ccce502ee 0x21043168a410fe2 0x200c41c88d917da 0x118452c8c6101b6))) (q (q (w 0x30b40a08bc108d2 0x13ec07e8ce71246 0x1ba42524c2d8de2 0x18b405989250b8a) (w 0x246448a886917ba 0x280c30344a5838a 0x119c3ab80f10e82 0x129449186db19ce)) (q (w 0x1f845178819088a 0x212c42484030802 0x15d40e28ad318ce 0x249c3a78c2d113a) (w 0x29da252c4fb10d6 0x184501c22900fa 0xb0406d875914ef 0x2c0c2718b4f01fa)))) (q (q (q (w 0x2e244dc4c2d8796 0x246c23389b50c5a 0x3f427d851f0a42 0x327a48dc5070482) (w 0x11e454a8ae90052 0x1b6c4da862d1372 0x1b427d88911236 0x246c3788a329237)) (q (w 0x223c060491b87fe 0x1b448d8c6712e2 0x129461683ff0a4e 0x30669a800500b2) (w 0x36c1608a770fed 0x226c07e8b9b0efe 0x28cc48683ff18ce 0x243447a86f107fe))) (q (q (w 0x1469a80590182 0x36e1e58c008183 0x5dc4d180fd1a3d 0x319c6728a590482) (w 0xffc06d8543134e 0x140608cf7137e 0x30602c837b1a6a 0x22e4f48a410115)) (q (w 0x36e19283490f6e 0x36a13cc5e504f1 0x36e46e84e3042a 0x15544208d0d0bbd) (w 0x2284581859515a6 0x2102252c955129a 0x1f0c4958ab90116 0x15a44a880db094a)))))) (q (q (q (q (q (w 0x147c3a9846708c2 0x253427d8b090a42 0x11e4557408b92aa 0x1b6c4a8862d12a6) (w 0x1bc404586bf0d76 0x2a8a045c94d12aa 0x255446e84e3042a 0xebc147845281b7)) (q (w 0x156c2ac88c310c6 0x254406d8d330b2a 0x1d4c23384610ad2 0x13ec43985210a3e) (w 0x1b45018d3281b7 0x1f0e61e8a0e894b 0x246e4aa88dd09c6 0x2104520862d1a61))) (q (q (w 0x12944508b0315a6 0x1afc36d89511236 0xfc4203892b01b6 0xc944a684fb0116) (w 0x150c58489550de2 0x244c69a805911f2 0x1641bd80050182 0x86c129827a8117)) (q (w 0x2c7451a8b908183 0xffc21f8cdf0336 0x29045338c5281b7 0x2c62252c3ff13d2) (w 0x21044f0891b8a1e 0x12944d649bf8f6e 0x2904570859b1a1a 0x1bc41ff83cb137e)))) (q (q (q (w 0x28ce1bd89069407 0x26bc4cb85bb1406 0x1c641218bb09407 0xffc4f48a4118a6) (w 0x44658b8110946b 0x117622e80e50a25 0x144908a0300b1 0x1292501c08b129e)) (q (w 0x18b46904a598de2 0x21044f08c6901ba 0x299e1e58a590f6e 0x43c3bc852b1341) (w 0x27a4520883315c2 0x1b6c502477987fe 0x17d415389ab11d6 0x21045e4889f18d2))) (q (q (w 0x26b43bc87b70fb2 0x248402c83cb14ce 0x22c4d7894f000a 0x15a428f47799406) (w 0x280e42889f31632 0x28ca502c65b1769 0x16602c808b0ef2 0x1482045c1010e81)) (q (w 0x119c55b8385870a 0x119c1c283548ef3 0x16465e89b0870b 0x1a042e18ac494cf) (w 0x26dc4dd8ce108ce 0x18cc31887dd108e 0x29de1928d1b13b2 0x3c43eb82230c0d))))) (q (q (q (q (w 0x1d5c23387410a42 0x23cc44a891709f6 0x245a53bc9b114ee 0x15d445a80fd147a) (w 0x18cc4db4a3d8ad2 0x1f5a53bca77156f 0x148430380f1043e 0x13ec3ab84670e82)) (q (w 0x2efa562c895122e 0x2c265ce8bcb18ae 0x2b1653b8ac511a9 0x2e6e507865b1809) (w 0x20e44f98ab91281 0x47441987d70f8a 0x3f45c28137021e 0x2c9421f88b5037a))) (q (q (w 0x1f5a41cc4fb0ea6 0x26ec4e18a95023a 0x23541f989410c5a 0x2e6c47984fb0ea6) (w 0x17d43894bb1864a 0x27444f98bc9180b 0x2ec441c87db185b 0x245c0368b9b11e6)) (q (w 0x29dc46a83251362 0x26c451e8ac5136e 0x28f661687c49073 0x11a40538077008d) (w 0x1f5c09081010452 0x2bc145850b0a72 0x25041d483a70f52 0x1b444a83f107e6)))) (q (q (q (w 0x2a5431689ba808f 0x11c03bc833021e 0x2e6c48b88f3147a 0x1af435d86c3064a) (w 0x26dc31988d50d82 0x1da023c8390db6 0x2be21f87d913d2 0x52c3eb82990571)) (q (w 0x25041d483a71a12 0x11a405783f107e6 0x245c2e1851d08c2 0x15a42ba88b501fa) (w 0x1b0436d89b7008e 0x26c441c86c30d7a 0x142e36d8ac4808f 0x1f5a03bc4fb00ed))) (q (q (w 0x1a2c54a811d08d2 0x250431689bb1386 0x2354479807707e6 0x26dc3198b9b147a) (w 0xc9448b84fb0a16 0x1f744238b0880ef 0xf8c4798a0f13b2 0x2bc1fd83f31282)) (q (w 0x170c28584fb136e 0x15cc2b588b5122e 0xc9402380770aea 0x26444ba889315a2) (w 0x1449489b1137a 0x16533805912ae 0x245c023c4fb180d 0x18cc46a40778dbe))))))) (q (q (q (q (q (q (w 0x40c03b89b706f6 0x1645338005121e 0x1662f18602800b 0x31241a5856d167d) (w 0x15ec681407793a2 0x27cc5e58076815f 0x142e5e58c5680ef 0x1c1c0a588c30751)) (q (w 0x11342fc89689073 0x4143ea489588a2 0x225c45b82c101e6 0x28f623c891e922f) (w 0x207a533ca5b0e15 0x19b43564a778cea 0x4140798458958b 0x2cfe1608a070d42))) (q (q (w 0x2ec626c86d50d41 0x2f1616982d71789 0x301e38a84350009 0x1c32616c22512e5) (w 0x1e344f9808d0546 0x8843ea4c2f8de2 0x1f4261ec8b70466 0x30f4113821d045a)) (q (w 0x8b61178cee843b 0x30f645e83e1112d 0x2892624c56d0e1d 0xc042204a2587a2) (w 0x29ba220c3cd0386 0x3b46614c5780da 0x282e3748a0a993f 0x1bc4242884b1449)))) (q (q (q (w 0x22ac1608cae997b 0x25f44b0887f197a 0x67c66a4caf920a 0x281a661cb53087e) (w 0x3356458834d16c2 0x339668987050031 0x3392677c5850b1a 0x20403c81630e0e)) (q (w 0x33bc5fb818f19ef 0x2b1c11987e90292 0xd361a68c8d16c2 0x2d0a646c031109d) (w 0x144a613cadd184e 0x81435b860708b6 0x28bc01083510696 0x340e387884b108e))) (q (q (w 0x9ba686c7071725 0x33bc0c74d138486 0x5243fb4d1b8292 0xb040ca818f00fa) (w 0x345668a89189a3f 0x348645b8917158d 0xe34698c1f3049d 0x1f846618ae09a67)) (q (w 0x330e420884b1482 0x23ba0cfc19f1651 0xd3619a88b1069a 0x136269ac233158d) (w 0xfa45b986d516c2 0x32ea26cc8b10d42 0x8d459f8b7316da 0x34525b0c8ab11d2))))) (q (q (q (q (w 0x1740624b6d899e 0x32ee2a484dc96e7 0x1f52025c04b0159 0x32d2056c19500fa) (w 0xd2a68ac43506f6 0x1112646c4d5191a 0xcac1a54d398386 0xba409640e181c2)) (q (w 0xba63758c92825b 0x32aa649c6e51945 0x10d465a4ca38676 0x30b636e8c2c9957) (w 0x2e0a64fc0fb193d 0x1b946114b8380a6 0x145636085149847 0xa265ac3e319c9))) (q (q (w 0x3d45314ce580d6 0x33be1f18cee94c7 0x346a1a7c3bf069d 0xb046074d1b87c6) (w 0xe1636d8384981f 0x345a5cdc3d51735 0xf8c68f4d17880e 0x2d8636e8b609a3f)) (q (w 0xad2646c44d1919 0x332c08842b58136 0x2c261e78b088223 0x1bea285c3cf0a15) (w 0x128415a46fb8dd2 0x1de1ea8076856b 0x67a285c2f90a15 0x67e21f843d0162)))) (q (q (q (w 0x34ee4828ca51215 0x24f437e819f0e35 0x5aa69ecc2b1116 0xf244f04d3f8272) (w 0x34cc4c54d4181ce 0xd92699c32d0dfa 0x350e0cd8b1d0d66 0x2f5c49d4d459652)) (q (w 0x6c59c4bd7927a 0x89c5634d478022 0x2b1e0a487e8844f 0x13cc088845d165d) (w 0xac0b641118ebe 0x2c5c0a280e50a26 0x13742798a2b0662 0x20b42d284990c7a))) (q (q (w 0x2643af88110ef6 0x1c6c44f82d70c22 0x1f841af80210e32 0x210442588471482) (w 0x15ec51281bf0386 0x301c2de83d1015e 0x44408b402b8de2 0x330419886770ee2)) (q (w 0x27244c987190cf2 0x290460e87e10042 0x2104425884713d2 0x15ec51281bf0386) (w 0x39637883d1015e 0x1c6444f82d31549 0x29043f0898b011a 0x210442589e9085a)))))) (q (q (q (q (q (w 0x2bc51281bf0386 0x3941dc832d0de2 0x16943cb882e81cb 0x1c6416f863f1a66) (w 0x10b4520898b011a 0x1ae2088c32d13d2 0x1e5427b824f03ea 0x5b630880990ee6)) (q (w 0x14520faca4105c1 0x28bc5dc445d9742 0x350c169816c89e7 0x27a45208a1b1722) (w 0x2ed442088470162 0x1bc41e58c690eea 0x67a0b6c32507fe 0x286c38d871905be))) (q (q (w 0x27644f48a410fba 0xc945e485cb0f6e 0xb7e37883cb07fe 0x13de031846b171d) (w 0x286c05882d31a89 0x1f14428889f087e 0x114a31ec3cb0fb6 0x18041748677808a)) (q (w 0xe0a35cc5e11692 0x81c4ec87dd1a0e 0x1c6425a86370fda 0x2164634870f0ade) (w 0x1bc41e584851096 0x1dce080851c8ee3 0x1dca181c3031a71 0x404638447388e6)))) (q (q (q (w 0x2a1c0458b7e8ee7 0x257c4f0408b88ce 0x1e562f18c308ef7 0x1bea3cbc3cf1409) (w 0x1edc4e88a4116be 0x296c5f646fb8de2 0x28161ff8c669327 0x146c57e80f508a5)) (q (w 0x2a9657e8be89457 0x2c5e3f482c111dd 0x147a597c1070329 0x2d745034a2b9456) (w 0x2d844824b5d8582 0x2ee64288ae09743 0x18025f4c7070db1 0xf8426b4c1d8cd6))) (q (q (w 0x197432b8ace89af 0x2f2c25a857e8caf 0x195a618c1771632 0xcd426b4c678ad6) (w 0x12d42a58b5889af 0x10125acc1771632 0x26c2db4c718cd6 0xf841ef88989983)) (q (w 0x226c1f188d69a0f 0xfa445b4d079a0e 0x3744f04d33912e 0x35265468ce09a73) (w 0x352e36985e91549 0x23641608cb51005 0xb0465a87e89a9b 0x169c3d24d4f91de))))) (q (q (q (q (w 0x354635a85f88f4b 0x347a0b4c13902d1 0x226c0ed82c1193e 0x2cac6594d1f91ae) (w 0x347a595cb1b0f06 0xa7c655890d07a2 0x14442fc4d1f8efe 0x13e450783510d6a)) (q (w 0x8544258847145e 0x144a35ac65b152e 0x28bc01083510bee 0x172c42588470d6e) (w 0x150451e8a6e9aa7 0x18cc49288bb00da 0xffc1b98a3d8c5a 0x24741b88c5c9aab))) (q (q (w 0x18e26aac3ff1aaa 0x356635a8d5786ee 0xddc6adc63311a5 0x354a6accd591abb) (w 0x1bc4512857b01ce 0x6440a385b69aa7 0x2c3436780811016 0xf8c61487631056)) (q (w 0x22dc44b836d03b6 0x18b431988d110be 0xcec1bb86391aa6 0xfe45f083f10e2a) (w 0xffc51e8d591aba 0x24741bb8c5c97c3 0x35541ff8be11ab3 0x309c6588a9297c3)))) (q (q (q (w 0x2d1419d81db0582 0x1dfc1e5874f1606 0x2f841d88cab1a3e 0xffc1f884351aaa) (w 0x328c64884888e9f 0x2a4e09185af08f2 0x2a4c5f0c5411345 0xffc49186311366)) (q (w 0x20ac46783f91276 0x242465e88af03b6 0x13a41bb88cf06e6 0x26144da89991246) (w 0xffc3a7888712d2 0x232c5c486c48e9f 0x15044688cb71aa6 0xddc31686330c72))) (q (q (w 0x1d3c1bb83731ab6 0x2a4c1a3474f980e 0x13a446786311366 0x15044d183770246) (w 0x301c1fc874f1276 0x30841ff8a3c8e9f 0x356460387150e9e 0x2a4c652474f87fe)) (q (w 0x247c0368490947b 0x166c3168d3a984f 0x15044208a410e36 0xdcc48686f1144a) (w 0xf246a98d5c9947 0x130c2cb4ca39946 0x20ac29c86a70a02 0x10f433a859b05ee)))))))) (q (q (q (q (q (q (q (w 0x48c27487190e36 0x268c52087e10dda 0x6f42a088411096 0x1bc41e880af144a) (w 0x301c0ac8ca3136a 0x2a4c5184ca38e9e 0x2344465847909d2 0x18b4319854106ee)) (q (w 0xc1430281c89463 0x28c65188c068c0b 0x18cc1bb83731171 0x4545938c809527) (w 0x232c0d5812308f2 0x1ad442f88d1116e 0x18cc2a0837711a6 0x2a4c5a782410c5a))) (q (q (w 0x328c60384351462 0x1ad41b989088d6b 0x2ce423280109463 0x1b3c280898705d2) (w 0x202c09384790dae 0x233a093c6ed1712 0x49c4d9863106ee 0xd1437085411346)) (q (w 0x301c35a88891462 0x202c360812685d3 0x11960738ca8824f 0x210431681110055) (w 0x1ad637883d1144a 0x2492370c6f11449 0x22ec3168541184e 0x22261748633180e)))) (q (q (q (w 0x70c0df8d11139d 0x30ac665843d087e 0x204424b84dc9463 0x30ac57086110d6a) (w 0x21044f48a411996 0x234a24bc6e10a82 0x12444d346b594f2 0x12464dc854100da)) (q (w 0x27cc3708a9391a6 0xb5c4f34b398fb6 0x1bc437084971082 0x279e2a089a6892f) (w 0x70c0df84971525 0x2ce42de843d087e 0xf441e486b4892f 0x351224bc62d092e))) (q (q (w 0x27a45208ccb1856 0x2c454b82f91082 0x181235ac43d087e 0x2c438c8b1d05ae) (w 0x7240cd83688c0b 0x1ed43c8878b049e 0xc1605883050f62 0x72408b876d0f0d)) (q (w 0xcc41828093178a 0x14242f78761065e 0x1f344f98b1902ee 0x1ad4302885910a2) (w 0x1bc421e843f0162 0x20aa049c5410c5a 0x2b8458c859b0ad2 0x1f643ed8a4113e6))))) (q (q (q (q (w 0x16f412081db0126 0x234c31684908127 0x2402049c0930393 0x242c2c2858d06da) (w 0xdec44d88d71a3e 0xc161e583cf1a2a 0xb043628d1b0159 0x225c1b6891703b6)) (q (w 0x22e445b88d1117a 0xee41e5862d060a 0x72404983b1079e 0x1d3c3198c07092e) (w 0x1f7451840939112 0x1edc4ec89e91482 0x242c23c8904815b 0x29043f08a308393))) (q (q (w 0xdec484430593d2 0x26d43788d2f065f 0x3940154491919e 0x25a444389b50c62) (w 0x248c3a78491130a 0x20aa015c09305d2 0x1f642b48a4116be 0xf3c6808cc30e1e)) (q (w 0x3262072c6f10b7a 0x268c2d380810c6a 0x150441581950706 0x1c342b4856d0aee) (w 0x25a42de8cc30e1e 0x76c07288ed0de2 0x12464438985115e 0x6542c2858d1931)))) (q (q (q (w 0xdb468d87e300fa 0x12441dc893b0582 0x3ec07288ed07d2 0x1d3c4da8b311212) (w 0x301c01588af03b6 0x248c4b486311366 0x24c443898505d2 0x242452c89be8057)) (q (w 0x29bc23c89b306f6 0x3962a089a300da 0x26d407283cb065d 0x24c491802b119e) (w 0x316c015cc0705d2 0x20ac25f89dc8127 0xbdc0de8b8f0d4e 0x17ac21f84e900da))) (q (q (w 0x2b8438c859b0cea 0x21044258a410fc2 0x1bc44cc829f152e 0xdec46440e5933a) (w 0x186451a884085d3 0x17d413d8c690c3e 0x24740568bc9040a 0x266c0368a6f06ee)) (q (w 0xc4c17489030c5a 0x1bc41e880e511ce 0x23240ac8999133a 0xac3a78c070126) (w 0x3962fa8176815b 0x18f44e889f31792 0xdec4818377123a 0x25e43a78c070b7a)))))) (q (q (q (q (q (w 0x2324056899910f6 0x2b6015899d0126 0x10d40568c891a6d 0xae01580931192) (w 0x31c2049ccbf199d 0x84c03b40ad88c6 0x2c6432e850f06a2 0x1d6a03bc9f302ee)) (q (w 0xba63a2884f0412 0xd42197ca2f00ed 0xba4074c0e90426 0x125e4288b1c8923) (w 0x21640bb8a770e31 0x1a9a2f5c6f11096 0x6c54586750cca 0x166c2d385af0e2e))) (q (q (w 0xe9c0c083ae8bdf 0x161400d87050532 0xcbc42841818682 0x6042e985ef10b2) (w 0x245448f8d091006 0x29bc231805706ee 0x13a427b806d171e 0x2442197c1db0de2)) (q (w 0xcbc2e7460586ee 0xac60385410c0a 0x173e1ff83f907e2 0x2aca30cc37710d1) (w 0x842898c8d0126 0x211c35b87e1145e 0x1b8407385cb1096 0x186420085cf0af6)))) (q (q (q (w 0x2462049c6f107fe 0xdec47a45cf86ee 0x24c30fc3770c33 0x249a049c3ff0b9e) (w 0x16bc0aa45cf86ee 0x12ac3dc83af1056 0x1a3c00b83410582 0x288c131843308f6)) (q (w 0x29bc54882f10c3a 0x13a40368a990d4e 0x556189822b0cda 0x1c541bb886b11b2) (w 0x173c04983f10056 0xffc3028c0707fe 0x84289409387f2 0x39c2e588470d6e))) (q (q (w 0xcbc44e857b0dc2 0x1bc4434837b11ea 0x1b45c7845b0a82 0x8143298c02865f) (w 0xb7c0b689bf146a 0x18342f0837b120a 0x301c2de847b10fe 0x150437882650056)) (q (w 0x1de4e8807682db 0x2c544f48ccb0c7a 0x1bc46978325137e 0x19d462a861485bf) (w 0x1a9c3e687650486 0x216442a86650eba 0x16bc2f7801b1516 0x1fdc0c0882b0b4e))))) (q (q (q (q (w 0xdec6848d1d1216 0x13dc274838103b6 0x6060368b8f08c6 0x28542cb88151975) (w 0x10f42cd82f91056 0x1f8466585ef95c2 0x6f40e189e91482 0x2bc0df88411096)) (q (w 0x60412086058dc2 0xcbc0b6847905be 0x29bc231847700ae 0x1504378806d171e) (w 0x16f4049802b06ee 0xdec47f4181980e 0x2c6c48c8a41137e 0x17ec681432f8de2))) (q (q (w 0x1a9c2bd80e70bfa 0x19e417b8675033e 0x214421e8ae10e32 0xdec47a80770fb6) (w 0x245448f8479124a 0xcbc2a086f110d2 0x1b45378b8f09d2 0x301c2de802b06ee)) (q (w 0x1f6c2b48c8e8bf7 0x65c2d78cdf1056 0xd042f289d50862 0x342468e88650fee) (w 0x10d412081db06f6 0x29bc0b684f70e2a 0x17ec16f838100da 0x16f40158377065e)))) (q (q (q (w 0x56430245fd980e 0x2e3c23185fb0bfa 0xcbc0c0854100da 0xac04983770b7a) (w 0x2c7466f4181980e 0x21442e585fb887e 0x1bc403b83270fb6 0x21a448a89110c32)) (q (w 0x301c2de8377065e 0x184c4f6819e8bfb 0x1bc457087190cf2 0x1f84617843c8c0b) (w 0xcb4302885910a2 0x16f41bd88f70392 0x165c4088cba8c33 0x29043f085ee8c7b))) (q (q (w 0x210442581bd0386 0x56437080af037e 0x118c53785410c32 0xb7c015806d171e) (w 0xddc19781810bfa 0x17be60385bd0126 0xb7c2f7837b10c9 0x16f419781810bfa)) (q (w 0x606603809306ee 0xebc1d3817d10f9 0x9443478431014e 0x337c17b819704f6) (w 0x1b438a8435087a 0x1dec419417d8682 0x1f643ed89e913a2 0x3424540821f02fa))))))) (q (q (q (q (q (w 0x24c2de88b303b6 0x13dc448888f131a 0xac5c7846315ba 0x249c2a089a708f2) (w 0x1b4537818106ee 0x15e4125417d980e 0x27fc35786b10a26 0x1efc0e181bf094a)) (q (w 0x39c6828d0f0f6e 0x25c44c6809302fa 0x26e45c7845b111e 0x249c2a089a708f2) (w 0x301c0368a6f06ee 0x5f60c08a790302 0x1edc3ec8d0501b5 0x11e44dc8a79094a))) (q (q (w 0x29bc4938541134e 0x301c2de806d06ee 0x24fc37e888f131a 0x21206dc18102fa) (w 0x10c416382c10136 0x9ec177868f04c6 0x8ac189815508f2 0x13dc46c891f0cda)) (q (w 0x15c5c7846306ee 0x287a0aac06d14de 0x12945708d4f0b36 0x34bc4df82411482) (w 0x34a446b417d8de2 0x212a0c0c37b0482 0x6043708841060a 0x5540b6847902fa)))) (q (q (q (w 0x36c1328715086a 0x2e3c2318a6f09ee 0x24c197854100da 0x556603802b06ee) (w 0x172c05882d11651 0x10f421f8b5b011a 0x23d43f0854f064e 0x2364189837b0bd6)) (q (w 0x5b637888691222 0x314c088824317ad 0x9944df89e9094a 0xd8a0bec5410de2) (w 0x9ec2f582430f9a 0x23dc1158313065a 0x5b40be837b11ae 0x1b41bb832f02aa))) (q (q (w 0x17b460385bd09d2 0x55606d80930056 0x1d944298c4b0c29 0x314c4dc87c90f8e) (w 0x90c33a861d08ee 0x1a9c5378927121a 0x1b41bb837b1522 0x260c478831309d2)) (q (w 0x301c04980db02aa 0x5e45d740938056 0x1b040fe83af153a 0x303430184050d7a) (w 0xcec376812306de 0x19943d28b0c81b7 0x17940fb80db0cd6 0x49c684836f0faa))))) (q (q (q (q (w 0x232c0ed81230dda 0xcec27b885f112e 0x90c57380a681b7 0x2b0c1378053023e) (w 0x1784594804b0152 0x1e6442d89a519c2 0x258403b86310fb6 0xac60385bd10fe)) (q (w 0xbf42a084010806 0x12c5614155841a 0xbf43ed879919c2 0x246c1a8416d841a) (w 0x1bb40b689d113e6 0x36c10681550246 0x24c60385bd0676 0x100420183f10056))) (q (q (w 0x344c4fd41558a82 0x18c467089250096 0x1dc17e87db0f32 0x21a448a88bb123e) (w 0x301c2de81551266 0xffc14f80930056 0x5562a084010806 0x84c4e281c3199d)) (q (w 0x1f845178351041a 0x39c42583290656 0x100c37886e10b96 0x18c44c441798802) (w 0x231448c897d024e 0x5e40aa417d90ee 0x24c1ff854102fa 0x18c44854155980e)))) (q (q (w 0x219c4828179824e 0x2bba0c0c3731172 0x11e45c48c1104e6 0x1b7449285e10dd2) (w 0x22ec47a891f0c62 0x24c2a081550302 0x5561ff802b180e 0x216c091833f02d9)) (q (w 0x150403b8631126e 0x24b449888f7197a 0x31841b988bd10da 0xfe4201840102aa) (w 0xac27b80930b7a 0x155980e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,12645524643845),(1,1396185707433091094),(2,17047486656),(3,93394131665626430660116500),(4,2150098839976533167854894152990724),(8,128657491853445),(12,128657491853459),(13,128657491853475),(14,1008895386771816544),(16,3449173),(17,995364242830393397),(18,88521222914112),(19,1153061706299465897),(20,13288743048),(21,125358553686081),(28,66498779184508658393596037),(35,1099004217589932180),(37,29017097570010325697396745),(44,1099008067222937764),(45,74053606357933454424907910),(47,1148544913942175927),(59,69288585455819106010256009975772323846),(61,66498484090639526938181777),(69,125908376912006),(70,94905362591999278646181930),(73,7822180665414568648764),(76,14942214005766452543494),(79,465521978473571079637641101456),(82,1860056473481756734),(83,95668115996806),(86,15369609380),(87,38388006841624610300231709),(90,129660245848911147956273160),(96,8523188490707328589960),(97,140753462198417),(109,4645228929684787286437174878470172),(112,1387155418501259283),(114,14020097521898190503973),(116,11363577188362316259333),(117,207993875130472236912331505668),(136,8376949639954119284973431941423144),(138,127008022773910),(139,1252047977422446610),(140,117110539018387),(147,1040455223410614406),(148,2398355981899217051668),(149,963870386419851410),(150,100067035119783),(151,98967321632820),(154,792726454291169429),(159,1391681010508718133),(160,124809335447700),(161,234973840395912376422046390803157348393671558875545618),(166,7859155233203050152083),(170,524924964663842861167596240941),(177,619026846056096037842839535750),(179,11400650854582911991853),(180,85839452097665674579779604),(187,1711437685778645052),(188,68010010277532283032731689),(189,435807185773713844138603446325),(190,1013402280907104310),(192,1013410532747296820),(207,53171067177950769392573704594652364806),(209,131403183644834),(213,11611119761),(215,117659959255191),(216,619035913036677177452637946002),(218,14499438098204019703812),(221,507612242114560930430376452229),(228,896315288739037236),(232,106114550341766),(250,1860056473280430127),(256,125908376985769),(259,983017480915942727563469889542),(263,14020088505352818630716),(268,2028404381750012634529708617285636),(270,815242252061605928),(275,9002853380617993003156),(278,1031423831544315944),(286,1026915284316102803),(287,539798683283568282616250826892),(288,1277980),(292,1387144423317872676),(294,71939609518613187676946601),(295,10847144907794660253730),(303,959382729979379844),(304,63307059402984346203805621696369754118),(305,1035927981531652258),(307,130870831952070099880812585),(313,1108009218089869510),(315,761200156985180308),(316,1099008066819793059),(319,106179065807071620372715647736749119029252),(322,1031448573777354885),(323,2251510887994791519974630409420804),(324,212945635287622766310694371332),(326,1153061708850094270),(328,8671001142324062691491),(334,9445881518899032973502),(340,959354692097458312),(341,1148544913740521641),(346,340316931007193313763440874919893052563589),(348,1144042962843959422),(350,9408708775135029731462),(352,102815948365981),(368,1720444884831944751),(371,1076457628526428294),(372,8052879221495280024446808461721604),(383,742796666782169733297973993489),(385,11806208974137992650769),(388,58337570675921678262050950),(394,8707732492637753811089),(415,118209782374532),(419,127008492937366),(422,4949477463718093029736831745622044),(423,37782916774040687840886804),(426,127008962683044),(427,837725059920863261),(428,1098999270056042644),(431,3547421),(432,6494042136800291741832),(438,129208119943341),(449,269902968788186869195566759980),(450,8523427203478616965254),(451,105015240040582),(452,869299743993495686),(466,855787295844155546),(469,7010609527555657932954),(474,102258943959085),(475,9445881521098324631742),(478,1711436584052031547),(501,125357210992681),(514,129757741613220),(533,8080475632439965941907),(534,3383611),(537,1144045712696983726),(539,4237311745022750506392440503135045280143114246),(541,14020088501504192290861),(544,11806208975237772714001),(545,3514653),(553,887298196832829572),(554,109412279795844),(555,950348591616016516),(556,1022406185653944452),(558,4787230567499415941981584483303558),(559,1459212463857246212),(562,11363577191111095255069),(566,1053968221517553861),(567,990909029768396933),(568,69218567076679453313663109),(569,125908847075461),(570,1026937276964839561),(573,15436792007),(578,8782597818727640525625098340900870),(583,98967388422196),(584,65969186582495076837594343561932980230),(587,1873567272162041887),(589,2580789),(590,1396149973305188390),(591,923326993851793540),(595,986377388634980484),(596,1058434982672908420),(598,128657491853447),(610,125908847091925),(611,117660629770304),(613,184724396580940),(617,1098996520874180789),(618,983017480915942727563134345222),(619,959369537115160733),(620,8486533697738474569756),(622,12913153249393756520478),(625,105564659490869),(627,1153052360249286801),(632,102265856499770),(633,1950140556294660132),(634,77380661420840771300737158),(635,15369773189),(636,3449189),(645,517249968732870609721648218416342255255558),(650,8707894648615906992292),(654,120960574849172),(657,9003078578194030895252),(658,64383085276264854132596870),(660,105565263495208),(663,3121463),(665,135255702692038),(667,122060220711062),(670,1008928926708973726),(671,25390246427773483714920452),(679,3547451),(680,106114751643782),(681,124826092304153396034289690),(691,9224362949183414198299),(695,1711436583984922653),(703,2150173130585465956269840052797468),(713,123160135106716),(716,125357278396456),(718,81372987531287),(721,12913288357382577635358),(722,1648378493627318318),(731,1144036915530088606),(732,1144037465621479582),(733,15034138836),(741,4612235504314728464413),(743,11342413878),(750,92363272126504),(751,126456722923584),(757,130571663156617975836426300),(760,117660227215418),(765,4259877915452976946031804290344492154606551046),(770,34894767858753713084901885666783625767928262262790),(773,1153043015273152688),(776,14794640053176776130566),(783,11341840436),(786,130857387475110),(788,130857387614374),(789,8377244297794979301006968348926005),(791,14020088505351476314141),(796,125356406538292),(798,8113511075038627721432150487777310),(800,1004400035360940166),(805,130857387704535),(811,123315045777652445849600045),(815,9224218816401341014189),(816,8449410519962276364451),(817,1148522920890466438),(827,887299847174111366),(828,14093884496543895527471),(829,15101296833),(832,1099008066954502340),(837,127008023019689),(839,126456052408487),(845,1891642144012861500),(848,125909249466541),(860,604186074318050032504494243974),(880,14020097521897116803101),(893,765116767677119732293919236149),(900,61964385010237664622903430),(911,1157565307470667926),(918,1153061708313116862),(919,7674638261117061832844),(926,9003042553245571104865),(927,9224227823600461521050),(928,8449631219985530536068),(929,9445881510651151958184),(930,14647012050793696116740),(931,14295810181),(932,1157550457016320096),(933,14610172612439680614406),(934,33551602663466231138893870),(936,995382389537726610),(937,134154714497157),(938,3481897),(939,125908377288837),(940,89070240825468),(941,11363757328498919055396),(943,14462598659850004201478),(945,9224214310602019152006),(947,140753462198497),(948,3514711),(949,1711436585126092860),(952,172884213611704977710878363901544854953990),(953,14765695109),(954,38388006945207401595723824),(955,1144008871808311349),(956,73752924564648225502560390),(958,3350811),(959,98967589756989),(960,105565397712936),(961,14499618272979467206722),(962,3137845),(964,36890519250726862565056394988616843398),(966,3416379),(969,116559507628072),(970,134156191047844),(971,38388006913682203868504096),(973,1004422576154566802),(974,3547433),(975,1148555908588691606),(976,15772459221),(977,8412530542063915925548),(979,12147228712),(980,9224227824150619988131),(981,1153061707440644256),(982,3547437),(983,1153052362329661609),(985,129757741351045),(989,3252569),(992,89070240825423),(993,38388006913679454955257901),(995,3449143),(998,3547447),(999,11363442076524667445268),(1000,774708206148550700),(1002,756693807639068712),(1003,1144003375592931454),(1008,3547457),(1009,1026909785281298532),(1010,63144577091456966753701091441725644806),(1011,3252549),(1012,1035916984536039526),(1013,963859390498111574),(1014,14610298737421724516418),(1015,4685765761137155350569),(1016,115460939186890867376906362),(1018,134154714382483),(1019,810737003167514676),(1020,134156191047876),(1021,1711436585059000380),(1022,67402300479527328521109564),(1023,864780198695960640),(1025,819744202422255670),(1027,954852191243370580),(1029,127008023134391),(1031,42540468424318193448537771607183278214),(1033,108312365498509),(1036,3514721),(1037,1053962173800874068),(1039,130855843790957),(1040,7859114700806403817619),(1041,3121467),(1042,65894279507321682803384404),(1043,8080516166485946712196),(1044,1013431976714305681),(1045,123709958095008),(1048,66801232054392092378579076),(1049,1396149973036736534),(1050,990909029164671124),(1051,138003005079700),(1052,66195699233428501764817028),(1053,980563363679057017564230549533),(1054,58337570662409229239976070),(1055,1013430326977323167),(1057,126458200227942),(1058,96768366002340),(1062,986391685037916307),(1073,968391029819654291),(1079,959375035410972736),(1082,125908847075538),(1084,11806208974139200823344),(1086,96767761850508),(1098,1603406818917769252),(1103,11806488200064943972400),(1105,170427993702407),(1107,125907236135081),(1121,986391134744920196),(1123,11806208973589176516653),(1136,619044377030187124733630783666),(1138,11806488200064876847136),(1150,1053963823134769180),(1152,1053962173263806516),(1175,8191345281055680061597),(1186,9039760383413524512922),(1188,1067481769849749549),(1196,65893984296366659362726035),(1197,9408852908468268949664),(1199,87970057216021),(1201,9408902456312050704557),(1203,71333523232275341860118673),(1205,93697986771819783501832242),(1207,1148541614802862225),(1209,1099008066819752099),(1211,37887541377321827859103476480848560132),(1213,125908847075476),(1215,19647258416744840498020384),(1219,15101116612),(1221,1396185707433091110),(1223,71333560125763489614766213),(1225,14130777986340447854637),(1247,124524045456298213913321525),(1248,138003474981012),(1249,1040434329870999715),(1251,52594619603403980974112900),(1252,11437445230550093021225),(1253,125359359328352),(1254,584365431650461100515561529484),(1255,193133457167108237248782532614),(1256,3416373),(1257,15089733908562725355524),(1259,1711436585125773371),(1260,3449141),(1261,1108007019066613958),(1263,2150158270771006118228631549427716),(1264,1387141674270367764),(1265,1387141674538803236),(1266,3481957),(1267,14362312789),(1268,3383607),(1269,2629943),(1271,75566940623001157109244051),(1272,140203505017030),(1273,3416445),(1274,3121473),(1275,1148524020670529670),(1276,1715907196317302816),(1277,127008962699430),(1278,1387177408666705940),(1280,3121461),(1281,948335822426856595646787330108),(1282,4686035998006323896349),(1283,1031427131153162388),(1284,517282373208643998530327267998798855946285),(1285,130857387671767),(1286,11363649245956354228269),(1287,11363757354887399489581),(1288,97318390186118),(1289,11363464594523139973161),(1290,15089787958356128956422),(1291,127008962420909),(1292,1711489362825150524),(1293,1396149973036736550),(1294,73751374894025347125452948),(1296,1860053722890649650),(1297,123706736386182),(1298,14020088513048594620445),(1299,134155184283795),(1300,1387141124380270633),(1301,73752592523266992083542150),(1302,1108007568553976006),(1303,3547445),(1305,123156644495412),(1307,1108007568553975958),(1308,1108016365720871078),(1309,116561118240832),(1310,8523409190181431369911),(1311,9445881512850846253229),(1312,3383679),(1313,1099004218327728261),(1314,1108003720128938134),(1315,3121505),(1316,37782916774043986845630496),(1317,73753219784624744734957716),(1318,9003024534998502252701),(1319,1445689568937787414),(1320,11806479210458210877469),(1321,2150158270771006118235229424582662),(1322,14093884496543291498551),(1323,1004422574141300882),(1325,3137917),(1326,106114952101928),(1327,1053962173263740972),(1328,1153052360450777257),(1329,959369537249321107),(1330,837768498280669245),(1331,1724947384947802204),(1332,995415378645057565),(1333,1153052362329825449),(1334,1153061707843240112),(1335,15101116552),(1336,140752589652128),(1337,2398355981899552628777),(1338,1099003118413848772),(1340,11342413876),(1341,119859250946199),(1342,129757741859029),(1343,1819515279467397166),(1344,729663413110751364),(1345,71334187369106840803901597),(1346,123158255108136),(1347,125909249728676),(1348,97318120980524),(1349,97318121750662),(1350,2629941),(1351,1711436584052031539),(1352,8449401514412490408072),(1354,127008023134358),(1355,14020097521898190503981),(1357,73751411787513495148585108),(1358,118211594469559),(1359,1153045213960839328),(1360,824257694701199412),(1361,38388006873147058308923428),(1362,73752592523266993358651526),(1363,762644816534049580795700879396),(1364,869292046472691846),(1365,140752589668572),(1366,11363757329598632009764),(1367,4990044759108075060881991611637813),(1368,1053962173263904832),(1370,1711436585125814331),(1371,139653278580777),(1372,1711436584052023349),(1373,7932901677101242024083),(1374,1013427027301343380),(1375,1396146124611698710),(1376,1387144423317872660),(1378,1153047412648313005),(1379,69520134439794206617665638),(1380,1153051812507025584),(1381,19647332235249081842450464),(1382,139652339056737),(1383,15053020595190753755202),(1384,1144019866924589109),(1385,14020097521897922068509),(1386,1711436584387567645),(1387,9224444023324234522794),(1388,140203236540614),(1389,13960249513),(1391,8117414164280441471121),(1392,1720444885033271358),(1393,1148553160413692070),(1394,140204176105638),(1396,134705677983913),(1397,15301836841),(1398,56826413396899792099238028),(1400,125908377190569),(1401,959372284619038784),(1402,74357940935343790536409266),(1403,7084410011900531949695),(1404,117659019305046),(1405,140203236565190),(1406,1098999269653364869),(1407,1148522920622030982),(1408,1099008066954502349),(1409,105563585749045),(1410,123616244075262640916799494),(1411,87970863448087),(1412,34714232175998011382568290275386300969195655241734),(1413,14832738502),(1414,1053962173263708200),(1415,14093884496543291547707),(1416,11363464595622852927529),(1417,1026913077574344741),(1418,227057338966066),(1419,69520134417270159623110700),(1420,1711437685778513980),(1421,210015244730447),(1423,117659287593004),(1424,11437445230550093045801),(1425,269902968419197943425664385065),(1426,11806353092076257058845),(1427,123709488152735),(1428,237708063293524588113074192390),(1429,519972560624343503476501620839113801875486),(1430,77380661362296176107815099),(1431,66498779238544706290942085),(1432,2576175530366135145069707572715561),(1433,8043618173639388725384),(1434,11806208974139200757801),(1435,125907236135076),(1437,56826413392396192471875724),(1438,1153052361323290800),(1439,8449451058406706356358),(1440,9445881521099734106175),(1441,128657491853436),(1442,8670825501939333521581),(1443,564532698138107373520033136656),(1444,1099008066954502308),(1445,628911625031406149845175746576),(1446,11437445230550361497641),(1447,105565599014965),(1448,130857387352227),(1449,11806488200064943906857),(1450,477897147109416773485173669941),(1451,1153061708850094302),(1452,7707630123940640747250698320052273),(1453,792376530320781445275872280607),(1454,8449451058406706356308),(1456,69218899221673709832339484),(1457,9408870918461617520724),(1458,9408870925058687369302),(1459,1040454672580345942),(1460,1720506457818873950),(1461,129757741736132),(1462,55010810828453738168361001),(1463,69217681669002059599462444),(1464,8265010643660253265948),(1465,7674638256168252833925),(1466,1076460377775333538),(1467,38388006945204652346851364),(1468,4645231412515377402008530311356466),(1469,124808865546388),(1470,1148547112696766647),(1471,125908376912020),(1472,959369537115234468),(1473,1022438075987673239),(1474,1098996520874254493),(1475,115463853326540416083222566),(1476,15772475607),(1477,138003005153428),(1478,9445881507354026614944),(1480,11437553318590417379350),(1481,9224227824150619857043),(1482,1062970472097415308),(1483,1035933474257084469),(1484,1445724208050831420),(1485,4612140932570844381229),(1486,11806353092076122857503),(1487,1098999269653110932),(1488,69218899221621480748318748),(1489,1062975420973555876),(1490,106389051217826614904102941),(1491,75566940623006105717063858),(1492,1098999269787607236),(1493,1098999269787607221),(1494,1026942225304035460),(1495,896324638480711828),(1496,1031427680908976276),(1497,11806479192865823391789),(1498,38388006945207401595723808),(1499,124808999780535),(1500,1873567272363868222),(1501,93095811537533775506800693),(1502,9445881518899301408958),(1503,3568263527607189239452275158109090302256349190),(1504,120960574849181),(1505,1711436584387829820),(1507,8412553061708635938874),(1508,1387141674270367780),(1509,1711436585058664493),(1510,1153061709118496927),(1511,1148555359906701527),(1512,127008023158967),(1513,8523427204578195865762),(1514,869290396399935622),(1515,6862936449039901311034),(1516,135255702692006),(1517,117660629868608),(1518,419244659132234346855631746457575073382406),(1519,10883930309550351187974),(1520,125358687682645),(1521,9445881521099733713071),(1522,1148555360443310255),(1523,1008923425392205920),(1524,74357940935341590908985522),(1525,20771398466877200190775678618201882630),(1526,14020097521898190544941),(1527,982944340424173133789904551940),(1528,56825417187140972093513861),(1529,9445881518900173562039),(1530,1720444885033402462),(1531,66497819940297229112336524),(1532,1878069771338743868),(1533,1108016365720379555),(1534,122060220711091),(1535,129757741752468),(1536,14362312801),(1537,135805525598372),(1538,14020088501504192249893),(1539,15033425985),(1540,75566534542408513138040986),(1541,1144036915731415198),(1543,628940037776913478527738871934),(1544,134155788370125),(1545,1062975420436611220),(1546,8744815141316914987162),(1547,127008962683053),(1548,66499000599488434212601996),(1549,130306759041148),(1550,1099004218328064196),(1551,130307497607292),(1552,9371972910221762240575),(1553,140202833797267),(1554,14363033697),(1556,8080529691580627828893),(1557,210015244378174),(1558,129757741490339),(1559,8458079279273944582846546448883757),(1560,517250301749798462151743692890155155562524),(1561,8670825501939333456026),(1562,126456051449897),(1563,8264983616569360810080),(1564,73752924452054386326397076),(1565,1891581670873464892),(1566,6973684503757633945628),(1567,314474552636862094993137106964),(1568,125908511531156),(1569,140753461944496),(1570,7121289991997915218074),(1571,1148549307223376006),(1572,14020088513048997437500),(1574,544755279439118144216222564484),(1575,77077138554231572078747805),(1576,11437481259347111985199),(1579,15101116585),(1580,8486529193584326156325),(1582,125358554021972),(1583,66800973763935815044956200),(1584,837769594772398143),(1585,8154415749262129758261),(1586,11437229051169768382483),(1587,1010196855010560369844457848877),(1588,14020097521898660306997),(1589,38388006945207401260097577),(1590,120960574529669),(1591,75566940623001156505264311),(1593,1153061708178972880),(1594,75566940623002805772632227),(1595,1053968771273293926),(1596,8634058123378244501636),(1597,579421832369809290518511001762),(1598,1053965472738410592),(1599,1053962173935091798),(1601,73753109104167449840492708),(1602,9408965512754416566462),(1603,7822284280641524047925),(1604,954868679756455989),(1605,864780199434297408),(1607,1878070871991222332),(1608,11678236809),(1609,1148548761561784510),(1610,140752589668497),(1611,1053968221517422755),(1612,1053967671761666148),(1613,207993875130472240211067715588),(1614,95668317429894),(1615,89070979162164),(1616,9408695264887715373203),(1619,126458065109089),(1621,102266661511229),(1622,89070979162196),(1623,291312780439986898081244024974145080533033),(1624,89070979162236),(1625,7748194942241065255946335701008450),(1626,8043699253277296402579),(1627,810740296265998376),(1628,63473212966840317992277348378045153346),(1630,21104029944759379108411043335368843270),(1631,119686534126683053747314694),(1632,1144036915530088593),(1633,518611431217482212378118684140299893309446),(1634,11806208974138261184544),(1635,1012658528587207463445446500358),(1636,4237577169921246848400250581401117624841248774),(1638,9482693894969058492552),(1640,11363649245956354187284),(1641,6936818032266821402764),(1642,69521684078899584251510812),(1643,71333560112247742191992966),(1644,1720444882952659003),(1645,126452361027686),(1646,1008895387510153312),(1647,53171067135856878937267547814341345286),(1648,11806208970289970487328),(1649,4138077081123561902506967917707388),(1650,13288939665),(1651,125908377288852),(1652,105564391399488),(1653,116559507677268),(1654,117661972045908),(1655,8302030231502895423635),(1656,207993875831552098353216012292),(1657,117659019255848),(1658,125908377272518),(1659,31240651152300351843461196176707133574),(1660,123156577443936),(1661,102266124640317),(1662,1076460377775333541),(1663,74357461319984127709348005),(1664,11806479192865823367209),(1666,11363577188362450542621),(1667,851283137400242204),(1668,118210050629779),(1669,8486533697737938059366),(1670,8080529691580627656851),(1672,115463853326514027334344751),(1674,102265923313725),(1675,572008833682432038),(1676,14295408668),(1677,68008977214817165452148883),(1680,604171263131810607647852658716),(1681,1387199398966386741),(1682,92919471194260),(1683,69218825353623829635694676),(1685,12147925020),(1686,140753461968945),(1687,4612235504314862706717),(1688,10847144907794861588519),(1689,6973684503756694421532),(1690,9002853380617992831109),(1691,116559574630452),(1692,1387190602873364533),(1694,4259877932568085542736766995211049967984951324),(1695,85839452097665674579779596),(1696,11363577191111229612061),(1697,115463853326514027334213663),(1699,5071211541165355067697819817230470),(1700,11400380600668360351776),(1701,73752998414692509457752198),(1702,539803519245128170964003504172),(1703,569518312055557765267955957804),(1704,13134568224770857787428),(1707,125356607963188),(1709,11275305061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481044 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dc3ed88510bf5 0x1de378885d1182 0x4a43ed850f191d 0x219c0bc41299a02) (w 0x5e62a0818082db 0x1b7419a822d06b5 0x232c1f080fb1a12 0x20aa0fec8971172)) (q (w 0x9042cd856903b6 0x29044f98ae11632 0x8b668087d90fb6 0x130c31e41fd83fa) (w 0x217441586a70c22 0x166c33a82d705ee 0x2b8438c843d1a02 0x70c52087e11856))) (q (q (w 0x6fc420884b037a 0x16f40ac86e1015e 0x1da057c4e90de2 0x125a03bc129118a) (w 0x10f421f8cdf185e 0x181408841298de2 0xcb409487d91482 0x231442e88bb117a)) (q (w 0x7f40bc822d0de2 0x5542a080af00ee 0xac0498c070b7a 0x22ec06d88bc80ef) (w 0xb0468d87ea815f 0x23a44558caf03b6 0x44616087e881b7 0x9043188d09162d)))) (q (q (q (w 0x49c2318d4c8253 0x11e402a8273130e 0x90409486e913f6 0x5561ff84f701b6) (w 0x15409386311279 0xcfc09186ed06de 0x2bc0aa8c61126e 0xac27b80930a82)) (q (w 0xfe41f88077180e 0x32f2057c34507fe 0x81459b88b710c2 0x144c232845b089a) (w 0x1adc0be8a2f0042 0x39c2a0884b108e 0x2bc2bd86e10b96 0xac3788093180e))) (q (q (w 0x30d2010c3ff00ee 0x236445d88f5142e 0xffc01085410302 0x1dc0158093180e) (w 0x342416087d48043 0x166c05287b6815f 0x15a4287882b1582 0x10f4168819e814b)) (q (w 0x29043f0808d15c2 0x2c64420884b085a 0x2bc45e8327014a 0x22dc0ed85411196) (w 0x16f4462885d112e 0x55616088d8815f 0x9040948a3d17a6 0xac27b84e90126))))) (q (q (q (q (w 0x2cc20bccc0700ee 0xc944df8b6d162a 0x36a0c0c6f106ba 0x6041a2854102f2) (w 0xac27b8077015e 0x36e60380210126 0x2f5c49e8055024d 0x76c05289371222)) (q (w 0xac2f682410c62 0x34f202acc070a82 0x21a443f8631024e 0x29043f080490122) (w 0x2c64420884b1986 0x6040be80db00aa 0x13dc04985bd015e 0x842a080770056))) (q (q (w 0x3ec5d84049980e 0x22e445b8d3300ab 0x9646484091912e 0x2965e98b270912) (w 0xd7409489fb08f2 0x13dc2748ba102f2 0x1240488c070a82 0x2be015809300ee)) (q (w 0x36e48f83731209 0x152094c37302d9 0x227447a805587d2 0x301c06d812911b2) (w 0x15448240db8056 0x2944fd405591d2 0x24f2052c90b0392 0x194c4c58c2d17a6)))) (q (q (q (w 0x27cc21e817704d6 0x216442887e10f9a 0x1364477412986ba 0x1c642cd86751416) (w 0x154052812915c2 0x36c1ae82410c62 0x24c0248091015e 0x1dc01584e90de2)) (q (w 0x12660380210a82 0x23a43188a0b11dd 0xbdc353866d116e 0x1c6421e859b0cea) (w 0x212c52087e115c2 0x150402486e11082 0x301c27480770042 0x8637880930056))) (q (q (w 0x2f4c1398c97130d 0x1ba423c8b89024e 0xac60386311372 0x24c01088d31122) (w 0x860108541134e 0x335a024c59b1965 0x156005807d0466 0x63c040807919c5)) (q (w 0x33dc68d40778326 0xcd400980f317ee 0x24e3828c088123 0x232052c2510405) (w 0x2632057c3330502 0x312206dcb1b0de2 0x87469041298dea 0x5e632e871282db)))))) (q (q (q (q (q (w 0x21fc529417d8aee 0x8e41ad418192c2 0x1563378054833f 0x295a0fec3d10481) (w 0x16c462342038ac2 0x8b6399872b0e52 0x277a0c0c97d0301 0x158429e424b8252)) (q (w 0x16344d742818366 0x646a342df9166 0xfcc4934305895a 0x24e41f98920865f) (w 0xcfe33586a28667 0x2460a48cef0121 0x23ba200c7330f55 0x1136102820d166e))) (q (q (w 0x119619283271221 0x8b63738aff0459 0x29c57f868d0e51 0x13b435644978dce) (w 0x13664fa8712894b 0x13de053866317c5 0x16da289c96f0459 0x15840c545798aba)) (q (w 0x14042d985388bdf 0xe9c17687308bf7 0x2e40c742ed8842 0x3cc3eb45fd8326) (w 0x27ac4194105820a 0x1f645044605887e 0x1f144f4878d13e6 0x2f22308c6f7079e)))) (q (q (q (w 0x28044fe4615842a 0x11b460e46199572 0x2b544fa8a5088db 0x168c2e2463d87e6) (w 0x1ad633f881a8d1b 0x306202cc66900b1 0xbe45d946c58b0e 0x1b7c52646e187f6)) (q (w 0x123a7c4fb0ddb 0x2e9a0e8c1e503a2 0x8e422a475d8dfe 0x2f1a3b0c355044a) (w 0x1d9638787130dee 0x1db63f4862d0fc5 0x1dee3fd8bcb11d9 0x255446e83c31255))) (q (q (w 0x640ab478799f6 0x115a0abc7010dfe 0x2d323c5c239044a 0x1b8c67f479187e6) (w 0x17642b487fc8f33 0xea23d2c4ef0bb6 0x19ca3d5c3af0576 0x62339c4a10956)) (q (w 0x254a3d8c6710cd2 0x199455847b58c62 0x1b4c27e8b6b1822 0x7e441847b988ce) (w 0xd3c11d8ab11256 0x29f4329866d0cca 0x37410288731822 0x15a408188f90082))))) (q (q (q (q (w 0xd3c2f087b4869f 0x22fc3dc895510ea 0x1ee607887fe869f 0xd3e020834f043e) (w 0x254c3e4c6e315c5 0x2a5c4aa47fd8c5a 0x276442387fd12ae 0x7ec46e83d306a2)) (q (w 0x1ffc45081f70436 0x37410280f101fa 0x23e41a789510082 0x138c61f41fb8206) (w 0x22fa408c8dd12aa 0xd3c0fd883187d6 0xe3416d871883f7 0x1ff44ab42db8812))) (q (q (w 0x1ffc0fb821b1022 0x10406e820501e2 0x254435f810311f2 0x22fa1a7c1fb0db6) (w 0x1b6c41844098c66 0x1ee20fdc1fb069e 0x3f41f7434f8082 0x40c1a7821b03f6)) (q (w 0x1ffc11183ee869f 0x40c02080f101fa 0x7ee1a7883103f6 0xd221a7c299074d) (w 0x211c51784f91aa2 0x1ee632d8a971096 0x1ff60e283cd0889 0xf8c5ea828b1889)))) (q (q (q (w 0xa4c18482c89023 0x8541dd83489063 0x67402543bb864e 0x21040728348909f) (w 0x87c12f40e58f6e 0x17841aa8875050a 0x196426a87ec84bf 0x1b6242ac5f50caa)) (q (w 0x13b4355485b8e0a 0x219e5008a0e90bf 0x2a6a068c0d10751 0x6cc1d4486b866e) (w 0x13de33184f70e56 0xac61d482b1075d 0x21de4958b4f13c5 0x2fca444c3d50f85))) (q (q (w 0x115c28d48918d06 0x6c008801908a6 0x18b447744ad895a 0x90c50d489791da) (w 0xa1410f8454915f 0xe9248ac08b15e2 0x118463c49178406 0x1b5c182491b88d2)) (q (w 0x147441b85210b12 0x11941a448379236 0x3240f782869267 0xc4c5808d0e32) (w 0xe16d802d080e 0x18fc0f880cb0011 0xb4046838f0e32 0x69408b400985b6))))))) (q (q (q (q (q (q (w 0x2ae208bc36706c6 0x9fa0f8cb210a5e 0xe3c046813b027a 0x47429d413b8dfa) (w 0x15843cd413d8a06 0x9cc2d9800484ff 0x1fb2139c5010a6a 0xa1e5e5817d0252)) (q (w 0x21cc318812712a5 0x244c2a0894d0f02 0x252a093c8dd155a 0x1ffa16dc0230b16) (w 0x6540c7807d0292 0xb0464583e30582 0x252a297c4e30a07 0x252a093cbbb024e))) (q (q (w 0x194c6598a7d0ada 0x5dc5e5863f896a 0x276452088471632 0x140c46e81270f6e) (w 0x166c4a985e11286 0x1ccc4ab86f11056 0x16f401282db14e2 0x5dc31b863e824f)) (q (w 0x2a8c52088470e2e 0x21dc19387b713b2 0x17844a181271256 0x1bc4415859b12a6) (w 0xb6c538873312ae 0x49e4aa85bd004a 0x49a281c52f169d 0x140c31989510c62)))) (q (q (q (w 0x255416d85bd004a 0x1a6432584c6824f 0x17844398a7102f6 0x19b45a486db1296) (w 0x943da88dd12a2 0x92a012c2db0b7a 0x834012424b81c2 0x25543198127040a)) (q (w 0x49e2338abc804b 0x150c4a680fd008d 0x15144a582db8db6 0x18cc4a88025129e) (w 0x11e44f88004804b 0x14842c3891b0bbe 0x25344a884fb0a3e 0x16f4439854305b6))) (q (q (w 0x9447c81090dbe 0xb6e0908136804b 0x14be2c784611781 0x1172012c0251475) (w 0x13f427f88370cd2 0x1b6c23385210a3a 0x177e31989b288bb 0x18fe3878c670e19)) (q (w 0x1d5c233874114f9 0x18cc27d89b30cda 0x15142a1899b134a 0x266a334c8d1111a) (w 0x26ea3cdc54517fe 0x7d442047b599b6 0x420fac6f11632 0x31da41bc6650cd6))))) (q (q (q (q (w 0x82439c7070e0a 0x19ec4a948778a0e 0x1c044dd88770cf7 0x1ce44a949718b0a) (w 0x19344dd86a310ee 0x25c463b86ff0cca 0x151445889ad09d2 0xefc19386ef0b96)) (q (w 0x1af46088873127a 0x2a1a326c6cd0bbe 0xefc326899b16f2 0x3044439893d064e) (w 0x1bbc35e86cd0bbe 0x276461d89ba8c9b 0x81463b875b0e02 0x2a1c329864711de))) (q (q (w 0x23443668a7d0402 0x18024b8c3270c9a 0x128c23649838986 0x1b344b8898b8942) (w 0x1b3423649718d7a 0x1c1c38288730d7a 0x246a4b8c971127a 0x26fe25184a1111a)) (q (w 0x27161f188110321 0x21dc4cd89bf0a35 0x26ec1e886cf0d7a 0x21de4dc89530e06) (w 0x346a4dfc07d165d 0xb044df87e901ea 0x22c449e81e10b16 0xf5c1df8b9711de)))) (q (q (q (w 0x27564dc83b107aa 0x208e1c788230e19 0xd6c11982210fd1 0x10044d2422187d2) (w 0x141c01089bb0a82 0x278e1dc81db13bb 0x2c41358bdf1a61 0xd8c1c68b5b05a6)) (q (w 0x1f342a78879087e 0x27ae1f9832d0fc2 0x273c594856f0a15 0x9ac058819b0b86) (w 0x12d443c843f05a6 0x1bdc1dc870d0e1e 0xfcc196836306ca 0x9ac26580b493db))) (q (q (w 0x1e3c3f98001049e 0x294c31e815b02c2 0x18ec0a189df0f06 0x3342a682d903e6) (w 0x10b41c7838d0342 0xd8c4f687d90fbe 0x12d41f9832d06ca 0x27ac425870d0e1e)) (q (w 0x15fa000c6f70772 0x153431d85c302b6 0x1f641c7838d087e 0x43e289e90f1a) (w 0x212c387870d096a 0xee41f9832d13d6 0x278c45840b58dee 0x151442589ad144a)))))) (q (q (q (q (q (w 0xee437b80b513d6 0x5864c4896d1116 0x1bc45708b590e31 0x23441bd890a83e7) (w 0x294c1c18b5310aa 0xf444c4896d1116 0x25ca127c1bf0386 0x11cc51387e90446)) (q (w 0x1fec12742d98db6 0x1f8416c8a2f1366 0x142c47781f310b2 0x1c342b484b50ca6) (w 0x25b4445856f0e1e 0x6fc1e886f11312 0x120c2c1891a83e7 0x149c23d84e91056))) (q (q (w 0x169431a849909ba 0xb5c50a8815105e 0x290457087190b36 0x223444581f31082) (w 0x6f437889ad1312 0x16f421c81bf0386 0x70e38a8435000a 0x177c0f9c37711a1)) (q (w 0xb5e33682d8849f 0x16cc64986910e55 0x1b94333866f18ee 0x273c5f58a4885b3) (w 0x7141e889b30bbe 0x122c45884670aea 0xff41fd80a90356 0x48449280a71922)))) (q (q (q (w 0x223444585fb0246 0xa7c372898912da 0xfc464986870a92 0x1cac34b89b9194e) (w 0x1b941f885b31926 0x342408844998e06 0x7141e484448997 0x1e3e38a800489bb)) (q (w 0x23423efc0211335 0x199430447f38c66 0x20ae2748cf4902b 0x1c2a4b9c6fd14a9) (w 0x23422b5c6f50ad6 0x2ffa4f1c63318ae 0x5844dc49f18206 0x254c1b98925127a))) (q (q (w 0x27c44cd49ff86f2 0x194c32d85451366 0x254c2ba81c51492 0x15463b49f186f2) (w 0x30a43f48293028e 0x198c65083a70752 0x301c4dd87030356 0x23bc16085bd111a)) (q (w 0xf4445883b1079e 0x27fc19a837912a6 0x234411a85de80ab 0x28264ff837b1702) (w 0xf8431987791365 0x234417e89f11162 0x27fc446837b0206 0x1b7c02a837912a6))))) (q (q (q (q (w 0x15144cd8a0911de 0x79433183b680ab 0x22342a089dd134a 0x26ec39989ff0e06) (w 0xde44a9899b0042 0x2ffc4f8c055135a 0xdec46885df07a2 0x194c504c37912a6)) (q (w 0x28242ff8986943f 0x26b46858c2308f6 0x287c3ba89bb00aa 0xbf41e88373124a) (w 0x177c4ff8a0711de 0xdec468837912a6 0xf445bf89f0930f 0x254c1bd88d10bbe))) (q (q (w 0x27c24c3c98706f2 0x254c1e889870206 0x2dc154498786f2 0x6bc01e84c1010e) (w 0x63c0ca851d0442 0x1d3c2c584d709fe 0xdcc4f886ed0dbe 0x27fc1f080fb066a)) (q (w 0x26b44c388b103b6 0xc645b940b780aa 0x1f439984f709de 0x1b7c01587e91376) (w 0xb0404886bb0d7a 0xf3c477834d19aa 0x22c41f081db016e 0x223402a89ad130e)))) (q (q (q (w 0x27fc19a837912a6 0x52c01e8c4c80ab 0x26e2048c4a10d8a 0x199c63b405580aa) (w 0x334c50882cd0cde 0xf8c07e888d0d8a 0x353c3318838816f 0x223403e80790102)) (q (w 0x26920d7c8ef07c6 0x19a42a182290996 0x2de47781af016e 0x2e6c2b585731611) (w 0x6be37083250cb6 0x26cc36d8a4b0f35 0x150c4d284fb035e 0x8141a489d9108e))) (q (q (w 0xc944c4896d1116 0x6ba110c0551216 0x2dfc4d986151402 0x222c07e80b70442) (w 0x154485898912da 0x58449e85451336 0x14742708594816f 0x1a3c16388130916)) (q (w 0x273c03680a904f6 0x222c3cd85df11a2 0x23bc17b85bd1312 0x110c0b483ae835f) (w 0x1fa43df8341051e 0x37408080f10696 0x218a0b4c0551216 0x1fa422183431a7e)))))))) (q (q (q (q (q (q (q (w 0x8a410d80ab0f7e 0x81446889cf0692 0x5a43cd81af0bbe 0xd7447782d90932) (w 0x15d449e8703064a 0x150c4d283fb07e2 0x26e40b088b1038a 0x222c4c480551216)) (q (w 0x22c5178d2282d3 0x2e6c21b89b31096 0x2c940b48ce10602 0x22c426e8575038a) (w 0x223444589b9016e 0x2e74192898912da 0x15144cd80551216 0x16f43c740b79376))) (q (q (w 0x3241444169886a 0x90c1b1836707fa 0x23bc189806d04f6 0x316430a820b11a2) (w 0x8144cd8b7f1366 0x15142a180dd005a 0x27a44e889e11792 0x5a405b87d90fb6)) (q (w 0x242c4b6888b064a 0x119c55340b780aa 0x23bc4d9820d0db6 0xddc46886690c66) (w 0x150c4cd89a509f6 0x242c3ed89d10a8a 0x5a605b892500aa 0x1ff429080fd1161)))) (q (q (q (w 0x26cc17e86db08ce 0x2344334863311de 0x266c4d284fb06ee 0x2dc49285450a86) (w 0x2e5c48540b782d2 0x2de05b843500aa 0x2dc0b4c37d12a5 0x154226890a835f)) (q (w 0x276434d86008443 0x37408083510e82 0x13f42ca42898db6 0x2ffc290851d0cd6) (w 0x22344dc85750512 0x5642de80551216 0x234423382210db6 0xb664d98ca7035e))) (q (q (w 0x26921a6c3270721 0x3f436d8543008e 0x329c16c88b11366 0xa2c0b982c8808f) (w 0x266a16ccbd51022 0x5240c580f502f6 0x242c16682370fd2 0xc5c16c82c100aa)) (q (w 0xe4644689530cda 0xe243f488731725 0x110e03c807d0102 0x23bc49e82c10722) (w 0xf5c1ea83bf1162 0x254c02a890b111a 0x11c4dc83b1016e 0xefc1a440479366))))) (q (q (q (q (w 0x26fc56340b7864e 0x1fca1c8c2c1031e 0x442023c047035e 0x2042088c0ed01f2) (w 0xba414341af82e2 0xe461f18390889b 0x110e160888d0885 0x20aa004c6fd0011)) (q (w 0xbcc219449988f6 0x26943438bce8983 0x22344ee85411446 0x198a265c047135a) (w 0x26942d683b7192a 0x266c01089bb0a82 0x2e5c02389ad111a 0x13de02a890b086a))) (q (q (w 0x17642c183870c15 0x26b444684e91556 0x1d441d24669808e 0x74c2c1828b12b2) (w 0x13a42ec85d11446 0x11c4d6888d0cd2 0x245a34dc87309ee 0x1b1663b89590526)) (q (w 0x20fc2b083ab014d 0x11c4d6888d0d8a 0x11c27489ac8757 0x29c17986aa8ddb) (w 0x1ed43d2474f911a 0x160c63b8a3f1376 0x28443a781e50bb6 0x26e444683f10372)))) (q (q (q (w 0x10d402a890b172e 0x176a3a7c047135a 0x1b141d5858303ca 0x13dc34d86ed0e9e) (w 0xeae4398047135a 0x1f7c3618afd1185 0x15842ae89bb0752 0x2e5c44686c50b52)) (q (w 0x21cc21a80551216 0xeac02389ad0b92 0x10fc0e1843c8d37 0x2b8442c87e10387) (w 0xfc439089bb0fbe 0x10d45cb859b0d36 0x26e402a890b1162 0x2e5c0e1469b8756))) (q (q (w 0x15448589b9086a 0x15f442a83828387 0x15bc58c81770c6e 0x29044e889f30e32) (w 0x1bc40e187d90fb6 0x26244b6888b1376 0x1544858435172e 0x26b439986c59372)) (q (w 0x1bb61f8829f008e 0x266c01087331375 0x11c4d686ed0e9f 0x1544858435172e) (w 0x11c3a789ac8ddb 0x1544858435172e 0x11c39989ac8e9f 0x160c41480a68ea3)))))) (q (q (q (q (q (w 0xea45118c7702a2 0x249419d865f168a 0x1d444dd86c507fe 0xeac34d86ed0e9e) (w 0x11c4d6888d10e6 0x1fa20a8c29f1162 0xeae36d8473144e 0x2342237c10108dd)) (q (w 0x288c053813700ce 0xea414580d70bbe 0x3c408c8343074e 0x1ea41d5846f0fd2) (w 0x26b4446858910ee 0x13da06bc435008e 0x844dd87030e9e 0x1544858b971336))) (q (q (w 0x35e06b846f886a 0x198c0f284e512b5 0x1304337876688e7 0x11bc2c486ed08e6) (w 0x22340a884a301ae 0x35e4588047135a 0x1b6c1d5827911a1 0x26cc3b885690ca6)) (q (w 0x27cc5f68b1902ee 0x25b444581c30fb6 0x26e421a8b971312 0x25ba0a8c0551216) (w 0x70e02389ad03ca 0xc7433f86650d49 0x2e6c46889b30e66 0x26e402389ad14e6)))) (q (q (q (w 0x31dc13cc0551216 0x70c2b485890b06 0x107c3318925064a 0x22341f881511376) (w 0x1544858047135a 0x2e6c3d089b282a3 0x160c63b8569064a 0x242c02389ad0b12)) (q (w 0x7ca0e1c9b900aa 0x26ec58c884b090a 0x26244b6888b16fa 0x10d45cb8047135a) (w 0x24944dc80551216 0x16242c18c770386 0x70e02389ad0ad2 0x17542e9869d0c05))) (q (q (w 0x7e414a82031446 0xea451385e50407 0x25c436d83ab074e 0x26e4446833b049e) (w 0x11c4d68435172e 0x35c47781c302a2 0x11be02a890b1162 0x17941d382030751)) (q (w 0x1b6c1d58a270682 0x2e5c4dc888d12e2 0x54402389ad086a 0x23bc0e180551216) (w 0x11ea0e1c8b101ae 0x278c3818733076e 0x70c4d987c31376 0x26b42378925064a))))) (q (q (q (q (w 0x242c5cb89b9008e 0x23bc0a8843500aa 0x13da06bc8b101ae 0x844dd87030e66) (w 0x11c4d680d71336 0x1544858435172e 0x79454f830481af 0xcec1168b7d177a)) (q (w 0x2c642b482d682a3 0x25b444584851096 0x242c21a8b971312 0x70e4dc85df00aa) (w 0x70c4dd86e702a1 0x26b444684f70db6 0x10d406b83ef008e 0x26e432688b10bbe))) (q (q (w 0x1f7a0a8c0551216 0x54439989bb0386 0x242c5cb8047135a 0x15406b83ef1162) (w 0x277a0a8c1f3086a 0x37c602820b0afa 0x15bc4f08bc901c6 0x196441d41f38ff6)) (q (w 0x151c40087bb0f06 0x1fec4f1847b0a4e 0x26b44c4896d0ade 0x242c21a8b97008e) (w 0x151a101c9b900aa 0x274c23d88050a4e 0x38c06f820b13c6 0x212c51789e11792)))) (q (q (q (w 0x26b44b6888b0406 0x242c21a8b97008e 0x1b54470420380aa 0x145460186030b06) (w 0x25c436d8b3705ae 0x80c4d9822b0cda 0x26e402389ad0a0e 0x1544858435172e)) (q (w 0x1bbc265420391a2 0x266c0108d2f1376 0x1544858435172e 0xedc24c43ab9372) (w 0x19340e189bb0e66 0x26b41d582030bbe 0x15448589b9008e 0xfbc4588151124a))) (q (q (w 0x54621a805501ae 0x1c942d48b3d18ed 0x13bc64a896f147e 0x26b40f2888d1422) (w 0x6e44dd8663008e 0x13dc10186690386 0xfbc458888d0dda 0x5441ca843500aa)) (q (w 0x1bb43d241c381ae 0x26ec51180a70de2 0x249420f841b083a 0xfbc0a883f10386) (w 0x26b444688b101ae 0x26e421a8b97008e 0x210a06bc0551216 0x76c53884010b16))))))) (q (q (q (q (q (q (w 0x11c4d6873301ae 0x1f7c07e812682a3 0x242c5cb81511376 0x11c4d6843500aa) (w 0x8543dc412781ae 0x23bc09389b30387 0x3f428e839108b6 0x5444dd87df0b16)) (q (w 0x11c4d680d703b6 0x242c4dc8435172e 0xddc49240d780aa 0x1fbc0b088d1024f) (w 0x242c06b893d1372 0x162c289415180aa 0x242c5cb888d12e2 0x26b40ed843500aa))) (q (q (w 0x26e40b08925008e 0x266a101c0d7127a 0x2e5c101839193ba 0x26ec02a890b086a) (w 0x11c4d681db02a2 0x19fc5a082788407 0x2a7c5c6856918ee 0x1ccc11681e512de)) (q (w 0x1b9c2e5899b12e2 0x58410189251162 0x2e5c02389ad111a 0x1544858327086a) (w 0x26e406b893d0dee 0xeea0a8c1511376 0x2e5c0a889b302ce 0x1bdc02a890b086a)))) (q (q (q (w 0x5464dc80d7127a 0x24f40b0824f1249 0x59e2f689b901ae 0x24f44dc8161024d) (w 0x132c4dd412781ae 0x15a416b899b0042 0x5444778435172e 0x234432681671366)) (q (w 0x15448589b9024e 0x11740de839082c3 0x8141368c03088a 0x3743f08a2f0492) (w 0x58455c86191096 0x2e5c02389ad111a 0x234406b893d086a 0x26e402a890b024e))) (q (q (w 0x26cc0a888ef0cda 0x110c0ca40d782ce 0x35c4a981e70222 0x1132088c047135a) (w 0x44449e412781c2 0xf5c1df88ef1162 0x154485802307aa 0x27544cd83b101ae)) (q (w 0x26b402a890b1372 0x19ec4d64111808e 0x1544858023008e 0x5a20a8c9b901ae) (w 0x884144416181ae 0x58446886331366 0x26e4088888d0a32 0x5444cd80551216))))) (q (q (q (q (w 0x19945ff40558ad2 0x160c63b86331366 0x5444cd8739153e 0x26b406b895303ce) (w 0x234202ac055008e 0x35c4a9805506fa 0x254c0f3873914e2 0x11e02389ad01ae)) (q (w 0x15602b805114dd 0x221206bc6330ee1 0x15c028854514de 0x540058013100e) (w 0x1554262876c80a3 0x14dc54a86e50b72 0x150c44084fb148a 0x4c0288055003a))) (q (q (w 0x15c00a800b00a6 0x1cd4395400b8142 0x1cac34b87308027 0x14633286a2802b) (w 0x10ca029c66515ad 0x183423d40558c1a 0x2862f0804680af 0x11a088c5e7008d)) (q (w 0x1a0c02341518c36 0x59e310804682c3 0x11a0b4c627008d 0x189402342038c46) (w 0x8b630682628443 0x11a127c60d0d1d 0x1ba402342638dd6 0xb5e371804684f3)))) (q (q (q (w 0x11a12bc257008d 0x185c02343918bd2 0xeae33e8046872b 0x11a1dbc689008d) (w 0x11e4023441d8d0a 0x96e12d80468867 0x11a129c253008d 0x95402344438c3a)) (q (w 0x97612e804684ab 0x11a12cc259008d 0x27ec023444d952a 0x45608a804688bb) (w 0x11a1aac355008d 0x2b64023446f95ca 0x11e6536804688e7 0x11a155c2ab008d))) (q (q (w 0x2ba4023424d849a 0x12665a8804688f7 0x11a260cb49008d 0x2d9c02344cb9602) (w 0x13be57d804689cb 0x11a27bcbcd008d 0x2e24023451397b2 0x177e5e980468a2b)) (q (w 0x11a2f0c71f008d 0x192c02345e78e86 0x13d627a80468bd3 0x11a30bcaaf008d) (w 0x18a4023461b942e 0x188640580468c3b 0x11a311c7f1008d 0xdb402346259386)))))) (q (q (q (q (q (w 0x189e60b804686db 0x11a1a3c347008d 0x31cc02346298d16 0x193634080468c97) (w 0x11a32fc963008d 0x17c02346699472 0x19ee5e8804680bf 0x11a33eccff008d)) (q (w 0xe1402340c18182 0x1a065fd8046870b 0x11a341c6b9008d 0x1bec02346859416) (w 0x14ce29980468d13 0x11a345cd4b008d 0x1f240234497892e 0x183630688968d1f))) (q (q (w 0x11a34dc75d008d 0x1e64023469d8ec2 0x1b1644880468d73 0x2782023c25f008d) (w 0x55444e425f87ae 0xad405341559222 0x273414583a30742 0x5d455481bb059a)) (q (w 0x12e4261807d028e 0x4ea15ac00b07c6 0x2c4e3413b8782 0x29e00580a68747) (w 0xe221e0c00b0e81 0x2c0b143898016 0x1b8e0058a2282c7 0x16a320c00b0c81)))) (q (q (q (w 0x2c2a8405b8016 0xb9e00582e68aa3 0xaf2374c00b1421 0x2c4fb42bd8016) (w 0x198e00586628dd7 0xe1a376c00b15fd 0x2c0bd43878016 0x1bee005883c82f7)) (q (w 0xc2224fc00b093d 0x2c22b43098016 0x12a600584a888af 0x129a38fc00b1501) (w 0x2c22c44a78016 0x114e005845288b3 0x230a3a0c00b1551 0x2c41347438016))) (q (q (w 0x1d460058a8a8e9f 0x13d23aec00b17a9 0x2c40744f58016 0x1c2600587088ec3) (w 0x1d8a3b3c00b0f11 0x2c3bc47638016 0xe1600583848edb 0x2cfa292c00b0a49)) (q (w 0x2c55247718016 0x1a0e00586828ef3 0x1a2a045c00b0115 0x2c515468b8016) (w 0x1e3e0058d468f13 0x125a03bc00b00ed 0x2c48a44978016 0x19de00586768f33))))) (q (q (q (q (w 0x246a3cdc00b1939 0x2c40847a18016 0x1e2e005878a8f4b 0x20c2023c00b008d) (w 0x2c0e847b58016 0x1ee600589c483a3 0xb62144c00b0511 0x2c0d742d98016)) (q (w 0x2e0058b54835f 0x5c14782c10361 0xd0414a80a48363 0xa561eb8ad2814b) (w 0x723e4c0a9014d 0x117409e846b04a6 0x16ec27282790c52 0x30da272c9970a82))) (q (q (w 0xf4c66847df8682 0x1fc61c483a88fd3 0x198c17286ed0851 0x1c9c35280c30372) (w 0x58430e40c38e52 0x1c9a30ec62d0853 0x3fc0cf47f382c2 0x67e219813c81ff)) (q (w 0x3de34e80f70709 0x1ee234ec3bf13ad 0xc243a082b3028e 0x2b3c32b862e9003) (w 0x66c50a8cdf0ade 0x10fc3708bcb0162 0x265a402c3d5087a 0x2594441812712f6)))) (q (q (q (w 0x202e4d783d51302 0x203e16b81610e51 0x3743ad82131015 0xc9450689ab0696) (w 0x15a44d788eb07aa 0x27445098a849017 0x26bc47583d50f8a 0x202c3894811864a)) (q (w 0x27cc1ea843d054e 0xc943e289d10eb6 0x23ac4d78811129e 0x1d32153c9e90fb2) (w 0x2c640bb854b096a 0x1bc457087191796 0x284347475b87aa 0x1d6c4d889cb1017))) (q (q (w 0x1edc4ec8a41108e 0x233458889c9048a 0x26bc47583d512ca 0xa9c50d8243064a) (w 0x1cd45f284f4848b 0x211c402894f0636 0x1b3450789d90fba 0xb5c405868f1356)) (q (w 0x26bc4c089651106 0xdf400244f5864a 0x13d612184f51023 0x2014413c37d129d) (w 0x2ab44ec87dd108e 0x9144c089651106 0x23ac19282a706ca 0x2dfc4cb4805935e))))))))) (q (q (q (q (q (q (q (q (w 0x27cc1a5812701ba 0x259444187db13a2 0x49e4d783d51302 0x49c21e82f71089) (w 0x814109837d129e 0x13d431689ab100a 0xd9450d8243048a 0x26bc47583d5054e)) (q (w 0x179422c4127864a 0x5f40948b2a848b 0x26c4378840d1796 0x29044b2854116ca) (w 0x2c444ec88470f6e 0xa9e31889af07aa 0x31f427e8a1910e9 0x29f460886530cca))) (q (q (w 0xf5458889d9108e 0x1b6c31880a1135e 0x23ac09382a7132e 0x1112153c2651396) (w 0xff41fd850b198e 0x1cd4567857f129e 0x17e440784b10a1a 0x1bbc35786f51362)) (q (w 0x2f2c38687c31736 0x27944c089651106 0x276442387dd0f7a 0x8541928a0f0c5a) (w 0x26bc1ea83f10cb6 0x103647581271356 0x233409383ff104d 0xa2429044f5854e)))) (q (q (q (w 0x2a1c2338569040a 0xa1400e84ff008e 0xb5c34084e50db6 0x28427a89b102c2) (w 0x103447589af07aa 0x1482023c2a7119a 0x15c38f84fb01e2 0x22c578821f0462)) (q (w 0xa1623386db00da 0x103402382a7119a 0x12f425c848a808f 0x1f7c0c48c2889cb) (w 0x29c3cd846b10fa 0x1a1c34c81210916 0x324c14e85fb002a 0x1b9427285910aaa))) (q (q (w 0x10d419980050e06 0xfc44d780230b26 0x313c1994015932e 0xdf4280894f000a) (w 0xa762bd80068313 0x6244568d0501ce 0x29a27ac35d135e 0x1a9c19984ed052e)) (q (w 0x16d439a8751129e 0x1bfc39887290ca2 0x20441f886e50cfe 0x142e63e86650bc6) (w 0xd7422d846309ea 0x122c270850a8b27 0x1a5c395450b80da 0x1b9464985b30e02))))) (q (q (q (q (w 0x27644238b191362 0x13d4456850d1a0a 0x164c245850b0312 0x265c2dd806d002a) (w 0xd744d783d5008e 0x1034475812707e2 0x12a200ac2a7119a 0xddc67c40478532)) (q (w 0x11ca093c0151242 0x33220c4c433176e 0x331434e804b0cba 0x1d543ee884704de) (w 0x1ef44ec83f507ee 0xf541938a2914e6 0x1a9a025c2fd041a 0x4dc03484810642))) (q (q (w 0xa6c3cd8cdd0cca 0xa041d483af07de 0x126437383450e62 0x253c025893904ba) (w 0x25944c0824306ea 0x584277836b1106 0xddc466880b0312 0x26bc47580151242)) (q (w 0x24e4381841f024e 0x90c1ba894f0096 0x220c1bb88cd1016 0x23ac4d7898112ca) (w 0x62609380151242 0x24840c483771395 0x13b42454189802a 0x202c235825d014e)))) (q (q (q (w 0x58424c801d00c6 0xddc4e5811b023e 0x5449081270312 0x47c1ba8004823f) (w 0x1200ac0151242 0x47e00a890706f2 0x11cc2f480f70b75 0x18c44e580a102c2)) (q (w 0x54483811f119a 0x5600a890706f6 0x3de1c882530d1d 0x1b6208fc0a114f9) (w 0x28bc12441278e02 0x2484199849c8313 0x143c4fe42819272 0x212c3e2870f13a2))) (q (q (w 0x1bdc4f58001016a 0x27f4287870e816b 0xa043e289d113e6 0x1b44cb8a910486) (w 0x18b44d583130402 0xddc4838921016a 0x26044b2888306f6 0x24e437b8d15002a)) (q (w 0x2a44e74281935e 0x1e6c0d6844503d6 0x27643ee896b037a 0x5414f89811106) (w 0x26bc1e5843504ca 0xfec1928367034a 0x25aa14dc2431436 0x25dc05480a7035a)))))) (q (q (q (q (q (w 0x32414d8bc9005a 0x286c1b381a507f6 0x18b412a83250796 0x3744d789ab0486) (w 0x9dc0db80a6834b 0x7cc456879b0356 0x6943e289d113e6 0xf2c00a898101ba)) (q (w 0xddc490862d04aa 0x26ac4418965135e 0x17845f385ba834b 0x27a41b3829b021e) (w 0x1cc40d2834b0f6e 0x3dc0b0880f04aa 0xf2c121862d05ae 0xa0421a80050e06))) (q (q (w 0xddc4908325135e 0x5418988451356 0x27444f981f2834b 0x6ac50d88ad0f8a) (w 0xfc433188450486 0x26044b28883034a 0xf2c00a83130502 0x24844d78435000a)) (q (w 0x1c4a0d2c9ab06ee 0x2dec2b4847d103e 0x8842dd80f1144e 0x584347884708de) (w 0x7430e862d13b2 0x86c11482711792 0xddc49081a5040a 0xf2c00a83131356)))) (q (q (q (w 0x69621a8005135e 0xf8c4b386631941 0x39c14e8d4083e7 0x52138c3cb0437) (w 0x7cc00e42018402 0x248413888ad0582 0x8044cb846b06ee 0x8ac59b866d08b6)) (q (w 0x10d44d78005034a 0x28cc00a83130502 0x17f40b1818e803b 0x10b4520800282c7) (w 0x1864551884113d2 0xc9c1df86f71572 0x7600e88268007 0xe3a0d2c41d0499))) (q (q (w 0xc1c053415f82be 0x17c4e542018622 0x26841ba8631000a 0x93600e88cd0a82) (w 0x4a437984b31645 0x259469780070e26 0x233400a829f1302 0x211c073857b003a)) (q (w 0x9344908d0513b2 0x4a64cb89af07ae 0x54318861b1395 0x4a4483801d119a) (w 0x301c0ec800a8253 0x544d789b1000a 0x1609488ad132e 0x1c9a126c01d19f1))))) (q (q (q (q (w 0x139c076815704fe 0x1064375876115be 0x58439a82bd0896 0x241c002802305ae) (w 0xc5c5b881d906f2 0x5414f89af086a 0x93409488ad132e 0x2d61e580b4800b)) (q (w 0x744e5854116c9 0x144a78c071362 0xc22002c997049a 0xee443c4129855e) (w 0x1b7c0858d3482af 0x9c623383c08217 0x93400286270029 0x56270864a800b))) (q (q (w 0x272a126c47d0a41 0x12b2002c01d000a 0x14943c4401d89fa 0x9c453e427f8582) (w 0x9c37184008503 0x263214dc4e90e66 0xa764bc80210796 0xa74153c37d128d)) (q (w 0x122402b829b1322 0xa6e142806d09d2 0x142a2828512f1 0xa6e31888c50536) (w 0xa6c14ec62d1309 0xabe2a289788537 0xaf613c843302d1 0x6c00c80110f81)))) (q (q (q (w 0xc260108978860f 0x1bea199c4c31745 0x121b5c0a30136 0x1cdc00241e183c2) (w 0xfde39c800487eb 0x120efc1df0009 0x162c00241db83b6 0x103639980048803)) (q (w 0x12240c4df0009 0x1624002449d8b1a 0x12ce2e48004895b 0x1226fc5ad0009) (w 0x16ac00244f58b52 0x14362d880048a17 0x12287c5af0009 0x13a400245258b8e))) (q (q (w 0x13ae275800489d3 0x122c4c5cd0009 0x160c00241e783ce 0x16162c280048b07) (w 0x122c5c5a70009 0x74c00241d583aa 0x73e0e7800483a7 0x120f4c1e90009)) (q (w 0x176c00241e583ca 0x164e2e880048b1b 0x122d3c5d50009 0x174c00245a98bae) (w 0x162ec80048b57 0x16e229ec5bd0a79 0x16f42c845ad8b7a 0x16562de85948b23))))))) (q (q (q (q (q (q (w 0x1cea0f5c5bd03d5 0x2740e845af8b7a 0x16c61e3861483a3 0x11b219fc4e1067d) (w 0x161c048446d8942 0x6760ce8d428123 0x208a0e1c3d50385 0x10d400544e18dee)) (q (w 0x16e60f3858c8017 0x29c2a8841d0d55 0x16340d681e90b77 0x1e8429045bd8b26) (w 0x121c25b80108b8f 0x13a435645c98912 0x1b9426f8b568b9b 0x174e21985348ba3))) (q (q (w 0x175627d829b04f2 0x164a2ebc1030709 0x36a2ecc481095a 0x194c4c886f114ce) (w 0xeac1c386a30e5a 0x15a42c183070c16 0x17642748593000a 0x175a14ec29d131a)) (q (w 0x160c18345db8c62 0x13a423385930ff2 0xa7614e86db0bb2 0x17662aa855d0a35) (w 0xc1c2568a751821 0x1b6c23387f90bb2 0x1e8424145e1853a 0x13a42c584330a2a)))) (q (q (q (w 0x1aac13a82208bfb 0x29c285830684eb 0x118413a841d0756 0xa7467284830912) (w 0x12b42c6427589d2 0x29c2ec81ad060e 0x1ae14e806b08fe 0x15741ac83530db1)) (q (w 0x122c3d0855f0aaa 0x54420e839500d6 0x9d427486df053a 0x1ac3d0848a82a3) (w 0x1aac3a8830d0a16 0x13a436f829d02a2 0x264c06d406b84ea 0x251c28688e31322))) (q (q (w 0x1aac18d87510626 0x2314274806b0756 0x26144c686330c5a 0x36a035c29d0bc2) (w 0x14344c88a9714b6 0x138c471898d0ea2 0xa9a0a8c31b0626 0x36c42889f318d2)) (q (w 0x11e435689910ca6 0x13a431988c502a2 0xa7403588ff0536 0x1ae4c685e1130a) (w 0x231431985db168d 0x25c04a808f06f6 0x54624a8493091a 0x25f40a6810f0a59))))) (q (q (q (q (w 0x1f043d082bd02a6 0xdb428e81410072 0x24c406e82570c4a 0xc9c1a883131232) (w 0x238c46286b7064a 0x2fb431980e50bea 0x194c2b4811f130a 0xa6c1e58c691632)) (q (w 0x133c266815111fe 0x21645178a41131a 0x215c3b4885113e6 0x264201cc94701b6) (w 0xfdc0358039081a 0x134c0c0403980d6 0x25c04a808f0a86 0xe424a8493091a))) (q (q (w 0x36e36d846700d7 0x17a4314805f19f9 0x23c2a18181057a 0x124c2468097012a) (w 0xd540508039092a 0x36c47f84670536 0x15d45e088a480bf 0x21444f9870b0ad2)) (q (w 0x17c4c886f117ea 0x28423386010ca6 0x1b6c06d88ff0536 0x263401c84cf09a2) (w 0x121c0908c9080bf 0x17a4219844d05e2 0x1b7c03540db857a 0x13ec06d829b11fe)))) (q (q (q (w 0x25404785430302 0x1254249848d012e 0xeac34040db8072 0x13fc27e84570f42) (w 0x1e820a6c4690d92 0x10cc28a815393b6 0x18cc4c2427584f2 0x94c3e0405f80be)) (q (w 0xa6c13c82bd033e 0x17c462837b11fe 0x23c2a1818108d2 0x124c2468097012a) (w 0x17e06d8039092a 0x36e35f82750d15 0x10cc22681531705 0x23fc14d83910222))) (q (q (w 0x17c36986c702a2 0x2c2c067878e82a3 0x444219844d0bb2 0x1b34363829b0baa) (w 0x1b4c290851b0daa 0x1ac47f40cf8d7e 0x17c35f8151019e 0x25f42a1803880bf)) (q (w 0x17e157803980be 0x25e4035c54507ed 0x1dc445240cf8072 0xf4447f88e31262) (w 0xac1e583cf0772 0xe44c689910612 0x151420680cf128e 0x13aa067c03912f2)))))) (q (q (q (q (q (w 0x29c64884890a8a 0xe44bc83470242 0x13ac24441518866 0x54e28780a71922) (w 0x17a4178815100be 0x17e219845d0142 0x25e402f854112f9 0x13a4241405f8072)) (q (w 0x120a14ec43302a3 0xa740c042a78866 0x25404785410a8a 0x1254249848d012e) (w 0xb9a157c03912f2 0x163435186ad0a1e 0x11d425e84bf0b26 0x10cc27482af0912))) (q (q (w 0x23c2a085450302 0x124c2468097012a 0x33c01c8979092a 0x13a4002403980be) (w 0x23e318803880bf 0x25627581e90009 0xa6c47f837b1189 0x1e8a01cc08f0072)) (q (w 0x159436c408f845e 0x157457a40978ac6 0x60628585aa819f 0x31ea117c0790711) (w 0x1fbc004429b8036 0x321c12483f91582 0x257449a88c9064e 0x19a2004c90310f6)))) (q (q (q (w 0x5c11d42af84ae 0xe43a5400d801a 0xc1e01c87ec85cf 0x1d7a04cc0390131) (w 0xe450a43098072 0xd4e01c8ace868f 0x15fa1cac0390f05 0xe41c1448d8072)) (q (w 0x50e01c81428707 0x2efa21bc039086d 0xe43f244938072 0x12fe01c8b28892b) (w 0x982266c039197d 0xe458242618072 0x121601c8484899f 0x2c22268c03919bd))) (q (q (w 0xe44e744d38072 0x157601c8bdc8a17 0x30c206bc03901ad 0xe432b455f8072) (w 0x159601c884e8ac7 0xa1a09dc0390275 0xe412542878072 0x601c80008497)) (q (w 0x18fa2bfc03913d5 0xe402545d58072 0x176601c89ec8097 0x239a01cc0390169) (w 0x240c49a88c90fde 0xb9a05aca650042 0x2ec35345db8e8a 0x18562a18b628bc3))))) (q (q (q (q (w 0xc1a30ec10310d5 0x174a31fc45f0fce 0x1fca2e9c27909f6 0x199415c465785ae) (w 0x19762568a7d0b06 0x14d2028c3ab00a1 0x13ec13c84330bfa 0x12b42c182b88bfb)) (q (w 0x119c26287f90cd3 0x13f42c188748d8f 0x30443fc829b0dc7 0x119c2eb83550c4e) (w 0x320a379c0a10db6 0x16ea37dc6db0f2a 0x16ee1fb81e903aa 0x16342448b0b08e9))) (q (q (w 0x13a421985bb054e 0x1cce2b085ac88eb 0x1f5c1aa81f708b9 0x10cc3198747136e) (w 0x26a43188279033e 0x1cde2a28543133e 0x32444ed81d30301 0x122423182590036)) (q (w 0x10cc153845d0bbe 0x1ce6274851504f2 0x1fe4608801d10e9 0x267c23386db0cba) (w 0x28439c89a90a82 0x1cdc1328633136e 0x9740a9401d8c62 0x48c22e84330a6e)))) (q (q (q (w 0x267c2a089a902a7 0x7455b86310de6 0x24da29bc2650e6e 0x1ce232ec90516c2) (w 0xfdc2c6473782a6 0x1cee4a6802303ce 0x31fa3a2c3cb0041 0x1442c680050aaa)) (q (w 0xf441dc865c8e97 0x8432ec3cf0796 0x30440f3874a8eab 0x1cec1fb89050dba) (w 0x14dc2a08755129a 0x1cdc37984e90142 0x2a8a39dc2650c62 0xf641d7890308ca))) (q (q (w 0x341d188e706ea 0x1af436e8063040a 0x6e40d988a90d86 0x13941998317061e) (w 0x182c2db849d1822 0x142b485551036 0x79c1fb80510b1a 0x1cdc37984e90142)) (q (w 0x341d183ae8667 0x28c0dc81b3016a 0x16ac26485b70102 0x128435e86c3093a) (w 0x20c0d987aa816b 0x15a42d584c90b6e 0xfc41fc8b19126a 0x22a424280d71096)))))))) (q (q (q (q (q (q (w 0x122c01b8069016a 0x12843358463080a 0x21ec4ae84e904ca 0x20e35e86c3068a) (w 0x16ac2cd8cb90e2d 0x15bc58c84b50ad2 0x1214425885902ee 0x330419040b58de2)) (q (w 0x32cc3b1825d0a92 0x247449a82030d4e 0xffc1fc86750c6e 0x252c4ae871b0e2e) (w 0x194c2cd86bd0d76 0xd3415889348747 0x6cc353827d0642 0x1944051809b0372))) (q (q (w 0x153440d85b70756 0x1074353409b8a92 0x60405386e904fb 0x239c31a81ab1036) (w 0x153c04d855f091a 0x194c25a83a310b2 0x32244ae86f102ee 0x16ac35e86c31152)) (q (w 0x1594137409b89d2 0x239c10682fd198a 0x247410187630486 0xb8438b83ff0cea) (w 0x1f843ce89350e36 0x210442582611482 0x1aec454887b0c62 0x26c58c426f8d7a)))) (q (q (q (w 0x9942d5859b04de 0x252c64480b50de2 0x18c4274895d10f6 0x2a425f409b8a6e) (w 0x2d4c17b8321088a 0x16843538297104a 0x199432887e1126a 0x212c130826f0756)) (q (w 0x15a42c28b191036 0x1bc435e80830136 0x22a439b89950142 0xccc4a58c89016a) (w 0x14dc274895d10f6 0x1cec13286310de6 0x26e0fc86768107 0x1c14328836d001a))) (q (q (w 0xeac3ca87f90cca 0x98c637400d8142 0x166c38d83ff123a 0x1c1c0c085ab0af2) (w 0x76c006881b0b0a 0xd1424280091152 0x2844a5887b12ba 0x10b4318826518ba)) (q (w 0x212c51788411482 0x227c1b9891c8013 0x240c30d88e705fa 0x13a43788c110012) (w 0x18c462e87370142 0x212c3f0894b04ca 0x80c12e891c8013 0x29c06b841d07fe))))) (q (q (q (q (w 0x74c0ed81e51152 0x21ec4ae87150106 0x267435d86310142 0x99462e86dd1206) (w 0x4842d640839296 0x10cc22682730a6a 0x1b040418543132a 0x20e31887150d76)) (q (w 0x10cc13c82731035 0x2d62a189950a2a 0x35e38287071035 0x2840418c110169) (w 0x2d6318826518ba 0xf3c481861b11cd 0x2458c426f8796 0x2d44ce826f0e2a))) (q (q (w 0x18c41328c5d0106 0xdcc00642979296 0xffc1fc891d126a 0x79416780a68563) (w 0x167c2d5874d03a6 0x290438c871b0b36 0x12d4158843d0fb2 0xa5c2b4800902ee)) (q (w 0x19944ca86a705ee 0x1c5431a85150756 0x267413786f112ba 0x317404180b509d2) (w 0xa5e4a5863104ca 0xa7c16781e50641 0x166c1c1874d0b56 0x290438c871b0c6e)))) (q (q (q (w 0xac617b843d0fb2 0x240c0d584851151 0x239c0c086a1014e 0x1f8421f8d01037a) (w 0xac435385eb083a 0x1bc4319887b12ba 0x194c14b881b0a92 0x2c642b48177096a)) (q (w 0x252c13787150012 0x304405a84e9133a 0x99462e80a10106 0x141404d42b18c62) (w 0x1c1c04b86d9075e 0x247449a82630676 0xac41f883ff07f2 0x5dc32986030c02))) (q (q (w 0x267413787150012 0xa5c40d894b016a 0x317405080831822 0x58a004c63104ca) (w 0xe0a041c7070296 0x29a04bc4b50c6e 0x98c157409b8242 0xf5c2ba8aa2816b)) (q (w 0x211c3b585f882c7 0x2f243de89d913ca 0x1994335881a84df 0x58427a80c3052f) (w 0x1aaa157c2d70cae 0x143439282b18ea2 0x239c53988c88643 0x1caa1a6c6e90ea2)))))) (q (q (q (q (w 0x206a1d1c6e509be 0x1c9c5ab84e70e02 0xebe39686e70dda 0x119633786671035) (w 0x12861ee81e10895 0x2e4c1d380471035 0x101c49a83dd1852 0x13ac002404787e2)) (q (w 0x13262748488897f 0x29a272c2151559 0x1aa20f4c1d503d2 0xdec67545658dd2) (w 0x9e421989da8af3 0x168626f85348b3f 0x18ec2e1815b0919 0xe3c21f84b50a9a))) (q (q (w 0x1e343ec870f071a 0x15fc3e289e91096 0x1bdc1dc83f30002 0xf142b7415b865a) (w 0x12d431683828c07 0xe34301870f0c76 0x1f643ed842d13e6 0xe0e1f9832d0dee)) (q (w 0x206a2cbc4bd0b2d 0x5406187010dfe 0xf0c4eb401582c2 0x180e18d860a8187) (w 0x7560ea850f0009 0x195a31dc37b18b9 0x150c157474d89ea 0x244cf8b630e02)))) (q (q (q (w 0xde436e84c1052e 0xabe31d837b1192 0x5414b8505024d 0xde405086dd05ae) (w 0x8e411288070672 0x267a00ac63b055e 0xdec46480150012 0x83a00ac57906f2)) (q (w 0x127440d41278ac6 0xabe0ef80a6841f 0xa5a282c3771191 0x1734002858d0aaa) (w 0xa5e0de81c509d2 0x144cf850d0ea1 0x13a41fc81bd052e 0xecc26e843d088a))) (w 0x31dc0151206 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,767560607052231791949409345542),(1,2576175532481312576006844515188742),(2,1153043564357484640),(3,93394131665626430660116500),(4,954868682642325545),(5,7121222423156741546037),(6,73753145997634154232348774),(8,128657491853445),(9,9408965512753543913662),(10,140751716917332),(12,128657491853459),(13,128657491853475),(14,139650191573033),(16,954832945695694908),(17,995364242830393397),(18,864777446627999785),(19,1153061706299465897),(20,13288743048),(21,125358553686081),(28,309515839865008225913460400134),(35,340317595600916221537103326625334477447223),(36,7748432628240355637306558062886978),(37,20771134708888993481676134483518341126),(40,1153050712592744550),(41,1126030764498788522),(42,1144045712696524903),(43,14362927207),(44,1099007517064011940),(45,9039746869864923635853),(47,140752387833952),(53,17248559189),(59,4462595634781988683334969405374588),(61,66498484090639526938181777),(65,66499000599488435621961876),(69,15369674916),(70,94905362591999278646181930),(71,815244452360388652),(72,542282119443709078823553441940),(73,8670816494189718904986),(74,1153043563350728800),(75,33551713334925124348428332),(76,1823983139865886726),(77,118209178165392),(79,465521978473571079637641101456),(80,15369789542),(82,8338770590665645785251),(83,11678236816),(86,15369609380),(87,94905362591999278646140963),(90,1071982617677865062),(91,1387177408666705956),(96,6494033129600969670758),(97,1711436585125765165),(103,9076897086833958805682),(104,75564874335441879278198931),(107,1130520068394278996),(109,8375790200495231377510),(112,1387155418501259283),(114,124524045456307010006327346),(116,11363577188362316259333),(117,207993875130472236912331505668),(123,140199075274854),(127,9003042535651170205829),(130,9371761230047985442942),(133,959369537115234437),(136,15772442726),(138,118208641286246),(139,93702007797178551429808146),(140,117110539018387),(143,129757741752422),(147,8276163990502249358653165312376877),(148,7121285482900595450013),(149,963870386419851410),(150,100067035119783),(151,98967321632820),(154,792726454291169429),(157,3501389870579092290673567386909221339546042372),(158,135254360244371),(159,1391681010508718133),(160,124809335447700),(161,28683330126454147471867255597749883952221590355986),(166,959382732328476774),(168,13289160800),(169,1031442524449587296),(170,6715348961458999623708),(171,11806479192865622122544),(173,2535571102215730766344075073740806),(175,6368978701026023118460197177368597),(176,17114718310),(177,38388006895661207953637405),(179,1108016365385072742),(180,1108009766435995750),(182,604171263131810597752248008732),(187,1711437685778645052),(188,14020088496555383291949),(189,53199119357137852752724021),(190,14020088492707092594733),(192,8117553795110544859232),(196,1950094376739184676),(206,14094708658021261910047),(207,135254359826534),(209,131403183644834),(210,7010555477762724143206),(213,11611119761),(215,7121285480700766822549),(216,75565907353110007013286051),(218,14499438098204019703812),(221,507612242114560930430376452229),(225,4686036000205548462125),(228,896315288739037236),(231,88521357631584),(232,17046970513),(233,10805829728),(234,9445701354021337686112),(237,10805813344),(239,88521223315552),(240,106113677893728),(242,10805715040),(243,12953329760),(244,106114550341728),(245,7084274890716363227233),(248,309516143055680310604768649257),(249,631420753558776215540413472915),(250,4686035996358868434991),(253,959372284820365376),(254,85770296107069),(256,97318390276254),(257,1108016365384810598),(259,983017480915942727563469889542),(263,70730314890237663878316116),(268,2028404381750012634529708617285636),(269,309510702004061840584061919261),(270,815242252061605928),(272,130855172620390),(275,9002853380617993003156),(278,819750800901554279),(279,7121303502796663005325),(286,1026915284316102803),(287,539798683283568282616250826892),(288,1277980),(290,125909316288644),(292,1387144423317872676),(293,4237560836368202573108849644834255883902959620),(294,9002970490153639403668),(295,100067035111527),(297,92919941062758),(298,96218610196582),(299,100616656707686),(300,96218475946086),(301,100616522457190),(302,100617059360870),(303,11363757329598631878676),(304,7727912524777882931335927376871430),(305,16577388646),(307,130870831952070099880812585),(311,309517654545023244365528997924),(312,125909316837508),(313,1108005919286411456),(314,995413729444667494),(315,761200156985180308),(316,16577650790),(318,1062963873081319526),(319,73752592523255998645117085),(320,129757741752452),(322,125908376952935),(323,119697676230340994650308653),(324,4645199220935830952932357561557028),(326,1153061708850094270),(328,8671001142324062691491),(330,14020097521897922011165),(331,633894518939499805239721336861),(333,70730204146705235658997925),(334,118210654158944),(339,118211460235366),(340,959354692097458312),(341,1148542161538850918),(343,783714856452989024),(344,1153052360450580638),(346,547231461933678811951114969221),(348,1144042962843959422),(350,124259243704422),(352,102815948365981),(363,17114783846),(364,584366036150313937223810293917),(365,968361891486400648),(367,995408225913012252),(368,1720444884831944751),(371,1783450743219552262),(372,8052879221495280024446808461721604),(374,631424986976067841270991962287),(383,742796666782169733297973993489),(385,11806208974137992650769),(386,75566940623005555088785586),(387,1783483732595408962),(388,1765436344710070278),(394,8707732492637753811089),(400,77380661299230937984606304),(407,819723306264944699),(409,5152299074202386466289008713138260),(415,140753462141133),(419,1841997538375368710),(422,524940077454068649297415938098),(423,75566534551416262752616611),(425,1837526928123854914),(426,125908376911974),(427,837725059920863261),(428,1098999270056042644),(431,3547421),(432,6494042136800291741832),(437,869297543829512349),(438,129205167038566),(449,436943330524956808793286353093967424618525),(450,1031441424804118630),(451,12819243169),(452,106115691405456),(456,15235047526),(458,1769972933713297474),(465,9445881521097653338208),(466,855787295844155546),(469,16040943718),(471,633902377916765228121776824404),(474,102258943959085),(475,140203773485158),(477,1387164214527172653),(478,1711436584052031547),(480,1031449123533389956),(501,125357210992681),(506,141304358510688),(507,17248559200),(512,121510330343520),(514,129757741613220),(516,105564391383104),(518,17249067104),(526,16040452198),(532,140202162307174),(533,8080475632439965941907),(534,3383611),(537,14430036070),(539,517249968874817763061610332816706338160646),(541,14020088501504192290861),(544,11806208975237772714001),(545,131404995551334),(550,118211594076262),(553,108312768168068),(554,109412279795844),(555,116009349562500),(556,124805442584708),(558,125908511146086),(559,1459212463857246212),(562,1067472972682731604),(566,9003065076192315613389),(567,140204175573094),(568,69218567076679453313663109),(569,140202900766822),(570,77379665139024359806779488),(572,1153061706299474022),(573,134701919838310),(576,14027432032),(578,1072094459851175063384188231686),(582,262472305979671137239836409884),(583,98967388422196),(584,65969186582495076837594343561932980230),(585,435579043897361967101744708191226041860102),(586,7708078258234492957876059268947974),(587,77380661420814381813465190),(588,130854165962854),(589,2580789),(590,121509793472608),(591,112710814679172),(592,77378373754335464418156640),(594,140753327489169),(595,120407396073604),(596,129203489095812),(598,121510330736736),(601,141302211256416),(607,1153043561136136288),(608,1099008066819752038),(610,125908847091925),(611,117660629770304),(612,13288669280),(613,1099008066820087910),(614,14610114065644726231046),(615,15089873537195483340806),(616,6490608777303409563919483784101894),(617,4237577169921632248848063414657918930960883718),(618,983017480915942727563134345222),(619,959369537115160733),(620,1445724207111176252),(622,11806353092075653038109),(623,140202699579488),(624,37782916638933249178353690),(625,105564659490869),(626,11363757354887533731885),(627,1153052360249286801),(628,1712224),(629,14026940512),(631,140203102093414),(632,102265856499770),(633,1950140556294660132),(634,140202699612256),(635,1153061709117907046),(636,3449189),(641,66498004349191165414187061),(642,116560514154536),(645,14811038588914364519153670),(646,140202699120736),(647,122609976205408),(649,135255702159462),(650,15772344422),(654,120960574849172),(657,9003078578194030895252),(658,122610379268192),(660,105565263495208),(663,14295867549),(665,135255702421606),(667,17046683689),(670,1004422578033639521),(671,25390246427773483714920452),(679,3547451),(680,12953460894),(681,124826092304153396034289690),(686,51177326524515450954035860108170362886),(687,63140905975317195086882768413532725276),(689,15053106174029839482925),(690,9445804952206936744094),(691,9224362949183414198299),(693,1711436585126076507),(695,1711436583984922653),(700,116560380092500),(703,1072092950022066122254306435078),(705,121510733455456),(706,121510732996704),(708,141302076940384),(709,122610245099616),(710,1153042464845856864),(712,995415378645057633),(713,1153043565163184224),(714,995415378107793505),(715,995415378645000348),(716,125357278396456),(718,81372987531287),(719,121510733471846),(720,9408947481311798935648),(721,12913288357382577635358),(722,1648378493627318318),(723,1153043565162791008),(724,9445732885816805687392),(725,999920077515260000),(726,1144036915529629793),(727,141304291393633),(728,11363649248705267540013),(731,1144036915530088606),(732,1153042464846127200),(733,936854836170506336),(734,9445723872019474071648),(739,9003065070144129220756),(740,1053962172860792965),(741,4612235504314728464413),(742,140753327489120),(743,11342413878),(744,1153061708111732832),(745,122060220833894),(746,1010273924621969205001953181741),(747,125908377051238),(748,7708108024709140407901392850051078),(749,163421989087109479419942584324),(750,92363272126504),(751,8449577159745693040742),(752,1071986467646087309),(755,9445881492508136243302),(756,130857052069990),(757,130571663156617975836426300),(759,67405694964184562686656652),(760,117660227215418),(765,1148553159608295574),(766,118211795009632),(769,9445728381117666959529),(770,19647332235249081842401302),(773,1153043015273152688),(774,125355869134892),(776,93998594453823910320685101),(778,9408870918461617610836),(779,4990032371242582009589378387992629),(780,563000534916046868),(781,125906229502054),(782,9002970478057132236963),(783,11341840436),(784,118211594346598),(785,115460754669907780031168614),(786,842268249416818790),(787,125908376985702),(788,118210654707814),(789,8377244297794979301006968348926005),(791,14020088505351476314141),(796,125356406538292),(797,53174312695295787040302389178216611869),(798,4612122903329330618397),(799,32039855012065095621033988),(800,122607426191521),(805,1153061708178784358),(806,1099008066820014182),(811,1153061709118423142),(814,8449572624804480557117),(815,9408902456309097799782),(816,8449410519962276364451),(817,140200551866512),(820,9371999953267587006560),(825,130307430506668),(827,108312969625746),(828,14093884496543895527471),(829,118211795673190),(830,74357276726433804014887014),(832,1108016361559580774),(833,73753182891128349166551142),(834,130856783634534),(836,765111928727205296960700866613),(837,9003033546046249017446),(838,58493130969887786238063657035741003806),(839,140202900504678),(845,77078097897524390775898214),(846,1711436585125765173),(848,125909249466541),(858,9408915957763809050708),(860,77077359820566719657975910),(866,9445881518896750977126),(867,76775792588079449318080608),(880,11806479192865353621549),(881,125908779966560),(884,11879686302),(885,140200686117008),(886,140200551833744),(889,1031441423931326560),(893,1031448574113259684),(900,7564011842070027419788),(911,89070240858244),(918,1153061708313116862),(919,7674638261117061832844),(921,1144036911503073377),(923,1031442523442954336),(924,8449577159745692549216),(925,9371977382485039947817),(926,9003042553245571104865),(927,9224227823600461521050),(928,106114751766686),(929,120409074065540),(930,7821991513130707460149),(931,14295810181),(932,1157550457016320096),(933,5192863899758026446436015908061270),(934,9445881521097921052768),(935,986391133604241540),(936,11879653534),(937,134154714497157),(939,125908377288837),(940,89070240825468),(941,63478344428853673239700496770534850605),(942,106114550341789),(946,114856365416451480232886332),(947,4503237213223493965460985716383892),(948,3514711),(950,9003042549395535339668),(953,14765695109),(954,38388006945207401595723824),(955,1144008871808311349),(956,9003002017000365400226),(957,14020552411300689174588),(958,3350811),(959,98967589756989),(960,105565397712936),(962,3137845),(963,105565599924285),(964,9003002017000365244573),(965,1031440325292630162),(966,3416379),(967,619044377583661507287331520658),(968,11437445232199628939305),(969,116559507628072),(970,134156191047844),(971,38388006913682203868504096),(972,1031448573777354898),(973,11678261405),(975,1148555908588691606),(976,128657491927237),(978,7121285480700766822554),(979,12147228712),(980,9224227824150619988131),(981,75564874330933331513000077),(982,3547437),(983,1153052362329661609),(984,1067479020399337619),(985,129757741351045),(986,584378730055891841214181515404),(988,66498041364285305107202188),(989,3252569),(995,3449143),(996,11678236689),(998,3547447),(999,11363442076524667445268),(1000,774708206148550700),(1002,756693807639068712),(1003,1144003375592931454),(1008,3547457),(1009,1026909785281298532),(1011,3252549),(1012,11363649242107526488084),(1013,963859390498111574),(1015,4685765761137155350569),(1016,75564985015906321535549584),(1018,134154714382483),(1019,810737003167514676),(1020,134156191047876),(1021,1711436585059000380),(1022,11806353092075317469213),(1023,864780198695960640),(1024,8117436689976502100125),(1025,819744202422255670),(1027,954852191243370580),(1029,140203101831270),(1031,1153061709118160998),(1033,108312365498509),(1034,9003069579791942844580),(1036,3514721),(1037,1053962173800874068),(1040,7859114700806403817619),(1049,1396149973036736534),(1050,990909029164671124),(1051,130307497607301),(1062,986391685037916307),(1069,74357940975877835846017202),(1071,140753461706897),(1075,14056981989648994025517),(1077,9002857884217620324500),(1079,959375035410972736),(1082,125908847075538),(1084,11806208974139200823344),(1086,96767761850508),(1092,4686036000204541804589),(1098,1603406818917769252),(1103,11806488200064943972400),(1105,170427993702407),(1107,125907236135081),(1111,1396207697866973237),(1123,11806208973589176516653),(1138,11806488200064876847136),(1150,1053963823134769180),(1152,1053962173263806516),(1175,8191345281055680061597),(1177,11364032118995359801380),(1186,9039760383413524512922),(1188,1067481769849749549),(1196,65893984296366659362726035),(1199,87970057216021),(1205,93697986771819783501832242),(1209,1720444882952609847),(1213,125908847075476),(1215,19647258416744840498020384),(1217,9003042556544575709380),(1221,1099004218328129741),(1223,71333560125763489614766213),(1247,66498779238551853317988485),(1248,138003474981012),(1256,3416373),(1260,3449141),(1261,1108007019066613958),(1264,1387141674270367764),(1266,3481957),(1267,14362312789),(1268,3383607),(1271,75566940623001157109244051),(1273,3416445),(1274,3121473),(1276,1715907196317302816),(1280,3121461),(1281,948335822426856595646787330108),(1282,4686035998006323896349),(1286,11363649245956354228269),(1287,11363757354887399489581),(1289,11363464594523139973161),(1293,1396149973036736550),(1294,73751374894025347125452948),(1296,1860053722890649650),(1299,134155184283795),(1302,1108007568553976006),(1303,3547445),(1307,1108007568553975958),(1312,3383679),(1313,1099004218327728261),(1314,1108003720128938134),(1315,3121505),(1316,37782916774043986845630496),(1319,1445689568937787414),(1320,11806479210458210877469),(1325,3137917),(1326,106114952101928),(1327,1053962173263740972),(1328,1153052360450777257),(1329,959369537249321107),(1332,995415378645057565),(1333,1153052362329825449),(1337,2398355981899552628777),(1340,11342413876),(1341,119859250946199),(1342,129757741859029),(1343,1819515279467397166),(1345,71334187369106840803901597),(1347,125909249728676),(1348,97318120980524),(1350,2629941),(1351,1711436584052031539),(1352,8449401514412490408072),(1355,14020097521898190503981),(1358,118211594469559),(1360,824257694701199412),(1361,38388006873147058308923428),(1366,11363757329598632009764),(1368,1053962173263904832),(1370,1711436585125814331),(1372,1711436584052023349),(1373,7932901677101242024083),(1375,1396146124611698710),(1376,1387144423317872660),(1378,1153047412648313005),(1380,1153051812507025584),(1381,19647332235249081842450464),(1382,139652339056737),(1384,1144019866924589109),(1385,14020097521897922068509),(1386,1711436584387567645),(1389,13960249513),(1391,8117414164280441471121),(1392,1720444885033271358),(1397,15301836841),(1398,56826413396899792099238028),(1401,959372284619038784),(1403,7084410011900531949695),(1404,117659019305046),(1406,1098999269653364869),(1409,105563585749045),(1411,87970863448087),(1413,14832738502),(1414,1053962173263708200),(1415,14093884496543291547707),(1416,11363464595622852927529),(1417,1026913077574344741),(1420,1711437685778513980),(1423,117659287593004),(1426,11806353092076257058845),(1430,77380661362296176107815099),(1433,8043618173639388725384),(1434,11806208974139200757801),(1435,125907236135076),(1437,56826413392396192471875724),(1441,128657491853436),(1442,8670825501939333521581),(1445,628911625031406149845175746576),(1447,105565599014965),(1453,792376530320781445275872280607),(1454,8449451058406706356308),(1457,9408870918461617520724),(1460,1720506457818873950),(1463,69217681669002059599462444),(1466,1076460377775333538),(1467,38388006945204652346851364),(1469,124808865546388),(1473,1022438075987673239),(1474,1098996520874254493),(1475,115463853326540416083222566),(1477,138003005153428),(1480,11437553318590417379350),(1482,1062970472097415308),(1484,1445724208050831420),(1485,4612140932570844381229),(1486,11806353092076122857503),(1487,1098999269653110932),(1490,106389051217826614904102941),(1492,1098999269787607236),(1493,1098999269787607221),(1494,1026942225304035460),(1495,896324638480711828),(1496,1031427680908976276),(1497,11806479192865823391789),(1498,38388006945207401595723808),(1500,1873567272363868222),(1504,120960574849181),(1505,1711436584387829820),(1508,1387141674270367780),(1509,1711436585058664493),(1517,117660629868608),(1520,125358687682645),(1522,1148555360443310255),(1524,74357940935341590908985522),(1526,14020097521898190544941),(1527,982944340424173133789904551940),(1528,56825417187140972093513861),(1531,66497819940297229112336524),(1532,1878069771338743868),(1534,122060220711091),(1535,129757741752468),(1536,14362312801),(1541,1144036915731415198),(1543,628940037776913478527738871934),(1544,134155788370125),(1545,1062975420436611220),(1546,8744815141316914987162),(1549,130306759041148),(1551,130307497607292),(1552,9371972910221762240575),(1554,14363033697),(1556,8080529691580627828893),(1558,129757741490339),(1561,8670825501939333456026),(1564,73752924452054386326397076),(1566,6973684503757633945628),(1568,125908511531156),(1569,140753461944496),(1576,11437481259347111985199),(1582,125358554021972),(1583,66800973763935815044956200),(1585,8154415749262129758261),(1586,11437229051169768382483),(1588,14020097521898660306997),(1589,38388006945207401260097577),(1590,120960574529669),(1594,75566940623002805772632227),(1599,1053962173935091798),(1602,9408965512754416566462),(1603,7822284280641524047925),(1604,954868679756455989),(1608,11678236809),(1609,1148548761561784510),(1612,1053967671761666148),(1613,207993875130472240211067715588),(1615,89070979162164),(1616,9408695264887715373203),(1621,102266661511229),(1622,89070979162196),(1624,89070979162236),(1625,7748194942241065255946335701008450),(1626,8043699253277296402579),(1627,810740296265998376),(1634,11806208974138261184544),(1638,9482693894969058492552),(1641,6936818032266821402764),(1644,1720444882952659003),(1648,11806208970289970487328),(1651,125908377288852),(1652,105564391399488),(1653,116559507677268),(1654,117661972045908),(1656,207993875831552098353216012292),(1657,117659019255848),(1658,125908377272518),(1661,102266124640317),(1664,11806479192865823367209),(1667,851283137400242204),(1668,118210050629779),(1670,8080529691580627656851),(1672,115463853326514027334344751),(1675,572008833682432038),(1676,14295408668),(1682,92919471194260),(1683,69218825353623829635694676),(1685,12147925020),(1686,140753461968945),(1687,4612235504314862706717),(1689,6973684503756694421532),(1691,116559574630452),(1692,1387190602873364533),(1696,11363577191111229612061),(1700,11400380600668360351776),(1707,125356607963188),(1709,11275305061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481044 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfcc3aac3771239 0xbdc14b843f0ebf 0x18b446489990c76 0x240c49a83b30c62) (w 0xfcc0af4297802a 0x267448e86f71572 0x2b0431888c906ee 0x1f6c21689d113e6)) (q (w 0xecc19382970fb2 0x57e00a8903126a 0x2744419895f1581 0x21e43ec87db13d2) (w 0x1b41bb891d07e6 0x5448183b30f36 0xe2a14bc30d05ee 0xc9c15082091936))) (q (q (w 0x170c2e6438b805a 0x239c4ce866d1572 0x1f64560843d0716 0x27a44e8878d13e6) (w 0x247450d8acb0f8a 0x81413d83770486 0x240c1d9887b12ba 0x24721c5c06d002a)) (q (w 0x4dc1bb810f1066 0x9ec457891c8b87 0x170c656821f06ee 0x27a43ee843f037a) (w 0xe2c12487b713b2 0x22a400a89030766 0x22a414b875f00da 0x92431689988493)))) (q (q (q (w 0x18c40af89351192 0x926286856482bf 0x2c416882a30a15 0x23940468b5b0d3a) (w 0x1f842a789f3087a 0xecc193885910a2 0xaa14bc3f90dee 0xa5c38c8675016a)) (q (w 0xfe44648039123a 0x10d443d895d0012 0x267437b80151206 0x239c23286a8852f) (w 0xfc42758a73069a 0x240c27b880f092e 0xeba151c161002a 0x3172124c4650492))) (q (q (w 0x257402582431016 0x206a025c26510f6 0xa8c12486ff0902 0x12c47383af09ea) (w 0x58401c891d0a0a 0x25744ce8297133e 0x54481832710f6 0xddc30a8c5c8097)) (q (w 0xe44ce42498096 0x54481887b12ba 0xa5c124891c852f 0x94c23588068493) (w 0x28415e819f0c52 0xac4648279052f 0x267c2a18009132a 0x57c21a804b0492))))) (q (q (q (q (w 0x202c4cf404b926a 0x57e1328c5d0012 0x22a44738b5d1269 0x9261e883cf0772) (w 0xa8e07c80ed0fad 0x12421a6c75104f5 0xbc1a840e181c2 0x95c28940318062)) (q (w 0xe2e274848a84af 0xebe4de8023133d 0x163c1d743b38b0e 0x41448783b30572) (w 0x255c1ed818b0f72 0x6ec15c41058582 0xe740a4814b0fae 0x10443a083db020a))) (q (q (w 0xe2403c840f0eba 0x1ed21cec2c112ae 0x116c56d43af8cce 0x15d42fc83b389d2) (w 0x211c38687130d5e 0x23543de89d913ca 0x24a2207c3d70c66 0xd24192841186ee)) (q (w 0x18cc46a840f08cb 0xf5c232440f87ae 0xfc414581a488cb 0x6f40e8843f014e) (w 0x11ec05341a58626 0x2d2c33480a90a3e 0x26a416e83fd0a86 0x43c08e83671066)))) (q (q (q (w 0xdf44ab81a5026e 0x3c427f836d0232 0x6961bb8929064a 0xe42e683f712ad) (w 0x24a40d2894115aa 0x25d4449806d06ee 0x18b41eb856f0626 0x27644f487dd108e)) (q (w 0x195432984650f6e 0x103c32d88f30cb2 0xd442f98006834b 0x7461eb80e70af6) (w 0x26a216ec06d0181 0xe2c24385430866 0xb72032c06508d2 0x46422942dd8626))) (q (q (w 0x110c05384870e8e 0x95403686a5094a 0x110e22186a686cf 0xd9c2d784e90912) (w 0x1eac43e436780da 0x208405384310262 0x1d0c3a780f10232 0x2b32232c7070fae)) (q (w 0x1194234838b0c52 0x9541b3866f0572 0xc4c1b6862504f6 0x103a1b3c06d06ee) (w 0x267a232c2150cb6 0xe44a083670436 0x18b42fb83771252 0x26f41eb89751126)))))) (q (q (q (q (q (w 0x84446a8205086a 0x1f5a10dc9bd081e 0x18b40d2806505ba 0x7444cf853711aa) (w 0x23cc10d85f500cb 0x23ca0d2c9bd08ca 0x1962fa846500ca 0x103c108837d11a9)) (q (w 0x6944ab406580ca 0x76c2c6406580ca 0x343415c41a589d2 0xb1403e82930fae) (w 0x7461608a83059a 0xb040a482b50fad 0xb6421a81048423 0xae2094c3db0252))) (q (q (w 0x4a2108c14b0422 0x8441ed83a5056e 0x742094c435073a 0x4a418a8389062e) (w 0x61c082412987b6 0x41610887a5086a 0x4143b3822f0315 0x130c15c85570aaa)) (q (w 0xf6c10887a50252 0xa2c38482b8820b 0x6a43ae81730296 0x4141ed8c0f0f4a) (w 0x12ec06280a68253 0x6ec01a82cd0516 0x5240a387d70082 0xd616080810322)))) (q (q (q (w 0x1e403e87430fe1 0xae4383814b0f72 0x200409481af006a 0xeba01ac3db020a) (w 0x12ac65a87d700fa 0xf6c16080350946 0xf5c3bb8941116a 0xfdc5354035877e)) (q (w 0x4a61188a42820b 0x642068c0d301a1 0x228201dc18f0076 0x51c2a84025804a) (w 0x61e27486a281a7 0x13a42c641a98cda 0xfdc0f08401035f 0x63a0e8c5430377))) (q (q (w 0x2c428540d381a6 0x10f421f82d30423 0x27a44198a1b0226 0x86e4ec87dd0f6e) (w 0x2afa117c063026d 0x94c15e42b5821e 0xb4c28542538722 0xc0417c82e6856f)) (q (w 0xb760f284be85b3 0x137c16e86ed0745 0x8be07c822e85f3 0x3864f980e1050d) (w 0x29a143c4ff08ad 0x21d20f2c1e503a6 0x155429e4315895a 0x2be057813a86cf))))) (q (q (q (q (w 0x208209dc0211329 0x84487439d81e2 0x1b426443af9206 0x1b7c36e802a881f) (w 0x121e29b88d488cb 0x124608183851345 0x2ba24bc6310d1d 0x1be038806f065a)) (q (w 0x1c60ed84010b4d 0x18cc318838511d9 0x12960db85ac815f 0x75c11e812b0551) (w 0x108c331837b00d2 0xd9c200423d86e6 0x19dc0d1851d0e62 0xea41d3814703f2))) (q (q (w 0x341c19a8109047a 0x7e6381834502b2 0x13ec5c2869b14bd 0x8f465081f886cf) (w 0x4240488367070a 0xcd41a281591a0e 0x150c20041f98dbe 0x13fc057821c847b)) (q (w 0x2be08486df0a3e 0x16b4200421d847a 0x113451680af036e 0x87447484fb0866) (w 0x341c084809103f2 0x1832048c34502b2 0x341c08486df0eda 0x246048834502b2)))) (q (q (q (w 0x183413c821d11d1 0x42436f80910eda 0x2461a281591a0e 0x28b2057c11110b5) (w 0x446219844d094a 0x235a0fcc40d101d 0x8945b7421d86e6 0x96c1c882bc847b)) (q (w 0x15a406e861886cf 0x119c27d84c50a42 0x12961bb88b6870b 0x7e225dc40d08f1) (w 0x18cc25244bf8e06 0xc0c10382e6894b 0x1f845178b5b166a 0xc9c420884b085a))) (q (q (w 0x13f42368a5e840f 0x21d43b987f90782 0x15a4173c6db08ce 0x297a181c4a511da) (w 0x2ffc290866b09fa 0x22c3fc82050512 0x23b436d830308ce 0x23c410e84e3094a)) (q (w 0x137c3cf82f88607 0x150420688e90246 0xf2c01088f30a8a 0x237410e830311ce) (w 0x1544354421d91e2 0xc0e19e8c7485f3 0x1732088c4fb0221 0xdd410e433d87ee))))))) (q (q (q (q (q (q (w 0x12962a8844a843b 0x23c264c631116d 0x23b436e84050c9a 0x14162cd85aa811f) (w 0xbd2198c33118c9 0xfdc46e453d883a 0x78c18f80c48aaf 0x138c0e8889883c7)) (q (w 0x2e7a0e8c8f107ae 0x28430345c38d86 0x17941a086d88be7 0x17e60d987328bef) (w 0x150c47486310a29 0x10042c3858f14be 0x23b2306c37d116e 0x183428e84670c66))) (q (q (w 0x18361be88b701fa 0x135a30cc37911ad 0x23c2048c8d70122 0x135e10e88d902ae) (w 0x13a447484df0009 0x15142a088f3081a 0xa14312c8e70042 0x18b431888ed116e)) (q (w 0x6f446f88610072 0x23c41c08cfb087e 0x18ee10e88d907e6 0x1892334c40d00bd) (w 0xe0467d843f037a 0x189610e88d907e6 0x22dc31d837b11ad 0x1e4415b469b8c66)))) (q (q (q (w 0x212c4f4857f06c6 0x138438681991082 0x2c437b83f3065a 0x194c233808e8333) (w 0x189434d88ed0332 0x33ec21f863b11ae 0xe0443084d711e2 0x23e10e88d907e6)) (q (w 0xe0c2a684b50285 0x1c3438781a1019a 0x1bdc1dc8001071e 0xd943ed89f3085a) (w 0xfcc19687d913d2 0x50e1c38004819b 0x218404780cd11e1 0x23e10e88d911be))) (q (q (w 0x31420ccc3fd06c9 0xb7433141a187f6 0x13d426bc3a30707 0x150447988e9081a) (w 0x236c38385070042 0x1b8c47344e1811e 0x3ec1ad44e189c2 0x226419a86dd047a)) (q (w 0xec41e8877f109a 0x1384478808f11b6 0x138614284c8847b 0x150c47488750b3e) (w 0x8f42a288e709fa 0x3f44c18594847b 0x13143a9852104e2 0x150c474846709f6))))) (q (q (q (q (w 0x8f42a288e70db6 0x12b43328a5e8a9b 0x178c53e823d0a9a 0x153411e84ad14be) (w 0x10342e842e785ce 0x342407f87d08ba3 0x226419a86dd185a 0x841d883d10efe)) (q (w 0x236c33285d111e6 0x1504474854d011e 0x178e47882e711ce 0x122c153806d0991) (w 0x13a42f18a5f08c6 0x1504474854d047a 0x103a11ec2e711ce 0x103445b880f00ae))) (q (q (w 0xfc41ff88f30c66 0x87446c823d11da 0xb9e319850a854f 0x2f243e285f517f1) (w 0xdec46b821b1436 0xb9c16982fb116e 0x10f421f80b1037e 0x8f44768543054e)) (q (w 0xf44430821d11b2 0x22da10dc8e911e2 0x278446b863306f6 0x23cc5708859145e) (w 0x6bc2d5840d0b36 0xf4421f81bd02ca 0x23c42ba84e90ad2 0x87446c823d11da)))) (q (q (q (w 0x1034316880e82cb 0x5941f883ff11e6 0x23b4478821b0aea 0x226410e88d9047a) (w 0xffc0fc88f282cb 0x86e10e88d907e2 0x103401381e5035d 0x7942d542a789d2)) (q (w 0x2b842f5859b061a 0x13a41e882a711e6 0x103435142e791e2 0x1e8447986530cfe) (w 0x15a42c18b190e26 0x1b41c5821b05ce 0x18b431984e9116e 0x1f8452089f30a86))) (q (q (w 0xf440b287d90fb6 0x8f447688f11132 0x1e8428d416591d2 0x1c1c52f8543095a) (w 0x59435e86cf0e0a 0x596474808f11b6 0x23a40b2854111cd 0x103426f84d682cb)) (q (w 0x151401088f30e06 0xf4404788db11ce 0x86e0b288f11132 0x8f4476862d0bf9) (w 0x1f42173c21b02ca 0x58445b87470d02 0x18b43198433033e 0x281447982fb8dca)))))) (q (q (q (q (q (w 0x23b4478889905ce 0x59410e88d9047a 0x24446d41658436 0x1ea048c165011e) (w 0x68c52f809f093a 0x30a439883a70c9e 0xbb40b281db01f6 0x1dfc19a854509be)) (q (w 0x150447486e50762 0x239c01588f30e06 0x10d42718091047a 0xb7203dc08f11b6) (w 0x137c03d8663081a 0x151401588e911e6 0x138c04888e70a82 0x8f404788db086a))) (q (q (w 0x27e17d88e880f7 0x23b42a2854311ce 0x1c842d540fb847a 0x1744474421b8b1a) (w 0x12744738a5f0a82 0x13ac10d84010b0a 0x236c33180fb03be 0xe8a0efc165011e)) (q (w 0x1c0c2a088e9081a 0x23e0ef808f11b6 0x239c200840d0349 0x23e07d8165011e) (w 0x23cc03d802111cd 0x9e431540fb811e 0x14ac474416589f6 0x29040b2883315c2)))) (q (q (q (w 0xc94072862d13d2 0xffc37880fb0122 0x23b403d808f11e6 0x87446c88f1047a) (w 0x19cc30181ae80f7 0xc6c27485cd0b76 0x18b431988b707ee 0x23e2f6807b11ba)) (q (w 0x2e0c31140918a86 0x44422682530b3e 0x18cc0478279116e 0x24447484fb0c5a) (w 0x236419280e51482 0x2463788715043a 0x3ee02b846702a1 0x29f4102865316ed))) (q (q (w 0x13840b2c0a106aa 0x23b410e88d9064a 0x9e408840918122 0x24604888f08223) (w 0x150c0fb80fb0d1d 0x23a436984ff0fa2 0x25ec26288750082 0x194c1448c1283bf)) (q (w 0x211c0ef85690e26 0x22c102834913b2 0x87446c832508ce 0x27a0efc09111e6) (w 0x77c476808f0a86 0x23e478809111e6 0x2372048c4670c99 0x235c04fc07b06f2))))) (q (q (q (q (w 0x25ca047c08f03bf 0x101c37e838f0ace 0x162c30541f7865a 0x7542c680050aa2) (w 0x150447483f709d2 0x23c473854503ce 0x1baa047c07b11ba 0x25626f83a3012a)) (q (w 0xe9a11ec0230349 0x1ec2ab42e7825a 0xf5c306889885db 0x239c03d88dd011e) (w 0x27c46b88f10a8a 0xf5c478409f85da 0x77e44c81df011e 0x77c03d860d11b9))) (q (q (w 0x151411e861883bf 0x186211ec07b11ba 0x1bc411e88991a5e 0x1ec46e821d11b2) (w 0x142408a5e843b 0x137c04a86ff0e02 0x239c2a281e7013e 0x25603d88dd03be)) (q (w 0x23c404a821d11e5 0x25604f81df11ce 0x744047409f963e 0x27c473809511d2) (w 0x1ee03d88dd0c32 0x23e3828341069d 0xc2204ac1cf055d 0x30a04fc1c1038e)))) (q (q (q (w 0xb9439440c38cb6 0x1caa0e0c6870d56 0x71452441cf8706 0x1ba411f41d18aea) (w 0x8762ba8ba483bf 0x1ea11ec3db00f5 0x127448042af862e 0xbee59b807a85db)) (q (w 0xc2638186630e61 0x18a40cf84690fed 0x1aec31c862d04a6 0x5e21a7c6df1212) (w 0x1b840bcc4d30ae6 0xd3e36d834e8707 0x150c48285451206 0x2fb452d8ae087b7))) (q (q (w 0x16ac487859b07fe 0x7941c58517054e 0x18e4316847b00da 0x240c27486db1212) (w 0x26a264c3db0a82 0x1c9c29c82dd0d0e 0xd3c1d784df081a 0x1aec1e784c9120a)) (q (w 0x23e41ed86c10d7a 0x28b40b083ae8137 0xd3e48281c90d0a 0x13a4002802703c9) (w 0x240c1d78545081a 0x18c448488b9050a 0x12013c34f0c5a 0xa1445c434f83ca)))))))) (q (q (q (q (q (q (q (w 0x18c41d783db9212 0x132613c86e50c5a 0x1312013c905004e 0x30441d7890113b6) (w 0x134e28a80a109de 0x1fdc2a287471205 0x134c31c8253081e 0xf3c264819f0392)) (q (w 0x132647c809b120a 0x240c1d7854509bd 0x18b431883da875f 0x241401383af0992) (w 0x242013c8f9079e 0x194c32d890901f6 0x18e431886f28123 0x15a407dc2a71172))) (q (q (w 0x2440bb8713121e 0x26c1e785411206 0x23e401385430a4e 0x2b840de8504854f) (w 0x3ec48783ff176a 0x15c2d240fb89d2 0x22e404c840f105a 0x2ed46808441033a)) (q (w 0x27a41ff86f10e32 0x226c42587e10dc2 0x160c48086350802 0x149c04880fb095a) (w 0xf3c4208a410136 0x150448188650a86 0xebe01388f9054e 0x10f447b83f11659)))) (q (q (q (w 0x182c35182f702ae 0xebc487840d0cfe 0xfbc42587e109d2 0x160c480829f0802) (w 0x149c04880fb095a 0xf3c4208a410136 0xa9c2a089030a86 0xd4a013c02711f2)) (q (w 0xd1c2b785630c5e 0xc041e78bcb09a2 0xb7c5a140919766 0x3ee115807a8137) (w 0x175437a81270925 0x55e1c88458824f 0x49e1e78bcb024d 0x8ae4d4845d136d))) (q (q (w 0xa9e40584291345 0x117216fc6a100f5 0x1e821d7c2470486 0x14741ac8203076e) (w 0x2da1edc2d70d16 0x11744d340b7827e 0x4400c8454827f 0x130c3c743ef8036)) (q (w 0x25ec36b84ff09fa 0x88c03d442999ce 0x1eb403782ac8447 0x1c4c420884b085a) (w 0x58a037c3c3080e 0x196c3884163864a 0x13a42dc43c38de2 0x127465a87fe8883))))) (q (q (q (q (w 0x2d3c28182c10b0a 0x10cc4d144c983b6 0x2c4ca44d18c66 0x151439d44d38c4e) (w 0xc941ea8165132a 0x7642e588aa82cb 0x1ec31384d3132a 0x596378832502ca)) (q (w 0x1d2a269c54503cd 0x134c2a283f709d2 0x1b742488c11132a 0xebc4a68165120a) (w 0x28431982a70456 0x29f20b2c2470486 0x19743ba813b0ca6 0x9ac0508165075e))) (q (q (w 0x91c31982a70456 0xa405341658486 0x1f8c09080630053 0x4f408a8391083a) (w 0x134413c82bd0442 0x4fa09ec6331346 0x91c121813d02ca 0x5962a08008827f)) (q (w 0x1104115c5550009 0x2672153c4e90b76 0x9942a186f30a82 0x26a1d7c247027e) (w 0x1246459809b8b0a 0x90c347835d0039 0x4fa00ec2470142 0x7419984d38a82)))) (q (q (q (w 0xebc09f82650a86 0x91c05082430d1e 0xcce2a186f2803b 0x99400e84d302be) (w 0x76123813f0486 0x86c27a84ad0031 0x203c32b8157070e 0x13a4206875308f2)) (q (w 0x9942698c5d0a86 0xb5c289846f027e 0x91c34786d30d9a 0x227a0afc01d0486) (w 0xc941e58349151a 0x40c10dc909136a 0x144c3d043af86b2 0x40c28f851d0d92))) (q (q (w 0x91c12183af0436 0x26dc015826b04d2 0xebe319801d02be 0x2c6210dc6df0435) (w 0x9041e8889f13ea 0x150c2b48401136a 0x9a4015821b075e 0x740af89b704d6)) (q (w 0x6ba10dc13f0c66 0x24ea1d7c54307ee 0x1a8c3298c1500de 0x6e40d9807b0d96) (w 0x16dc18b85130756 0x1430582411932 0x31740dd84ad0b06 0xebc2b489b50a82)))))) (q (q (q (q (q (w 0x86c4a883f70b76 0x57c4db854309d2 0x4fc293801d12d2 0x994134826b0c66) (w 0x761238243009e 0x1f8a037c3cb1369 0x23d209fc10701ea 0x13a41a7415f86ee)) (q (w 0x13b4034848a8437 0x9a6336807a848f 0x1ea11cc2391485 0x139c03d4235846a) (w 0x1f1c42085d884d7 0x142a18bc7d3085a 0xe345ad834f85a2 0x10fc43c80b1062e))) (q (q (w 0xfcc1dc86f7019a 0x50c1d143af865a 0x13a42dd414389be 0x90c33a8b868747) (w 0x10cc13c81690bd2 0xcde19b8c3888f3 0x2672269cbb100f5 0x240a26bc9a7098a)) (q (w 0x1d4c1384015802a 0x9fa138c6db0da6 0x8c2d3427f8802 0x1c603881db1296) (w 0x2b4213fc27f00f5 0x1e044894035806a 0x139e229852089c3 0x1b412987470e3d)))) (q (q (q (w 0x13be13c819f0866 0x29a161c2c300f5 0x59c0b482f109da 0x48413c84330912) (w 0x151448e84fb089a 0x67c0ab8543123e 0x13b62a1891f04f2 0x13b464882590579)) (q (w 0x4843a3880302ae 0x10cc13c844d033e 0x24742a1891f09f6 0x140e31884ed8a8a) (w 0x22ec142862d1245 0x13b42a2891d0a06 0x289c57e845289db 0x1ea281c4fb1752))) (q (q (w 0x15dc183428b8516 0x1c4407582e90ada 0xe3c14182a50196 0x84c1a586f7071a) (w 0x2872109c3490412 0xfa403d4283866a 0xba61f1807a854b 0x1ea1f1c3e700f5)) (q (w 0xc4403d43138626 0x8de11b807a8623 0x1ea119c23300f5 0xf7c03d42298452) (w 0xf9e337807a87bf 0xfb21f4c66700f5 0xb3403d43ed853e 0xb16162807a859b))))) (q (q (q (q (w 0x1ea28bc67100f5 0xb2403d40818102 0xb1e163807a8593 0x21a165c2cb00f5) (w 0xa7c11d4087853e 0xa3e147807a8477 0x1ea03ec07d00f5 0xa7c04442938526)) (q (w 0xc2e185807a8113 0x1ea18cc31900f5 0xafc03d42b38566 0xaee15d807a857f) (w 0x1ea03cc07900f5 0x16c03d451b9522 0x153656f807a80b7 0x1ea2abcb4500f5))) (q (q (w 0xa7c0d145638dd2 0x159e576807a8347 0x1ea0bdc17b00f5 0x256403d456d8e82) (w 0x15de5fb807a8ae7 0x21322dcc73f00f5 0x1ea403d45bb853e 0x1746607807a8b97)) (q (w 0x1ea148c29100f5 0x306c03d423f847e 0xb06160807a8bab 0x138a0d5c1ab00f5) (w 0x32d403d44e3853e 0x183614f877e8bc7 0x1ea30cc98f00f5 0x1dc03d40938126)))) (q (q (q (w 0x1896453807a80ef 0x1ea02cc05900f5 0x21ac03d462f9676 0x193e14f87868c77) (w 0x1ea333cac500f5 0x1eac03d466d8f62 0x19c614f87648cdf 0x1ea339c29f0ef5)) (q (w 0x1ebc03d4685937e 0x189e313807a8d17 0x1ea30dc61b00f5 0xdb403d400b8016) (w 0x197e32f807a86db 0xa6a060c0c100f5 0x7cc03d429b853e 0x806100807a83e7))) (q (q (w 0x1ea0d8c1b100f5 0x6a403d410b8216 0xa7e30e807a8353 0x1ea2b2c56500f5) (w 0x77c03d4227844e 0x1ee264807a83bf 0xb9617582e50585 0x18ec1ad8233050d)) (q (w 0x42c0d882868467 0x2eb2175c6cf07be 0x2172264c5190086 0x15a28cc86906ee) (w 0x1a416e848909be 0x29c286821a80d3 0x49e26781268913 0xf020ccc1130331))))))) (q (q (q (q (q (q (w 0xbec3008c130082 0x219c21b42fb84d2 0xff41fd83250a16 0x133e36d86c68783) (w 0xae402b866b0995 0x33d437184cf0ff2 0x133e27486db08ce 0x3312250c5510941)) (q (w 0xdec243461d879e 0x69e0d385a28d1f 0x79234dc6c31289 0xfdc220469d85e6) (w 0x94c0cf871e8d43 0x13ec226425380da 0x1b7c08182268d5f 0x1b1e13484c0844f))) (q (q (w 0x1c64570854b012d 0xbaa374c1770de2 0xf3c5e542eb89fa 0x18fc3f388090b02) (w 0x1e2a22fc4b108be 0xf141de44b189fe 0x13fe1be85dc877b 0x7841204581886a)) (q (w 0x17761d181ae83c3 0x187437082fd024d 0xcde36e8336824f 0x235230ec4010481) (w 0x13ba208c5370822 0x150c4cf89a9050a 0x267a29bc9b70a8a 0x151431689a909de)))) (q (q (q (w 0x94a29bc5370a86 0x27cc109425384f2 0x4dc02884c88427 0x1d4428781b700ae) (w 0x12f42aa860b0572 0x13a41c580050b1a 0x18fe29b806d081e 0x1aac2ff82f104f5)) (q (w 0x1b4274838b0b9a 0xd8610f83608bff 0x1d4403285ff136d 0x76c0e981e50482) (w 0x243c4de85370c7e 0x1fd43cc45ff8d1e 0x18a231fc6db08ce 0x196c137462988d6))) (q (q (w 0x3f420085d1042a 0x25044d48541133e 0x116c31680390866 0xfdc207838b12ae) (w 0xd44ba889300da 0x17fc032824103b6 0x1044347890f137a 0xecc00340658a6e)) (q (w 0xd40738d410af6 0x26f4347890f0822 0x14dc2ff83f712ae 0x19426789b68767) (w 0x61404744cf8a6e 0x29c21882b9018a 0x143c2c580a50ea2 0x15a42ec85ab1282))))) (q (q (q (q (w 0x1c4f487dd108e 0x87c2f287b713b2 0x224c06e82a313c2 0x15044d4835d12ea) (w 0xecc12081db09d2 0x1b41c5846308b6 0x1944db84cf133e 0x17fc1fb89570822)) (q (w 0x243c4de80350a6e 0x5f412540078d1e 0x1f144e889f301d2 0x9ec0d5863512d6) (w 0x7b410f80a70572 0x16ac3eb83610b0a 0x484298811d0ea2 0x118c2358007026e))) (q (q (w 0x103c274838b03b6 0xecc4d4824100da 0x224c267899f0a82 0x14dc208832512ea) (w 0x1a3c48789bd006a 0x1e2438065136e 0xb9201ac3e30481 0x1a1428e8095008a)) (q (w 0x1e24143810700fa 0x100416082e904fe 0x15d468c851c80cb 0x18422a408f8ad2) (w 0x16346058004812b 0x3a60ed8240814b 0x244a073c0e70fd1 0x212c51784e506ee)))) (q (q (q (w 0x255427188bf152e 0x141c015863300d6 0x1722035c5ed000e 0x9e4219825304e6) (w 0x1a0bec06d0a2a 0x6fc048424b8e9a 0x27cc3ec86e1087e 0x9ce1e887c513d2)) (q (w 0x290457084bb000d 0x2ecc04882f71082 0xf6a13fc4e90dc2 0x22e42b4846f0206) (w 0x2b84272843b000e 0x1f6c52089d113e6 0x44c62e827f0fb2 0x45446585410a56))) (q (q (w 0x18b42f6885d1182 0x6941204113821e 0x15a400381bf081a 0x230421d8a970122) (w 0xf3c21f86e110ba 0x45627484ba8123 0x130c2d286351291 0xd1c35385ab105e)) (q (w 0x2b840ce86750b36 0x45400386f10e32 0x27a4520862d09d2 0x2c417b80911082) (w 0x1b8421f8bb3037a 0x234c1e785ed10ba 0xd9412181128123 0x27cc38686b306c6)))))) (q (q (q (q (q (w 0x196c3ec87db13d2 0x234c45d8091079e 0x1c25f88bc8123 0x2441f883ff07e6) (w 0x2c32048c62d1176 0x147425781138b06 0x116c01780dd0a7e 0x70c1a883290656)) (q (w 0x141c42e8889042a 0x12a408c80a6805f 0x122c24c825d00c6 0x22f41d58513048e) (w 0x70c1dd802f08b6 0x212c51783731172 0x13a42f68bed0056 0xf3c316809104c6))) (q (q (w 0x130c2c6402f91a6 0x6f41f8828d1292 0x234c1e784451766 0x30c42587e1081a) (w 0x192c08a88bd05ee 0xbc003840d0d8a 0x13a4048826311a6 0x22ea017c5ed0c5a)) (q (w 0xebc45d409186e6 0xf7c45e80c386e6 0x6763d3885d1182 0x151426f840d039d) (w 0xfb438188cb0dca 0x1c21a88d3033a 0x1e9c28383b10042 0x19a20cec1590a82)))) (q (q (q (w 0x9042a284df03b6 0x1c2a088cb033a 0xec428387a70042 0x60c23f82a8833b) (w 0x43c28f8521148a 0xcb41f9861106ca 0x1b7c1b986e51176 0x234c0848c3d1a66)) (q (w 0x13ec12083e5117e 0x27e20dfc19d1192 0x15a4200870f0b82 0xfe4501871b0a3e) (w 0xec427d81bf000e 0x67446481090dbe 0x22fc61e88d30dee 0x233a0dfc24107ca))) (q (q (w 0x150c200897b005e 0x42445f81bf1196 0x23241208d3307ca 0x23040614109833a) (w 0x4240ac83ed10ba 0x30e4698381086a 0x42667384b10115 0x22f41ef802f119e)) (q (w 0x67446481030186 0x42608181088187 0x13ec5d582750a41 0x233c31685431196) (w 0x30c08186df0212 0x30e3d3819d1192 0x1d4a084c3890749 0x18ba0cec6d70d86))))) (q (q (q (q (w 0x1bc4a841bf8452 0x73e01288be80df 0x1b2c36a82550405 0xba414581de848f) (w 0x76419a837e84ab 0x9c486427f8676 0x145c40d428d91ea 0x23241ff8a728547)) (q (w 0x352450942a9923a 0xb9603f84708573 0x1b54361812904fd 0x91e20e82468653) (w 0x18b42a287531331 0x1b5c3618329048e 0x91e13f879b03b6 0x80610082290585))) (q (q (w 0xcd466981df83be 0x6540c5855b0742 0xba403e80f9048e 0x23e4631895484ff) (w 0xcae1cd8bf08653 0x6321c0c6630726 0xdfa1c9c1950732 0x103a1cdc3350676)) (q (w 0x4dc0db812b0a62 0xeee20087888767 0xece03080f90765 0xecc2a287531295) (w 0xcec36b86c30736 0x17a21cdc2470686 0x2324318816916ea 0x6dc0958531033a)))) (q (q (q (w 0x5a636586d5026e 0x334c2fc8be5014d 0x5a402e80330316 0xf741a086d10d96) (w 0x3e4123839b06fa 0x1762a2833b0686 0x6dc6698033026d 0x91c117403381f2)) (q (w 0xe2403a81e282d3 0xf742a8844b0266 0xf74195838883c7 0xcc0f18168845f) (w 0x1741ee85250966 0x1282019c2470736 0x63c0a3816987ee 0xf7402e822f0066))) (q (q (w 0xce12380f90736 0x181c008803f0bdd 0x8c403082e50f2a 0x3e401580210552) (w 0x62c01f852080bb 0x17407c83bb0bf2 0x176003843509c6 0x4401f85550319)) (q (w 0x18417287950c0e 0xac01082a90462 0x1c02e8399033a 0x1b5c36183230daa) (w 0x138c12380f90682 0xcc21a827f051a 0x181a02ec33b066a 0x18020f1c03d007e))))))))) (q (q (q (q (q (q (q (q (w 0x20dc23586c30daa 0xe640c682e58aaa 0xcac17281948657 0x150426f891e85cb) (w 0xb92195c91d0a8a 0x3e436186d503c6 0x1b446541e3848e 0x117a172c541026e)) (q (w 0x276442381f90ad6 0x18b432d8b9b04de 0x25744cc8215141e 0x138c3688323133a) (w 0x18c41724399886a 0x137c28681f90256 0xcac0f183990a8a 0x7c1a186d102b2))) (q (q (w 0x3e4123805d0702 0xcc21a827f051a 0x1b0c3a9833b066a 0x4a415440338dae) (w 0x10d4271802b0042 0x18c235848a80bb 0x7c2a284ed0732 0xe0439587310d2e)) (q (w 0xa340ce805d000e 0x1b0c19186d502b2 0xcd419d86d10d96 0xcc13f824701f2) (w 0x19fc184401f886a 0x1d4365802b000e 0x24bc1c9807f0022 0xfc00888150dae)))) (q (q (q (w 0x24bc1c9807f007a 0xcc12380f90daa 0x1b5c1a0801f0776 0x8c43ca405d8d86) (w 0x10d427180210552 0xe04206872a80c7 0xc8c0318075800e 0x91c07c86d10d96)) (q (w 0x1b5c1a083bb0066 0xcd413f828d0d86 0x127400884350676 0x17600f805d0b0a) (w 0xeec02e802b00e9 0x1b4436586c3003e 0x91c07c83410dae 0xe04642401f8066))) (q (q (w 0x16aa02ec6d10d96 0x252c2d780230d2e 0x1e4a031c8f912aa 0xeac0b480758c62) (w 0x174031836b06fa 0x91c019801f01f2 0xd0413f81a3066a 0x17419a8063045e)) (q (w 0x3e41238033003e 0x8bc1b584a480c7 0x68c07c824707ba 0x4ae031834104fe) (w 0x25544a5854500e1 0x18c095807191f2 0x18e019801f066a 0x112c18780330435))))) (q (q (q (q (w 0xcd403883dd045e 0x3e41238033003e 0x4ac2c880d28257 0x1c41ee822f0896) (w 0xcc00f84ab0946 0x1c619a80f9048e 0x151448188891331 0x267403589b481a7)) (q (w 0x194433280d3121a 0x16bc1ee818f0742 0x1b4419186d50b22 0x17400384ab0946) (w 0x3e4123827f0066 0x1ae0388063066a 0x1c400f83f712a9 0x8c4cc40d380d6))) (q (q (w 0xfdc47c412b9112 0xfc304812b02d3 0xe8401d818b007a 0xc8c36a8651072e) (w 0x1c19a86d10d86 0x9fc019801f00ba 0x1c403180f9048e 0x5a201dc0d300d6)) (q (w 0x1ac0388335003e 0xfdc3ca895080c7 0x212c5178349040a 0x18c1ea888902ee) (w 0x1ac03886c30646 0x7c02e800701a6 0x3e4123827f0066 0x4201dc03b0ca6)))) (q (q (q (w 0x1b5c497839300fe 0x2a8c10688c880bb 0x18e2b483d50046 0x1514035c1590135) (w 0x9fc1918063133a 0xcc01d805d003e 0x18e00380f9048e 0xbb2038c5451205)) (q (w 0x18c038807f8b0a 0x7c19a832906fa 0x91c019803b00ba 0x4c194406381f2) (w 0xec02e8335003e 0xcc03180f9048e 0xca2009c6d10d96 0xec02e8013045e))) (q (q (w 0xcc12380f9066a 0x1482009c19d003e 0x1b0c2a28807195a 0xd0400984530dae) (w 0x137c5fe401f8686 0x201c22a85410fd6 0x7c36186d70776 0xce1a083430026)) (q (w 0xee01183f70349 0x1b5c1dd8807086a 0x7c3ac83350fee 0xd0c1a080130d86) (w 0x1743a287fe80bb 0x201c01980070eb2 0x4c3fb801f0776 0x1b5c19a83410686)))))) (q (q (q (q (q (w 0x15043f540138d86 0x12a425383050dca 0x840038703093e 0x1faa00fc3cb0a0e) (w 0x115c22a85410b42 0x141c0108033800e 0x4c00f86bb0796 0x32b4200851c803f)) (q (w 0xca02ec453100e 0x1fdc02e86bb08ca 0x18c435c4033803e 0x141c1e78021000e) (w 0x8d431987e280c7 0xa0c1bd87d500c6 0x327c22a845906e6 0xcc02e801f0fee))) (q (q (w 0xec3fb401f80ba 0x7c3ff805d06f2 0x25342a0894a803f 0x11143598b988067) (w 0x2744070403b8572 0x1a4343848880bb 0x103427481150d56 0x12e025894a80c7)) (q (w 0x645868455081d 0x233a034c01b0022 0x2542038c62d0c62 0x143c10d409b8056) (w 0x34e2e6830d0ea2 0x2c3c1938a4101c9 0xf5458840e18de2 0xf3c1e881548257)))) (q (q (q (w 0x2a1c00480210772 0x2842ef867d124e 0x247c49182790866 0x18cc318843504ca) (w 0x20dc3414155800e 0x188422b86c10a02 0x98c2198367033e 0x26a0cec63102d3)) (q (w 0x18cc21a819d0cf6 0x31fa0cec0070c62 0x1b0460884fd0ff2 0x161c12041a388ce) (w 0x1b8c0e8873d034b 0x1b6c3fc866b18fe 0x189c32982fd0346 0x197409d846714fa))) (q (q (w 0x6744d180a1134e 0x67600386330c62 0x189c4d3865318d5 0x269a0d1c0a114fa) (w 0x268c0d1813b0cba 0x1ce209dc6330c62 0x10d413280090a8a 0x19f41aa40098c62)) (q (w 0x9e413280090866 0x2840ce81550276 0x26d2004c0070c62 0xda43e3885315c2) (w 0x11342e9810f0b36 0x4ec004809b09f6 0x6740aa801d07fe 0x1c3198631086a))))) (q (q (q (q (w 0x242458186048013 0x16ac08180fd037a 0x2c6209dc4350a3e 0x5562b4840103fa) (w 0x1f144f9852b0276 0x150c4da84350136 0x964143413b8b36 0x5542d5877303ca)) (q (w 0x1c642cd86750406 0x1f1c4f9885315c2 0x67636986f10f8a 0x68e42c86e91631) (w 0xc941338a731096 0x26d44b4843500de 0x4ec364819c80df 0x26d427484350136))) (q (q (w 0x14ac1b4413b8a86 0xbac28f413b8276 0x1f844f98d0102aa 0x24ec42c8851066a) (w 0x40c09d8d1715c2 0x26d4037863908ca 0x248c610801d0a86 0x18c421a82650136)) (q (w 0x1be00480070c66 0x10d40b282650de5 0x2403785430c62 0xcec5f4406f800e) (w 0x2413283328277 0x2421a81650c62 0x81c0d14165800e 0xfe41e586f1090a)))) (q (q (q (w 0xaec0c6419d8fde 0x16dc0d98651031e 0x29a0d1cc990756 0x68c0c0856304fa) (w 0x16ac32981411382 0x76c07e852f156a 0x90413084010356 0x25a444387ef033a)) (q (w 0x13a421a80070136 0x4fc2bb87e281fb 0x1941608c6d00b6 0xa2c29e405b8802) (w 0x16ac0f2825d0616 0x25c1f887170b36 0x1c3458c856f0dd2 0x1214425885902aa))) (q (q (w 0x25a4443805b0482 0x1c04d83cb0de2 0x338202dc4e9086a 0x27642d587dd037a) (w 0xc1c65984d50b36 0x1c3458c856f096a 0x212c42c81550ce6 0x2c4c1e586f1090a)) (q (w 0x27cc2af406584ca 0x1c5c3d088510a92 0x7c24c86750756 0x1bc42838a631782) (w 0x166c120840118da 0x10040ed801f8b56 0x24ec02d80650482 0x26c29384e901fa))))))) (q (q (q (q (q (q (w 0x1c4b48887086a 0x150c1b989090796 0x240378165136a 0x2e0a004c6310c66) (w 0x188c02dc59f0722 0x1c27d8111089a 0x43c3e68abe80df 0x90c52288591246)) (q (w 0x266409e806f0cf6 0x149c13c84330a8a 0x18cc4da86f10c62 0x150c4d1406f800e) (w 0x18e2037c63300de 0x2544132806f06f2 0xb9a037c0090c66 0x1af423c82bd07e2))) (q (q (w 0x2c4c17f40fd8d7e 0x20bc1bc83471212 0x29043d687170b4a 0x7d432988411096) (w 0xeac1ec86a31632 0x182c64c82af0c6a 0x160c256859b032e 0x90400280a50ad2)) (q (w 0x9940dd85fd035e 0x13a41d183f7110e 0x29600389b50de2 0x29462e847517c1) (w 0x9944a8806f07ee 0x1be31986310012 0xd742a185df1329 0x150c0b48994814b)))) (q (q (q (w 0x29613280a5123a 0x58a088c36719d9 0xe9c120823d041a 0x24d405680d7008e) (w 0x4b40ff83f1080e 0x10cc22e86170cfa 0x24742a1899504f2 0x240c052800f0222)) (q (w 0x1c37880a104ca 0x2962a181c8808f 0x1bc3188545008d 0x15144ce404786f2) (w 0xcfa023c04701af 0x155438b881b0cea 0x21040028a410b36 0x1bc427485691632))) (q (q (w 0xe8c1eb858d133a 0x26741fb84e900a2 0x4b61fb85dc8223 0x9040968585041d) (w 0x13a41fb80510222 0xa744f341119206 0x13a4028806b0b2e 0xe8c274822b07ee)) (q (w 0x4b41fb86310046 0xde402381110012 0x4b6003863100de 0x14433582a71201) (w 0x1a8209ec3f709d2 0x166c10d407f80fe 0x2c644208a410e2e 0x1fc120857b07b2))))) (q (q (q (q (w 0x1a8c157830f0cea 0x2434378813d0b9a 0x4b427483f700a2 0x18c41bc80470222) (w 0x131a023c06f000e 0x1fe4a582650e6e 0x11c088c94b0a8a 0x11e03786310012)) (q (w 0x2ac46208bdb0dc5 0xd5460887f903f6 0x4b636d80a108ce 0xc0a09ec3791201) (w 0x23d42ac823b04c6 0x1b6c1bc88750ea6 0x1fe409e84fd06aa 0x1b6c05086271822))) (q (q (w 0x9e433e413d88ce 0xd742a180a5120a 0x2961aa80a1027a 0x1c3442584f319cd) (w 0xa6c27e80a507aa 0x194c1aa82050de2 0x284608862714fa 0xde436d84670ff2)) (q (w 0x18c40378047025a 0x1bcc13280070012 0x994318806f008e 0x269c2cf84d68013) (w 0x29f460f86e30a86 0x11c00485070142 0x11d2004c63100de 0x4c443e404787ee)))) (q (q (q (w 0x13dc0e080a680df 0x65412040a585ae 0x147c2e18232825b 0x1b5c119413d8dbe) (w 0x8c220413f8dbe 0x26c1fb89990056 0x1f74423812682c7 0x36c0818b7a824f)) (q (w 0x13ec36f86d90c62 0x15144d189990dca 0xcd400487030a86 0xda40818b0681b7) (w 0xfc41c38999017a 0x1c0c25f8541014a 0x13a408a893b09a2 0x743a480010bce))) (q (q (w 0x1f1c58886311212 0x994443896913b2 0x2438a83cf06ba 0x18c425f40a5936a) (w 0x231c21e893b07e2 0x2417e80a50fba 0x24ea052c9b5079e 0x18c4484800101b6)) (q (w 0x49c4ec87c71622 0x25a44da83cf014a 0x1abc4d14001910e 0x2f601186a0814b) (w 0xe206dc545086a 0x25a406d895100e2 0x198a06dc265110e 0x18c40fc81150632)))))) (q (q (q (q (q (w 0x42a280070e06 0x24ec28389510136 0x104c407412781b6 0x151400483f50e06) (w 0x36c093893b0c62 0x49e26f800681b7 0x5963788a2101c9 0x4543538b69000d)) (q (w 0x1b4c18a416989d2 0x33d43fc83ef08da 0x1b6c371846709d2 0x65e2068006832b) (w 0x66c16981ef0bb5 0x286c05880c9005a 0x10fc4f08bc91066 0x1f8451787cd113e))) (q (q (w 0x184c3ad402d87fe 0x1c641928a1b0342 0x1232064c6f107fe 0x152c06485bf04e6) (w 0x2b8425a86e90c6e 0x2164634870f0e32 0x1bc41ff802d1096 0x257443d87550193)) (q (w 0x232469b85ed133a 0x240a0cdc7150012 0x26740cd83cb0492 0x5f4676419b8056) (w 0x1c21a8313022a 0x16d418441158336 0x4520d0c6e5014e 0xd2208ac9990c5a)))) (q (q (q (w 0x31720d1c35119e2 0x33b41c54115822a 0x9bc22d817d00da 0x196c1e78435042a) (w 0x247408a8999133a 0x26643168d3706ee 0x1034025411598ba 0x1c04608881a8357)) (q (w 0x66c00386bd0dfe 0x2d8a0ddc1150142 0x4540cd80070a4e 0x36406a81368383) (w 0x24d40368343015e 0x2674676803903ca 0xaac0e0895d10f6 0x1a0440380b5123a))) (q (q (w 0x66c00382d7076e 0xe608a80a10252 0x16626080590545 0x19b4265865f1035) (w 0x16411b8223100e 0xd1401c800c80b3 0x3dc4034039822a 0x1032057c0a10252)) (q (w 0x1d0c067865719da 0x304401c881b0382 0xb5c08a80a10376 0xc2205ac19b000e) (w 0x58416b8657199a 0x35467684f481ab 0xf4329803b037a 0x11ac2f98601006e))))) (q (q (q (q (w 0x2bc46482fd016a 0xb5c01c881b13de 0x26740508c110376 0x1c08a81c11912) (w 0x19da01bc4350336 0x164326822313de 0xb5c01b82690d8e 0x6ec050819b000e)) (q (w 0x150c2064037822a 0x265401b804b0073 0x66c00384350382 0xee30a840c806f) (w 0x5408a819b000e 0xf841204037806e 0xb5c01c86c4807b 0x7e41f88a728073))) (q (q (w 0xe448e8ced064a 0x1c5b181610bd2 0x240c0dd80a10336 0xde08a80370dba) (w 0x7e427483210cad 0x34e44b54039881a 0x1f643ed89e913a2 0x33b401c4059864a)) (q (w 0x23240cd80070376 0xdc4648297006e 0x4540cd800705ae 0xdc01d804a806f) (w 0x4540cd8007086a 0x150c20681a8806f 0x66c0038b6302c2 0x6aa01bc037022a)))) (q (q (q (w 0xe60cd8007086a 0x90201dc631006d 0xec464404b85d2 0x18c0a18056815f) (w 0xdc206840f09d2 0x66c00380390e06 0xddc0574039815e 0x2be5f782d880c7)) (q (w 0x146c05ac24f058d 0x1894054806d1026 0x814057850b04d2 0xbdc1fd80df01c6) (w 0x2c945ce89e11792 0x4543f08a2f09ba 0x90431888c90792 0xe4031891d1206))) (q (q (w 0x2be43d895d006e 0x2e421b80590889 0xb1c042899d0152 0x1ecc121824f1596) (w 0x9a4189851b015a 0x212c1e4811501f6 0x71431888c900da 0x21ec4ae89030482)) (q (w 0x18c48e8037015e 0x1a6439540598072 0xc7421185b50342 0x1b94381830d0ea2) (w 0x206c09085fa810b 0x1b94343867f014e 0x324c029881a8173 0x17ec044806e80a7)))))))) (q (q (q (q (q (q (w 0x2e4116881b001e 0xfc402986870cfe 0x9ec121824f1596 0x247401b8115015a) (w 0xf2401c81c500c6 0x66c00386e50482 0x10dc4ce400f80da 0x276418087dd164a)) (q (w 0x3c1028bc912fe 0x150c4ca8059010a 0x18c446480af1096 0x21ec12081c50792) (w 0x1c0c01c803712ba 0x240c192819b000e 0x349a007c063123a 0x342401d88c90462))) (q (q (w 0xe4676800f022a 0x14c2fd86b480b3 0x286c55f83f1021e 0x2f0c1c140538dca) (w 0x1f144f489f30fb2 0x1984030880680df 0x14e029824304f6 0x201c2fd82990035)) (q (w 0x93c13d80610266 0x1b94381891d00a6 0x2b408a4053810a 0x4c684806f00a6) (w 0x1c4ae887b19da 0x322401c80370336 0x267401d88c9086a 0x3c02c8063123a)))) (q (q (q (w 0x201a029c1151206 0xb0417481f30c32 0x16402982690626 0x66c003803b1192) (w 0x2322007c00f022a 0x15e4007403b9a6e 0x18c401d400f806e 0x62201dc345006e)) (q (w 0x17641c6884b0542 0xfcc1968317118e 0x274410940538dee 0x14c3ec87db085a) (w 0x267431e83af00de 0xfcc01d8903190e 0x3c49a8631065a 0xdc01c8063123a))) (q (q (w 0x3e21a887b12ba 0x228c1b182d3013d 0xe62a2800e806f 0x21a201dc3f306c5) (w 0x136026804f157e 0xf0a027c6db1315 0x8541ea8aad1402 0x10d41a2837e80b3)) (q (w 0x77a031c35d04ca 0x178c0a3875900fa 0x128c25582930126 0xf1c16083b1068a) (w 0xf2412080130796 0x29a042c435169e 0x2d0c0a3808104aa 0x32c4041854d00ee))))) (q (q (q (q (w 0x1aa041c0130582 0x20c035c8fd0072 0xf2c1e383b1068a 0x10d45a783c90482) (w 0x12e45a14083810a 0xc440c580c50296 0x1e4033854d03ae 0x802033c2c11962)) (q (w 0x1d64053807d0516 0x2261608149028e 0x19c044806b00ed 0x32c400980850106) (w 0xec421a8b4f0582 0xf2412083cb078e 0x19e27a80068027 0x18fa035c2930749))) (q (q (w 0x3c4a5407784e2 0x86010800e8107 0x95a042c279033d 0xcd4175408984c6) (w 0x2b60098bc8813f 0x199a057c6df0ef1 0x1b7407f40b98626 0x36636f829e81ab)) (q (w 0xcf207bc4970011 0x28411c40ff8636 0x4a61a081b0822b 0x27ba099c63109a1) (w 0x4c30241438e0e 0x2623980088313 0xba0cdc6f10e31 0x17f4023402f8c66)))) (q (q (q (w 0xee196803a808f 0xbea0cfc3f7054d 0x4c13741a18db6 0x6ae1e881d08353) (w 0x10a20d8c40b1a21 0x1ec58141bb8db6 0x1761ea805c80f7 0x1a0e0c6db0709)) (q (w 0x1b9c00341c98e06 0x76e372800683a3 0x1a0efc6ff000d 0xb5c00341e38e02) (w 0x7ce39a800683df 0x1a0fac41f000d 0x1c8c00341f98e4a 0x5860b0800683f7))) (q (q (w 0x1a0fec67f000d 0x1c8400341ff8d0e 0x81e20a80068407 0x1a107c413000d) (w 0x109c00342138b66 0x8be21280068457 0x1a118c417000d 0x108c00342338832)) (q (w 0x91e21080068473 0x1a124c3f5000d 0x1cb400342558a1a 0x966394800684af) (w 0x1a130c72b000d 0x1cc400342678e4e 0x9be38a85b6800f 0x16b202ac71500a9)))))) (q (q (q (q (w 0x1c5421742738e2a 0xa0e38a85ae84ff 0x9020a4c1490481 0x51c120417382e6) (w 0x5fe0bf8240828f 0x9020bac1750481 0x163c120414b8296 0x2060408240850f)) (q (w 0x902079c0f30481 0x3b412040f581ea 0x7660ec824081db 0x9020ebc1d70481) (w 0x61412041dd83ba 0x5c60b88240830b 0x902083c1070481 0x1f412040f981f2))) (q (q (w 0x60e0c1824080fb 0x90203cc0790481 0x72c12041cd839a 0xa5e2c282408397) (w 0x90214cc49d0481 0x63c120429d854a 0x64e0c98240831f 0x9020c6c18d0481)) (q (w 0x62c12041918322 0x4360ac810c8317 0x7aa120c1590b29 0x584351415982b2) (w 0x18c403f41eb832e 0x1d4456487a0853f 0x6bc2c981ad00ce 0x7fc05341ad89d2)))) (q (q (q (w 0xa8e0ff82588543 0x1ffa152c3e90ac9 0x63a153c0f901da 0x52404942a98296) (w 0x6de0db82728127 0x52c1d642738a76 0xaae025828f0252 0xae668c861d0a39)) (q (w 0xd6215dc5f71255 0x1bcc03f42bd834a 0xaec28142c184ca 0x253405b84fd04f2) (w 0x15142a185750106 0x83455882c1004a 0x2544134866b0cca 0x253215dc9550c66))) (q (q (w 0x942a182410b3e 0x2ac433283ea804b 0xca426180250b06 0x1b6c0884025868a) (w 0x9431982bb12a2 0x2544371807e8223 0x19ac1f5407f8c66 0x444323807f1562)) (q (w 0x18cc4378ba880ff 0x15142a18083129a 0x9408886bd00fe 0x346430e851e804b) (w 0xff 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8412165693312111845417),(1,2576175532481312576006844515188742),(2,1153043564357484640),(3,9224480053219892379774),(4,124258102329385),(5,7121163857117447626796),(6,73753145997634154232348774),(7,14227767361),(8,128657491853445),(9,4362575925),(10,140751716122676),(12,128657491853459),(13,128657491853475),(14,3691323431),(15,164643002989031934618539218392970493273669909579407388),(16,116556755902524),(17,995364242830393397),(18,8744621438146171019305),(19,7084360440960562659373),(20,108863329386632),(21,125358553686081),(22,1072094459851175067233418649606),(23,756660269178429485),(24,1387146622408237061),(25,117661972824128),(26,106115556016156),(27,7951472116774661223595516512051233),(28,14227873857),(29,1396151622572630054),(30,103916399665180),(35,1026938925493305440),(36,7748432628240355637306558062886978),(37,103916398542876),(38,170436516552711),(39,125909249728717),(40,1153050712592744550),(41,435612939779102526912097436995129646096390),(42,1076488965479981159),(43,14362927207),(44,38388006913697047275544621),(45,8375808215994325983334),(46,126035128763685774618370054),(47,140752387833952),(49,35737819324457),(50,170629313695457635565361060268777846393586248593940486),(51,122610244370528),(52,1053962173263118376),(53,8670825501939333283884),(55,6308138901064377235555771897716742),(56,15302197351),(58,116559507677281),(59,15369674921),(60,79724055724060),(61,58033309714318412401254444),(62,77524495597596),(63,1098995421160407068),(64,112709404557340),(65,14228652116),(66,14429610086),(67,918813498284212269),(68,129204898570342),(69,15369674916),(70,94905362591999278646181930),(71,959374481158840413),(72,99517077045288),(73,71031328720402175523913756),(74,896309245452107913),(75,33551713334925124348428332),(76,1823983139865886726),(77,1026937276158959716),(79,959382731657486380),(80,15369789542),(82,8412674646802403459158),(83,11678236816),(86,1387144423049437220),(87,990909030104211618),(90,584362711161498060632718368812),(91,563000534916046884),(92,1153047412648255532),(94,7121006215187571146805),(96,6494015111902113087532),(97,103915996905512),(100,21104029981899393675701877375335047174),(102,794795286588340077791671582726),(103,9076897086833958805682),(104,9224227824150619791507),(105,1153051261408714848),(106,1031427680909017221),(107,14228095073),(108,959370086870966316),(109,68913383854458986018807849),(112,314474552637015223978544291893),(114,124524045456307010006327346),(115,11363649259700249534493),(116,10805313564),(117,207993875130472236912331505668),(118,10000424988),(121,99515802738716),(122,117107988783132),(123,15167963177),(124,10000310300),(125,125905424130092),(126,4259864323766299538227829260195835527773863991),(127,129755325472864),(130,1071986466639650912),(131,117107988668444),(132,7121289991997579542672),(133,959369537114906668),(134,7822230217109191819293),(137,70730314867715268433149992),(138,1099004215307575398),(139,93702007797178551429808146),(140,117110539018387),(143,129757741752422),(147,122609975935072),(148,9224353924940186279980),(149,11363757329598632009769),(150,8117414157133011845148),(151,98967321632820),(153,125357680934953),(154,792726454291169429),(157,74357940935341590908985527),(158,8117526762519073554476),(159,7859263338287885090860),(160,124809335447700),(161,9076897086833690108051),(163,102815008776220),(164,102814740275228),(165,120409073868828),(166,959382732328476774),(168,13289160800),(169,1031442524449587296),(170,114856107283606899226574913),(171,124804368728166),(172,7084274890715557535773),(173,2535571102215730766344075073740806),(175,98967388340276),(176,16040050790),(177,68916593709546994672599093),(178,314474552637033247722902560818),(179,1108016365385072742),(180,115461123429100488565194846),(182,604171263131810597752248008732),(184,88521089130524),(185,88521089064988),(186,121506840666140),(187,1711437685778645052),(188,4237577169921632248845041063192876212468162566),(189,53198639584143957704482860),(190,118210386272358),(191,121506437898268),(192,8117553795110544859232),(193,121508719763484),(194,103913849200668),(195,140753462198368),(196,2398355982999265476630),(197,6936696432327499284508),(198,8117288053044910587932),(199,8117414157133414563868),(200,8117414157133414498332),(201,8117414153834476961820),(202,15369674848),(203,17248010336),(204,11437373174605322534943),(205,1720444885033402430),(206,21104029981893953472593097949635125254),(207,120409476087904),(208,125908377174060),(209,6247190151800804306102736316841988),(210,121510733455388),(211,12913288357382577635351),(212,309517654545023247114308067364),(213,4612172460517820334109),(214,633896937086453634993023336544),(215,140752253616224),(216,14094708658021262041135),(218,14499438098204019703812),(219,1004422573805527137),(221,75566940591480358435463316),(223,56826413392393991502209068),(224,8449577176785236746293),(225,4686036000205548462125),(228,16845856894),(229,10805829660),(230,106113677910044),(231,864783493941952540),(232,16577388670),(233,10805829728),(234,9445701354021337686112),(235,10805714972),(236,12953329692),(237,16577650814),(238,106113677795356),(239,16846250110),(240,106113677393948),(241,16846119038),(242,11678261344),(243,12953329760),(244,106114550341728),(245,1062963869725278304),(247,16576921702),(248,309516143055680310604768649257),(249,17248559230),(250,105015911309438),(251,63477006094381798199058578649008005175),(252,131406606360702),(253,138004750131326),(254,16040943742),(255,16040452222),(256,56825786176067840299278380),(257,141302211010686),(259,106115691372670),(263,106115691405438),(264,14811038588914364720594950),(265,122610245099646),(268,2028404381750012634529708617285636),(269,140752387948640),(270,106390084249006641032732701),(272,130855172620390),(273,125905155678252),(275,959369537115201580),(276,92919806599212),(277,105015642677374),(278,819750800901554279),(279,105015642808446),(280,106115691307134),(281,106115691176062),(282,125906229436460),(283,125905155432492),(284,105015911112830),(285,6641584561993418833965),(286,106115557187628),(287,539798683283568280966848938028),(290,125909316288644),(291,105015911243902),(292,141300197212256),(293,9445858986051112845408),(294,9002970490153639403668),(295,100067035111527),(297,118208842465382),(298,122606217838688),(299,1153052361390276734),(300,9445859000902036734078),(301,100616522457190),(302,100617059360870),(303,11363757329598631878676),(304,9445859000900962992254),(305,16577388646),(307,9445859000902036996222),(308,15906676780),(309,1153052360249057324),(311,1004422578033639551),(312,15369789653),(313,609133904986599416346117660769),(314,995413729444667494),(315,761200156985180308),(316,16577650790),(318,1062963873081319526),(319,7084410014099555205247),(320,129757741752452),(321,141300130111585),(322,125908376952935),(323,121510330736668),(324,4645199220935830952932357561557028),(325,102816082649132),(326,864791196093284397),(327,102815814148140),(328,8671001142324062609452),(329,129205167022124),(330,14020097521897922011165),(331,121510732496924),(332,121509792972828),(333,70730204146705235390537773),(334,103915995889692),(335,8449563654439536427049),(336,131402243899518),(337,9445859000898815385726),(338,9445804951657180807212),(339,864780198896730140),(340,66499000599488434413928476),(341,9224214307852568068124),(343,12953460780),(344,1153052360450580638),(345,97318255829036),(346,1396198901304172582),(347,14810964783923121415651334),(348,117111142481948),(350,1098998719897042972),(351,103915728248876),(353,6936768498718703976492),(354,8707709976289287110700),(355,8707655929794820931628),(356,8707709976289286914092),(357,8707709972990349377580),(358,8707709976288884260908),(365,968361891486400648),(366,140752387711072),(367,125909249466412),(368,1720444884831944751),(380,9445804952206936907934),(389,11879702572),(392,97318121644076),(393,11879653420),(404,995412078767800384),(407,819723306264944699),(408,1396146123604926483),(411,1031427680908894356),(415,140753462141133),(422,761199607497867400),(423,14810964797434470053576710),(425,1837526928123854914),(426,125908376911974),(427,837725059920863261),(428,1098999270056042644),(431,3547421),(432,8449401515512002011272),(438,129205166456876),(452,106115691405456),(453,13154451552),(458,1769972933713297474),(462,959364587500781715),(466,855787295844155546),(469,16040943718),(471,309504959495711182305943158790),(474,102258943959085),(478,1711436584052023325),(480,1393934065102628254362415282727498128373710854),(495,103916399665196),(499,15906480172),(500,15906725932),(503,128657491853511),(507,17248559200),(514,129757741613220),(516,105564391383104),(519,13288939616),(526,16040452198),(533,8080475632439965941907),(534,3383611),(537,14430036070),(539,517249968874817763061610332816706338160646),(545,8707800060926620917862),(550,118211594076262),(553,108312768168068),(554,109412279795844),(555,116009349562500),(558,125908511146086),(573,134701919838310),(576,14027432032),(578,1072094459851175063384188231686),(583,98967388422196),(584,1053963817161850908),(585,435579043897361967101744708191226041860102),(586,7708078258234492957876059268947974),(588,130854165962854),(589,2580789),(595,120407396073604),(596,129203489095812),(598,121510330736736),(608,1099008066819752038),(610,125908847091925),(612,125359158239381),(614,14610114065644726231046),(617,1031427680908771372),(620,1445724207111176252),(622,11806353092075653038109),(624,105557411676200),(625,105557210341421),(627,73752334255312772049027204),(628,1712224),(629,14026940512),(630,12214607926),(631,118211795558502),(632,102265856499770),(636,3449189),(639,106107167473704),(642,990906277969002591),(645,14811038588914364519153670),(647,122609976205408),(649,135255702159462),(650,15772344422),(652,3624206343),(654,120960574849172),(657,9003078578194030895252),(658,122610379268192),(660,105565263495208),(665,135255702421606),(679,3547451),(680,12953460894),(681,124826092304153396034289690),(683,8670825501939333521452),(686,51177326524515450954035860108170362886),(689,11879563308),(690,9445804952206936621100),(691,56826413396897592673140780),(694,106114751643692),(695,1711436583984922653),(697,65893984296366659362512940),(703,1072092950022066122254306435078),(704,12952436776),(705,121510733455456),(708,141302076940384),(710,1153042464845856864),(713,1153043565163184224),(716,125357278396456),(718,81372987531287),(719,121510733471846),(721,12913288357382577635358),(723,1153043565162791008),(724,9445732885816805687392),(725,999920077515260000),(728,11363649248705267540013),(732,9224227823600461365292),(733,986391685037711405),(734,9445723872019474071648),(737,120960574709908),(739,9003065070144129220756),(741,9224227824150619906092),(742,140753327489120),(743,11342413878),(745,122060220833894),(746,130306758639660),(747,125908377051238),(750,1153042463838748768),(751,8449577159745693040742),(752,1071986467646087309),(756,130857052069990),(757,130571663156617975836426300),(760,117660227215418),(761,1099004216314462310),(763,75566940623002805772705955),(769,9445728381117666959529),(773,1153043015273152688),(774,98960409075757),(781,125906228920364),(782,121510329843740),(783,11341840436),(785,115460754669907780031168614),(786,125907236102188),(787,125908376404012),(788,1031442523510317158),(789,8377244297794979301006968348926005),(796,125356406538292),(797,9002857884216949112876),(798,4612122903329330618397),(800,122607426191521),(807,105565599014957),(823,75564874330933330237825068),(824,114856365416425639494778925),(827,108312969625746),(828,14093884496543895527471),(829,118211795673190),(830,74357276726433804014887014),(832,1108016361559580774),(836,765111928727205296960700866613),(837,1153052362329628716),(838,58493130969887786238063657035741003806),(845,1103486374928408730),(846,131404458631264),(848,14765531232),(855,118211795402854),(893,1031448574113259684),(911,89070240858244),(919,7674638261117061832844),(923,1031442523442954336),(929,120409074065540),(931,14295810181),(932,1157550457016320096),(935,986391133604241540),(936,11879653534),(937,134154714497157),(939,125908377288837),(940,89070240825468),(948,3514711),(953,14765695109),(958,3350811),(962,3137845),(966,3416379),(969,116559507628072),(971,38388006913682203868504096),(976,128657491927237),(979,12147228712),(982,3547437),(989,3252569),(996,11678236689),(998,3547447),(999,11363442076524667445268),(1002,756693807639068712),(1008,3547457),(1009,1026909785281298532),(1015,4685765761137155350569),(1019,810737003167514676),(1020,134156191047876),(1021,1711436585059000380),(1022,11806353092075317469213),(1023,864780198695960640),(1036,3514721),(1037,1053962173800874068),(1049,1396149973036736534),(1050,990909029164671124),(1051,130307497607301),(1071,140753461706897),(1086,96767761850508),(1092,4686036000204541804589),(1098,1603406818917769252),(1111,1396207697866973237),(1138,11806488200064876847136),(1152,1053962173263806516),(1177,11364032118995359801380),(1188,1067481769849749549),(1205,93697986771819783501832242),(1248,138003474981012),(1256,3416373),(1260,3449141),(1264,1387141674270367764),(1267,14362312789),(1268,3383607),(1273,3416445),(1276,1715907196317302816),(1280,3121461),(1282,4686035998006323896349),(1286,11363649245956354228269),(1293,1396149973036736550),(1296,1860053722890649650),(1303,3547445),(1307,1108007568553975958),(1312,3383679),(1314,1108003720128938134),(1315,3121505),(1319,1445689568937787414),(1320,11806479210458210877469),(1326,106114952101928),(1328,1153052360450777257),(1332,995415378645057565),(1337,2398355981899552628777),(1340,11342413876),(1341,119859250946199),(1342,129757741859029),(1343,1819515279467397166),(1347,125909249728676),(1348,97318120980524),(1351,1711436584052031539),(1355,14020097521898190503981),(1358,118211594469559),(1360,824257694701199412),(1361,38388006873147058308923428),(1366,11363757329598632009764),(1368,1053962173263904832),(1370,1711436585125814331),(1373,7932901677101242024083),(1385,14020097521897922068509),(1392,1720444885033271358),(1397,15301836841),(1401,959372284619038784),(1403,7084410011900531949695),(1404,117659019305046),(1413,14832738502),(1414,1053962173263708200),(1417,1026913077574344741),(1420,1711437685778513980),(1433,8043618173639388725384),(1441,128657491853436),(1453,792376530320781445275872280607),(1477,138003005153428),(1480,11437553318590417379350),(1482,1062970472097415308),(1485,4612140932570844381229),(1486,11806353092076122857503),(1495,896324638480711828),(1498,38388006945207401595723808),(1500,1873567272363868222),(1505,1711436584387829820),(1526,14020097521898190544941),(1536,14362312801),(1551,130307497607292),(1554,14363033697),(1558,129757741490339),(1561,8670825501939333456026),(1568,125908511531156),(1569,140753461944496),(1582,125358554021972),(1583,66800973763935815044956200),(1588,14020097521898660306997),(1608,11678236809),(1612,1053967671761666148),(1621,102266661511229),(1625,7748194942241065255946335701008450),(1627,810740296265998376),(1644,1720444882952659003),(1652,105564391399488),(1653,116559507677268),(1657,117659019255848),(1664,11806479192865823367209),(1676,14295408668),(1682,92919471194260),(1685,12147925020),(1686,140753461968945),(1687,4612235504314862706717),(1707,125356607963188),(1709,11275305061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2481044 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2842a28a7d0105 0x44453e829e8223 0x9431989510142 0x44603c8190804b) (w 0x174a0c8c1610441 0x10aa0dbc6af036e 0x59a0a7c019029e 0x78c0ef816787de)) (q (w 0x3262110c1ef0d9a 0x59a120c1e303be 0x65c110824b03de 0x14940dc82b082cf) (w 0xa7e0f7826704b2 0xaee27483f714c1 0x8c61198231014d 0x182a160c63111a5))) (q (q (w 0x582169c0050aaa 0x7fc10d42d78c62 0xb961e6802085b3 0xb4e20e81e505a5) (w 0x24ac2dc869d0009 0x1a441ec83c507a2 0x1a4416942e78d26 0x1e9a169c6930d2a)) (q (w 0xb9c16c80210c62 0x29a42aa85590ab6 0xb9e34882d30986 0xb9c14b86311619) (w 0xdec32184c305a6 0x6422b84e685a7 0x40c36f80110036 0xf3413442e78b06)))) (q (q (q (w 0x584174c02b0042 0x25545a182c1052e 0x130c1bd82e705a6 0x99a169c3790c86) (w 0x14d2133c12703b6 0xbae1f7812703b6 0x6c00c84530905 0xbb6332883707de)) (q (w 0x54217dc4e90986 0x64008845307de 0x96200cc4c30036 0x25420a8c1d1045e) (w 0x1c2000c9230002 0x22fa17ec057081e 0xa7c46782ff805e 0x340217ec19705fa))) (q (q (w 0x26d44a883cf09b2 0x7bc12c83f10c66 0xfa432386530ad2 0x191c17e8631032e) (w 0x95412b42fd87d2 0xbf418f85510462 0x13a40cb80190d56 0xde4482401985f6)) (q (w 0xbf612a821a85f7 0x103c57c43038146 0xb74118430580ae 0x640cb855504ae) (w 0xc1c2a08082860f 0x15642c1824b060a 0xbaa00cc1970032 0x99c36781e303be))))) (q (q (q (q (w 0x660cb84c30032 0x1a5427481970c15 0x155410d41df8032 0x65c00c81ff03be) (w 0x77e1e880208033 0xb4c31882b1117d 0x77c4a683290b3e 0xa5c2c180190a82)) (q (w 0x140f3821b0146 0x17a0f1c55509d2 0x15544aa82d383ce 0x642c1829705d2) (w 0x78c169808285d7 0x78e2c1855505d6 0x25342cf86310a51 0xfdc04183290a82))) (q (q (w 0x160c14b82e903c6 0x18b428a41e38032 0xac04d8ab1129a 0x20c2a084e905da) (w 0x150401182fa85a7 0x142a88c5d0a1e 0x13a430582ed0c06 0xb4c21a83f703c2)) (q (w 0x640f184c314d2 0x166c2a98cb285a7 0x140ae80730d6e 0x2a8c44a83510c6a) (w 0x2c4c4a481e9055a 0xabc187807107ae 0x182c301863905ee 0x78c26183f706f2)))) (q (q (q (w 0x1eb451788411482 0x1c2c42384f91096 0x6432985690de2 0xb4c0ca84e90c3a) (w 0x9601288be80e7 0x2174460855d119d 0x221c4b4848482bb 0xbc1f442ad8c66)) (q (w 0xab4174c069119e 0xdcc00042ad804a 0x18cc64c83e905d7 0xbb417488be85db) (w 0xba60ca82ad0c72 0x70c4b480c91245 0xe2c146845b009a 0xfa4044806d06f6))) (q (q (w 0x65428383d100d2 0xdec01342ed84ca 0xfa4044891300b2 0xba41768ab112a2) (w 0x1c2c42089e91096 0x9e0ca86530de2 0x248c3dd84cd1769 0x15c29383770a8e)) (q (w 0x6544438507081e 0x1c44a8867907a2 0x65403980270c5a 0x210452081e30986) (w 0x194c2b486f10e16 0x9e169861d0032 0xaec4698c1f15d5 0x130c0f18b430c86)))))) (q (q (q (q (q (w 0x167421f4059804e 0x27644f487dd1722 0x249c1ff85b10f6e 0x1b41bd8089121a) (w 0x1b424584c90c5a 0xf3427484c31686 0xac30e863311a6 0x307c4da805912aa)) (q (w 0x9c00c81e30baa 0x1a942c486a680b3 0x16c453c407380b2 0xbdc21e87db13a2) (w 0x22449383ff00e6 0x12b42c18b430756 0x41446941e3805e 0x1640f189550c66))) (q (q (w 0x12b42c18b430756 0x25541fb8186820b 0x16408283cd03c7 0x160c5a183ab0c3a) (w 0x65c0c34105895a 0x2d0c1d5810505a7 0x41602c84ad0b06 0x78a169c05905a5)) (q (w 0x17b402c82d30056 0x11c4f341e3820a 0x78c0b0802b12aa 0x11e2f68105133a) (w 0xbe2082c1270009 0x78e1fb81fd04aa 0xb4e4698631008d 0x1aa42aa826f03f1)))) (q (q (q (w 0x3fa0fcc059000a 0x65457542e980b2 0xbe60a4818e85db 0xeac023831300e5) (w 0x2d0c17688d30c5a 0x234a023c4ad0b06 0x1ce4da863306f6 0x232a176c59f036d)) (q (w 0x18b431985430cf6 0x1d0c0ab80ce85f7 0x6dc2e9808504f2 0x249a067c4fb0ea6) (w 0x16ac0de83770312 0x62602c859b0a56 0x283404680b1069d 0x153c472843d16b6))) (q (q (w 0xfe400987e1145e 0x173a046c3270dfa 0xc1638d852b1722 0xddc13d88af124d) (w 0x28341a48313040a 0x27a44e883050d66 0xc1600987d90fb6 0x14ac04c8a7f0e39)) (q (w 0x2660cc83650362 0x16ac087859b0a59 0x278406e8047026e 0x1f143e589d10ed2) (w 0x4c35886f90132 0x6243534047864a 0x11c38c871b0cea 0xbdc0588377124e))))) (q (q (q (q (w 0xc1421f843d037a 0x150c274840f08ee 0x269c0368013111e 0x234c316843502fa) (w 0x173a023c90d0c66 0x16c415b409987fe 0x249c19281991436 0x10fc21e80b106ee)) (q (w 0x21643f08a2f0f9a 0x5f44d38099008e 0x10d4319862d11a6 0x26d44868013111e) (w 0x94a023c02b00e6 0xa2c1d340998c52 0x5840f982588313 0xd0c1a087f68333))) (q (q (w 0x440d281928363 0xb0c29183e90742 0x1b0c1148313059a 0x4603e81070dae) (w 0x6620c9c32f127d 0x7bc0b082310442 0x79c1fb80048453 0xb40448910800b)) (q (w 0x4c046892d117a 0x9bc092813684a7 0x1dcc2d5847f0952 0x12ac30e8d190572) (w 0x6741b6893a824b 0x794274812500ca 0x97409985150a86 0x12642998513119e)))) (q (q (q (w 0x32449182630112 0x4c1d5888712d2 0x496023802b0a0e 0x216466c81550a09) (w 0x79412984f11096 0x144c017825d06da 0x1a9a0cec2630112 0x116c0e183e90626)) (q (w 0x94e274806d0716 0xbc1d7836d1179 0x67412988c11176 0x2174017c3ab09d2) (w 0xac1d5854304a6 0x6760928633008e 0xc9444483e90d15 0xbc044828309da))) (q (q (w 0xeac28a887f1196 0x11c0928633033a 0x94c4aa402f8056 0x22fc28a894d0a86) (w 0xbc4a883ab0c66 0x22613580a6805f 0x1c7a092c079014d 0x1b43b982130ae6)) (q (w 0x23c4d185cb08c2 0x17142a1804b0ad2 0x71c0e4859b043a 0x51c1d4419d8166) (w 0x1f416441c78096 0x52464c87e30526 0x9d2129c04b0296 0x4fc09e85210c62))))))) (q (q (q (q (q (q (w 0x150c4cc89a30dbe 0x233c14e8d2b0a8a 0x622135c1c506f6 0x71a0c4c1c9048e) (w 0x34b20e3c1c90472 0x10f40cb84e902c2 0xfcc06685450c62 0x25a444383b9075e)) (q (w 0x1aaa13ac92304df 0x99403884e902c2 0x8e404442b7832e 0xdb412582591932) (w 0x65c0e4816103de 0x62431885450113 0x9d449d833507be 0x10d404d89b5001e))) (q (q (w 0x92c1bd88ce8497 0xaf42e3424b86e6 0x9ac21f42758126 0x24ec1dc83f3019a) (w 0x221c19c807f04ea 0x248c36f89b512d2 0xa74695813f06e6 0x1d4c3f1407f8496)) (q (w 0x34ac31d813f00fe 0x1fe12586df053a 0x15fc0ad884b1569 0x25a444386f70c62) (w 0x150c17340cd9246 0x21405784bd1346 0x1b7c038852106da 0x3643f18103013e)))) (q (q (q (w 0x33449d810b07be 0x233c1b9807f07a2 0x1fe12589b50a0e 0x27e03f82270495) (w 0x221c1b883af1245 0x1fc13289b512d2 0x233c175809f1276 0x248a03fc37b086a)) (q (w 0x4cc004409f86ee 0x36631885dc815f 0x1f8a085c3f712a1 0x204096413f80fa) (w 0x1c1464c424b850e 0xc7c42f426b8e0e 0x1fc1bc895084eb 0xb361ba892280ff))) (q (q (w 0x268a0fcc1f90b19 0xd0415542eb824e 0x191432185e885ef 0x41c09487e2860b) (w 0x444096814b0292 0x126c1a5430780f2 0x4b409c80dd071e 0xd411880790222)) (q (w 0x24241df86f7064e 0xc261f889b500fe 0x26d403f800b1211 0xc56157844a861f) (w 0x6ba187c30f12a1 0xc3c4cc83178c3a 0x1cba187c95103c2 0x36c467831109d6))))) (q (q (q (q (w 0x7d4053892300f2 0x3a44da8239048e 0x26c007807f1212 0x9bc4da4311886a) (w 0x9be21a809b001e 0x29c03c856310f9 0x248c115822f0633 0x3a4188893b04de)) (q (w 0x802115c4350136 0x1f8c1d2807d028e 0xa6464c85730526 0x4fa03ec04b052e) (w 0x12c0c7812d0292 0x34407c87e2827f 0x155c06d892281a3 0xa6403e8c99119e))) (q (q (w 0x172c068813f052e 0x1fc484804b0392 0x98203ec0e9136a 0xa64120854105d6) (w 0x7fc12a831881f3 0x744074825904c2 0x1f449d826f1246 0x3c21a809b0456)) (q (w 0x7ec2b242eb861e 0xf9c24085a904aa 0x74407c82eb0482 0x1f449d826f1246) (w 0x10d4007809b0456 0x4fa007c30f01d2 0x3341d7407d8556 0x25a4443835d019b)))) (q (q (q (w 0x1f449d85070026 0x187468c85c31382 0x242418780e9001e 0x63207cc9b500fe) (w 0x29c03c80bf1666 0x6e40748067045e 0x10f45ad8210817f 0x1f842a780f7087e)) (q (w 0x9fc42c82cf05de 0x3e449180bf19b2 0x10d444383f10372 0x166c0a0858d0026) (w 0x24ec37b83270b4e 0x34642e189c100fa 0xc3c074800f0c3a 0x2fe4da807f1212))) (q (q (w 0x32640e881fd04b1 0x9b4285418d80ce 0x2d6c1c680b105a2 0x153c21f843d0692) (w 0x336442c87e1145e 0x3e4491818d07f2 0x24ec19386f7017e 0x27042cd84b700fa)) (q (w 0xae42d3858d0b86 0x3a4007861d1a32 0x26d4443830f0026 0x442007c07f1212) (w 0xd41c48307073e 0x2c6085800e80fb 0x4fc07a81070fc5 0x3c04d8748817f)))))) (q (q (q (q (q (w 0x3a07cc0b1086a 0x46c09b400f8e92 0x1dcc12d847f08aa 0x233c03880f70012) (w 0x3c064892306ee 0x187468c82b90282 0x4c07480f90a0e 0x26d44b488870162)) (q (w 0x1514007c07f1212 0x34409f40b19332 0x34601a85cb03b2 0x15b464c814700d5) (w 0x112c035c1a5050e 0x254401a81d901a2 0x1ac05f40d18162 0x2c44a880350896))) (q (q (w 0x20d402282c280d7 0x5d40b981710fc6 0xa2c0c483a50686 0x7740e6856d014e) (w 0x72410785cb00d6 0x1160588951006a 0x62c2a18a7b0149 0x1e42b481a503e2)) (q (w 0x81c11883091246 0xdf44678d1907e2 0x1fc484893b006a 0x3c4da80b112a2) (w 0x1144a88035062a 0xb0a022c95103b2 0x5cc0b888350cee 0x6241d2834302ea)))) (q (q (q (w 0x1ae0e485cb0516 0x1164a881f30089 0x1f431881a5036d 0x150c4d180b112a2) (w 0x34203ec045001e 0x92c467807d04d6 0x2c401a8d1906fa 0x504057407d92a2)) (q (w 0xc2a186310ad2 0x25a444383751246 0x26d4484837d119e 0x25440078d1900fe) (w 0x1f449d80450162 0x6fc2b387e280fb 0x25440ec807c814b 0x94c03c810880fb))) (q (q (w 0xa4c1f481290592 0xabc01a8c990e0a 0x2bc0d282a8815f 0x2c44a880350496) (w 0xf9c04082c881a3 0xa3c1558707015e 0x3d408387e30682 0x254401a82af01a2)) (q (w 0x29411f40af8162 0xe940a5814902e6 0x7740e680a70516 0x1fc05784470892) (w 0x1f603e8951006a 0x25a444380030599 0x2964da807f1212 0xe3c2df878d1771))))) (q (q (q (q (w 0xefc19386f1080e 0xd40c78139059a 0x2942b4807f1212 0x2544022807d1276) (w 0x2c468c89b5001e 0x155a022c95103b2 0x5fc100407d83ea 0x15cc1d287e3028e)) (q (w 0x29664c82930096 0x8e412381250591 0xdfc18980a507d2 0x326403e8293086a) (w 0x2fc0d28d190496 0x3c01c81c905ee 0x1f6025804500fe 0x29c123830b00d5))) (q (q (w 0x12c03e81d70396 0x1ae022800f0072 0x18c403883af013d 0x32642a189a30a2a) (w 0xe44b48887034a 0x1ac49d8045001e 0x334491407d936a 0x4c4da8969110e)) (q (w 0x1f2052c07f1212 0x1140078039050e 0x2a745d7851c80fb 0x150c4d184fb0246) (w 0x346428380a500fa 0x24ec022800f0072 0x18c412e40af80d6 0xddc2e188cf06de)))) (q (q (q (w 0x74403e8d190262 0x1ac49d80a5045e 0x29c00780390a0e 0x11405781d70396) (w 0x1f600980c880d7 0x13ec54e8133119d 0x248c2a189a306ee 0x1ac010854500fa)) (q (w 0x3c4da8969110e 0x1fc48480450026 0x1162a28998801f 0x268c093819700bd) (w 0x266402280e90a82 0x17e30e86a0808b 0x744d182b50d5d 0x1edc4f485430c62))) (q (q (w 0x1fc48489b50256 0x3c02f8599003b 0x18743a481ae80bf 0x5e2035c04501d2) (w 0x27643ee88471786 0xfec13d8205155a 0x43c09088330ea2 0x1bc192896b026e)) (q (w 0x291c2e240af87aa 0x136c23e808f0e26 0x1d4435282b10ca6 0x14c619893a8163) (w 0x1c4c1f7884b0fc2 0x15a4143818302ea 0x3c1ea8969110e 0x2fe03f8909136a)))))))) (q (q (q (q (q (q (q (w 0x1f8c49d81490739 0xbd412182510076 0x11f43d086a70c92 0x346428e85c30ee6) (w 0x205c4f986708077 0x136c12685c50d36 0x5d405f86530d4e 0x80c01d85690306)) (q (w 0x29142cd82130162 0x76c1ea806f0a72 0x7fc3a881bd09f6 0x2bc0e581d7014e) (w 0x1fc4848d1900da 0x26d444385431346 0x3c02f895112d2 0x268c03680af0262))) (q (q (w 0x1ac0008543119e 0x11468c805f12a2 0x26d40078969110e 0xee03f89091246) (w 0x2a8c1fb856901b1 0xf544678b130002 0x24244918325136a 0x141c03e404580fe)) (q (w 0x25a444389510136 0x17e03f8909136a 0x3c022807d86fa 0x2662058c03b1246) (w 0x2c4c5518571003a 0xc944da83d5119e 0x2c403e807f1212 0xee00789230076)))) (q (q (q (w 0x268a03ec54500d5 0x2c631885430cf6 0x2664467806b0076 0xddc01d406b80fa) (w 0x7a035c06b00fb 0x24ec074807109d2 0x254404d87ef0c3a 0x26d400783d512d2)) (q (w 0x1ac01d807f1212 0xc5c0b1400f919e 0x1fc48483f703c2 0x3e035800f136a) (w 0x26a00fc6310cf5 0x233c035803b0162 0xdd401d400f801e 0x222007c07d001e))) (q (q (w 0x24ec03882b70616 0x248c00080db014a 0x233c03f8909136a 0xbf42b1400192a2) (w 0x1b3407b403b8616 0x16340f282e302a2 0x13a40b08187004e 0x43a48071056e)) (q (w 0x3262000c8cf136a 0x160c02c84ad03c6 0x1ae27486a1000a 0x13a40c380270b79) (w 0x36c035899880e3 0x26d403f89091246 0x6ba035c001119e 0xdd4035407d895a))))) (q (q (q (q (w 0xb6413340018002 0x34bc4d186ef024e 0x24244da800f0a82 0xa7c0d6406b80fe) (w 0x226274816103d6 0x49c06980270b25 0x1184120808900ae 0x1b420784e90716)) (q (w 0x26d4000806b1332 0x2013c9230e92 0x182a000c02706ee 0x364013c4e90b06) (w 0x36c4cc83f7055e 0x26d403f8909119e 0xdf4000892300be 0x1ae000892300be))) (q (q (w 0xdf403580450001 0x116491800100be 0x74c0f2856304f9 0x25c38b859b0b56) (w 0x15bc274865300ca 0x21646348b1902aa 0x26c31884851096 0xf5c4b4888712a2)) (q (w 0x1bc403f8909001e 0x112000c9b50002 0x6467800106ea 0x600083770089) (w 0x242446780631245 0xe400f807f12a2 0x233c4a885431346 0x310c114401f8002)))) (q (q (q (w 0x18c4022c1f310be 0x266416b801d055e 0x7c46780010a8a 0x2200ec01f059a) (w 0x268c0db86af00b6 0x150c31889990266 0x4467801d0a8a 0x72412382a28013)) (q (w 0x9ec0f6822c803b 0x7e13282050432 0x14c408e87470fc5 0x7fc0ac800704ee) (w 0x7b404e80a3048e 0x81410c801f04f6 0x24ec0e4806d04ca 0x13bc0ed83130c7a))) (q (q (w 0x26d449185431346 0xe4004888712d2 0x37c06e89510002 0x1fc484800f01c6) (w 0x1c09082a0803f 0xfc4054819d146e 0x211c52884dd086e 0x1efc4ec88190fba)) (q (w 0x25a401c800904ca 0x18f449d81c9110e 0x150c4d181db001e 0x1fc4848951136a) (w 0x7c056405b8002 0x24244da805b04be 0x248c4a8807f001e 0xc343208538803f)))))) (q (q (q (q (q (w 0x45c121827b0262 0x81410481b50ede 0xc0421b405b864a 0x1f7442387fd14a2) (w 0x38c02d80ae80c7 0x97c05680dd01be 0x76c27d806313b2 0x7c2a1806f1346)) (q (w 0x1b413283d71246 0x25a44da800f0012 0x25440008039110e 0x241bb807f1212) (w 0x3e1be80088003 0x17c04f40018002 0x600780010012 0x261798239014d))) (q (q (w 0x71c0c481250259 0x7e3198000801f 0xa9202dc22f04ad 0x17e0fe82550a4a) (w 0x16e10d81ff00b5 0xb9a031c5411209 0x49c02d4065895a 0x1aaa02dc5411196)) (q (w 0x58427483030ac6 0x1ae00081970c5a 0x4035801f05fd 0x99c004826080d7) (w 0x2609381db0392 0x13a40b083030561 0x71c0c480a680df 0x18b4037407f8096)))) (q (q (q (w 0x1ae000806b032e 0x7e2037c19700dd 0x22627582dd024e 0xabc31882d70089) (w 0x2f445c409780d6 0x1ac21a80971192 0x8cc0448230812f 0x6ba044c1e70492)) (q (w 0x1f40338b0d00be 0x44a02fc06b0492 0x17c12b85a703fa 0x79c157808900fa) (w 0x1ac1248097003e 0x46ad806b06f2 0x18b40b0807080bf 0x19e03580010492))) (q (q (w 0x1ac00082d30d41 0x1a8202fc05f00ce 0x7fc15d40678ad2 0x92417481ae80e3) (w 0x1f403881e880fb 0x20a02fc06b00be 0x1c602f806b8a8a 0x1f60538c910189)) (q (w 0x4f203fc1d700fd 0x55a044c29d0206 0x10cc2f480850e8e 0x1c4316816119e6) (w 0x21602f801f0002 0x22f419a809302d9 0xa1c0d28b0d075e 0x1b7c42e88c10112))))) (q (q (q (q (w 0x22606183731176 0x17a2007c07f001d 0x5f44a6407f82c2 0x26e2a1862d012f) (w 0x276042805f0002 0x12c68c85c3001d 0x28e2cd821c813f 0x6c201bc439006d)) (q (w 0x23dc025800f0022 0xf44389400f9a32 0x25413d40118aea 0x31c19882430322) (w 0x2560f781610d02 0x3ac052c4ef12c1 0x81410b820b012a 0x1344f080ad0a86))) (q (q (w 0x210442589e9145e 0x2561ae80130a0e 0x2a60d4845b011d 0x27c0a0807f126d) (w 0x1fe2b48d190a86 0xc4c04a8ab50e26 0xddc276409f8026 0x1a3204fc09f015f)) (q (w 0xe54249880d006e 0x2940ad807f006f 0x1f740268b9d0a86 0x1efc4ec89e91032) (w 0x2540568bc30f6e 0x4c283835d064a 0x1a9c26d86590caa 0xc4c0b0809f0ca6)))) (q (q (q (w 0x18b404f85f5015e 0x6941b6890080ff 0xebc00788f7050e 0x1fc432815f11f6) (w 0x3e316826506f6 0xf0400380b30145 0x20640268a5107e2 0x212405289e90fc2)) (q (w 0x442a188411096 0x5840f782650356 0x18f41ab81c906ba 0x2f0c052803680ff) (w 0x211c2a1804d173a 0x27644f488190fba 0x2b426d87b70f7e 0x195432c85f50d4e))) (q (q (w 0xd74192807f0ca6 0xf442ba862d02c2 0x2e2c1104037815e 0x5bc2cd80dd000e) (w 0x7bc05980ab043a 0x1e1e881c50aea 0x1fe432822710d9 0xfc416a80070a15)) (q (w 0x20645288b9d000f 0x212c42487e106be 0x461e881ab0022 0x5bc0b580cb0289) (w 0x2e7422284370156 0x15d43f0835f14a2 0xf445e1863d038a 0x2e741fe8a4e812b))))))) (q (q (q (q (q (q (w 0x207410e85a3034e 0xe543be880d012a 0xf445e18a8f06a6 0x111204ac5750a86) (w 0x20645288b9d000e 0x212c42487e106be 0x136c2a180a5012a 0x194c32a86590d4e)) (q (w 0x99431e807f0022 0xf440e281610626 0xc4c00780370c3e 0x17c00080390c5a) (w 0x3002003c09d010a 0x1c038862d09de 0x1e042805f0002 0xa32007c3430125))) (q (q (w 0x2a45cd401186ee 0x2bc32d8215064a 0x18b40be8c00806f 0xdec01c8011006e) (w 0x402f8007013a 0x18b40004007810a 0x8cc2a88044806f 0xdc0b081ef0332)) (q (w 0xc6c6794071800e 0x1b340b080450bd2 0x1c01b805f00e2 0xdd419284ec800f) (w 0x1a02fc5751736 0x15840c74007803e 0x11c4aa4071834a 0xdf4469407f800e)))) (q (q (q (w 0x174a049c07f010b 0x24a038c1b700e2 0x14440d14093803e 0x28bc0e183510062) (w 0x211c27c88951096 0x8541ea8007152e 0x2ab428c80010cb6 0xf5454b884b145e)) (q (w 0x40038633042a 0x355c14640318126 0x43198580812b 0xc60188095812a) (w 0xfdc350819f0c05 0x18e42748377051a 0x20a04ec0010c5a 0x151402f837705f6))) (q (q (w 0x212c5178aad09da 0x410a8007052a 0x17e04a80310126 0x256256858300d1) (w 0x116c04180dd0a3a 0x8540e180e706a2 0x2a5c4258a2f0c66 0x4316802f07a6)) (q (w 0xdf445d409f800e 0x28bc556809f06ea 0x24c54b86331096 0x410a805f000e) (w 0x17c04e803107a6 0xd7436180fc8063 0x1ce039803080bf 0x1e5c1ff85c115c1))))) (q (q (q (q (w 0x18cc42088bb1482 0xdcc1bd81cf17da 0x1cc01880070002 0x1022049c03106f2) (w 0x2760038001140a 0xdec04e86330121 0x24c03983790002 0xba435040738062)) (q (w 0x2761bd80308127 0xbfa024c0490b55 0x4039809d0c66 0x2412018c03106f2) (w 0x9cc29a407389de 0x23241be8082813b 0x234a051c545013f 0x1c02389550126))) (q (q (w 0x106c14582f48127 0x24ac3a7866e8153 0x7dc0f28af700fa 0x170c4e0847b029e) (w 0x114c558858306b2 0xbc2168a4115e6 0xdc07280c1029a 0x244c47c832500f6)) (q (w 0xdec00383130002 0x11a423084e90062 0x1f203dc06d0716 0x11ec0f28af70cde) (w 0x160c1ac87070e9e 0xdb40d881191202 0x23ec43283af11ee 0x3c423084e902be)))) (q (q (q (w 0xdec31680c108a6 0x1c1be837700f6 0xc418980010126 0x2ae036838b08d2) (w 0x1584070866f06ad 0x16ac03e80790b36 0x53c0f28af7014e 0xd642e189c108f6)) (q (w 0x4c01783ef0b06 0x30422980f10156 0x1184234807b0c5a 0x13a4036840f0716) (w 0x4189837d06ee 0x1e60498031000e 0x431680270b79 0xfdc01882af09d2))) (q (q (w 0x17aa013c079117e 0x4003808d07f2 0x794520804880f7 0x1a9c24a841d0f6e) (w 0x15bc2be86530bea 0x1bc458c81770ff6 0x126000862d000e 0x1f620e825d0151)) (q (w 0xab40ae81810f91 0xb840b4840307ce 0x7942d5859b0e36 0x13a400386f10062) (w 0x28bc000862d086a 0xb403e88ba811b 0x21044258a41011a 0x18b446080310092)))))) (q (q (q (q (q (w 0x13a403d88bd0002 0x1e82024c85d000e 0xae4074804b0552 0x1ec45e80491a32) (w 0x13a4049885d0062 0x18b40178095196e 0x10d403c88b90002 0x22f2024c027000e)) (q (w 0x38415f82b3074a 0x166c0dc81b3172a 0x16ac3d080690d3e 0x158c0e98181035e) (w 0x18b401780950092 0x1c00088b9196e 0x10d427480930062 0xdb2017c079004e))) (q (q (w 0xebc03288bd0c5a 0x30c0818091027a 0x230442e8027005e 0xc4000809300f2) (w 0x34bc2704027803e 0x23e44aa802f8de2 0xac041801f0f4e 0x214024c007004e)) (q (w 0xc40058a5c80cb 0x18cc024806503ce 0x19602483790002 0x9c464837d0091) (w 0x126000863300ca 0x1c013802b0f4d 0xc4005858080cb 0x2e042804903c2)))) (q (q (q (w 0x1c013802b12aa 0x2a24074817a80d3 0x23e445f80490062 0x194013802b0016) (w 0x4319800700d2 0x43198027013e 0x2a013c5450017 0x1c400340498146)) (q (w 0x76401a8d190016 0xdf446540358062 0x2c2a18049006a 0x257201ac037003e) (w 0x2c2a18027014a 0xdec2a18072806f 0xd400580270106 0x22fc04488b88093))) (q (q (w 0x9c01a80830062 0x12601a807f0092 0xffc05687850335 0x1940be891e80cb) (w 0x1a2c33a8543012e 0x1c00582830062 0x1a24465406580fe 0x22ec1ff80ad0a86)) (q (w 0x1c2fa8065117e 0x1fc00086530016 0x2ba032c0350092 0x212c4f4804d005a) (w 0x1c0098c691082 0x2c000809b0016 0x19401a804900fe 0x31a4016884a809b))))) (q (q (q (q (w 0x22fc45d885d0026 0x1c0328049009a 0x4319803500fe 0xbea016c0010c5a) (w 0xd740058001015e 0xb401380350106 0xdec00f88c0804f 0xc94057401f804e)) (q (w 0x4c31981651182 0x250c023801f11f6 0xd4013844f08a2 0x7e00580070002) (w 0x2c003805f019d 0x431984fe804f 0x18cc3d388f8805b 0x9a016c001005a))) (q (q (w 0x39445e89e91482 0x232c2ba83d70006 0x41be88d310ba 0x2c2a1801f0062) (w 0xa013c325000e 0x1c4d3887f0aea 0xe00f800b0062 0x13bc31580e511a5)) (q (w 0x101c00184fb04f2 0xec411e83570dfa 0x7c0188001004e 0xc94003800b0a86) (w 0x2c27680010c5a 0xe0008633005a 0x18cc45f862d02f9 0xc2a1894d0002)))) (q (q (q (w 0x9e1ba80038016 0xdcc47c83770049 0x431680270006 0x431980a28007) (w 0x2a001c0030016 0x1c023801f140a 0x7c276800a803f 0x7c1bb82fa803f)) (q (w 0x2c00380010056 0x1c01b8002800f 0x431988c10c5a 0x1312000c0070006) (w 0xe00081b7034a 0x5840f982750451 0x1e00080a1009e 0x2005c1950001))) (q (q (w 0x1dc000401f8c4e 0x150c0018904804f 0x210452086228007 0x13ec00183d915a6) (w 0x1bc40508543120a 0x1c00f800b0002 0xc146801e8007 0xae30d80008007)) (q (w 0xc016c5d70001 0xc016890c8007 0x1b6c27e813a8007 0x2a840ca40318002) (w 0x1fe40dd40358002 0x436d8467023e 0xe01a8002806f 0x201ac6db0001))))))))) (q (q (q (q (q (q (q (w 0x118c000404788ce 0x13636e80008093 0x202fc2690001 0x1014000406585be) (w 0x1c6335800080d3 0x2039c46b0001 0x87c0004077844a 0x1ee303800080f3)) (q (w 0x203ec2910001 0x1314000407f983e 0x2263ab8000810b 0x2046cc2d0001) (w 0xcfc00040918c4a 0x25626980008127 0x204bc0b90001 0x1304000409b8512))) (q (q (w 0x28e22e8000813f 0x2045c08b0001 0xd5400040a58bbe 0x2860508000814f) (w 0x2054ca870001 0x35400040ab8502 0x2be3fc8000815b 0x2058c2850001)) (q (w 0x3400040b38e6e 0x1460288000801b 0x205cc6fb0001 0x70400040bf82a6) (w 0x31608f80008183 0x2063c5f30001 0x45400040c98bee 0x33611180008197)))) (q (q (q (w 0x2067c2350001 0x3ec00040d184e2 0x35611b800081a7 0x206cc3610001) (w 0x68400040db9882 0x38619b800081bf 0x2027c04f0001 0x91400040998132)) (q (w 0xe01680028003 0x322016c03500f5 0x194c062407b8e0e 0x2ab44ec884702ee) (w 0x7c1ea80a7040a 0x38c276800a81c7 0xbb404240e38006 0x38c0058543134e))) (q (q (w 0x3414d80b8810b 0x2e614d80c6801b 0x17c2063c3750109 0x2e410280b70062) (w 0x19ec053808f015e 0xd141318035008e 0xc050804f004e 0x13c00640b78016)) (q (w 0xc4006c0350142 0x2dc46987ef127e 0xc1a28027004a 0x21413180c7003e) (w 0x22425340318142 0xd427e814300f6 0x1c4c500893280f7 0x29c0478653040a))))) (q (q (q (q (w 0x1a042c047018a 0x1ec00640078062 0xd140f780a1004e 0x138c0428003001b) (w 0x9c469407b8006 0xc94006819314e6 0xc03d892712aa 0x1e00f8031000e)) (q (w 0x2a006c0410475 0x3401b4007800e 0x13c24c8221014e 0x9c0f780a102c2) (w 0x1c00f8003068a 0x19f404f40038062 0x1e13c80a10866 0xbc40908c910051))) (q (q (w 0x17a421980a3089a 0xc61285010142 0x1c360809c801b 0x3413c80990866) (w 0xc14038881a800f 0x3400380030a8a 0x1aa003c003184a 0xc7c114400d8006)) (q (w 0x5840f980450126 0xa60248068803f 0x1e0068007003d 0x1642ee403181fe) (w 0xc6003803107ee 0x103c189844304f5 0x34c02f806d09d2 0x4c0104037851a)))) (q (q (q (w 0x4c04c80328027 0xc0038031006e 0xde003806f0063 0x1ab2020ccab0041) (w 0xfdc27482af00be 0x2402024c007008b 0x67c028806b8532 0x1c1fb86a109d2)) (q (w 0x8340338aa280df 0xf5448e88c9064a 0x19e21a8003017a 0x1a8427480510921) (w 0x124037806707ee 0x1aa024c037000e 0x2cc0314067852e 0x1be001808300d7))) (q (q (w 0x1bc038c0130049 0xdc00180070092 0x65c02f8186806f 0x7e00f828d02c2) (w 0x65c0d78019030d 0x1c01b80e902c2 0xc0ef848e8033 0x240a01bc019121a)) (q (w 0x1c01b800300d6 0x16f200fc007003e 0x23241068aa30ad2 0x1141fb83251a5e) (w 0x13a400983d7004a 0x16f201bc0030de2 0x13a401b891d0046 0xc009802507ee)))))) (q (q (q (q (q (w 0x267405989e68047 0x1c01880230006 0x59a00cc01f0032 0x65c274809300a2) (w 0x6400fc0a102c2 0x8e1bd8019800e 0xc04183f70029 0x3cc17c4015868a)) (q (w 0xae01580188063 0x193c01080cb0ffd 0x3841ad83350672 0x253201bc04d0006) (w 0x84022c5410166 0xc69580370762 0x64011801506f2 0x8201bc02b000e))) (q (q (w 0x2944a64049879e 0xdc03b80490a82 0xc00a83790056 0x560118019000e) (w 0x20a015c3790031 0x540ef802b008a 0x5601180070006 0x21c1d584eb0bc1)) (q (w 0x62c03f82990922 0x1d640a485bb0062 0x3a419a80e1015a 0x19417283b51a56) (w 0xde44aa80210762 0x1c00180a1002a 0x1e003801f0032 0x5603980d500d1)))) (q (q (q (w 0x18a00cc375000d 0xc041800d017e 0xddc00c800300e2 0x77c47c400d800e) (w 0xe400f4023921a 0xae00188f9003f 0x34015801f0049 0x1c001801906ee)) (q (w 0x4bc001c00706e6 0x34c1f38028800f 0x1a400a8452801b 0x66067805f011a) (w 0x17c00a80ab19d5 0xa6a00fc00306fa 0x13c04580af057a 0xd40238d1901a2))) (q (q (w 0xc318837d1192 0xa63188002804b 0xde42a28025003d 0xa5c3018c5e803f) (w 0x2c35084e907ee 0xc00f8631086a 0x961608002803f 0x7e1bc801f06fa)) (q (w 0x212c51787cf09d9 0x334016402b852a 0x18c445c87d50056 0xae00180f101ba) (w 0x30445e81c90191 0x13ec01a88b90faa 0x11c015863103b6 0x13ec04480d10162))))) (q (q (q (q (w 0xdd400180db01e2 0x1d4001402b86f2 0xae00f802b06fa 0x35c00180b10581) (w 0x2c4679402b8056 0xdf43c9402d8006 0xae014802b005a 0x2a016c04701bd)) (q (w 0x15442e640318056 0x13a41fb81d500b2 0x29a201ac02b0d42 0x13a458580050aaa) (w 0x15c015801f0d42 0x160188003006a 0x232a008c0111171 0x7e2a1802701b6))) (q (q (w 0x42013c0030c62 0x81404d4011800a 0x3c400080470152 0xb41ec80110202) (w 0x9c3188d190aea 0x40c00f40018006 0x234a000c0290002 0x18c400180010162)) (q (w 0x20a000c00b0006 0x1514005c001000a 0xfc05a827a8023 0x7e00180d300c2) (w 0x12ac02a806d01b1 0xca42d540278006 0x4dc1d885310042 0x6c02b81e500fa)))) (q (q (q (w 0x1b4006840f01b2 0x25c3538197004e 0x4400f845309d2 0x402f83130122) (w 0x52006c003000a 0x141bf401580be 0xddc674400d801a 0x14001800d003f)) (q (w 0xddc31887d4804f 0x3600a8003001a 0x1c1416580810035 0xa3c17b83b10e0e) (w 0x4c02080210046 0x560028001019a 0x65c02f803b0b99 0x9c00680150037))) (q (q (w 0xe2a006c05f0022 0xd3200ac06100e6 0x1b416d87c512d6 0xbc019805d01d2) (w 0x244c19288711286 0x4002800b04ca 0x164c0938056804f 0xc0cb84e9081e)) (q (w 0x1ffc03c80270057 0x142a2800d002a 0xa445f40278016 0xca44aa8027005b) (w 0x4002800d051a 0x1d4402c85cc804f 0xae0cb83030056 0xdfc018c0010026))))))) (q (q (q (q (q (w 0x3414680270072 0x7c013c001000a 0xaa00fc003000a 0x401c860d0042) (w 0x65c014805a806b 0x183401080350016 0x9c00f8039006b 0xb1a006c001001a)) (q (w 0x93c08682c5030a 0xc4c04881350086 0xc000805f01a6 0x1c5c3078a20803f) (w 0x1bc458c859b0a12 0x3a4274802b0b56 0x27640868a41108e 0x138c4f080150f6e))) (q (q (w 0xca400680dd003e 0x244c192801112aa 0x14005800311f2 0x1467440158002) (w 0xddc00a80278006 0x1a00ac005005a 0x6a006c00d003e 0xe4006801f8026)) (q (w 0x86a006c001002a 0x49c0ed88bd003a 0x1f6c3e288cb00a6 0x2174460805d0a82) (w 0x840cb80291176 0xc416080010016 0x3400ec60d051a 0x1400180150072)))) (q (q (q (w 0xddc003400d8002 0x5401c801f001a 0xe400680350002 0x3492003c001002a) (w 0xcc07482a7023a 0x99447c8017005e 0xac000800b000a 0x144aa8011000e)) (q (w 0x63a006c005005a 0x3c07480ed00ce 0x104011804b0292 0x6c00280010026) (w 0x4003800d0072 0x3401c801d000f 0xe00080050006 0xe40018035000d))) (q (q (w 0x2a001c001001a 0x150400540078af6 0x3600080208017 0xb92002c0050c9d) (w 0x4024400f8002 0x4e1bd80028003 0x30c00c80ef0129 0x5600980030052)) (q (w 0x21a00bc013004d 0xa64305818b0176 0x13a40d785bb0292 0x2b400a80290faa) (w 0x34ac01e80e1066a 0x440cb80e90006 0x5c00980150002 0x269c08e8aba8003))))) (q (q (q (w 0x43ac81490016 0xcd401e80ad01c2 0x232a000c0031a56 0x4c00584e9020a) (w 0xa4006c00d032e 0x1400b801101d2 0x22000c0150002 0x2c465812705ba)) (q (w 0x5c0078011032e 0x1600980150002 0xfcc1de81bd13f1 0x22ec00288bd001a) (w 0x440038015079a 0xdcc0098001002e 0x4c01280030052 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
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
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h56 h58 h59 h60 h64 h76 h92 h100 h108 h120 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u52 := (R (R (R u60 (R (R (R Z3074 u28 28) u58 58) u59 59) 60) u64 64) u188 188)
  have u44 := (R (R (R u60 (R (R (R Z3075 u28 28) u58 58) u59 59) 60) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u116 := (R u52 Z2647 52)
  have good : Claims4 f s2481044 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3726,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u65 Z853 65),Z1562,(R Z2588 u116 116)⟩,⟨⟨Z293,Z3924,Z293,Z293⟩,Z1028,(R u100 Z1851 100),(R u120 Z2836 120)⟩,⟨⟨(R u76 Z481 76),Z4024,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1196,(R u121 Z2102 121),(R u121 Z3143 121)⟩,⟨⟨Z688,Z4118,Z688,Z688⟩,Z1447,Z2354,Z3454⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3778,(R u1 Z36 1),(R u1 Z36 1)⟩,Z895,Z1594,(R Z2641 u116 116)⟩,⟨⟨(R u71 Z327 71),Z3965,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1077,(R u101 Z1891 101),(R u120 Z2905 120)⟩,⟨⟨(R u76 Z526 76),Z4043,(R u76 Z526 76),(R u76 Z526 76)⟩,Z1229,(R Z2167 u108 108),Z3247⟩,⟨⟨(R u7 Z716 7),Z4140,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1490,Z2401,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R u65 Z69 65),(R u65 Z69 65)⟩,Z915,(R Z1630 u64 64),(R u37 Z2719 37)⟩,⟨⟨(R u71 Z368 71),Z3985,(R u71 Z368 71),(R u71 Z368 71)⟩,Z1121,(R u101 Z1938 101),(R u121 Z2933 121)⟩,⟨⟨(R Z620 u5 5),Z4064,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u121 Z1279 121),(R u60 (R u44 Z2226 44) 60),Z3319⟩,⟨Z768,Z1508,(R u44 Z2442 44),Z3570⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3901,(R u76 Z181 76),(R u76 Z181 76)⟩,Z966,(R u100 Z1749 100),(R Z2776 u56 56)⟩,⟨⟨Z450,Z4004,Z450,Z450⟩,(R u7 Z1149 7),(R u120 (R u100 Z2049 100) 120),(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z661,Z4087,Z661,Z661⟩,Z1358,(R u101 Z2317 101),Z3385⟩,⟨Z800,Z1532,(R u121 Z2516 121),Z3619⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3745,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z869,Z1568,Z2592⟩,⟨⟨(R Z298 u69 69),Z3928,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1049 u5 5),(R (R (R u100 Z1869 100) u108 108) u116 116),Z2843⟩,⟨⟨Z485,Z4028,Z485,Z485⟩,Z1210,(R u44 Z2118 44),Z3166⟩,⟨⟨Z698,Z4122,Z698,Z698⟩,Z1467,Z2366,Z3472⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3820,(R u1 Z41 1),(R u1 Z41 1)⟩,Z902,Z1600,(R Z2645 u116 116)⟩,⟨⟨Z334,Z3971,Z334,Z334⟩,Z1097,(R u101 Z1899 101),(R u120 Z2909 120)⟩,⟨⟨Z538,Z4049,Z538,Z538⟩,(R u57 Z1244 57),(R u44 Z2174 44),Z3259⟩,⟨⟨(R u71 Z733 71),Z4146,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1496,Z2411,Z3528⟩⟩,⟨⟨⟨Z88,Z3878,Z88,Z88⟩,Z932,Z1652,(R u101 Z2736 101)⟩,⟨⟨(R u1 Z389 1),Z3990,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1126,Z1957,(R u121 Z2937 121)⟩,⟨⟨Z631,Z4069,Z631,Z631⟩,(R (R Z1310 u28 28) u58 58),Z2276,Z3324⟩,⟨(R Z780 u12 12),Z1512,Z2464,Z3577⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3905,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u52 Z974 52),(R u100 Z1753 100),Z2786⟩,⟨⟨Z460,Z4009,Z460,Z460⟩,(R u71 Z1167 71),(R u120 (R u100 Z2054 100) 120),(R u121 Z3039 121)⟩,⟨⟨Z675,Z4091,Z675,Z675⟩,(R (R Z1366 u28 28) u59 59),Z2329,Z3397⟩,⟨Z804,Z1543,(R u121 Z2529 121),Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3754,(R u65 Z23 65),(R u65 Z23 65)⟩,Z879,Z1582,(R u52 Z2598 52)⟩,⟨⟨(R u7 Z312 7),(R Z3936 u126 126),(R u7 Z312 7),(R u7 Z312 7)⟩,Z1056,(R u37 Z1876 37),(R u120 Z2887 120)⟩,⟨⟨Z509,Z4034,Z509,Z509⟩,Z1220,(R u44 Z2132 44),(R Z3183 u58 58)⟩,⟨⟨Z702,Z4130,Z702,Z702⟩,Z1472,(R Z2376 u126 126),Z3501⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3830,(R u1 Z45 1),(R u1 Z45 1)⟩,Z906,Z1604,(R u60 (R u52 Z2656 52) 60)⟩,⟨⟨(R u7 Z342 7),Z3975,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1104,(R u37 Z1910 37),(R u57 Z2924 57)⟩,⟨⟨(R u92 (R u76 Z578 76) 92),Z4054,(R u92 (R u76 Z578 76) 92),(R u92 (R u76 Z578 76) 92)⟩,(R u57 Z1251 57),Z2214,Z3263⟩,⟨⟨(R u71 Z745 71),Z4152,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1500,Z2418,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3882,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z944,(R u37 (R u1 Z1678 1) 37),Z2748⟩,⟨⟨(R u65 Z418 65),Z3994,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u7 Z1132 7),(R u37 (R u7 Z1974 7) 37),(R u121 Z2941 121)⟩,⟨⟨Z641,Z4073,Z641,Z641⟩,(R (R Z1314 u28 28) u58 58),(R u37 Z2294 37),Z3331⟩,⟨(R u76 Z790 76),Z1516,(R Z2482 u108 108),Z3591⟩⟩,⟨⟨⟨Z264,Z3909,Z264,Z264⟩,(R u92 Z998 92),Z1757,Z2798⟩,⟨⟨(R u76 Z470 76),(R Z4015 u126 126),(R u76 Z470 76),(R u76 Z470 76)⟩,(R u71 Z1174 71),Z2064,(R u57 Z3106 57)⟩,⟨⟨Z679,(R Z4099 u126 126),Z679,Z679⟩,(R u92 Z1422 92),Z2341,Z3425⟩,⟨(R u1 Z817 1),Z1553,(R u52 Z2545 52),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3762,(R u65 Z32 65),(R u65 Z32 65)⟩,Z887,Z1589,Z2636⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3961,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1067,(R u37 Z1885 37),(R u120 Z2894 120)⟩,⟨⟨(R u76 Z520 76),Z4039,(R u76 Z520 76),(R u76 Z520 76)⟩,(R u120 Z1224 120),Z2161,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u7 Z707 7),Z4134,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1479,(R Z2381 u126 126),Z3509⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,Z910,Z1614,(R u37 Z2706 37)⟩,⟨⟨(R u71 Z362 71),Z3981,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1109,(R u101 Z1933 101),(R (R (R u57 Z2929 57) u58 58) u59 59)⟩,⟨⟨Z599,Z4058,Z599,Z599⟩,(R u121 Z1271 121),(R Z2219 u108 108),(R u120 Z3310 120)⟩,⟨⟨(R u71 Z751 71),(R Z4160 u126 126),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1504,Z2432,Z3564⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,Z956,(R u101 (R u65 Z1704 65) 101),Z2770⟩,⟨⟨(R u65 Z428 65),Z4000,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u7 Z1141 7),(R u101 (R u71 Z2000 71) 101),(R u121 Z2945 121)⟩,⟨⟨Z652,Z4083,Z652,Z652⟩,(R u92 Z1328 92),(R u101 Z2310 101),Z3339⟩,⟨(R u76 Z796 76),Z1520,(R Z2486 u108 108),Z3614⟩⟩,⟨⟨⟨Z287,Z3920,Z287,Z287⟩,(R u92 Z1007 92),(R u100 Z1799 100),Z2824⟩,⟨⟨(R u76 Z477 76),Z4019,(R u76 Z477 76),(R u76 Z477 76)⟩,Z1184,Z2086,(R u57 Z3116 57)⟩,⟨⟨Z684,Z4114,Z684,Z684⟩,(R u92 (R u76 Z1432 76) 92),Z2347,Z3445⟩,⟨(R u65 Z843 65),Z1557,(R Z2566 u58 58),Z3710⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,(R u1 Z5 1),(R u1 Z5 1)⟩,Z859,Z1563,(R Z2589 u116 116)⟩,⟨⟨(R Z294 u69 69),Z3925,(R Z294 u69 69),(R Z294 u69 69)⟩,Z1032,(R (R (R u100 Z1865 100) u108 108) u116 116),(R u120 Z2837 120)⟩,⟨⟨(R u76 Z482 76),Z4025,(R u76 Z482 76),(R u76 Z482 76)⟩,Z1199,(R u121 Z2106 121),(R u121 Z3144 121)⟩,⟨⟨Z694,Z4119,Z694,Z694⟩,Z1450,Z2356,Z3456⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3780,(R u1 Z37 1),(R u1 Z37 1)⟩,Z897,Z1595,(R Z2642 u116 116)⟩,⟨⟨(R u71 Z330 71),Z3967,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1080,(R u101 Z1892 101),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u76 Z529 76),Z4044,(R u76 Z529 76),(R u76 Z529 76)⟩,Z1235,Z2168,Z3251⟩,⟨⟨(R u7 Z720 7),Z4141,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1493,Z2404,Z3522⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R u65 Z70 65),(R u65 Z70 65)⟩,Z917,(R (R Z1631 u28 28) u64 64),(R u101 Z2729 101)⟩,⟨⟨(R u71 Z370 71),Z3986,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1123,(R u101 Z1939 101),(R u121 Z2934 121)⟩,⟨⟨(R Z621 u5 5),Z4065,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u121 Z1280 121),(R u60 (R u44 Z2229 44) 60),Z3320⟩,⟨Z772,Z1509,(R u44 Z2448 44),Z3572⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3902,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,Z969,(R u100 Z1750 100),(R Z2777 u56 56)⟩,⟨⟨Z457,Z4006,Z457,Z457⟩,(R u71 Z1161 71),(R u100 Z2050 100),(R u121 Z3036 121)⟩,⟨⟨Z662,Z4088,Z662,Z662⟩,(R (R Z1363 u28 28) u59 59),(R u101 Z2320 101),Z3386⟩,⟨(R u76 Z801 76),Z1534,(R u121 Z2519 121),Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3746,(R u65 Z19 65),(R u65 Z19 65)⟩,Z873,Z1571,(R Z2593 u116 116)⟩,⟨⟨(R u7 Z304 7),Z3929,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1051,(R (R (R u100 Z1870 100) u108 108) u116 116),Z2845⟩,⟨⟨Z486,Z4029,Z486,Z486⟩,(R u120 Z1212 120),(R u44 Z2121 44),(R (R Z3179 u58 58) u64 64)⟩,⟨⟨Z699,Z4123,Z699,Z699⟩,Z1468,Z2368,Z3473⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3823,(R u1 Z42 1),(R u1 Z42 1)⟩,Z903,Z1601,Z2646⟩,⟨⟨(R u7 Z337 7),Z3972,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1098,(R u101 Z1901 101),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨Z545,Z4050,Z545,Z545⟩,(R u57 Z1245 57),(R u44 Z2177 44),Z3260⟩,⟨⟨(R u71 Z739 71),Z4147,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1497,Z2412,Z3530⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3879,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z935,Z1656,(R u101 Z2738 101)⟩,⟨⟨(R u1 Z392 1),Z3991,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1127,(R u37 (R u7 Z1962 7) 37),(R u121 Z2938 121)⟩,⟨⟨Z635,Z4070,Z635,Z635⟩,(R (R Z1311 u28 28) u58 58),(R u37 Z2278 37),Z3325⟩,⟨(R u76 Z785 76),Z1513,Z2471,Z3578⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3906,(R u100 Z186 100),(R u100 Z186 100)⟩,(R u52 Z977 52),(R u100 Z1754 100),(R u120 Z2791 120)⟩,⟨⟨(R Z462 u12 12),Z4010,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u71 Z1169 71),(R u100 Z2055 100),(R u121 Z3040 121)⟩,⟨⟨Z676,Z4092,Z676,Z676⟩,(R u92 Z1369 92),Z2332,Z3412⟩,⟨Z808,(R Z1549 u126 126),(R u121 Z2532 121),Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3756,(R u65 Z25 65),(R u65 Z25 65)⟩,Z881,Z1583,(R u52 Z2601 52)⟩,⟨⟨(R u7 Z314 7),Z3937,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1058,(R u37 Z1879 37),(R u120 Z2888 120)⟩,⟨⟨Z512,Z4035,Z512,Z512⟩,(R u120 Z1221 120),(R Z2142 u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z703,Z4131,Z703,Z703⟩,Z1474,(R Z2378 u126 126),Z3503⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3833,(R u65 Z62 65),(R u65 Z62 65)⟩,Z907,Z1605,(R u60 (R u52 Z2662 52) 60)⟩,⟨⟨(R u7 Z344 7),(R Z3978 u126 126),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1105,(R u37 Z1911 37),(R u57 Z2925 57)⟩,⟨⟨(R u92 (R u76 Z580 76) 92),Z4055,(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,(R u57 Z1253 57),Z2216,(R u120 Z3298 120)⟩,⟨⟨(R u71 Z746 71),Z4153,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1501,Z2420,Z3548⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3883,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z947,(R u101 (R u65 Z1692 65) 101),Z2753⟩,⟨⟨(R u65 Z421 65),(R Z3997 u126 126),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u7 Z1135 7),(R u101 (R u71 Z1988 71) 101),(R u121 Z2942 121)⟩,⟨⟨Z644,Z4074,Z644,Z644⟩,(R u92 Z1317 92),Z2299,Z3333⟩,⟨(R u76 Z791 76),Z1517,(R Z2483 u108 108),Z3593⟩⟩,⟨⟨⟨Z267,Z3910,Z267,Z267⟩,(R u92 Z1001 92),Z1758,(R Z2804 u126 126)⟩,⟨⟨Z472,Z4016,Z472,Z472⟩,(R u71 Z1175 71),(R u57 Z2067 57),(R u57 Z3110 57)⟩,⟨⟨Z680,(R Z4100 u126 126),Z680,Z680⟩,(R u92 (R u76 Z1423 76) 92),Z2343,Z3427⟩,⟨(R u1 Z823 1),Z1554,(R u52 Z2553 52),Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3763,(R u65 Z33 65),(R u65 Z33 65)⟩,Z891,Z1590,Z2637⟩,⟨⟨(R u71 Z320 71),Z3962,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1072 u69 69),(R u37 (R Z1888 u5 5) 37),(R u120 Z2895 120)⟩,⟨⟨(R u76 Z522 76),Z4040,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u120 Z1226 120),(R Z2164 u108 108),(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u7 Z710 7),Z4135,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1485,Z2382,Z3512⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,Z911,(R Z1627 u28 28),(R u37 Z2710 37)⟩,⟨⟨(R u71 Z363 71),Z3982,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1110,(R u101 Z1934 101),(R u121 Z2930 121)⟩,⟨⟨Z602,Z4059,Z602,Z602⟩,(R u121 Z1274 121),(R Z2220 u108 108),(R (R Z3313 u124 124) u126 126)⟩,⟨⟨Z754,Z4161,Z754,Z754⟩,Z1505,Z2434,Z3566⟩⟩,⟨⟨⟨Z153,Z3898,Z153,Z153⟩,Z958,Z1712,Z2771⟩,⟨⟨Z436,Z4001,Z436,Z436⟩,(R u7 Z1145 7),Z2011,(R u121 Z2980 121)⟩,⟨⟨Z656,Z4084,Z656,Z656⟩,Z1339,(R u101 Z2311 101),Z3341⟩,⟨(R u76 Z797 76),Z1528,(R Z2487 u108 108),Z3615⟩⟩,⟨⟨⟨Z288,Z3921,Z288,Z288⟩,(R Z1019 u116 116),Z1817,(R Z2829 u56 56)⟩,⟨⟨(R u76 Z478 76),Z4020,(R u76 Z478 76),(R u76 Z478 76)⟩,Z1187,(R u121 Z2093 121),(R u57 Z3117 57)⟩,⟨⟨Z685,Z4115,Z685,Z685⟩,(R u92 (R u76 Z1434 76) 92),Z2348,Z3446⟩,⟨(R u65 Z847 65),Z1558,Z2573,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3732,(R u1 Z6 1),(R u1 Z6 1)⟩,Z864,Z1564,(R Z2590 u116 116)⟩,⟨⟨(R Z295 u69 69),Z3926,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1044 u5 5),(R (R u100 Z1867 100) u116 116),(R u120 Z2839 120)⟩,⟨⟨Z483,Z4026,Z483,Z483⟩,(R Z1205 u56 56),(R u121 Z2109 121),(R u121 Z3149 121)⟩,⟨⟨Z695,Z4120,Z695,Z695⟩,Z1455,Z2359,Z3458⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3789,(R u1 Z38 1),(R u1 Z38 1)⟩,Z899,Z1597,(R Z2643 u116 116)⟩,⟨⟨(R u71 Z332 71),Z3969,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1083,(R u101 Z1895 101),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z531,Z4045,Z531,Z531⟩,(R u57 Z1239 57),(R Z2169 u108 108),Z3257⟩,⟨⟨(R u7 Z722 7),Z4142,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1494,Z2408,Z3524⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R u65 Z71 65),(R u65 Z71 65)⟩,Z922,(R (R Z1632 u28 28) u64 64),(R u101 Z2732 101)⟩,⟨⟨Z386,Z3988,Z386,Z386⟩,Z1124,(R u101 Z1940 101),(R u121 Z2935 121)⟩,⟨⟨(R Z625 u5 5),Z4066,(R Z625 u5 5),(R Z625 u5 5)⟩,Z1288,(R u60 (R u44 Z2235 44) 60),Z3321⟩,⟨Z774,Z1510,(R Z2459 u64 64),Z3574⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3903,(R u100 Z183 100),(R u100 Z183 100)⟩,Z970,(R u100 Z1751 100),(R u120 Z2780 120)⟩,⟨⟨Z458,Z4007,Z458,Z458⟩,(R u71 Z1163 71),Z2052,(R u121 Z3037 121)⟩,⟨⟨Z665,Z4089,Z665,Z665⟩,(R (R Z1364 u28 28) u59 59),(R u101 Z2322 101),Z3388⟩,⟨(R u76 Z802 76),Z1538,(R u121 Z2523 121),Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3752,(R u65 Z21 65),(R u65 Z21 65)⟩,Z875,Z1572,Z2594⟩,⟨⟨(R u7 Z305 7),Z3930,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1053,(R u37 Z1873 37),Z2850⟩,⟨⟨Z491,(R Z4032 u126 126),Z491,Z491⟩,(R u120 Z1215 120),(R u44 Z2128 44),(R (R Z3180 u58 58) u64 64)⟩,⟨⟨Z700,(R Z4128 u126 126),Z700,Z700⟩,Z1469,Z2370,Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3824,(R u1 Z43 1),(R u1 Z43 1)⟩,Z904,Z1602,(R u60 (R u52 Z2649 52) 60)⟩,⟨⟨(R u7 Z339 7),Z3973,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1102,(R u101 (R Z1904 u69 69) 101),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u76 Z574 76),Z4051,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u57 Z1248 57),(R Z2196 u59 59),Z3261⟩,⟨⟨(R u71 Z740 71),Z4148,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1498,Z2414,Z3534⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z938,(R u37 (R u1 Z1666 1) 37),(R u101 Z2740 101)⟩,⟨⟨(R u1 Z398 1),Z3992,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1128,(R u37 (R u7 Z1971 7) 37),(R u121 Z2939 121)⟩,⟨⟨Z637,Z4071,Z637,Z637⟩,(R (R Z1312 u28 28) u58 58),(R u37 Z2285 37),Z3327⟩,⟨Z787,Z1514,Z2475,Z3579⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z3907,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u52 Z983 52),Z1755,(R u120 Z2792 120)⟩,⟨⟨(R u76 Z467 76),Z4011,(R u76 Z467 76),(R u76 Z467 76)⟩,(R u71 Z1171 71),(R u120 (R u100 Z2056 100) 120),(R u121 Z3041 121)⟩,⟨⟨Z677,Z4093,Z677,Z677⟩,(R u92 Z1375 92),Z2335,Z3422⟩,⟨Z811,(R Z1550 u126 126),Z2541,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3757,(R u65 Z26 65),(R u65 Z26 65)⟩,Z882,Z1586,(R Z2620 u59 59)⟩,⟨⟨(R u7 Z315 7),Z3938,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1060,(R u37 Z1880 37),(R u120 Z2889 120)⟩,⟨⟨(R Z514 u12 12),Z4036,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1222,Z2148,Z3211⟩,⟨⟨Z704,Z4132,Z704,Z704⟩,Z1477,(R Z2379 u126 126),Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3835,(R u65 Z63 65),(R u65 Z63 65)⟩,Z908,Z1606,Z2700⟩,⟨⟨Z360,Z3979,Z360,Z360⟩,Z1107,(R u37 Z1913 37),(R u57 Z2927 57)⟩,⟨⟨(R u92 (R u76 Z586 76) 92),Z4056,(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,(R u121 Z1268 121),(R Z2217 u108 108),(R u120 Z3299 120)⟩,⟨⟨(R u71 Z748 71),(R Z4156 u126 126),(R u71 Z748 71),(R u71 Z748 71)⟩,Z1502,Z2427,Z3550⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3884,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z950,(R u101 (R u65 Z1698 65) 101),Z2758⟩,⟨⟨(R u65 Z422 65),Z3998,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u7 Z1137 7),(R u101 (R u71 Z1997 71) 101),(R u121 Z2943 121)⟩,⟨⟨(R Z647 u69 69),(R Z4077 u126 126),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u92 Z1325 92),(R u101 Z2304 101),Z3335⟩,⟨Z794,Z1518,(R Z2484 u108 108),Z3596⟩⟩,⟨⟨⟨Z284,Z3914,Z284,Z284⟩,Z1002,Z1763,Z2806⟩,⟨⟨Z473,Z4017,Z473,Z473⟩,Z1177,(R u57 Z2070 57),(R u57 Z3111 57)⟩,⟨⟨Z682,Z4101,Z682,Z682⟩,(R u92 (R u76 Z1426 76) 92),Z2345,Z3430⟩,⟨(R u1 Z827 1),Z1555,(R u52 Z2554 52),Z3699⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3764,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z892,Z1591,Z2639⟩,⟨⟨(R u71 Z321 71),Z3963,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1075 u69 69),(R u101 Z1889 101),(R u120 Z2899 120)⟩,⟨⟨(R u76 Z523 76),Z4041,(R u76 Z523 76),(R u76 Z523 76)⟩,(R u120 Z1227 120),(R Z2165 u108 108),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u7 Z713 7),(R Z4138 u126 126),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1487,Z2392,Z3515⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,(R u65 Z67 65),(R u65 Z67 65)⟩,Z913,(R (R Z1628 u28 28) u64 64),(R u37 Z2712 37)⟩,⟨⟨(R u71 Z366 71),Z3983,(R u71 Z366 71),(R u71 Z366 71)⟩,Z1112,(R u101 Z1936 101),(R u121 Z2931 121)⟩,⟨⟨Z605,Z4060,Z605,Z605⟩,(R u121 Z1276 121),(R Z2221 u108 108),Z3317⟩,⟨⟨Z758,(R Z4167 u126 126),Z758,Z758⟩,Z1506,Z2435,Z3568⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3899,(R u76 Z178 76),(R u76 Z178 76)⟩,Z961,Z1730,Z2773⟩,⟨⟨Z440,Z4002,Z440,Z440⟩,(R u7 Z1146 7),(R (R Z2032 u36 36) u56 56),(R u121 Z2981 121)⟩,⟨⟨Z657,Z4085,Z657,Z657⟩,Z1341,(R u101 Z2313 101),Z3382⟩,⟨Z798,Z1529,(R u57 Z2490 57),Z3616⟩⟩,⟨⟨⟨Z290,Z3922,Z290,Z290⟩,Z1023,(R u100 Z1845 100),(R u120 Z2833 120)⟩,⟨⟨(R u76 Z479 76),Z4021,(R u76 Z479 76),(R u76 Z479 76)⟩,Z1193,(R u121 Z2096 121),(R u57 Z3118 57)⟩,⟨⟨Z686,Z4116,Z686,Z686⟩,(R u92 (R u76 Z1437 76) 92),Z2349,Z3449⟩,⟨(R u65 Z849 65),Z1559,Z2584,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3733,(R u1 Z7 1),(R u1 Z7 1)⟩,Z866,Z1566,(R Z2591 u116 116)⟩,⟨⟨(R Z296 u69 69),Z3927,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1046 u5 5),(R (R (R u100 Z1868 100) u108 108) u116 116),(R u120 Z2841 120)⟩,⟨⟨Z484,Z4027,Z484,Z484⟩,Z1209,Z2117,(R u121 Z3150 121)⟩,⟨⟨Z696,Z4121,Z696,Z696⟩,Z1461,Z2362,Z3469⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3810,(R u1 Z39 1),(R u1 Z39 1)⟩,Z901,Z1598,(R Z2644 u116 116)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3970,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1089,(R u101 Z1898 101),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨Z535,(R Z4048 u126 126),Z535,Z535⟩,(R u57 Z1242 57),Z2170,Z3258⟩,⟨⟨(R u7 Z723 7),(R Z4145 u126 126),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1495,Z2409,Z3527⟩⟩,⟨⟨⟨Z87,Z3876,Z87,Z87⟩,Z926,Z1642,(R u101 Z2734 101)⟩,⟨⟨Z387,Z3989,Z387,Z387⟩,Z1125,(R u101 Z1941 101),(R u121 Z2936 121)⟩,⟨⟨Z628,Z4068,Z628,Z628⟩,(R Z1309 u28 28),(R u44 (R (R Z2245 u12 12) u36 36) 44),Z3322⟩,⟨Z778,Z1511,Z2463,Z3575⟩⟩,⟨⟨⟨(R u76 Z184 76),Z3904,(R u76 Z184 76),(R u76 Z184 76)⟩,Z971,(R u100 Z1752 100),(R u120 Z2783 120)⟩,⟨⟨Z459,Z4008,Z459,Z459⟩,(R u71 Z1165 71),(R u120 Z2053 120),(R u121 Z3038 121)⟩,⟨⟨Z673,Z4090,Z673,Z673⟩,(R (R Z1365 u28 28) u59 59),Z2325,Z3390⟩,⟨(R u76 Z803 76),Z1540,(R u121 Z2525 121),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3753,(R u65 Z22 65),(R u65 Z22 65)⟩,Z878,Z1581,(R u52 Z2595 52)⟩,⟨⟨(R u7 Z306 7),(R Z3935 u126 126),(R u7 Z306 7),(R u7 Z306 7)⟩,Z1054,(R u37 Z1875 37),Z2858⟩,⟨⟨Z493,Z4033,Z493,Z493⟩,(R u120 Z1217 120),(R u44 Z2130 44),(R (R Z3181 u58 58) u64 64)⟩,⟨⟨Z701,(R Z4129 u126 126),Z701,Z701⟩,Z1470,Z2373,Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3825,(R u1 Z44 1),(R u1 Z44 1)⟩,Z905,Z1603,(R u52 Z2651 52)⟩,⟨⟨(R u7 Z340 7),Z3974,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1103,Z1905,(R u57 Z2923 57)⟩,⟨⟨(R u92 (R u76 Z575 76) 92),Z4052,(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,(R u57 Z1250 57),Z2213,Z3262⟩,⟨⟨(R u71 Z742 71),(R Z4151 u126 126),(R u71 Z742 71),(R u71 Z742 71)⟩,Z1499,Z2415,Z3545⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z940,(R u37 (R u1 Z1677 1) 37),(R u101 Z2742 101)⟩,⟨⟨(R u65 Z415 65),Z3993,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1129,(R u37 (R u7 Z1973 7) 37),(R u121 Z2940 121)⟩,⟨⟨Z638,Z4072,Z638,Z638⟩,(R Z1313 u58 58),(R u37 Z2291 37),Z3328⟩,⟨Z788,Z1515,Z2477,Z3589⟩⟩,⟨⟨⟨Z261,Z3908,Z261,Z261⟩,(R Z991 u28 28),Z1756,(R u120 Z2795 120)⟩,⟨⟨(R u76 Z469 76),Z4012,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u71 Z1172 71),(R u120 Z2057 120),Z3105⟩,⟨⟨Z678,Z4094,Z678,Z678⟩,Z1393,Z2339,Z3424⟩,⟨(R u1 Z814 1),(R Z1552 u126 126),(R u52 Z2542 52),Z3666⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3759,(R u65 Z31 65),(R u65 Z31 65)⟩,Z884,Z1588,Z2632⟩,⟨⟨(R u7 Z316 7),Z3960,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1064,(R u37 Z1882 37),(R u120 Z2893 120)⟩,⟨⟨(R Z515 u12 12),Z4037,(R Z515 u12 12),(R Z515 u12 12)⟩,(R u120 Z1223 120),Z2160,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z705,Z4133,Z705,Z705⟩,Z1478,(R Z2380 u126 126),Z3506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3837,(R u65 Z64 65),(R u65 Z64 65)⟩,Z909,Z1608,(R u37 Z2703 37)⟩,⟨⟨(R u71 Z361 71),Z3980,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1108,(R u101 Z1932 101),(R u57 Z2928 57)⟩,⟨⟨(R (R u76 Z594 76) u108 108),Z4057,(R (R u76 Z594 76) u108 108),(R (R u76 Z594 76) u108 108)⟩,(R u121 Z1270 121),(R Z2218 u108 108),Z3300⟩,⟨⟨(R u71 Z749 71),Z4157,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1503,Z2430,Z3563⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z952,(R u101 (R u65 Z1703 65) 101),Z2762⟩,⟨⟨(R u65 Z424 65),Z3999,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u7 Z1139 7),(R u101 (R u71 Z1999 71) 101),(R u121 Z2944 121)⟩,⟨⟨(R Z651 u69 69),Z4078,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u92 Z1326 92),(R u101 Z2307 101),Z3337⟩,⟨(R u76 Z795 76),Z1519,Z2485,Z3613⟩⟩,⟨⟨⟨Z285,Z3919,Z285,Z285⟩,(R u92 Z1004 92),Z1765,Z2817⟩,⟨⟨Z476,Z4018,Z476,Z476⟩,Z1182,(R u57 Z2074 57),(R u57 Z3112 57)⟩,⟨⟨Z683,Z4102,Z683,Z683⟩,(R u92 (R u76 Z1428 76) 92),Z2346,Z3443⟩,⟨(R u65 Z840 65),Z1556,(R u52 Z2557 52),Z3708⟩⟩⟩,⟨⟨⟨⟨Z35,Z3776,Z35,Z35⟩,Z894,Z1592,Z2640⟩,⟨⟨(R u71 Z322 71),Z3964,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1076,(R u101 Z1890 101),(R u120 Z2900 120)⟩,⟨⟨(R u76 Z525 76),Z4042,(R u76 Z525 76),(R u76 Z525 76)⟩,(R u120 Z1228 120),(R Z2166 u108 108),Z3245⟩,⟨⟨(R u7 Z714 7),Z4139,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1489,Z2394,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R u65 Z68 65),(R u65 Z68 65)⟩,Z914,(R (R Z1629 u28 28) u64 64),(R u37 Z2716 37)⟩,⟨⟨(R u71 Z367 71),Z3984,(R u71 Z367 71),(R u71 Z367 71)⟩,Z1116,(R u101 Z1937 101),(R u121 Z2932 121)⟩,⟨⟨Z609,(R Z4063 u126 126),Z609,Z609⟩,(R u121 Z1277 121),Z2222,Z3318⟩,⟨Z761,Z1507,(R u44 Z2436 44),Z3569⟩⟩,⟨⟨⟨(R u100 Z180 100),Z3900,(R u100 Z180 100),(R u100 Z180 100)⟩,Z964,(R Z1734 u36 36),(R Z2774 u56 56)⟩,⟨⟨Z446,Z4003,Z446,Z446⟩,(R u7 Z1148 7),(R u100 Z2048 100),(R u121 Z2982 121)⟩,⟨⟨Z659,Z4086,Z659,Z659⟩,Z1355,(R u101 Z2316 101),Z3384⟩,⟨Z799,Z1531,(R u57 Z2493 57),Z3618⟩⟩,⟨⟨⟨Z291,Z3923,Z291,Z291⟩,Z1025,(R u100 Z1848 100),(R u120 Z2834 120)⟩,⟨⟨(R u76 Z480 76),Z4023,(R u76 Z480 76),(R u76 Z480 76)⟩,Z1194,(R u121 Z2100 121),(R u121 Z3142 121)⟩,⟨⟨Z687,Z4117,Z687,Z687⟩,(R (R u92 Z1442 92) u124 124),Z2351,Z3452⟩,⟨(R u65 Z851 65),Z1560,Z2586,Z3722⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
