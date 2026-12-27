import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2455741 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 126458870415456) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 12550758555) (lf 13134568224772871192612) (lf 3391803)) (node (lf 29139004497941) (lf 8412670172895966150788) (lf 15906726059) (lf 3539301)) (node (lf 55528894308389) (lf 62128917192777) (lf 141303419363565) (lf 524312)) (node (lf 792728653582860428) (lf 105181121531399715726917660) (lf 1157564759124410608) (lf 16643981364))) (node (node (node (lf 11074183301) (lf 139654889193596) (lf 11074183301) (lf 11074183301)) (lf 3557138461) (lf 127558852591782) (lf 3195205)) (node (lf 120409073885339) (lf 8560262142083443769540) (lf 110016824868412175078228012) (lf 3441009)) (node (lf 1026915284316102788) (lf 1744981) (lf 2039929) (lf 109961632350236)) (node (lf 16040468655) (lf 139103053652125) (lf 3514795) (lf 139650460008506))) (node (node (lf 110512261111941) (lf 4362592289) (lf 66527500738601) (lf 3260747)) (node (lf 53328528793625) (lf 1053962173398220994) (lf 139104127393965) (lf 3187075)) (node (lf 26940786663433) (lf 1827033) (lf 2072795) (lf 125355600674856)) (node (lf 62126769446953) (lf 1585320401457250336) (lf 3490073) (lf 15033983072))) (node (node (lf 5436088337) (lf 55531042021381) (lf 128108608430249) (lf 3277151)) (node (lf 6644080675) (lf 14832738445) (lf 132507192058031) (lf 11274616839)) (node (lf 1400875) (lf 14967087323) (lf 69826975096895) (lf 125355869110316)) (node (lf 3557187603) (lf 6778806307) (lf 3408169) (lf 14228774996)))) (node (node (node (node (lf 13020446852) (lf 126459138850916) (lf 13020446852) (lf 13020446852)) (lf 4362559517) (lf 129757943210148) (lf 3277117)) (node (lf 46732801155093) (lf 15503794375) (lf 62129722712165) (lf 3457383)) (node (lf 88253503491431971867082756) (lf 101553310987325458780586000) (lf 9445818464106941382832) (lf 14227767320)) (node (lf 1062944631225090188) (lf 139103053766869) (lf 3162371) (lf 12482797626))) (node (node (lf 73735) (lf 11658900732827557789724) (lf 62129454243941) (lf 3211591)) (node (lf 88521223397517) (lf 8560262142083443753096) (lf 139104127639781) (lf 3539313)) (node (lf 10846892702916925472774) (lf 51132995510293) (lf 206716307161192) (lf 136349911810076)) (node (lf 16040452263) (lf 69825498701855) (lf 3326217) (lf 647232))) (node (node (lf 95118293082253) (lf 565315) (lf 62129453998121) (lf 3211601)) (node (lf 53328528777241) (lf 7315529805) (lf 62129856929895) (lf 3416479)) (node (lf 10920940892388331929636) (lf 14564368585) (lf 2089147) (lf 138549740404776)) (node (lf 91882494582086001678942224) (lf 123710025113761) (lf 3277083) (lf 16107724912))) (node (node (lf 11879456909) (lf 125907840344261) (lf 136904835899593) (lf 3408225)) (node (lf 11476983971) (lf 647239) (lf 9372022478413690945710) (lf 524295)) (node (lf 102816082665643) (lf 53332555817045) (lf 1720444884563509310) (lf 12482723892)) (node (lf 3557072917) (lf 1876069) (lf 3522857) (lf 16643981391)))) (node (node (node (node (lf 4630585349) (lf 131956831289446) (lf 4630585349) (lf 4630585349)) (lf 8389091381) (lf 1062977070777794724) (lf 3375425)) (node (lf 18143619751945) (lf 44535120437257) (lf 68727060930661) (lf 3391851)) (node (lf 125905692565667) (lf 132506252353741) (lf 974899) (lf 16643981336)) (node (lf 7449485359) (lf 139103322218709) (lf 3252619) (lf 13893058618))) (node (node (lf 22541666164741) (lf 69823350956063) (lf 66528037642343) (lf 3408201)) (node (lf 990879889489084556) (lf 1679555) (lf 132507057823949) (lf 3252619)) (node (lf 11745435815) (lf 12544200348022960848916) (lf 141303956054201) (lf 11274813480)) (node (lf 35737416622121) (lf 17114587355) (lf 3260687) (lf 15301640256))) (node (node (lf 9961593105864873607174) (lf 1614019) (lf 136904835916005) (lf 3391829)) (node (lf 53330676293649) (lf 7315496973) (lf 69826572574767) (lf 3539325)) (node (lf 128104984289447) (lf 123709622493385) (lf 8389501021) (lf 11543248940)) (node (lf 132503030849705) (lf 141302345441441) (lf 3178789) (lf 17047249022))) (node (node (lf 11879587985) (lf 125907571875973) (lf 136905372803241) (lf 3514795)) (node (lf 29139809902627) (lf 1695943) (lf 62129856913457) (lf 15435874311)) (node (lf 1053944579064422562) (lf 68725987057749) (lf 141304359002361) (lf 13422362676)) (node (lf 16711622825) (lf 55531981545509) (lf 3309873) (lf 17046683727)))) (node (node (node (node (lf 10000343173) (lf 136355548954736) (lf 10000343173) (lf 10000343173)) (lf 8389140533) (lf 108203214755541699262988326) (lf 3506497)) (node (lf 153933775577096) (lf 12101532530700077006856) (lf 68727060930605) (lf 3285391)) (node (lf 125905692565637) (lf 8265082710607389065360) (lf 1666396739890462770) (lf 10469408796)) (node (lf 7449600047) (lf 139103322218653) (lf 3350935) (lf 126456320278586))) (node (node (lf 40134926016521) (lf 12819325103) (lf 66528037642341) (lf 3539273)) (node (lf 6375612447) (lf 1925327) (lf 132507057627309) (lf 3449251)) (node (lf 1384489) (lf 120960776315028) (lf 140754200232120) (lf 11274936360)) (node (lf 62125695672361) (lf 53332689952801) (lf 3375385) (lf 16912449600))) (node (node (lf 2214731785) (lf 55530505183301) (lf 132506789404873) (lf 3539285)) (node (lf 1335331) (lf 14832738501) (lf 69826438291503) (lf 3441023)) (node (lf 8560118009301034123428) (lf 1117015867454554312) (lf 140754468831452) (lf 11543371820)) (node (lf 132503030800529) (lf 9445746397715736690848) (lf 3227943) (lf 126457259802696))) (node (node (lf 1220629) (lf 125908377182341) (lf 7449976939) (lf 3391845)) (node (lf 29140078370853) (lf 53331750395977) (lf 13577312605488510992432) (lf 11274616856)) (node (lf 97318390292621) (lf 68725987057693) (lf 141304224751857) (lf 15033172020)) (node (lf 4228341787) (lf 59930162274341) (lf 3473717) (lf 131955623329876))))) (node (node (node (node (node (lf 1335429) (lf 131956428636256) (lf 1335429) (lf 1335429)) (lf 104466155389082) (lf 13134568226422339960868) (lf 3506491)) (node (lf 46731190542357) (lf 1630279) (lf 1958123) (lf 3359079)) (node (lf 55528088969221) (lf 53331750363153) (lf 9445818464107210014896) (lf 548888)) (node (lf 1062946280693907620) (lf 123709890978005) (lf 1157564759124410592) (lf 16912449588))) (node (node (lf 13221666949) (lf 8389042221) (lf 1071984270166769830) (lf 3227973)) (node (lf 14631256219) (lf 7969930299079227113608) (lf 132507057873125) (lf 3457393)) (node (lf 1368103) (lf 51132995625029) (lf 206716307161192) (lf 13892812828)) (node (lf 12819226795) (lf 9298167940976811344076) (lf 3522821) (lf 548928))) (node (node (lf 92368641532036) (lf 35738356162593) (lf 57731139051561) (lf 3293515)) (node (lf 53330676293663) (lf 1679437) (lf 9298240007368016167116) (lf 3219847)) (node (lf 26940786647049) (lf 1777863) (lf 2072763) (lf 126455112319016)) (node (lf 62125695639569) (lf 1585320401323032608) (lf 3522841) (lf 15301640259))) (node (node (lf 5436219409) (lf 97926090784102505085681668) (lf 136905372803301) (lf 3318163)) (node (lf 3422871587) (lf 15906480269) (lf 140203773485287) (lf 11543085063)) (node (lf 58827831894059) (lf 1810651) (lf 69826438225983) (lf 131952938975276)) (node (lf 3959840803) (lf 7181492323) (lf 3424553) (lf 15301640271)))) (node (node (node (node (lf 1089541) (lf 131956697071716) (lf 1089541) (lf 1089541)) (lf 8389140539) (lf 1062977070777794724) (lf 3277119)) (node (lf 117108525670533) (lf 1035941177416278210) (lf 68727060930667) (lf 3539303)) (node (lf 88255274414894044026257412) (lf 101553901283135817486237712) (lf 9445818463007429755056) (lf 15033171992)) (node (lf 1062946280693858444) (lf 121510733455517) (lf 3187075) (lf 13087752250))) (node (node (lf 319495) (lf 1564735) (lf 66527500755045) (lf 3227975)) (node (lf 121506840682651) (lf 745549) (lf 130307900350637) (lf 3359091)) (node (lf 10847144907794593103878) (lf 1531274456545771588) (lf 25233924200) (lf 138548935098396)) (node (lf 16040583343) (lf 12913153249393756454942) (lf 3162383) (lf 1695808))) (node (node (lf 95118293049477) (lf 581699) (lf 66527500509225) (lf 3342673)) (node (lf 35736342700049) (lf 6241755205) (lf 69826572574827) (lf 3441021)) (node (lf 10920940888539839889416) (lf 16711885013) (lf 1925307) (lf 139649252048936)) (node (lf 91882494649641645491191824) (lf 141302345490593) (lf 3178785) (lf 16644595832))) (node (node (lf 10805715081) (lf 112713432342661) (lf 136904835899561) (lf 3440993)) (node (lf 93469629776035) (lf 778319) (lf 1974385) (lf 13422362631)) (node (lf 102815948431523) (lf 68725987057755) (lf 1720444884026638398) (lf 524340)) (node (lf 1387137825643986964) (lf 57731139264549) (lf 3195179) (lf 16644694136)))) (node (node (node (node (lf 4630683653) (lf 136354877866086) (lf 4630683653) (lf 4630683653)) (lf 8389091373) (lf 1892455) (lf 3408193)) (node (lf 1261025489527668744) (lf 12101532530700077023300) (lf 62129722662989) (lf 3195245)) (node (lf 95119098552453) (lf 123709085556881) (lf 811091) (lf 16912449560)) (node (lf 4228243499) (lf 123709890928797) (lf 3285391) (lf 116560715481146))) (node (node (lf 40133852209157) (lf 69823216705583) (lf 62129454243913) (lf 3424585)) (node (lf 990878240020267148) (lf 1794253) (lf 132507057823917) (lf 3375481)) (node (lf 15503532199) (lf 1531274456545656852) (lf 136904835801273) (lf 11274838056)) (node (lf 62125695688745) (lf 1144037465621479630) (lf 3293455) (lf 15435874368))) (node (node (lf 1433745) (lf 1630403) (lf 128108608659657) (lf 3424597)) (node (lf 87046201075363972919820304) (lf 14027432133) (lf 69826438324327) (lf 3359103)) (node (lf 128105521160357) (lf 136904298930389) (lf 208915598770268) (lf 11543273516)) (node (lf 97318390276241) (lf 9445746397716005191888) (lf 3195173) (lf 116561655005256))) (node (node (lf 14027202705) (lf 125908377247941) (lf 132506789159081) (lf 3539297)) (node (lf 55528088969251) (lf 1827023) (lf 62129856716849) (lf 16643981319)) (node (lf 1417261) (lf 53332555767837) (lf 141304359002353) (lf 647220)) (node (lf 16644513960) (lf 59930430971973) (lf 3375413) (lf 123159530176596)))) (node (node (node (node (lf 11074084997) (lf 138554572243056) (lf 11074084997) (lf 11074084997)) (lf 4362444829) (lf 108203214782563847118569510) (lf 3522881)) (node (lf 1261025489527668744) (lf 128106595147973) (lf 68726792429645) (lf 3342703)) (node (lf 774711505958748292) (lf 6107603027) (lf 8523817079) (lf 102265050841116)) (node (lf 11879702699) (lf 139103053717709) (lf 3416479) (lf 131953878499386))) (node (node (lf 40134926082057) (lf 17114325179) (lf 62129454227529) (lf 3162443)) (node (lf 6375858207) (lf 1794243) (lf 139104127590605) (lf 3473785)) (node (lf 26940786663461) (lf 118761551593620) (lf 136904768684216) (lf 13892911144)) (node (lf 35737416605713) (lf 1585320401457348688) (lf 3408153) (lf 17046683712))) (node (node (lf 3288473609) (lf 55531042054213) (lf 132506789404841) (lf 3359067)) (node (lf 2617548835) (lf 15906480325) (lf 110620845065368920025317422) (lf 3473791)) (node (lf 8560081976655523119240) (lf 1794139) (lf 2089087) (lf 13892943916)) (node (lf 1080961229026295952) (lf 9445746396616225063072) (lf 3309863) (lf 131954818023496))) (node (node (lf 29138736029715) (lf 7822338331541218279556) (lf 13355938164705535475754) (lf 3424613)) (node (lf 24741763391493) (lf 62127843418185) (lf 13577312605488510795824) (lf 11543085080)) (node (lf 95119232770189) (lf 68725718556749) (lf 141304224751841) (lf 15301640244)) (node (lf 11584834533905444192282) (lf 13134568226422340206660) (lf 3506485) (lf 136353669906516))))) (node (node (node (node (node (lf 1597573) (lf 136354475212896) (lf 1597573) (lf 1597573)) (lf 4362559541) (lf 130307766132933) (lf 3195197)) (node (lf 29138736029701) (lf 12027628456416746422278) (lf 16040943787) (lf 3408231)) (node (lf 55528894341157) (lf 62127843385361) (lf 8892402629997261095088) (lf 1597464)) (node (lf 8707655931444491223180) (lf 139103322218715) (lf 1157564759124345056) (lf 17046683700))) (node (node (lf 13221798021) (lf 8389042205) (lf 130857387475110) (lf 3342661)) (node (lf 1286173) (lf 8560262138234951729288) (lf 139104396091627) (lf 3482023)) (node (lf 56627600613411) (lf 51132995624981) (lf 206716307161192) (lf 116558702215196)) (node (lf 16040452267) (lf 1826911) (lf 3547567) (lf 1597504))) (node (node (lf 1155085) (lf 4362477601) (lf 66528037642313) (lf 3342667)) (node (lf 18143888220177) (lf 5436448837) (lf 8855504637150434525356) (lf 3375485)) (node (lf 57727112224777) (lf 14899937478) (lf 2089195) (lf 131952670539816)) (node (lf 62126769446929) (lf 123710025212113) (lf 3195163) (lf 15302418532))) (node (node (lf 82209907429036952849055752) (lf 97926681079912863791333380) (lf 132506789388489) (lf 3342687)) (node (lf 11208532131) (lf 8707854109071898083468) (lf 9372026984762366017742) (lf 425991)) (node (lf 10994520702001000833058) (lf 1827035) (lf 1720444884563640414) (lf 136350985551916)) (node (lf 3959840787) (lf 6913024035) (lf 3457321) (lf 15302516836)))) (node (node (node (node (lf 1409359877) (lf 136354743648356) (lf 1409359877) (lf 1409359877)) (lf 3959857197) (lf 127558718357668) (lf 3326271)) (node (lf 10470203524) (lf 1646665) (lf 68726792478821) (lf 3211625)) (node (lf 95119098552483) (lf 123709085556937) (lf 974947) (lf 15301640216)) (node (lf 1433647) (lf 139103053766813) (lf 3195139) (lf 109963645616186))) (node (node (lf 581639) (lf 69823350956091) (lf 57731273498697) (lf 3342663)) (node (lf 121506840682637) (lf 12175328519692063703106) (lf 139104127639725) (lf 3391859)) (node (lf 11342766243) (lf 1531274456545771540) (lf 141303956185305) (lf 11274715176)) (node (lf 8781505959783715651750) (lf 15101321435) (lf 3211535) (lf 14227767360))) (node (node (lf 112711552966797) (lf 680003) (lf 108807751488355205487820872) (lf 3277139)) (node (lf 53328528744465) (lf 7315497029) (lf 69826572574823) (lf 3473789)) (node (lf 10920940892388331929608) (lf 16711950553) (lf 1794235) (lf 11543150636)) (node (lf 97318524526761) (lf 141302345474257) (lf 3244321) (lf 16912449603))) (node (node (lf 11879456905) (lf 125908377215173) (lf 128108474212521) (lf 3473761)) (node (lf 1351717) (lf 909391) (lf 62129856946257) (lf 14227767303)) (node (lf 129204227498147) (lf 68725718605909) (lf 141304358887615) (lf 548916)) (node (lf 1515687) (lf 59930162520133) (lf 3178801) (lf 16912449615)))) (node (node (node (node (lf 4630814725) (lf 138553901154406) (lf 4630814725) (lf 4630814725)) (lf 4362510381) (lf 108203214782563847118798918) (lf 3440961)) (node (lf 153933775577108) (lf 12101532526851584983048) (lf 62129722662957) (lf 3309933)) (node (lf 125905692598437) (lf 132505178579089) (lf 811059) (lf 92369446043676)) (node (lf 4228243495) (lf 139103322218701) (lf 3293443) (lf 123157785346106))) (node (node (lf 22541666230281) (lf 69823216705567) (lf 62129454243881) (lf 3457353)) (node (lf 990879889489035404) (lf 1925325) (lf 139104396091597) (lf 3408249)) (node (lf 15503515811) (lf 119311307415701) (lf 140754200363224) (lf 13087604776)) (node (lf 62126769446959) (lf 1843297) (lf 3326223) (lf 16107044928))) (node (node (lf 13825851536) (lf 1613893) (lf 128108608659625) (lf 3473749)) (node (lf 123705863938193) (lf 14832771277) (lf 61030076833839) (lf 3383707)) (node (lf 128105521225897) (lf 136903762026697) (lf 17249050861) (lf 13087637548)) (node (lf 132503030833321) (lf 9445746397716005191840) (lf 3309861) (lf 123158724870216))) (node (node (lf 7674638256168252833928) (lf 117111747289221) (lf 136904835670185) (lf 3260771)) (node (lf 55528357404707) (lf 1958095) (lf 62129722499121) (lf 16912449543)) (node (lf 3288703013) (lf 68725987057741) (lf 141304358969585) (lf 1695796)) (node (lf 1531963) (lf 59930430971941) (lf 3391797) (lf 125358553464916)))) (node (node (node (node (lf 13221568645) (lf 139654083887216) (lf 13221568645) (lf 13221568645)) (lf 8389140525) (lf 130857454854342) (lf 3547567)) (node (lf 10404224882845128286226) (lf 128107668906181) (lf 110016382146554406048989228) (lf 3375473)) (node (lf 1026915284316102818) (lf 5704933395) (lf 8121147495) (lf 10469507100)) (node (lf 11879702695) (lf 121510330736797) (lf 3449251) (lf 136351925076026))) (node (node (lf 79791760605864921497911300) (lf 139650796044462) (lf 62129454227497) (lf 3195211)) (node (lf 1318945) (lf 1925315) (lf 139104127590573) (lf 3506553)) (node (lf 22542605918217) (lf 120960574849172) (lf 2089213) (lf 116559507521576)) (node (lf 62126769446957) (lf 12986944728738600452128) (lf 3424537) (lf 14227767363))) (node (node (lf 5435957257) (lf 55530236715013) (lf 136904835915977) (lf 3391835)) (node (lf 2885984291) (lf 13758931085) (lf 132507192090855) (lf 3506559)) (node (lf 8560118009301034123400) (lf 6376104027) (lf 69826975227999) (lf 116559775957036)) (node (lf 3959857203) (lf 6913040483) (lf 3326247) (lf 136352864600136))) (node (node (lf 46730922074131) (lf 8412634141899923931268) (lf 16040960235) (lf 3457381)) (node (lf 55528357437477) (lf 62128917192781) (lf 13577312605488242360368) (lf 426008)) (node (lf 130303739125901) (lf 68725718556701) (lf 141304224686305) (lf 15435874356)) (node (lf 105015911211163) (lf 13134568226422340206628) (lf 3522869) (lf 138552693194836))))) (node (node (node (node (node (lf 1597603) (lf 138553498501216) (lf 1597603) (lf 1597603)) (lf 4362559533) (lf 129757943210180) (lf 3244349)) (node (lf 46730922074117) (lf 12027736546106338197510) (lf 1941613) (lf 3424615)) (node (lf 55528894275589) (lf 62128917192721) (lf 9445818464107209818288) (lf 1695768)) (node (lf 1062946280693907596) (lf 123709890977949) (lf 1157564758855909600) (lf 12482773050))) (node (node (lf 7231862348606289805445) (lf 11658900736126495326236) (lf 1908841) (lf 3162439)) (node (lf 18143888236565) (lf 8560262142083443769480) (lf 132507057873069) (lf 3506545)) (node (lf 56628003282983) (lf 46734814781461) (lf 25233924214) (lf 123155772080156)) (node (lf 12819226791) (lf 69825498701915) (lf 3178761) (lf 13422362688))) (node (node (lf 95117487743109) (lf 1441187619047604256) (lf 66528037642281) (lf 3178833)) (node (lf 35736342732825) (lf 6241787981) (lf 1957999) (lf 3391869)) (node (lf 10920688686960707141640) (lf 15101272277) (lf 2089179) (lf 136350717116456)) (node (lf 91880723694654925561987088) (lf 141302345490653) (lf 3244315) (lf 16107044931))) (node (node (lf 10805715085) (lf 117111747322053) (lf 132506789388457) (lf 3375457)) (node (lf 11476967587) (lf 663631) (lf 9372026984762365821102) (lf 12482723847)) (node (lf 96218878664867) (lf 1810525) (lf 1720444884563640382) (lf 138550008840236)) (node (lf 3557187621) (lf 106993846205060452603936802) (lf 3506473) (lf 16107823216)))) (node (node (node (node (lf 2483101701) (lf 138553766936676) (lf 2483101701) (lf 2483101701)) (lf 3959857181) (lf 129757741613220) (lf 3350935)) (node (lf 14228299908) (lf 40136939708425) (lf 59930565189677) (lf 3359083)) (node (lf 125905424130211) (lf 132505178579145) (lf 974931) (lf 16107044888)) (node (lf 4228259887) (lf 123709890928845) (lf 3227907) (lf 12482895930))) (node (node (lf 1122313) (lf 69823350956079) (lf 57731273498665) (lf 3375433)) (node (lf 990879889489084564) (lf 1695949) (lf 139104396091621) (lf 3473779)) (node (lf 127004935774371) (lf 1531270608053633044) (lf 141303956185273) (lf 102265856147496)) (node (lf 1450033) (lf 17114603743) (lf 3244303) (lf 15033172032))) (node (node (lf 385041) (lf 811075) (lf 132506789404901) (lf 3375445)) (node (lf 53330676293657) (lf 7315628109) (lf 62129856897071) (lf 3506557)) (node (lf 10920940892388331913224) (lf 16711885001) (lf 2072701) (lf 102266124582956)) (node (lf 132503030849709) (lf 141302345441489) (lf 3277089) (lf 16913031292))) (node (node (lf 14026940553) (lf 117111478853765) (lf 136905372803273) (lf 3490145)) (node (lf 24741763391523) (lf 1712335) (lf 62129856946225) (lf 15301640199)) (node (lf 129205167038635) (lf 53332555767885) (lf 17114718431) (lf 1597492)) (node (lf 12752191654) (lf 59930162520101) (lf 3244337) (lf 16913129596)))) (node (node (node (node (lf 78582687194285503361908741) (lf 139653412798566) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 4362510365) (lf 108203214782563847118798886) (lf 3473729)) (node (lf 153933305774088) (lf 12101532530700077023240) (lf 68727060930637) (lf 3211631)) (node (lf 125905424130181) (lf 132506252353737) (lf 679987) (lf 94568469331996)) (node (lf 7449468967) (lf 123709890863261) (lf 3326211) (lf 125356808634426))) (node (node (lf 40133852274697) (lf 11732417495893935505438) (lf 66527500754985) (lf 3490121)) (node (lf 4228128799) (lf 1794255) (lf 139104396091565) (lf 3424633)) (node (lf 15503581351) (lf 120960776315076) (lf 140754200363192) (lf 109962437656616)) (node (lf 35737416605737) (lf 53332690051105) (lf 3490065) (lf 16643981376))) (node (node (lf 1187857) (lf 46734412161093) (lf 136905372803303) (lf 3490133)) (node (lf 15033704592) (lf 15906513101) (lf 69826438324271) (lf 3408255)) (node (lf 6789194545579406164104) (lf 136904298930377) (lf 17249050845) (lf 109962706092076)) (node (lf 132503030833297) (lf 9445746397716005126304) (lf 3211559) (lf 125357748158536))) (node (node (lf 1812111379) (lf 125907840311429) (lf 9150666052578913616040) (lf 3375461)) (node (lf 55528894275619) (lf 1712209) (lf 13577312605488510992464) (lf 10469212184)) (node (lf 7315267629) (lf 53332555702301) (lf 141304358969569) (lf 14227767348)) (node (lf 4228341803) (lf 57731139018789) (lf 3424565) (lf 126458065109076)))) (node (node (node (node (lf 13221601413) (lf 138555109113976) (lf 13221601413) (lf 13221601413)) (lf 8389140509) (lf 130857454854310) (lf 3178821)) (node (lf 10404368998033204142098) (lf 128107668971721) (lf 110016824881924623630434348) (lf 3408241)) (node (lf 1026913085091496068) (lf 12470404363979179180050) (lf 8523800679) (lf 13087506460)) (node (lf 12819243183) (lf 139103053717661) (lf 3482023) (lf 138550948364346))) (node (node (lf 92918464454789) (lf 4362592305) (lf 66527500738633) (lf 3244363)) (node (lf 35736342749209) (lf 1925339) (lf 130307497500845) (lf 3539321)) (node (lf 57727112241189) (lf 990910679573102740) (lf 2072811) (lf 123156577386536)) (node (lf 35737416572945) (lf 1585320401457348640) (lf 3473689) (lf 14228676692))) (node (node (lf 3288604689) (lf 55531042086981) (lf 136904835915945) (lf 3277149)) (node (lf 3422855203) (lf 15906611405) (lf 140203907735783) (lf 3539327)) (node (lf 8560118009301034107016) (lf 12765570287955625000986) (lf 69826975227967) (lf 123156845821996)) (node (lf 3557187619) (lf 7181475939) (lf 3375401) (lf 138551887888456))) (node (node (lf 46732801122323) (lf 8412670170696942895236) (lf 1941739) (lf 3506533)) (node (lf 29139809902597) (lf 53331750395921) (lf 13577312604388730732592) (lf 12482723864)) (node (lf 130304007577765) (lf 105180088500219139439820828) (lf 141303956250849) (lf 16107044916)) (node (lf 12819325083) (lf 13134550210374361710628) (lf 3359035) (lf 125359358771296))))))
set_option maxRecDepth 524288 in
private def p2455741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ec4243899106c60e8c17089aa834b26e43dd851b0a9e14842c187b50642268c1b385270d6e1ae43658553090e26bc3d381d70a9e0c844d1899106c60e8c15a82d505c21424283818708b2069427449af8f6a153c19089a3135e075e0eb81cf00a926be1b389b90f76146c29386b70d721b2c2a984870d6a1b242a7832106c60e8c4d78902937315244dbc2110f0d26d62598410936710fc29446518ca217d419680ff01e20c7418d883090bb152c42e49b18ace154c26384870a0d26be33c86510f4a03b42fa88f50f6210fc12d89ad864e0caa2e5c0510b561b042e549ab91ea062a4d4c4b30815269e2eb85d38d86174a305c60b00a116c634c85b0934b062c243855293470abc15b83a2932b2654284428184a20a024d0c02f054d267e1448344933b07ac2f281489337152c16043278a260c9c1ff440b822a102a284c5090a160b7c23e82c09333131c2b348178a36205a4cbc2d905aa0a82431c4c710c5265612882530541264e17a82ef0a11264615882bb0745263e18084fe931b111c292498b88ca101a4c4c1331181261e086816b030126160b580ea93071b2c2a945898d82162400046238d62188a4c0c4390a4525fe35b86b90d4125f642185de92f72154196497984321eea322c645055925de29d853908de16124bac101087a053a42bc08906e2026c42b85f4905b0c0c14b46c78d8e20b42934973860214ac2cec59d0d6d25c6044809a92df0dc4196493384b624ca4b6c03b06020a622fac5f50ca222860f585170659179645085e492d70d3429c496982460532455c1c7105320a402845c38b860fea33ec5530b8722ac33e45bd8d7216f22d2c5a50b85259e1a5833892cb07c429c45ad8b5a01424b1c82b0c6125861ee841492bf028c058495d88ba14d24adc04d031122b645685e48b3f167c2f24959824607ba4abc0510c8e1b042d5495588ea254e1a7853a92a31304481494f826607ba4a6c523113e238a2f1c6b90bc5252e16e840e9293113c20449478106247a2e0c8790785168609185c1029a16842f3483d829e091c41e85e2928b0c040678299048e250e41e863292270c041e1463f8c7e0ab22cdc9430b361ad44a286550b3e19f448983fe928b0cbc28785229287194433c89289283033c0e0803b127f053c49ec09b0bca1a942df493b90ae194249cc403126f226c2f0493586ce1562499c3dd07f524c612d843b080524be044892d819e0252495c373124524a61ff8513065d249e1a78534924b032404a492384b60cca490c46b03e214da48fc0c91229247608a8408923709541994919869a14d248bc4690a69245601d809a9227143429448178a3a205a487c53d121e1e12488c4550811243e2a187a1040a1eea486c089065d242e239850a921313042ac4907825a07ba482c273081d03ee07d814e8c83197c2c9c2ad0b261902481c04d0315240606388fe91fb00ec29588fd012d23fe295809511fb1af447dc6710b8123e641e85bc91871124180829691830a2422984208243230416c88c2823b047400181208c1716c434c860a91ef01c402a48f58232044400448f384e60cda478c26d08a61032477c11704f21032476c51b0a4d23ae1d6834483a3074402a48e98946101a473c2890839137e26f8133083d239613383368c77146c292458b8b1618ec15648e387ba0ff2470c1c5060e13fa460c559094a12d446048df80b6016412348dd87ba147c20b48db8a2215a246cc6cb0ca71ae432948d7890e061a46ac16900a9234e136840691a3133427b48cf8c7a0ab2466c2890ef9232e1cf83389193150c463c549104116662cc8644918b133427e48c38a7e23062a082c0917f0854102874e917b21ac362488586e20f0a341c8850d0522ee42a832e917315c429a48b784321c4a45ac21504321d9a459c4bd081122c62438504915f07540af48ad8b3e1aea455c6a50d9922a6136840c914f216c0f548a587ba10ac1ff483783d620dc1ff48a3833e0152450c59f0bf1227e4168678913b1a7c44dc6c90cf116761e1859d0cd5226614482a6912f10e4292883f907e091a44ac2890841224e1b983328b8b1b0c2e24875878621d432848918ea207543da45eb8d8617aa3dfc7bf0011223e21885248cf71ae433d478b8f160022446c77b08ca1dfa445c4510a69222630a859d0b7a0252443c86b0ccd221636a869c9107014415685ad0d8618f2440c34b0a7121fe1c9833890fb118c29a487b88a214da43cc6190cdf19c433748778d8e21d6364866890e7211c34f487189f21594437c86b0d39217e42f86d28d0f1ae4343486d88d61022435c6d50da521a635c86b690cf115420f4865899a13e2431c3a50ac921861a5853a90bf1b54308485d872e0e1c160485b8b4a17f242cc0970bea215e36485ba90ab195c2fd46ab8d561462429c0ed08112146028803d0b561b042d3484f8092062a426c62d0b6b01442cc85b49097118c25984088caf168432b48498316061c0738170908f1b2436348458cee210e36a8682908311c429b483f8d6e20f635c861490770004028858d0d8616b22c8c0010b1f16442c7483987fa20de2fc88358d4a19f230dc5a50c3520ce364865090630004156858f0d6218fa2fbc59d0bed20be363882d8d921ad2415c6c90be920a62d586c10bd9209e06a8054904b096c19542bd857a0022411c26d066d) (q (ReplayFast.packedGroup 6 0x1a824e0c34f122d1c5e0028716937f117420f49bd896e1562369c0050da526e62438558936f0e9c1d48882935700d4066809a934b00ec224814e93371d6c3b184b50c1d2656044820d03d61d6c08085590ec214fc2a084bb0c1f00143074993863a0cb24b1c1eb12c60a624bdc5710f7525ce3ba8559094a12d42a08941800e001432e48fd800e001433148f58512117420e48cf800e1972451c5410ab2130425687ab0f92001c33148518afa156238fc7910e3d1f4622e89268f9f00ec0e0844912891c7e3e4871e8eab1f243aa47cb85fa220a3e4c5590a7e150426080048f8b18cc3d2c66f0f491f0606787a48c1f001c30747a58076112418089150edf0a6419483c28eab156429f854109821cd600386748e3f156429f854109821c5e003878a8cb7001c32d47058076230a36ac0070f7d198633083188da7001c33846c98af61eba363c4ff0bc61a82174c2e9109a0a1a360c6c10e2e081c38d46c388a2103420482db04f51b06104821b0e9d1ae62bc84570a691ade271841c8d6301240c046af836a122c44144c384f20094261818a8d5b152c00346a583be07842c846a385be0b6c19e469987be1aaa18fc3a70c8a164c18f859707c21aaa349c74109221d12348c25106791a3e0c38181094e12cc0038005023d0bc63d5816f000a05ac33142c1889623f2145c2f105150a1e1748286850b0ba4142428784960a1a142c24b0509001e00382c0800b001416040098f920022344c7c1001119e63e780088ceb1c1400446718f960022331c7a5001119763b780088cb71c7c00446518f8a0022326c7d10011190e39a80088c1f1d5400442bb85760022129c25300110ac6158800884a3094400445978c1e165a306c60f0c19177630785dc8b53183c2d442ad8cc60ab2028c66300a10006331800087671a641d945d98d621762315c6b10c5518f636188ce86831b0c1a046278d861a4a310c6c30c41181636186048b471b042d1461d8d82189a00bc61d002d17a630e85e88c671ae431945b38d9216ca2d7c6c90b5d16ae36485aa8c031b2430040658ce2019231bc6710c6d18d635286a28c171a9434445b78d4a18d223dc6d508f50d7e36a835e8a331abc28c45b38d5a146223dc68f08f516be348847a876719d41d9435f8cb60d7a2d5c65d06bd0c7e326831e855b190c15640658b6e0192028c5b300a1168e2d580508b2b16bc02840178b46005a000c5950001165e2cb80008bff264c4ca45fd88922502272c2ed0c79136e22289728243094409043e780522142095c02b025504a60158128863f093418f43b3849e0f9a185c2e706150996124826487570bb426d431985d60eaa131c24904c500f6014803c850f00b41434285805a0a12184c2e7061109ee128827a85df0bbc18c42f385e60eca13ec25104f909fe128827e85eb0bd427244e785ea139a274c2f509d10a2e129828a8b6313341ee84168b3304543cb458d8b620142240c56709f206cc2b284f90176070c1d1c60b046d0d062c6800083fb00fc0ab419f8882111c405417b86e205ea0bcc2ad0b32177203ac6d50bfd01a61b883a280cf01a403387ab0a4201cc038817880e701c4451406992f626dc03487ab034a019c0eb85210a9e01d43d781790a921604039417980aa07340ce80a983e607ba039c07307ae0d041ed40758a921eec0d287a50f5601a40338179016208040eb87b50a96028416080b500f20dc44dc83a305b603b44ad406992f626dc033819f04561eac0d285210a9e08ec3dd81d700aa146c3da858100d2074c03980b50e6201e44c686b30d6e1ad436a86b90d921b4c3658569074a0f5c3d783710ca21202033c9b700ce1c04112871d00ea02243d587a50a9607f41b887af104e05a42a6854904060b043dd80a90a3606040c388f50a4e03b424384b90f621afc35a87b50c3a1b242fe41fd8e02089438e87a50bea03b44cd848702fa15243dd417d8a3605ee363855280cf26dc03a8701044a1c743d5823b04721eec02a88270a36019c3d7852706e21adc2fa86b901da1b2c4d240758f561e940d28321044a1c740fe89b70a9601d433c804d02f60b04050820280eb266c0be807483fb1eac0d28321136e08e402a804903fa19e605a8021011d17f62fe867908720ff434bc51503d5194607683a289031eac0eb87b50f521e8c37483710aa6121c2458497031219440b489ab0e6105f6026817c80eb1a5c05a80b103020284240808f0582006416b80749337060c0c5816b00960022355c6d50d552356243818882f301340bc88d482fb05f446ac2030142266a34bc8d5030105b60b680ea8b1f027c000858f0b8d18f615684db0c7a1b0c34b49bb90d61aca0fec0b103fa06020d2c223034a1d424d1c3a5068926462dd809485c30b7c1708186834b06944bdc2250e392176223863a834b21740d2488f8c7620be417855290bb1eac3d2885d136d17d604483a28a13040440543a38bea1b2435a85270a22143c4bd81ea834b06944db43638a3a223a0d2c54f064215243dd81a5134626441b3850906c60e8c16c82e1137306bc28d85270d6e1ae4365855309221ec42458497090e1afc30e85e90d6a1b243d487a30dd226bc39884470ca201e40f4814f005e23d4013818902d600224d7c1cd1357074c02a4509834a0d9c2a783210a921eec28d85270d6e1ae436585530922) (ReplayFast.packedGroup 6 0x91a330c0bf012917b628d85270d6a20cc359886b045a15a42e686bf040a1b9452885a5125a1de42be877f149a173e2c686608b9b0c6c1ae832c86bf00d414ec0cd0131034e2fe829d01a61daa0e5c31b06d20e9c1af40d38a36149c35f885b0b4a1acc04481dd03d6083c07880ff0202072c06985cb806a025a069c9f501a602521d9c5a30b5a187c1a0831d065a0cbc165826481a7293c4358a510172034c14d85cd0b9e08cc2c88567063a136426b83b30d5502e605b80b90ad10a6e2e580d28397146c29386bf0b4a022404a80890a36149c35f85a513561acc4358a2913ea077442d81eb020203fc07880ed041a294435a88330bd20a6c0e582330ace1cec26c87b30ea21ec42278a12839728b452785a300a216b441d85ed0bb60d04225803b03960c740a686ab065a04ac1b783e30c790a6e044851b0a4e1afc2d289ab0d6621ac51481dd149e216c0f5810101fe03c4076820d14a21ad44198a4d0536292c3714a5185da0bac2b24a4f849a093c3554a4b85821baa371ca2d0b5a0d0418e832d06de0edc31e84cb0ac90a6e1468a4b0dc60ed42ad840f0a82102414d89f2864f078c1934a29875228a214ec29d0ed50c9e07983e1064e1aaa4e7c4ff09f20bf44e74a4d846613442b34759945e100c12f863c853b146c29386bf10b602240ee820d03d603b408087510f6212f414e875385821e9a371c4bd0ea61d64371883a853b103c14e840894971bbc3f187c3107716b43108341063a0cb4197836f04c91cee2b4856705d60edc199832d04aa092418e883b081e12f43b186e30e7520ee40586ef0e77134441d45fd8bfa291a321c73b0c85291e3978a470e592926249863e8c8700140038642948f08143984a45845a27122fec5fd1479290e2378926948327c427e4a3f869a201a51ec7830f3e08143dc4a3b8006023a50fc5d9025517f62fe8a1e9473133428f8564946f0a242124a35840a1eda50cca1903d528ce04780b494630f04279856a945f12241ef83fc945b0c6c1b4832c9457132c24484f8945308d42b44a27841a1d924c5c2691315287e50f87b68bcf19bc2f34a2584d2114c2034871886a13344384a21810624b250fc79d143e1e7451082090e5128863f58a20944721bc27c4a218a7e1504369895f809a257a50fc2070ec917f62fe8a1d8f26217e42f877693bb1e4c10287768dab001436a485f840a1eb22fec9dd0bfa217a50dc3ff0d0219fc42d865703d6145c48648c58076025a2fec8c50bfa286a432c559090e21944874a1b8ea208343c348fd8f5623f22fec5fd114528561a687ae8cb7001432d47c9896e12b426087e70a821f24003800893eb00a404b48c58bfa081438f88be8bfb15e42fe879b040a1ed22fec0890bfa1b244bd86e90f461ea43c381dd118a06cc0e18a15084e27d43d8810103d617cc2fd85f910d6195c41a892904b6097c3d3845d0f660f74266851f143527d629685710af611a4228828b13e9285646281b90ea2070c0d981dd0112284c3d88101087a07ac2fd85f90cae20d4494826104b61e9c0ee81eb0be621ac4bd87a90f461ba41a7853b13d21ecc4e28a15046a165250ac3dd099a147c50748c583ba25ec36487a90f461ba404488c5084e28543d8810103d626742f985fb0bf221ac47d86570b3e20d44d58975125200ec12f87a708ba1ecc1ee84cd0a3e049c50dc3fd0aca12244db4a15884e11a422887a70f6600ec18084cd09fa1aa42d28096918b07744bd8089142a1ec4080843d03d617ec2fc86570b3e20d431a8975125200bc01d82550f4e0d3c15282a905120bdc46287b2943317ec50bc8fb012928561068751142712f42038409004a283608886628bfb15c42bd82050f2a17f43d04a098c2221ac2b545fd819e1e3c3c486e7038202245048427141a1e5c080893d0bfa00c401a878d08ba1e641ee84cd0a3e283c50582470c22284643589c4941f18ac352828503d6105430585f8941b109c23484510f1a1e6426687c49413022445f8a09140b28143cb4a09819e1e3c3c486e70382022449e8031006a28243528a0b13ca091a505c22f04621652504c0890202281e0f585fb11f624b249ec93d12e928163c884bd0a7e150420384090e2e03b413485fd0f19280e1ee842f07f927ee185858b0c8d251e041837313f6251a500c89b0c6127ee2dd88331245217e42f876b13f61da24ffc34f0f1925063ba894093fb03f41fe40c7819e031c39349fb919e27e6103874c919f1dd42a0853f0ab21f2426088ce8f83070406787c1048d217e2bc877f10be1da23e2c30109fa1aa435086a70b4a1f1242fc85f0ed527de44e84f893eb15044f9c2f3068927c633786a693df00ec3d3485f90be27724f6c4510811217e4f6885e93cb18542de892c92a711a44a9485f838215c43c2877d0a3e1334116856710be27924f6c1c10af61de44f687c10ee227ae22e89ea93db15c44f2822d0f091f0630c866f0c2a18cc2de87c093d7271c4f4c28913cf07b421049e58af6091c067877893c7271c460c1ed1181278620e84210352139a4efc149024610824eec6ff13ab275437e49db84b60ffa4ecc59713af0da41b7864493ab081438049d385ee0f5a4e8c30305f226da4e7c4cb0c7927362db863509fe13f424384c7080e10744e5c25513930a0c14949c7869e117429d49c58a3e13342b349c38c66))) (q (ReplayFast.packedGroup 6 0x226c31b863507fe0a6427e80ed02af00bc0d7815695d3213434386d90ac91f2e18387ca8803144c2004ae79086105248fc081123d280e0808a0295cb009413d471f8e3e1da2564c45f0a6d1c7e3c38217117e1c6c56484ad0e3d1a0e34184fc90f321e41234ae38602112427e4ae1819e1bfa567c35512b91c7e3c8871f09822b3a56fc71f0e9d2b7634f889b07fa2b6e080876895b3169404c4ad78dfe2b56067824695a700ec04c46838d061052564c7910ab20e341d08ac895a31e5c07680f913da12f43a74acf871a1c5a565cacb0f0e15ec38f874f042a1da2565cacb0f0e1e441ca8399070a1c5c25686c0959715ec56548bb811222ea566c1f10e5d2b2e3c885590a8214fc1ca8716959314fc38b4ac78692208a562c3a5154d2ace562871f095a2aca562c5590a7e2aca561c0cf038200ec1808449013616fc2de86350c2a19ac27e82470ac60f02559c79107122aca090c4af0242101a560c4350382033c3e28abf899a243a55ec46b0a6d2ad63c885410a7e2ad438b83950ab12aee4f884fe957316dc3364ab78382269255ac791095212ec38b4ab387361c5a558c34906752abe10c8aad84161da2555c6350c2d2aa63208786954f0d2c1a2430f861e0b920ecc10703d507460ec81d0954b15fc29a845708de0a2a4b5c1f112d52a8e10b87829437091c30586169177040450d85150a2622ec0f54aa1842e1ee254fc0f30e69286e0808a1a909b105c20a8127109a0a1254ec33706722a6e011827c950b0cec16c8338891f123c542447f890611fc2834a998b7a19aa54bc333145a095c4414a959276025a549c57f062e0d5c1ed4a8b86e22a2c2a94a918b6e1952442c307019a2212547c289083a10844f981a9057e139a546c77108ba1df214fc3d7053e0f52545c6cb0ca60cca544c2890fa92a1e18e832e950b0f7c4fe4a8380961972540c1e307c216ca53fc1e5063a16ca53ec1970322052253dc19109c929e61ef83fa8ba316242e84a7792b2052253ac63f07c21642539c63f0c560a12538c135083d1a5644d883304c2040c4944641841608443b5449d893a0ab6156869489af135c2b3437f8c820dfa537c37b092e154a536c24d04920caa32fc65f04c9164e1f0859294d7121c2a8891b9236103a534c9f50bda220a3e1c7e30f861bbc4414a478092291a52ac0370135266e06680948993132420a40fb806203ea2e8c5d102152656065859492bf00c4081814e92af08143c148658192020c47f40db829e036c0a64049809228f23f0c14301311f260cb814c8ebb04ac0a64759809a0b923aaca2f0eb2124c31e45458a8a02ba39ac49309120fe43228597063a01f4197472589f213fc0cb870792ae0c22057c7ef000e001433c4049809202ba36ac4c711cd02be3c986d50a7e15043d68793015e082439240af92be02ba36ac75d040e1eb2057c7e10da9012602480af0dfe1c1c3aa86fb040e1c022fec5410a7e1c1c0028734815f01242fe80af0f2214fc2a0890f0e2e146c29386bb0c6a1afc2f485590e3e121c25a84bb0e9e1e6c3cb81b901fa111c43284f9134a05243cc84c70f1a048c51b40af815e1f22480c53f0a8223f2328c0090ca11f262ac87c90a7e15044cd82070fcf23f425a87b48fcb0b0413240c5806a031404d4009895e12ec3f38007000a0022328c80b0fca12d400380050ca11d8e3bf84af0ef51d8625b8a548dc71d8c2578760815f243c05780790112020c38c8559016a0b8c2e5c53f0a822502057c51b088e14ac359886b14a2293435a88330d7e216c2d285cb13ea034c2da866512021b8c11680ae9203111c29586bf0b4a216c04a80cf015f02bc2ac46e38dc615a2451c8a30ea102be057876b097a07744ca40af8ed61ec40ee810103d501262fe8049015e1e1a2c9c0f307f902be37f890f0b2601e404180af0e35164e47686bf0b4a164c3cd857d125a1e522c9c8ed0d7e16944ea86b510661acc435851b0ab61e3c373852109d6161c1da8593107e02fc2b4856709a2173a2c9c1c1088e23b435f85a513aa1aec31a86b5106617a4359886b0f1e1b9c11782311416188c2c989010f22121c2a0853f0e2e0b0c373878f0b5a111c28d87890e36173c2b284cb0c7a0c6c19782550cbe257c3a784950f2e099420780ed1349164e11781c109fe13e416384cd0b25275601a80cb0135164e11881c1141616d42ec864b061200ec4d285930299012602489d48e6b1c1c29f85410e69273e27f89cf060e16b22c9c0db02550e062e6832d0b260e02533c2050df9299610386fa94c706442b34a618076052a057c0af14bf15040514a5d86d20efa52dc0290131296617382ed09f90b1e16382c50665295e2d2809494ab12f4405483f888e070441f852a94a706cc0ca819902920fe427c4a4b836613f427f819707f20522509c5270d7e20ee2d2892c8e770b9c17583c08cbf00c400a814e8b270cb4165832e8703164c32f83808b9f17342e745cb8a36149c35f85a50b951b8e2e683188bdb0934124832e8093012448740d381720252024c5fd0a36149c35f861b0d6621ac069822d0412081c2b482050dca1db438c874d0dc617b403c807d010e02d4024804b0e760d0441d80bf0752091c3bc81c10afa1dfa41dc7750dca29442d6818d00a91cee06c865c8bdb146c29386bf0c3608b437185a50cc217b2371c1bf0196) (q (ReplayFast.packedGroup 6 0x2802357c1c5092e1aba560c0ed08192a4e12a802f054917fe06783d986e20efa036c3570afe0c5c15082a7003a010c035806d15260f641b085fe9573169436f48878ad2221c1df4831891a03cc4184a918afe2462511ca230acd290636b889b07f5286e03e80870681270e27f89c3053128064e284cd14450a4e1fd8a0105252816235853a93ff114429d40e381c61e1a4efc1f11081238e248810111c525160f88ac891bb096c45d4877887a04040a4478f845e08c4441478d88ea0d5429d478b89a2132c4414789860210cc468471f88be108a2b6c56d035608f2373ca910531038e0718aaf0f3d1a1e2a9887707751a0e214851f099a25822d8c4290b6118be286862b905e148a2fbc11102321e2a2ecc27b09761022247c3010781038e56587870e3e15c42bc879b01c6123c29887a10f2a07c439787690dfe2b0c03c808901021e4c465871a8b33090c335448f81c62b34247878d0e3e15e43cd8435087a1e644f18796891f1da43c6871f01c614bc24789e90f31123e3c3871f0af21e6c3c6859903822b2c3ca85710f42176437f848f117e1b64350822f04621b9c3c4878f099a147c27e83070c561654345885b0bd218bc2fb8149029e0494018859100f6283a2fbc787117e1c7c071852f0af21e6c5658795020207a4502448f8e3e15c43d0878d0b321e1c2ec85e3091e1e6428f85790f36133434385f715961e5437f80cf04620704373878f117e18bc4268035048518be38f80e30a5e14541ee8797097a102420380ed04da07ac04487928c57147c266830705fa21341f189b70ac917663c3871f0af21e6c3c68599038215c43d08acb0f2a1bfc56a86110c2a21ac2f1848f138a1e62247c7870e3e15e43cd81c101c614bc144848f13bd166656680e28a3313cc2b3448f81c61da40f8872f02022b42121c5e30b7a026c0f4814e836b27b4572840682532a9c19c833705e6008c159827c81c7090c4ff80e30e3e090c29685790f3610cc224872f0f3204cc1a1842081c71c7c121852d15961e1c2bc85710f421e6c3ca80e315c204a418089fe82530f04339866d0bd218d409484c7099a1e6420f812302661cbc0e0814909fe03b424389ed0ed204043cb4129878219cc33686350b4a199c42184fd035e07040de872f0e9e04a401780990dfd04a60ae815f024604cc08a879911ba1e5a071c71f048614b41a7834b0f1a1e4c071825504b61e5c2aa840681c71e3c3c486e715961e5438f85790f3615c43d08243069e1e341a587930f0e1bfc067852d091e18ac18083a707521a0c560872f01c616dc41a8635053213f401781af037a06d40af874f0b5a03b408a87550f2d038e397851f0602033c37387890f1e185c336876f078616542d6836f0bb218f41f1862f053200bc071841710861a7427e84f7035e06f4244859902bd038e2df812901c6146419280948c5f0f8c317863310861a8420b84fd09ee048c0d781bd091205642ccc5990e9d1a0e3c787890dce18ac18083a90f321a0c30b866d07860dbc3b782e9136e0a4c31986a109fa13dc0e081bd090e1224397874f0f2e04544f6476f845e06d412346838b6e18d414984fd036a0ba2315c3010752133426884cb05d226dc1b7825707862ae4149448f8602033c0e28037091e13f426685630f32091c4a2861704b627343cb448f8d521a8435385a50c6619bc3b7809a84872b2c3c3871f0af215c43d0879b0f2a1b9c3c4878f0a76109c50d82430f1a11a422e84750f2e1e6439783dd099a147c0e0848f074e2904183868309fa0a1456e862b149312245244a418382147c26683dd045e08c4505884d0c56210c142869d0d0628ac3e5448f8f0e1c7c2bc879b0ae22b2c29d82430f1a11d439787a108ba1e6426684690f2e0f7450d8231084e1e54373878f091e147c574448f860e2902121c7870e3e15c43d08a1b15961e542bc879b0a76109c121879908a21e5c22f872f091e07041808aeb078219cc2f48adb134a1bfa575c7870482286a247c1c1045e08c437387890f1e158c571869d0d521a7c35085e9113618cc247803912ea1da2247c3010b5a2bcc2f583df091e122423d8ad78b260592121c28d0e3e15c43d0878714362b2c2bc853b0f361e54209828b1346147c2668301084e090c2b24a4181a2071452083c084871b7436d866f0c6a0f0412184fc94371c7c2b88acb0f0e15e429d84270f421e6c3ca86e70f121e3c50d872f08be11d423587990f1a1e5c266851f07ba0c0456b81c5036a2bb44e286dd0db619bc3058635082e13dc091848915d626dc12a825b07761e4c1b3833695db0c041ee849304b2234444e83fa95af1e3418084cd09fa284434e4a1b8e3e15c456587870af214ec3d0879b0f2a070450d879708a211a43cc878d099a2b5a50dc7870e3e15e43cd81c10ae22b2c29d84270f421e5437387890f1e2bc450d84cd09a2132c3cc845d0f1a0c0457b82470c2a185c30c86330c6a19bc27f83c30782124c1ae83a915da2bca57bcacb0f2a2b843c34af58c7201e44534af3936e0ba412c8292943707043d087950ad6286c3c68ad795c62b5c3544a1b8752070421386e70f1e0a3422e87990a3e0f7450d84fd0d3a1aa4421861b109a03441234a1b83820c1c1dc8a1b10992bc60e086df15af186c56b4aef8b5a18141144aed8c7e00e4315828711852bae36b86dd0db6) (ReplayFast.packedGroup 6 0x1d043a2874b15961d0a5bec11116be06225bdc77f03821cb2482c111097e24125bcc6fd0efe1dc44d2872c96bb0d2c5ae4b7596ea091a5bbc4eb16ce10ec3a04b6b8a9a2dac0584b5f89562d7a5bac0cf16e722dc37e4b718a9a013435646b182d6043435881a300a92dbe26084ad000d1a3e0c384b90d1d2d7e25f800696bb15345af8b5d0d592db63bf89c50ef910be5b6842f101210d4405442f885e10f44084b6d8e821d14214874296d70e743564b5f82d615343568543073a013419b825505b609cc4ad818701da04340d781d712722d7c3a487130fbe1e0c407881b16ce2adc2f0882b11361a5a5afcb5f16d308643964b5f96be2d9e5b3843d08921f5a5b3c80b08861f6a5afcb5f16cb086437e4b5f96be2d8e10c877e96bf2d7c2f08ab704321dc25afc89b16be2d8610c877a96bf124420149398f6a1c043d387b90f621cc42218491127226925aec267073a0cda5adc26f01160cea5acc02504a115de3dd85770f5d00e601c882c8a5314a40f5489f8112076444f81ea96af02241964695810e1a525aac07d13252d4e0e181b3136d2d4627684d107860eec06689b6969f0e9c2b284ed077520be417852a915b111c29588ad13492d36223867b10d20ff4286898c969713344fb4b3786e218aa453c8a70d7d2c36025818a961321a42914af78ad206642b24ae9908e154a4c2c8331141128e2518408926f05a40c048c78a9a27ca3d2c2190eed15be07f80f10b21151625884a3015d11fe23f880f11ba1e0a23fc47f100e151408c81110cf115163f781a705c60e5c25f895b1206066c1008827016111fe40d8449019e11fc29587eb0f3a1e0c0448ac3118d11fe35f86bd0b4a18dc3d243bd926e24c21d7c10d1309057619c8b3702b90b563c1853508c6203c22b881507ba11c43a4846f05161f7c21381010e2623743fe834508fe1ee41d7883507fe095419b83c506c20b542a289f2875f0bdc1d2866d075e01e419c8367078a201c06783bc88ff1ee429a84710e92118c407810108ae2054237828b0fbe109c290871311ba00ec3fe834508fe0ebc10280790f3a2a140d3447f86ca04041ee859f106a053c50183ff035e121c12a850708fe0cdc2b780af071e0bca1d7c6db0bf216fc1d2803b1512024c0f5880704820ebc46d8820952f1f7c46e8712949f12e425380ae92670284059431f949e0c7a392c02b0e490e062f68380898709d426144f5849624ca1a1c45f06850c7e175831e8903294424043b38bda0eca173c2e709e929ce5868a968e4b296439245cf85d6173a1c0c2eb07011f1622487c4949710f45254a53887a294a261c01f0985274617589d08bb3176413f478b85da1e2a3e5c2e70f9521c628f8870936f0bac4db493385d629ca471c43511c516261248588809304e4024434383e20d0a0fec4b915d101b6237806c83a7074c0fe442d885a24ca576c1f11611262e5578aa892af12c44c547eb8416255a174c02d05d11e4659187ae8ec31164576475b895e2bda004c4a900111b8e3b086e28c1f1d6c30747178f221c5a369c7eb0da5069e2a581a68f3b038c3ce44c986360c742cb862d0c8a0a142644b49886a07040a4425d84ba041c1ff4aa186a609ea27ac4f515412d1e0f8895495e71854123432f8112096c19741fd822607f2539c3a714e5272e099894a8d0f10ec18084910aa61a1c36586cd0d9e0ea431986350cde13dc1e184cb09a203345794129851a0d2c09489cb066d04a61a58128968b0d9c491489f81ee227a0dac41d13c20ad423e81b4826304c411c81ee9687022c32e4b4182321972373c6e706552cfe1d08558967b041424a8b18953721841a5846b08be0a2c495caa713e60acc1b0896715360cda43ac0c906e621d4041892a86870d0c29d4b3b860603441e14b398e261bf410c8700966f0e741c5800482bb0cec19c82d904f9006e0ac801b02b92cd608a87509667074c01f811302bd2cc612a883312192cbe3be8b1d0ef515b6099841f0ada07ba596c51f099a12442148acb09f208ac34e81ef1086048c587487389220dc427c88730aa5218e14488e710c60d12595c57913bd2ca628f822f09b2159a565c49115950a0616d8280964f1ed42bc87b8964b1eec2ba87b4964715fc3da4b21821a197258fc5710a6d2c762488b1896370ea42b44b1987ba10a41fe4b17897a1042588c49116212c5628f85b0962714ec58985369623154c28f8b1096270d5c2c24b11899a1b144218b0f87ba10a420b4b0d849a09241984aa18f9613cc23d4a89819e2452385ca890e161fcc39f87ff11bb110c46e471f844a2a821a1c13306861c7a391c3430266117c210465b8e46196a585c4510a962782584c45f0a752b961a383911539252e2308ae4834f150c2a680ae8347068c0d380ea85c70b8c4a54b078202078403d81ea960b0cbc28983fa913f0fe439a831b065d14a62888515113e14a2581c301077529d61ef8a749603133420b4aff8102249257ec2170f0d2bee0a488ad0a511a5e19b833904aa01e434b83fe95672acc3a745898b12187c131489f913e0ff257cc0f70b212bde227840695e304042014aed89ba239a575c4dd083d2ba60ea890295cb0a242114ae186920d1248ec4b31239016e02d805d09fd2b7602e8059078110de28e84370a492b6e0d7815c95a307542814acd88be11d41454acb8852)))) (q (q (ReplayFast.packedGroup 6 0x2dfa0cfc491033d0a8e2a686ac85031ec4080876a835706ac10c877b15961e120d5c80902021df20d0c81704321df20cec18101d606740ed417f8076096c0a685e11066226c58240a9826a02a40bf81d70a92152c3148a3682ff05ac05481d7026a03ac097854d16e22df40d0817f0ef61dfc16b872c82ff06840b580a9026a03ac0bf854d16e22df406c8281171d06860b580a903ae15345b88b7d025e11dc53881a10e4902a60b58135025e036401c854d16e22df434781ab054611dc0548a7085470ee415182190f590a8e097816b026a03ac076818707722e045c782a307ad06ae2a6816b026a04bc5b8868f0f8e0a2421280a98e4a06ac05443b982d6061c09a80eb01da04bc3bd877f05461cb21d7c6d70acd0dfe04483710aa61b44365885b0ca6228216bc03901b203b414082a3890e1f1c1518219086e1eb2151c76b0eee1dc449886810bd22adc37e4281807215340b58b7101b2061c0eb8b8909220a043bb8549035e104c08680ed0a9618a4538845d151a0ef45bc428182d615240768b7d030e06bc086854f0a9618a4538845d04321eb43d3825b127107fe1b3867c81b32dc40b5854d01b20ebc0eb8186833f10f45a58a0281b3000c0b58b71033e00e40d382e114662dc401c80030a9a18ac5b780d9103e05ac0cf81810a92069c170837f03fe0b5c2a589870e921e0c0728b7d0502203c3fe84870e2623743ef83b9104e03541ab81ad00860a8c14482f487731d243c1880f0a921ee440385850e2623743ef8089125a1f442dd88151136280a1bfc003011e02ca0cfc54d02d62dc45be862b16de121c0bf83b9035e203c40d8783087a05ac080819f0bc2226c501837e8c57036401c854d02d62dc45be8189030e03b408681af0a861ff437a87ed0f9a203c40f881b0f061d243dc843d0c5620542a48821099a2074389808911ba1f7c1a788770bbe2256421886b0d0628e414189a290ef147c1ee814f12be00d45078a0a903b15340b58b710312069c0768187035e2df4407810d0e921ee42a48821099a0f7421e881d0c2219dc34e83ff09fa095417b82e5072e2dd4403481d8a922844410462b96e205ac0c4854301b2207c072862b0f8f117444a47258a961524273462b8a862dc40b58189021a1d243c1854d16fa203c01c8a970ff918a60d084e6886f1c0446e87a687af1c3c46e87da875f2dbc52740d98a9a03641d78b6f149e206a1d7c0d902d62dc40c3854303ae206a06cc54901b1067e0a4812301d503662a6816b16e22df406c8287075e261c0c38181090e2dbc07686f50fda1e0c40788210e9210e428d863b03821acc35f86b50d7621ac30d85e9113618d40a7814916322bc427f84f9033e01742688a1f14150ebe2a6816b16e22df41d78543101d0ebe46481af075e0434072852107ae08ac05443d787ae111c0d783af01da0a1c31d86bf0bd2053c01486bb0c6a29640a4861b0d6621ac28d80d9112e237c21b84d1099a04ac2ed80b900a110de31d86b310d6146c2b343d7835e0ebc08685430e910ebe2a6816b16e22df40c4848716de203c1d7882087731ac43a443af8a3610e429286bb0c6a13e4266837f902a04d407542878a861ee201cc54d02d62dc45be8b5d0a8610dc0978b8b075e08ac5c680eb01da2dac0c3868f090e00e43c1880f103e206c22085491042146c31d86b30d7e1ad435d886b0c3617a444d863515e21ee40cfc5690382091c43b814f09fe018405c8291058a0ee439240398a9a05ac5b88b7d086e04bc5c58b6b0d1e2d741d78b8d01d603b40c384871726067c115841300721dfc3e3880b050e146c292862b0d661afc35a886b0bd2226c2b4856714fa2e64578835d07be0b2c27242878a92207201cc54d02d62dc45be8437025e2e2c5b5868f16ba0ebc5c680eb01da061c2438b93033e150c01c877b050e15243c242878456156c28d85810ed62d3444781c1112e1a8436c836709fe02f42b482f707720e941eb8778807315340b58b7116fa10dc0978b8b16d61a3c5ae83af171a03ac0768187090e2e4c0cf822b08260c840528b950a36086431d888f0d661afc35a86bd10d6216c44d86370ad229442b384d109960d740c384870dd21e8c3d88b9915e2145416581eb0c7a18fc1bf80130c52188c4db8263050e00e25cac54912f12dae5b583ae971b04d421b43af886e04d421b812f16ba02a2097c12f075d10de2a686ad009a1ac421b8b8b8a862e12358c9af130d10de358854d0d5a2414026854316ba2e5421b8b8b0d621534356890516ba150c0268b95086e2e5c5ca86b10a9a1ab44828b5d0a86013421b8549171a1ac42a686ad120a2d742a1804d172a05ac09c843703e607bc0728181035e075c5968b889733061c0c0848711ab03b41fe443782d6203c40a8783027207cc21b86b5113607bc50180e511a92e5e5c7877a97232e4440f4b9596ba150c40f8b938f022e4610c87b696d72dc40398b6a8d632dc42a186b116d707fc5b545098e8a14243bf4b8f84321ec25c5c77d170f08643d94817970e2e32358c54d02d62dc45be8b5d00e61ac40c381810d1e121c076823b017a08ac5c28b8b102e2e363dd82190f092e2e3dc881b107e207a40bcb85085e2e245c3881310121ecc40b81c1112d2e263bf82190f692e1e4e28a010dae070444d8b1d0f612e163968b838e922e0610c873096ff) (q (ReplayFast.packedGroup 6 0xec0da851f0f6611441a5886113ce0a0c445855b0f5e161438286390b4a025c03c855706711b262868511020210f4248883903d51b0e3078806836b1e443ca80af0a3e156c3d987ad036a1ec446e89eb0f4d06d63d6808908a206d43d789190c1e1b243d387b900762164157851103d6262c11180ed0ea227b436184ab097e153400241b588a21eb404484eb0a1e14444f187a7036a00ec14188c30c7218c442d883310ed1e461578795015e147c3d987ad0f6a115c3c8834d069e1ebc3d388dd0f621f5459381210f711f56044850f0a221f723c8c0890f6a143c28886b90f721f543d8888b0f221f764b786590446216c3a881eb096603b44f647d5811204e42878511020223740f587a70bf6050c32b896f0f5d1f1e42a81ea8cfb202c33e87da8f2b02bc28d87b68e77143439d475f887a0ff239dc495087a27f2057c219015d183e22e834d0bcb14ec0f687c68ac3115c48c4143851201b2057c1430a3e146c2ad850d0a221584307881f100e20542cc82d510360704057873b03d617942fc87df0b3e20d414482050f3a1d7c22e880f087a25d454983fe8ebf0a24585473b80f2022444e40af903e03b408080f9101e1d9c4f684ab097e02bc2a687268bcb14440f585e5156d1c9e102879c8de72b9416d85588dd7150c10287948c1f146c35845618286146c2b085990c1e20141cc86f28c1f0d9c0a1851f0a1e14441a6880106960d3c3f987d501122d5c46e8659042a1ffc42d86eb0ebd166651f881e8ac30d9c28f851b0ac2183c40f881505aa206c0e082170e560e4c3fe8727101e27fc46087df00761662393c0890a22040421e88dd133a1f7c385c1230f8d0b562bf82d48c1f0e541c283990c1d1bce10b87288cfb23743fc460f8a7e19f22b0c1430272147c28d855b100220144038561042e1c9c1cf860e8dd711440f584bd10a5183e4f9870b0aae222a2ccc50f01122a545ab4561871a157610b8726828b259c0458253118d050e0a182190c1d050e375814311b203e408080ed019e147c28d88130ff620340a288f10fba166422483010ac2157415c460f8a3e146c30786b11029183e0a1897f11b2040428f851b0c1e1ac4407460f81f20404076845113da103416d86f10de612f425485410c1d1bce44e8a3300f22b0a378c6e30ece12cc40d414590261d9440c814510191bae46c80ed020203e40e0851f0a3608143ce82190a8620543b3881b101e051625989488287236407c810101da033c28f851b0a1e081404482190f3a05140e08143013616ec419890d04aa1bca0a2c0cf0112222428d80cf040a1e7410c808911b203c407f80f9020203b428f850f048e08bc11886eb0ce619a433685a5106618d452d8a89013626ac48681450766095452c86f10fd11bae06782470ac208c4117855f0a3608143ce82190112236407880ff01f20404076851f0e760f0437586590b4a27da375c0890a3e146c287890d04aa1bac379c6f110262064406875b103d1bc62a188150ece206c407845713691bae3e2830707661bcc37886eb13c61bba4fbca890a8628cc40f497f91b2033c2878367042e25fc0448b570cb2194c30d85a50cd6026c1df8143146d25fe10c851b040a25fc3ce48d98a3627dc03c8089010208143ce821911b225fe2a5897e94770d2c35c4a378ac2091a4fbc0cf13ed28ce40a87df13c6203a50fc7fb0e520e7c40f49f78a2228624bfc543129b1ff4395839d071602ba49cc39f07120e6c32d48d991b2150c44e48d98a86207a44ec9670ff9225e2d2861b03de08ac04c8247005e2b6a43bc90d03d609545604811902611c4408484583e214ea40ec42d113a13da15cc2b9048d205e2bd85388fdf0c0427e47ab801e0f9a3bac49108722cda2eac8450859042600085d502111d2e30382268e4b040429446b1840a1ab62a1879c8b33033c0e0844900761664247462b8ade18fa1ebc25b09220cac46c855285732aac27e42b787321562157c3d70f561fbc15b82b9055e1dd4102862a8cfb085c32d462b8a861c5a314c1131619142628e8437885625321ebc7ab04321dd20acc1f102b10b9e01b8298854713e417384f68477150c15188150f061fbc054876703e204b40f7823b0f7206f41eb84eb000620842668437101e043c2358abd140a10242068b130b0a0b6c5504437967a10a44fb43d7890e1254407810f10d90a8e2a182a285eb04c402a42a38f7204bc3b382150f0502a605480388343090404a419f8e961d0c3a28747099a18ec0cec97f09f100e606c816b0a922dc41518281034215345be86b1033e05ac0018b710d620a8c14081a1007203b40c4819d05be01c4519419f835e10bc2a7819f17090b86170877a833f067c10c877b0efe0b863be878509220b5e5a58b18833f1ec43d987bb0f6a067c3b541a182d62dc41518281034208ac15a854905ea036401c854d16fa060417080e5035a28ec05a882702d606040768187090e0b5c3d6876b0e020dfc3d742d782d606040768187090e2d8c16b83b906e21e921dcc2190ef10b5e2a986cb043219ec597428183ae12e40c341a196e205ac358854901b215345be81a0835702f412341a1835606842438187035e0a043d887b30f762b2c3da428196c612445b041ab81da14240c081af05ae06ac14041a1885e153c5c283b903422d8a1dcc7b3102e1ed216bc1af03ae) (ReplayFast.packedGroup 6 0x486231812095530f8c20b4aa18a7e1504400833c9537007c13e4a9794de1e2a53dc3a10b95017e02f8a7a952b09841ff48af88e222ba4bec97d08352a4e32b86dc8e730e2439c4a8f84da11941504a7b80c60f0252ec3a714b927de23889f694e308241028718947f159c59484d3136d0ebe1f184d30b660eba51ec4b303ae062a51dc56904820efa51bc4bd081d28d6104871b0ed1086e3a6821b0e3128ce2208522944f165450581b1048d289645a8783043a1d324fcc12315f51a4e349872c917f22fc4fc8768935b096c44d8833135a248a061c0c3077d287e5578a3c93ef15e429b49e787160e744a047c5819e02bc396877f16f61f042af87c493c30014003867493b705a402a49b984f226be08c840e9043208428f8814933b116c568497f822a22ca4bcc269081925be13c866282f305e40954939826a1082412c50f1049246622f88f7869a211246cc47914f52306286844313b522de45b8700815f02bc46048c99002101a460c70110ab086410287130a861bfa3f3c7e709051c6e42a8217040a1c6a3f3c53d0a921f9c44e487790ee227655487b890ef0864102879e90b31eb410c87fc90ab1e1c107871c90a712a420748138736204a3ebc7d7101610fc3ed47d7888a10e43eb4839864224e44a6483790021032413c90f0905205e03c82c0902700140038688902312fc512411b800e046a404c0050235201618583ba900309e413987ff800e09423fbc26f04a11fa62ed812a8f1b006404647438432201a057c7430f1a02bc3dc8549155102be05787e784320814464879e8fbb1ed425287e68f1b02bc3c687ba8fb31f7c3c8c80f11ba1ff23c6c0af04321cfa39bc07904aa1cda3a2c11508191d0e057890e8e7f243c4104739873623f239bc367067d12662438499166a27b217ac393158d0abe15782f481530abc0544039855e00e2140c2af05010576157815c8e670abc5b7472f855e2d7a347c2af0d1d036615780d88e470abc47b4121855e04820e8c2af03a1001615780048e2b0abc4d74007855e001a039c2af00e5075e15781d680ab0abc02a46f3855e209a364c4b311a51b0e29e85490f3a081432087b887af0dc41eb4643916a1e443dc447f84321d243fe847f0fbd183e08c82770821140638f872b04321c72241c97910410f1e089815b003a0d8600c833e815f146c0578b91015e146c51a86ac85270cdc094c023067102be28f80af0526205428f80af0a361ac43d940af815e1c8c09440af86c202bc5c1436182521c8c0578731015e120a0dac53f13c104a6057851f02521d0c0f881b5102e2054149c51f170d07fe5c38814836b147c094880103fe1fdc04480af0e8607c40da850f12aa1f6419786590b4a24b43d94129825202bc1494129815e04a430781ff15da1cf439883c706c20e6436443c7815e2bb45c143618e6e143c286857b11161d045bb832f04b6195441a89b907f504a60578aed03fe1cf4275850f0a1a0d84213812908a21cbc197825b0caa20d428083fa86c302bc57684eb0ab61b0c29a41ff83fe02bc28f851b06c21d0c408884486c302bc0ff829395da1d1435c8b8283ff0a4c28f80af0ab607fc14686430e860a2c0f88aa711020d841e389f28c870a4c0578aed0c860e4c39886c9842e1c52321caed0ab6147c05781ff052613ac3648367015e147c39c87330dc21cfc343874907120e6c29f86428d931cbc29a85570b090a4e28f80af05261b243a187b303e222042bd821910291b26149851f015e07fc146878d07d21bcc364845f17051bce19b857b0de51e3614980af0e5e1b2629a88450af62e0a349c2190e910a4e2ad851f015e07fc14682930e8607c454d42938a3e02bc4b383370046156c0ff828d09d61e341f4827d056627cc141843b04aa1434364845f0e7e0c0414985018d2614043a4478d815e1b24397c45f08a21d02364c0af0ab614d442286c38b0a14063988483840a150c39741ff83fe1d0c3ec81f10f1907fe0948861108a27a439b41b58e8620240f88a048253117c22e8736815f146c09480af0f6d04a624181b5015e04a40ff851f0f661ec43da810108ae21844f487a7088614044c582250ce31c741c5839d0a23152c47e4501869614342888967066e01e412a883683ff06d42418129015e14343d88101087a1b24248807907fa07fc4b34129836a02bc28f87b302521ee451d87b4825302bc0da84830252156c28f87b309d6140414687b90f5e0d2c2bd83910de60cda094c55b027202bc0da851f0f6613ac2808301076a0a342418b770a221ec43dc810102520e7c38e808101922862094c51102522bd44b345018f4e140456783b50af61b0a280c7a708ba1e9c1a58a8e8907146c280879d0422146c280879d090606d4190881f0ce2083c50f47d58a7e150436946718a3614043ce8483036a289c25e853f0a821b4c1398905067a103c01086708a03146c24181b50a86152c2a6881f0da614041ce82250e511406139833d044a1ca40458671120a088c3b24483836a02bc28f87b308a221844f38289015e06d4241851f0f660d2c44584eb164e114443081ed083e14044f68407004a198c088879184461d42241c0af0a3e1ecc0da834b1116114443087910af61ee40f6841f09061f541c7838311f91f561a5833704e623f42a6898a8f2b048c2fc859f02951e4605787b50f4e))) (q (ReplayFast.packedGroup 6 0x1d442f787b1133e1b5c419873101ee041c4cf86d711360da41b786e90f461ea439a817114ea16cc19183fb08761f620b8ca7f07e22a1a047c5410a7e23f4026895b1206066c0b88003011e1c8c05a45ef88d622ca0e3c0ed0a9e04e408080f90f621d4425e853f0a82150c47e804912b6240c0cd807103b5058e3d7870112361cc42a18787041a058c539864e82c71d4439880ed01121ba43d187a9145a0cb41998b55133e144c12a80150dae1b7436d8635162e1ec407b873504be0fdc2cb85910c8a17bc26585af1456285c0b180cd038d2c5e2358b1696df0c1c46d4b578096198a48dc0ed0112040407c87b10ea212f44f687b31422246a59fc3a1071a23f2508ca110c9d2b7618787af0f5a1c043a187b70a4e0eac1b7836701121ad44198a2d11361afc2d2885b0d6621ac27585870ab201fc39889c50f6604cc56e407f890e1ba43d187a900fe03e43d884bd0ea10eae04486b5106628b435e866f0d7e1694359886b0dd21e8c3d485690ace27141d484d109960eac1e180cd16fa025a3eec5430a8214fc38d87dd167e23f2503c7b30fa21e9a3eccb470f4d1d0e18787010f5e1eb43a1854f0fb21cc450387b516632c9c4ef4a078e621c043d78743140e29cc2f94add8dd21e8c4e285690ace236c3d983b7098e252c04d80370f4d29ce435899e907728b437487a30f5215a42b383a909a2132c41d87cb0f4e0f0c0668a72940f1c0404489e583d6077447c499f8ace2714263897386861eca3ecc30f0e021ebc3d687430a9e1f643da8b2702421ec449dc8dd14861e9a3ecc30f0fb21eb2497c20d11f3150c3c348db8ace2dbc2b4483b8ad227141a783a5133e1eca3ecc7010f5e1d0c04486e90f46150c3c381dd03d617cc2fd886b11f618dc32b8a29149a27142b389ab145a1e2c17487b306de1c1419987a704be278c3d8474381121edc29385f50d661afc435885b0b4a07ac46d83b701290c3e381830f10b11bc60e4805700a90c5656e8098861f1c0c3a18b570e06279445b820501c6086440d82150a02190c41d822b047e152c187869308e207540f888f9026207bc09981a709d212e418a8504861f086440d897304320814071881b01121bc44d580350b7616fc0d3882b106626142cf84b9009a07ac1b3814f0a2e109c4868255080e0c3c3ec46f18432033c3f686f5141624bc40d86f50f9a022428b893b0d4a203c378803108c6026c2dd8b31080d24be0448a0690771c0c2808b5713ca22dc321883b125e1a4a5c0c02f02b524be10c881b08e2081407180a903e223e4599867891f307c4157483b842a20ec0d8892f16e920ee10c881b11f20ea441d897381da040440786f108c6102241dc089107607ac2f9886b0ad120ee044883b11b523e610280e30152086440d88f901da04044078463136a19e400f8a3c91f3022447c897295a300c404d48f9837e26ac47c8b74925f18542de892e92e7086437a87ed0b2a1f34067808912e6203c49d8a0692e7086440d846312e524ee04485170d4a00c4130809b127624324f2c70310ee1c0c3a189e50e062d5c1158231045e22dc10c84eb0b0a1404321823f15a224840f88945101e07bc0ff8123099a24bc587860b0b7d2b4610c84eb0d2611fc56881011382203a568c2190fda1bd43e680cf01122704407843d127a00c401a85ad0b2a1a940f585fb0bf2195c41a8a2d0ea92796381874316ae1c0c2758585116e27943498089128a07fc41d89c493cb02240e089e516e92826504843515a12dfe18d831d013d2d7e1168b5e96fb003c044832d06660c6c2b384d10f160ecc12b83e6905318fc26585ae839320a40e44b7784be0cca5b8c36f05fa0f0a518c24715b60ea4518483b90761b7a5b7c3a90f152dae1028b5f8a86038a5aec47510892616415898496af1c0c42c8703116e086404488071426207a1d9c00f0112040401a803b01e20eca381c7030d61127e24f85668e071c0c37541578136055c12347038a4e081435f85a50a862d5a167c3a70ad1093612682490f7a243438142cb85960b3c2014b578dfe24bc50e4b4d874e28ea53bc22b047e29da03fc441020214a420183fd002629d4583807f0e11281623484088bb311ac25e81150bb125564308b4d110114ee29d8955154e2814179838985660e2454e4b4d88e216125a5c0a90cc52cde36584018cf6194c200832a8a772b3429d4b3592aa1e9a597c9550ee117662ec841092c310ac4b04a7b887e26b2061c3a90185127e12383c30322127a068c0d1048e018c1e1469b897a045453d869a950f01fc5434b1395da2bd62a1871a95db12f408a869b126f0e341d0853f11f90bb617682eb0ad51a6e204855908ce161a0e6c1cd126d131616d84c489cb1c642a18a3487571f2c1d584e50d360bfc2da42ad85920ab2572c1190cc52b6e3c58566932701fc4c949f183822b8c4f8891295a313340e082470572184418382fd10d628fa504c1c1099a282412349cd8af221f24b9c3e90de21024203811902220942452c77f0d7315e453d89728be31df43b884510892273228cc77d0d721dfa090c57902410a1e1b88286893f018c02885190be207220ddc3a70a4e1ad444d86bf0c361acc43588a504be159c4e28a3f09a6127c06881bb048d2a560818a94958301741e1449f886e229412f82ad855a127a409c389102521e60e08879091d) (q (ReplayFast.packedGroup 6 0x188c208818f04ca109c3f740318f72079c076850110ee190c0548223011200c43da807f028e1cc444880410f6203dc08380c1090e023a060c3710dd21e8c3d48a8b0aa62ba41f8825f04b61b1436585bb0cd21b5c3d386ab0ca616a42b38569069e0c6c18e80cd01820e941a2859706820a2432285ad09aa1eca020c4b30081051e07686430202212c3d8407f86e21e8c3d487b7009205ec35986b510d620cc2b38a2d066611e41fc82cd093900c6076837101120eac0248031090e122c24b807f09221cc43d8846b093210443d98255138a2a4c199407f8756012407680890dd21e8c3d481010f6227b43d98a1100eb28b45aa862a80630dc42a98ae90d9619a436b86531075005e3d787010f720dc428088770c8602a4111821101121ba43d4806906fe26143db86690dae005c39880310f6a22442388075020a01fc1d1818d03e20154599866280ff02241b889850cd20334560885680eb11c424386e90f46159c2b484c708f2141417b83c3019a01d43d8849b136e13644b94075822a01060c1884f13b500c600b87310e0202243d787b900d21edc1bf84eb0922161449087b0802f1c0404487af0f720dc44c286d70cd217842dd837f090e01a43db850110ee190c05482110dd21e8c3d489ab002e010408280750f622374246849b00fe063c0ca8af7028e05241d3803107e618fc19986a50f8d01fe2da89b70c96201203ac701011226142f0807f00e904161d480b707b101fe0c78195028e00ec3d38ae5140901d63808089130a16ec4d586e900bf1ea41d140418f721ebc37487a30e0213ac2458497092216145a887b10aca2d4c4d289c10f4d005e0448371130a16ec4d586d700d21edc1bf82230dd21e8c3d485670ad2131c23c83a70752010400b88dd09361e9c4db84d911ea1eca00bc479011226142f0849d059a0b44199865910b607ac0ef81e1002e1a941a085950d1a064453e84d9032e113401d8146802f00c400b4041892e1e2a007c30f0a9e017c03a8041001e0c3c3d787ad0e02022437487a30f52012435f86b510b61694419889b0a861e1c38d8233046a08343a8807f0e622bb43d880f7020e05c41a0899b0b5901fe38087ad0f5e022451686e90f461ea407880ff135601fc2d68b550681023e5ab818a80bf0104007830f0f5e017c2a1871b0f0e08d40b0873101da1c043d686e90f461ea42d987b1020a1d440e3836706de0da40478487044e07dc0fc422786d20dbc04486e90f4616ec36b8095019a0edc3c5856483f3041c07b883302e2164453a8828838f041408380f70e6207c411a823303ba022437487a30f52089c3278655106618d44c880cd0b5a22ac1a0831d0d560fac1f781f90396273a0b0c71b02021ec407680f90ea212f44f687b3086a13ac38087ad0112071c1b38b3f10a60954204833308d219543d385b712d9017e18787af09d6010400787ad0e02022437487a30f521edc02486b30d6a1af435d8833113619bc31a8a2d02c21cc42a187870e3608cc11a81f7041a1d4457687b101ee041c21c8735160a273c1f888ab00be158c151458f898223f20b0c5430e3624dc0e340418a9e0c3c3d680410f6a05843988b310e02022402486bf050f216c4f24161861e01043da854f0f5a1c0404485430f0e07740f585fb105623ec35a8049164e022404b8a4313dd012629387b680830c3c3d687af008205841b9871d06ce003c11587010112012439885b30f62150c3c381dd041a07ac3a885f903e220d41438487163224c43d989c70f4d0a1e483808f0226198a024c30f0f5a01041b3854f0e0202242a187870092077405e8a1882c31ebc38080890f6e149c35f885b03d60774143878680830c3c00787af0f5a1c0404489850b760584398858f0e0217d43db822b011216cc3d880410f0e07740f585fb03e2195c113c9231669010638085f50f6e16cc3d880a501122614342854f0dd21e8c0fa823b0cc6002c02086590caa216c41a81eb0d4a181c0f881ef044e04cc59e87b280830ccc49182550f4e11d4020834f054a0a0c14486830f6516ce2a18787041a1d440b1c1150bdd05863d687010f5e058c0b087b08b1f249438e4163811226142dd89ab0dae1a7c33485e10dd21e8c3d4843d1176098412f8a5302c6196432a885b106a07ac51785150d4a1d7c5a7863e82c7022437487a30f5228b445085fb0bf220d43aa8a17018216b20b0c7ad0e0217d43db8089130a16ec2a1878703ba08340f587510bf612f432b833304aa025c01d87a708d2101a007c54f061e058c0078075964e1f72007c30f0f5e1eb43a181630b660dcc38080890f6e149c35a8833145a226c35f85a510b61acc43580750f6a03b437487a303ce01fc39885430f0e083451485690ea222441db84b71626060c04d87b102c2003c07b81710b1e07ea03fc7af0f5a0dcc38e836f06ce1edc07680f900fe1d44143808e8b671c043d780890f6e149c35a88330d7a19bc35f85a50d6621ac03a87b501da1ba43d1832d06662d540f38255002a159c2b483a90b661cc42d480c90a861e1c1068751112212dc58981830f62058407b81fb0b22171c5bf45a986660f0c04d805d058e0a44185803d0b52192a2d9c6e90f461ea408089ab0ade1ec42ca875b09b21eca0b1cadd061e1ebc275874301da1eb438081e702c60d9c1b9871d038e1cc42a18787041a) (ReplayFast.packedGroup 6 0x121c168818b02321dea1ecc7830dfa0dc4067888707520f0c1ac82f707571844309886b108e159c2a984c711610d6637e8783043a1d340678371043e1c6402584eb0ee61db43728b7501a206bc0d882c70ef612cc08c818a82f7003c00b858302f506ee1b881ba864f1844309886b108e26c2187c887074e08cc24888db05d722f42a942a3910e0bac15142ed8076112c0a742e78586069a0ddc3c303760b1a168c3710b5a171416386670cd220cc4238b550aa6027424d848d0396220a163c5b50c960dc452e83c3028e220c185848d04b62cdc2a941478936051c4c142c586e2124421e855310e61b3c2b1866f0bfd0ab624587ca85471acc35f86bd10d6186c33781768523082c3ce417b8dfa1e0c37287730f02033c1b8852702f6289435986bf0d6a1af410e848710d6186c33783c305ee0a4409c8177001a1dfc0ea850b08e6119c3b88a7b0ef50a4637e80cf0f02149c35e866f07860bdc359886b169a28ec35f85e90c36121c3b686e50e5a07cc1488a77084e111c3bf81d70a150a461e182c9107e03442b38b75147e23620fbc6190cde033c0db81f6832f0bb40cb425780e2035a11ac889048d08ce0e283070b82091a01ec249002207043c582570079089e44383a716e229b446d41f78786297430886130c2a21ac41985bd14b60bb404d8333058e09240fb421b936e220c1df831b0b5619a20fcc54315bd07de14888db0081071e2a1879a8377017404c419794c607220bbc0c3093d051e16282c90801010618586490c8e18f426b85a2802f051c5af800f0ef2005c020872d028e2cac3bf80cf0eda1b940bb871901060dcc0cb86670ce619a4435861b1066091c10d8333038a09540dd877b145a097c46d41bb88d612f4205419786e6065a0bbc00f0ef2005c020872d028e2cac3bf80cf0eda1b940bb836f06d206ec333867310d6186c12381c511b506ee00780410e5a051c0c9800f0ef2005c020872d028e2cac0bb836906de1dfc06787730eda1b94180848f075206d43bd843b04b606ec308861510d618cc17388da8377091c3b78171038a220c36b889b145d06d6396854302c622fa0bbc0a50efe033c3b986e50a9e065c33386730cd221ac30d8247035e06f40e2874d036a0a3408281f502ee06de1d48886836b1dc40da85d9097a045458641b58ef610ec4d64197819e0656489819383e22cba0bbc0cf048e1dbc0de8aee828f003c3bc8017019e1e0447686bd0cde297435f861b0d6621ac3b686e5028e1dfc5b8807502e1003611880cf11da1afc30d876f0d7a19bc2d283c309b60c1c04c8095001a0f9a0b8c247038a28c20a3c00f0ef2005c3c088ed0d7a19bc35a88330d7e169402080cf09d6051c38c808306e60586449809b002216a20a3c00f0ef2005c3c088ed0d7a19bc35f861b0d6621ac020872d019e051c03a872d0ee211cc27587810ef21dcc3b686e50a9e091c0b0877b02e21df436a856682e3297421b81bb02ee0f042b584790559051e03a87790f0223b435e866f0d6a226c35f861b0d6621ac06787730eda1b94123814702c21dec12d843f07fe166c1f083df010e01f44ec41618d36150c45f4147835e13ac3c08779078629ec17b877b0ec6119c4cc8504820b1dc43bf80e3045a27142b38b6d151a1b52020c041002e003c3bc81050e320dcc0a38b5f001e023c3bc41478af204843bd894714861dc2082c041002e003c3bc86b916be1dfc067876d0dca03de3e0877114121df45468289036903063bf8b7b0ee22de42f38912811f1dfc09c8b7b019e1db43728ad50c221864435866f14ba0f0c17e8b6e8083005c00787790f02010403fc5270d7e16945104041801e1c643bc8017019e1e0429386bd0cde297435d86350d7e186c09c81f30ee61db4372804106ce01fc5bd877f0b0e091c223876f0ab208c424389ce80ff01fc03a824680ff04e42a781af036e1d3425b85430a7e172c523804d1092014c06b40418a4e1afc30d8139019e01045bd877f048e111c115895915f501060208075845a150c3b4404980761dc2020c4eb0d7a19bc06783c305ee030c35f861b0d6621ac3b986e50a9e2b5406881af036e06c43a6858d0b5a12dc30482290ace131c28284270d6a226c35f85a50d66033c3b686e5125a026450d803b064e22343b84031896a156200bc6fd001f0c3c38087a90f461ba43d787ad0112003c3dc85010c8621dc111801701da079c01880410f6a012442587b1020203dc0838731112207f403a848703061534178407586e22a2c2a98ae907e2097c36286cb0b7619a435586530b52041418d831d019a0d042cb85ad0c8a06640c9847a80931ed407687af0e021eb41b8822301121e8c3d487b7009205ec35986b5090e21ac4198a2d066609541fc82cd0f6212742088479089e11942b283590516268a020c30f0e021ebc3d6800f002e00c43dc808909d6161402080750e6224843d884911516096c3ec407581da0dc404486e90f461ea408087b100fe121c245849713da1ecc26680750c9e1954435863514722d4c4e08ae30f4d01d6044807480ff0dc437487a31516154c57486cb0b7619a434f89c10ca626ac08287a7145a0c0422482570f1613da020c0ed06e21ba43d187a90f6e01240bd86b30d6a1af435d84870916125c248886b106619bc31a8b510f622d3c1998885020a18fc12a80151106))))) (q (q (q (ReplayFast.packedGroup 6 0x16f40828a5511b50346067876d0dca091c0e288db14ae1b7a006c0cf0019027e2ad8321001e1d3400b86fd00021e0c03a80c30e5a2cac3bf80d1019e1dcc3b686e500fa021c07b80e3013e0da41b7832502c61dec0848a810c2619a436b8170813f033c119809f0c22184c30c886b106619bc113409f819e221c1d383a9046601f43b785ad0b8a286c04f81e301ba07ec30186010cde1b5c0bb40f78ab60c8400780010a861e0a068c0cf0ee61db4372808306e600360db800c8187156c190800f00021e0c37e807500921c64067876d0dca1ae407b877e811f01f411a4049814a139201ec5270d7e1ad430d8833008217b401e4041819e05d4123403d819e1af43378a5d0d7e186c12385a50d6621ac04d88df05460dbc0b885690752065a006c0cf046607dc3b785a30b4e091c44383a7001a199c339866910d616944198567013600f4199400d819e08cc0fb876f12262dc40b886df0b4a1eac04d40018ab60c8400783710dfa1b940678001043a00343c081310a4d00362ad8321001e012400681f10e5900362a7855b0642003c37e8001144a1dcc3b686e506e2005c076808f09d60034425877a801b0dc406788870752040c07980410b2e164432580d1006a00ec51386130c32211c33785530786126c18540018092156c190800f0dfa1dcc1b8854f002e03b4116876900021e040f9821f144a04e438c800d058e2d8a000c55b0642003c02486fd0a9e005c07681f10e5a289411f80010ef6033c1b8854f0ab6212c3bf858513821dc4489830113e219b426685f080031dcc3b686e501e6040c02085911416000433985a506bd010603e8040800317fc2b18371019e0f0c52e80f3020608bc118823f0b2e00042c8862d0bb6282c1af8b3b05fe06fc2dc828514ea04ac09f8ae68093156c190800f0dfa033c37283710a9e005c07680490f02149c0be821f144a1acc35e8aaf043a1c64435866f01862d341e1817b026304c4151417b8152121c3b686e5045e0ab45b1811783ae2c3432e40498ab60c8400781170e5a0dc437e80cf02f6221c1d383a90a9e2894557821d0ee61b9459780490ab61bf4067877f0b0a0d6448941178ab60c8400783710dfa033c0bd88870752005c08b808e803f007c13d41178a9e28943b9876d0dca03b42ad81170ee200ec425877b01a303cc08180cf06e2026402085bd00fa1854335859101a2289a0bdc55b0642003c1168769045607bc00b86fd02f61cb4099877d02460dc42a780ed03a21dec0208b1101062d8c38c8a25058f152c0fe821b8a9a25020e8c54f0ab62af42c2884b144905ee11581ef024608c411780cf0ee61db437283710a9e03b4512823f037e05ec3bd41bf86e203cc0208a1b0b5a0d7c01a85bb0b7e211c2cf855307ea0532020c371008105ee2ad884b0efe161429b887b08d21df43b884cd13e104c61b880cf110e05f447686b30d7e1ad435e886b0c3620cc337856715aa034453683c308f206c416489b6808324b42dd883315d20fe419940178ab60c840078017008205ea08bc34f12ed03060438ad080831e0c1b880410456045c06081f1124207bc3bd812302661df458889df0efd030637e872d018208b411782310f060dc406787730eda1b9433986690b4a20cc4238b550aa6289410f848705a20d7c537848b0b1a086c2e4809c81831cb43c183710dfa033c175877f16f6030416281be822f010411680e3045e08c411587830dfa033c2c2830f03e211c40988907022e19cc2d28099005e2894457815f8226197208bc4eb019e1dcc3b686e503a2015432e8057007e0b1c0af81170ef50bae11682eb01c50c3e39684eb045a038c11782310f060dc417586730cd216944238553144a087c24382d181c61c6405480cf0ee61db4372835f061e0b443bd430f819e026401d87710cba046450242eb845e08c406784eb0ee61db43728783144a087c38c80a90cba075c02581470ef60b1c02b80550a9a06ee0b4868e828f046451e40418f060dc437e80cf0ee61db43728887043a0e9c1d4874d008206ec09c8359078607c417b8abd0ef6051c187877f08e207542858327090e0bac0bb43598f061dcc3b686e50cce19cc334886b0c36211c2b38b750aa6131c0d784870d5e1dfc2388502837f27043bd41bb943e1cb40dd86fd0f060dc404784eb0416033c44383a9043e1dcc3b686e50cce19cc334886b0c36211c2b38b750aa6131c0c881af037e121c168850308c61dea0ddc6fd0f060dc404780cf110e08743a6821f0e3202a41d483c305ee0d640eb8326809f12cc28540418f061bf41b88a1f043a1d343b986e50b0a0104024c471027213ac0678887075207c409880490cce19cc435861b0ace2dd40c886f0809304c40ea8139019e0f0c17b83ab02ee1b7c36b8897108e04cc2a984870a0a152c2744041943e1cb427587830dfa0dc4067888704160ea410f87730eda1b941ec80410ce6186c2d28b75037e06c4168877b12a6012404c40418e5a13ac3c186fd06e2033c44383a9074e08743b9876d0dca0f0c1f386110c26185443588470b7a178c2b3855308f20b2424e81bb009e29f4221804087cf1e0c396821d0e9a087c38c80a906b30d6432e43d989d61e0c37e8371019e221c10e874d043e1c64054820b07521dcc3b686e50a5e075c32e804b07b219cc334861b108e2dd42a981bf0362) (q (ReplayFast.packedGroup 6 0x36629083b50b320b52049c4b906220134172827f004a075c48140398432007401c84571522000201cc001003a00e4036c357154a01b201cc28b000200742bf821f0e3208743a68aaf069a00e2028c5bb012d00e6475854b12820c441cb804d07b61bcc0b48280803b0c8401c80510e92206c04980e1003a08543b3810508a2140450f813d01b2101c25f81a681b303640b1c2710cf104f650f847f0a0104160e087ed0f9a1bd40008321101e1e443ef820501c6058c4ba802f027a04120b1c101087a02240e085df0bc2178c435882b11362c1c0f5851503be159c54a859109a22bcc09fc0bf132904f618681a6803b038404980510e9200e4190822d01c6007445a850108fe20440d3413181b61d7200ec22d01c6000419087910fbe11741ab88b50a0203640d3830d020a0a24158801d054104161ab845d11310386028878281271c4c028cb630d26014410c877280a30864028408f8492093c1fd405180722d94049820b01c6087c082805109221dea028c1c1082600041da876d0dca1dec21e8a23098e132c268805114de154c1b680e10262040c04740e18eda162c32386e503821dc40708883061202fc27f8aab048d03860658035048e18544df85e312d1014621e81c10da21b2c30d867b048e164c05f80cb00a21fa4070408f838210f451184d1099600ec12d8131138603cc17d8305027a154c1b6863f1106164405f808e827b1b44365861b0c66091c14a80bf05d104c61de8ab681272d9401c822d01c6087c2ad8093090e12443bd845113da101c0128a250e322c2c0548252812708b4071821f01261dec082c451144a1c6407bc0a90a9615344a084bf0c1e1972049c241043a08c411781c1082600041da843d0eda1b940778a6f0aa60db402b8035012601f4043832914ea0fec56c8680812700d43b6843d0382104c07b80930b7616fc44d86350b2628ac0bc40f7806a104c000814d02fe177c546877110d60d5c43140ef887a1b4436580e10b4a19ec2c9812b0bae176c50d8051006a024a070c43d0da21b2c36685e90ca619ec31a895f029a164c27f803501ea16b41bd825f14360d0418e8330818702a454180b480cb00a4015814c80af08bc11885ad0bd608b40e0878f0f1628ac1ef869d0d3e11ec44d8ad6807300e43a486f50f9a1fb440d88150fd61e0c38980e300ae0b9c10a84cd086a070400083b5138a280436f86db0c3617a431a824709fa02fc0658045020203fc07881e700ca19242d68309024e00ec0a640658c4e0d04250831d075d015e01c881b0e9220543c187130fd6038c2808a25064211fc0d382c3051a1bd43f681c10fd6038c1208089086a015c01a81a7127e03b4080880f08d225e202bc231045e133421a81c100020ed450585b50c461994325830909fa1a74354869f108621ac2f4883314720c641ae831b066221341ee865e80731a4c5b180c3038200041da8435099a1fac10e80d101ba289410c86fd0eda00e44e28acb14021b7c36b86db0916125c2a8861b0bd220cc3058635048e13f405f80cb008a015c06d814d024e16b444185d314360c6c08580150661015e048813d065a144c20b4045886a07045a4814f024e03d201cc0e30432087c38c80390eda1bf40e0843501ba133406880010ab609042a580e101de121c2458497020a03b409884fd0d4e03dc02b803500ca01140c5818902d2076a07bc54b0eda1e3c07b835b1282256c18989da826304c41828a050ee104c617b80f6820b1db437e84cd086a070408284fd0d5217a45bc814f006a1e3c07b835b061a2502082c2f701ee0c143b8854d08d2101c134894081ef1db43c7835b12820e5c02682e504ee197207ac03500761c1a077c1c1086a037426680d1043a13e434e86a90d3e210c2d285e9108e29bc2a9836d01de026401a813d15521e3a077c231045e133421a81c11692053c09280350f1e16b41f185af0bd60592070c4350ef60b8424883dd09f21a74354869f1086169444d8847161e037e1fd8553027a0ca404d40dd94a221bc52c40d1805a00a4015897d0299030e0ff877c813f2d8c40d4017886a005a03fc22b048207bc2d0809880eb0d344ff4041938a26ec1b1403d8496093c20a401781fa125416b400d819616b2000c55b00020c8400787788003156c190800f002e1bf4372876d001a1e0403f80010a4e1afc30d86b3019e010401e807d010e0a8c084832501be038435540018ab60c84007800100ea1e0a03fc55b0642003c37e800d0f02149c35f85a50c36033c00b807f0fc2091a03fc55b0642003c00086fd001a1e0429386bf019e01fc2d280c10ee61db43728017045a08bc1188a1300fa0d7c50585ad0b2218140778228801b156c190800f0dfa033c3b686e500021e0c00b80ed00ea030c3968b2b0efe003402086110c2a186443585bd0cde29745b880d1013e026c46d803703250346243849510da1dea04fc55b0642003c37e808700fa033c00080170f0601d4061872d16561dfc00680410c3219bc0ca86170c6a06f43b9876d0dca027c18384fb099606d44eb877b01ea165a04fc55b0642003c37e80cf0002005c3c1807501861cb4595877f001a010430886190cde2dc452e886b0eda1b9446d400d8ab60c8400780010f061bf4061872d002e01d4595877f019e1dcc3b686e5013e03dc006836906de0344308861510d6) (ReplayFast.packedGroup 6 0x3de3c0803900ad037e03a80dd045a1da43ce80af01bd023e28d80dd0a4e1afc2d289f501ba146c29386bf0c36032c359886b0d6a20cc2d28001076a023a077c0c116e2297421e8a2b0c7a175c07783fb153e0ffa077c43d04aa0a94150802f05ee292c098407f845a1ab203ac54300af13ac2ad8045015e147c28d87810efa015c39689451232161202bca1f09d601140578783043e1c6428f877d0a361e0410e874d00ae114407b405789d60114057878300ae01d428f877d0a361e043bd849100fe2a344f4877080ff10f406e81c10a3e143401d81c480af13ac02280af0f06087c38c851f0efa146c3c080570ef6114410e80f70e99015e117823109d601142af80dd038202bc37287730eda1e0c28f850d09220b1421e821d09f20904354869f01de169444d8a6f0aa60fec1b6832913aa015a03ac4eb008a02bc28f877d0a361e0403f81bf01ba070409c84eb008a147c057877d0a361e043c1850d0f8a112401d877900ea1dec24881c584b60fec4e186810cfe19ec182861b0c6e1a84123829509f202fc26882e880ff13ac022851f015e1df428d878100fe06fe4e3877080ff03740e0807e836f1fac3ce407f889200ec03f40dd81ba02bc37e41b58e361c620d0c45512fd037606e8a670dfd037627580dc802f06e400b419f822228da0cec50f0991065e0578a0e828b0d2c0a2419588aa15b20bfc433103904162be810482f70d2c29d4179849e29d20b2c0a51469057e227891c829f11543a2413f889e1b22095c3911025042e25b8a4e821312bc2a240f585ba2a6a014c02900561b840e08447029903762a18045803a00041da80450dea207c40d80910a4e1acc35f86b510d6186c2d2883301ba022407a80cb011f198404740f5803a207c06fc0890a4e1afc2d281a081bb01143c140d186360c62048c713008b2d8c10c80450dfa024410e80d10a4e1acc35f86b510d6186c2d288331136211c52885690ace29bc26384cb09a2032c06e807d010e2db409986e50eda04e44a588670fae1dc43bd825b092224c41fd83e10211037633085cd14d1032e06581c5048d036e4e283dd148102461168769008a03440488431087211143be877b13121dc2048c0450dfa034410e821f00021c643a680a90482057c2a5854d128201341cb88ff00f2030c0e686f280bb082c37f4045803a00041da804500ba1d2437a881f1036070422385250d661afc35a886b0c3620cc03282470e26022405f80cb011f159c2b484d10b9d019637a87ed0f9a169442d822f04621c4c04489d50482282c06089710d4a0ecc0f5405d843201163c1877f0e5a1bf4022855b003a160400083b503820174068898d088e1acc35f86b50d760374435861b0b4a17a441988470c6a037c41f85670ad202f41d2808f0aa229b403284d1019602fc0e0800d152e173404880db1435037e10e844707d2070411782310482296c06080df029a053c06d810b134e04aa06fca6f038200d401d80f5144e13fc27e86230aa2197c536832b06362a5a02ec1c10ab600742c080d1131a111c35f86b50d7603742f4889b108e18d410e8a6f01be01743bd40df931a1ad44238a6f0d7618d435e863710661afc2f486b310d6070422380dd000220fc2b38569017a02fc06584cb09a20e9404784910aa213b437787c3027e0c6c2e6862305d20cac04882970cbd017622381c100b9034600e8780811f223c27f836713a50176515822f03821244447808f0b2613fc1b686450bba04ac0a6802900ba015a022c0df0dfa1e0c3bf872d099a0fa400e8001076a10d40e080d1043a03743c0898d00821acc35f86b50d7608bc11888430b4a17a441988470c6a00f453784fd09f203d402280db048215440608b550ba1037e0b280df082610bc00e8001076a1d2437a87cd0fda207c407881b0382149426686b30d7e1ad435d884310d617a441986950c6a16c427e84f9024a0b240208a39046201141fc873506360d7419540df81be1dfa0bbc37b0936154a06fc413085e007400083b5099a037c40687410dde1f8c29281c100821afc35a86bb045e08c412085a5108e18d453784fd01ea026206fc413003a156c24880df0e8e067c11f804081bf12441ee84cd03822b2c27c82d704821a74354869f1086169444d884701be16c20b8cb090db10596389801d0e1e104c21784cd0df20704388870d0a4a12440ce409f897e12ac4a0401d803a027c23588f70001055e2bd896a813f027c000857b12d6007209ec1570ef9027e09e809e82af15fc4a2413d800200742bf89de813f027c09e8b61101d04f600e800116e6055c3c1813d02ee007400084290fda1f3437a81650fbe271412d80890dbe1b5c42d883311360cbc0b88b0482ef1fb43e686f5003a000411581f103de048c09988150b621a2c342885b1066226c0b287df065e10b40b8c517113d055e00e81f102ad003605f800c8067096c498829907f62c1401983e100fa04220abcb73003a00040ab821912321df20abc491003a104c21483dd043205c45658b6d048a1b7c36b86db0c36169444d88470c162c741fd85530b6203b4194812302ad05c611f8b2c82cb0d5c5ae413d9232205200ec01d16d6007401c800081c71b04071853f0a82196a071c395121100e62bd854301c600e445f4105896e03862ac83950bf900e65388399119d0076000801d0072))) (q (ReplayFast.packedGroup 6 0x1fc10c806f0a0101fe03f87188123087c551406d801e146c01c8045144a287c03682190e3202a432e804b028d01fe0548465136a09c432e406d8072289450f800f0a36011429386b510661afc2f485a50d6621ac00083b50dea1cac3c1808913aa01b403787df089600ec48a8065017e09142b385690f92173a037c0a908ca058c4da406d8152046433c4039801a003c28d800100721dfc02ec205038d00e6257857d0a86156455a83990412038a00fc693144a119c259811503aa062c4da82dd003d00ce006801b00721c3c59c84af0afa038200dc01b0e1100b62be871901a21d3200dc01b007200343878543020a299437f401b8e26017400d8713001e146c0488039043a1bdc37d80a903ea00b41cb8159006609ac1584039801e146c000870880671bfc37d86f7012600b2007c00f007201bc019806d00fe0e6c3ea406d80da01ba03fc8e50fa901be0078781001e1fec0068819007202bc06e870280db0d2401940398182003e0198b470066003c4f581a700ae00e4019800f00da01fc03785430f3a05ec0e08ad50c2221ac1028b6c80df1ac43bc406d8af2290a01cc00f006601b45b5803880db0d5c1c8853f0a82010e1498337003b099c3ff400f80660d3c0078783015e00743fe8877042e077a007c033069e010c0078219155e087c512871901522d6c32e400f80660d3c007800d003a2d8c057851f08de17943be404380660d3c037806d01b6010c10c821f144a1dfc5bd877d0ef61c640d08aca80870d3c22e8acf0512010c49c87f681b70d3c23489c104da2b1c17a833b079a1e34154406f843200e2021c2a5054201bc02183cd06c1036621480da807300cc3bb800d003a1dfc28f877d027a050a019c0390f021c9c2a18032818f0cd403a40398066156c01c80c702ae03ba063c03901b200ca01cc033034e00e408d803300ae156c063834b036e150c0fb879d0506079c4e6817b035606f20dbc34b02430e4403a40c7807200cc02b8121018e150c0db800f001a00743e28802836f0d3450e800d036e007201cc0330072069e358872c807300e427580330a86069c3ce400f8eee02bc00741a7841208140d341b7815e147c28c40c78ee21f4c057801c8073015c08d80330072150c3ce817b036e031c0f3c2050ee1031e1a580c7119601e456181bd840a1de2063c0c70382091c30c866f037a06ac2478283158906f62ae8778836f2d9c0db81bd007600340e087f50dda1ef43f98ad5019e0c043e78617107a21e415c825907f218d41d483a711c21e2a01cc03316d600e20dec67d0efd06de3e9800d0fb501d629f854100e9003e2ad800f0eed069e452871882f708143bf411b80fe00ca077c1f102f503662ad80d9015e055c00740d98eee07c400689f70efd00ce01980c1903e08643c0408f81ea0cf2019c033011e03040db855b01b2114407787fd069614d42c2854b0a9a042446440ef803a02bc3c140d98ab6208400e87fd0696079a047c03301b21ff41a980c10fd61e74047838f034d036600680d9103500ce01980ef037a046a0f1c4b1080d046e07780330182078c08d829083ef2a9c1b289f28237156c0f38451111616142a5854d1002101c19d840d096212cc010811a83cf0a2c46341e3869600ca0e2c54d100103be10c829100660d4c060854b0a9a023c1c789408067156c01980ef01ef02bc00740ef81820a443bb80ef043e289438c80a91682212a019c0c104320d3401980f6837b156c0de414582462c52060c145038a030410282170f3a0d2c0efc72b0642190c2a580a9129a06520e8c08b0169068611681a10f39071610c8145828a1e0a0dfc0f5067d06f60f88954834302a40d041ab83821c144a18ad4828b082c3ce821f0182156c5128719069602a40d081450a96279a0d0c393032b0cdc149825083270d2c49540c1818202bc00e885882b30c4425c87588183015c0ac80c10eee1dec3c187710ef2003400e825b06e2033c3bf850f0a3e0cac238877d0cb204cc0f8889681bf0a3c04c40c182b2015c06f850d0a1e1ddc372876d0ee61dec3c187710e5a1de401d825b08860dc406788250dce196432a865305f2169441a866b1512030446083fb14ba01f4418415981ee15fc06f851f0ac21df207bc77701df00343bf40df803a1dda06ec57d042a085c3b2872901a312dc15b40cb898e26fa047c54b0a9a01d6400833680af215437e40338afe21f2016c54b0a9a2782015c02d0056106200dc21f0e25003606e80df001a0224047800d00ea1c9a006c0df00ea015c2a780dd09d60c843b687730dca1da400d851b0a4e000402086b30d7e1ad41da877d10d6186c52685670ad2032c10484c70e32023c1cc80ef006602fc00685b51436199409988670ef603445404033864213ac06e80570a9e01d406f801b0a36149c35f861b00021da41048719073203bc09c86b310d6159c26386bd0c6e1ad444d883300821df4372876d048e06f427784f309e222fc0d0877b0066272c3b840ef96f606ac523401b81be01d406e8781003a147c3be80ef123225140f881330326117c1a18779032a0c0426380cf0ef610ec15c81af037a056400d8b210e9903be3c0801d0a3e1df428686e50ee61db406f80dd09d62dec39680f70ef2033c3e28ad5151a1dc430986150c2e18641a789e3051220cc44d85bd0bc618d433780ef0ef5) (q (ReplayFast.packedGroup 6 0xb342cb86250fc9007e0548229017a0f0c17b8663009602cc05081c7003e09dc17240ad81522b92055c7b110ee02a457280738152046c039896f067901ce1ce838b038e007a011c00b0f6202bc3dc8139044e1c0403980890a4e1afc2d282110f0e02ac3d38915017a190c05480230cc6012c08c80b10142071c51e801f0312062c17281690626076a011c2290152008c33140ab8f72002c3d882110f0e088c3a880a9015609c433140ab8f72002c3d882110f0e088c3a880ad0a92002c3d884530f661ee405584eb0e0201cc05785270d7e08442d286b310d6089c29086e90f521eec2c08041147202ec1d2829f017a1bcc4b8818d006a0e8a056c2110f0e02a457284110a9a071a055c7b900161ec43da846501561ee4108878704e22d2c32140ab83be26d40fd40738f5a190c3dc807302360844054878680e70d1c43f400b8202110405787b90a4a1ad444d822310ee1d44054870104661eb408d800b04520d9c1ce838b05e2198c11a804b090e12440c381d70f69002e05784410a4a1ad411187510152040411987ad0236226c0058367015a02ac1ce838b05e2080c11a807311ad002e11187510152198c05e8441015e149435a884704461d4409c804b0166080400585528403028402584910f6a075c100868e846b18bc1fe400b8202110405785250d6a1afc42d800b04662c1c44d85a50dd20b2c2a8859308062b4c2c44233815e149435f885b011217d42a88528845302a45ab80b4844f06941c987ac803f02a4178801f0cc507ee2a7864283bf153c1138642837702bc0ee86aa803b09bc00e41b784521d420aec55b02b9064e267812708350486090853d0326114423481ba832722e40c988450e6206dc03a81ba832709b446988a90952028c39c833e80eb0d2c0c980750f61064e38087a700761ebc1a587bb082600641f481930506230c31c863110b6169444d876b0e0200ec22486e90f521e8c080869706ce1a1c04b813d0f71071e25f84ab11f901d600c84eb00ea222c48b81bb851607da03ac5850aae01d200cc1bb003107162bd85710379006600c876a82bb0d2c1a681bc803308cc39881c50fba071c28080190a6607ea00cc70100321ed40ef846308de1ec43d388dd0f5a057415a82bf0a2108ce0f881c4843700dc14e41e383c61ed20e2c7b51082086c3d387b503f6118c3d888810f5a1cc40e2876a845312b42c7421b84361ed2113c11115c9086e23781fb83f61daa0fec90107421c720fdc1df0a420d341a586c30379079e0f8873083c71d4444880ee83bf06ec29a41c783761f7443b40198ed600640dd87dd10ee14045a581bb0fba190a0e2c8dd0e01006600c87b90ed606ec3ee40198a9e00643d6808b0a021daa00cc0190a9e190c3b541bd81ee1eea00cc7b50042008c0e287b10ed600640de873103761ed449d8700838b118c4da41bd83e222ba077c0a902b203bc33141bb83762c8c3da8b25164e15d42bc898b0ed603dc28081590152198c02580e30a220e744b341bb8ed61ed42bc86428357152c0e241a78b86154a0d0c48d0aa50566054811a82af14fc480873909760cf4051840e827b022404087ad073e1c7208fc5670176159208ec355122d028e3b581570f62028c01080ed02b21cc408e811f027a0684046413d8ed602bc03c854f011a02a40bd8787164e0774453813c834302a443b417b873e05962ac85410e65058e05789808147028c0acc76b02b21d44497864282b3008408686628147028c0abc76b004201e40768157141a190a0abc0af0a8614fc2a08787100223f40ee839b097601d42038559084e14b43db8149914e1492051c7310ed6008403c80ed0f62047408f843d01ce0234054878703ba07ac41586b510ee14fc2a0890f0e660e7c47e863b0ab201343db857b030e028c12b80b0828f10f433d88690e7614920a1c347066d01fe0dc807e827b28cc3db411b8116198a027c467009d045e22d84de821708142a1874e820f150c52f40b7816e0262082c1f1110103be089804b0c5207f407184a70009038e1c58932804f012c01384c302de0602070c473022a09b44da40dd9002078a06dc10715f10346413878481872a0413240c186de2dda004c0090ca2129440540bf81e60d02036c2050a861e82000c0bf000201b439f40bf80da02fc037c20500dd02fe000890f00da1e0a049c31b065901fe21e80fd029101be29e85490f3d01b600080658a9e0194241878480cb153c2a48a1e808b02dc04a403983ae141a016c54d000d007e0258188800300040b2800d8a860242000c00f0a360004006801f143e06d445f839902e600b4102879b0afa26f200fc543003e003c28d8045144a1a4c01c82190a0201942a6810a80cb02a40ea86290cf100e6512871900da02a40ea86290cb9007e007851b0a4e1afc42d8001001a007c50f81b5117e0e640b9802d0112081401c88510f3500b6016877e803f150c00f4039890e1b8c2208724803f007c007851b0a4e1ad441986bf10b61acc4358001076a00e440787830882022408080651176261429485670ad20c8c23c838080732894007801f0a36011409c800104321c640548039023e0084025806f070e0e5c2a5894080df030c05986f30142075c0dd4039807201b625384b9043500e60548116803f003c28d83210072011450f8a25012201b400f8693022a) (ReplayFast.packedGroup 6 0x1cc3aa430580e629a217fc0730c790bee039864485f301cc2d642f580e618fa179c0730b290526044814882bb057415142e38a8214fc2a182f311fa1dac3c384bb05c6103c16c820d0ea200fe2a1871b031600fc0c442f3833e0bae4878543055b00cc4ee419f8a8214fc40082eb055a0e6c29f854110020cf40518543033e08142fb88be833f0ab429f8541100200842a18769040e1d340cf82b085e3003c3db42ad8a7e15044008021000e0ab2010c5410a7e0084002839b06790bbe003800505510bae20784bb014b001c00282ac811b029404642e9800e202213fc1db032a0414135824f04fe007415042e783be234a170c24f15c10b7603a853885af070445642b38a3605c60b8856480e701cc3b940dd856603720c9c4350325010e082804285ab119c4d442d1876a1612166c3b50b05035e1da80d685970ed42c342c9876a0bba163c3b505e50aee1ea82ba858b0f4c15d42a387b60aea135c3ad057508ee1c282ba83c70e0c15d41cd868e0aea0dec3d1057506de1e482ba83370f3c15d4195862e0aea0bdc3c5057505d61e582ba82bb0c4415d4159871e0aea0abc3950575050e1c982ba81ab035415d411d87220aea08dc57d0575042e1a982ba820f15ec15d410586a20aea00bc5730afa005a021c53f0a82010a07bc24f0319031e08a829881770d5c15d40b1963e14dc2bd801680eb0d3415d407380ea01cc3f680b1001e1ea2058c53d0fe101d610c87a880e701cc3f887a900df08640374073815e294436c88690175008e0548194802f008c00b800f090601b6007890e802f008c3db801909d6005c2c2806d0f6201cc490873080e7005c01187b7003201b43d884eb0b0a06f408e817500e901b63dd80170f72008c3db801909d6161405786e9037a1244036843d042201cc47184cd0cee19ec43586a1090101ce135807480db005c01187b7003213ac2c281bd020a1cc200bc54f00461edc00c82bb037a1eec036820d04421e7438e839f02ba04843d880170e6208ec08d896680db2bd42a08023037a1edc3a8839f0f7606dc480815d009a0ce4051890312b600fe0cd810700aa01c405840238576008c03687b90e021eec0de88ed0d7e169401f839f15fe1c7201fc06d037a008c3dc87010a4200fc2a1853f12021c6c3c386a3041a15643a880730b0d00fe03680230f7206f406387b100f201b438087bb11da1afc42d81bd00461ee429085430a7e1504480871b0f0e046c10681dd0ea206dc0f5803f02f604042c381d50e61031e55080c702ad01160228b1a80db01b457a850080db0854011806d00ae08143cf876700021ff405482a30116012c07180f70a96001207bc0010ffa022c1ce8275067901b6036821501ee0e7c02b82050a42042c2a181f90b0e14fc2a085550e2e01ce0eb803f809a0e7c4a881871092039c02980d700fe050a011c219058a153c00587bb037a1cc4111875110ee008c05481e302b2198c0258113039a01cc3d884910872223c1b3807f0e46035c01f80268197032c24e42c58a9e140215dc2bb0f5d0b0e141818c85770ee415d42bf82de12ac0c4417581f605d215dc2bb0ef104ae11381d0808704ac02142bb85761eba0a2c291028a07ba15dc6eb100d0ae635a8935130907de1a78895050100de01b882c82eb0d2c0fb414b829605d40a642b7875202e41df42ad8cc60aa633a829d85620aec15e829d05461b4a14ec521001e193414e853d0cf10a8e0a18679053b086432e41438cba198c10b854f0cc600043df8251057a20e414e81430d110a7e0dc84f8853b02bc33180010f7e149c35f85a50a9e24b415e8079010220e434841a786e210ec12d849107ae144c0d340ab8a36003a03ac07501550a6648880aa822f045c055429792ba02aa148c94f01550a3e4ce80aa82bf057c055414f829e02aa146c939015504fe09f80aa825f04bc055428b90c602aa144c8e701550a064e380aa84ff1d84055427b95d602aa13bc949015509ae56780aa84d32b24055426593da02aa12fc7d10155096635b80aa84af23c40554137826e02aa09ac1350155093e14480aa84971384055424189c602aa119c4dd015504ce09980aa84531144055422788b602aa101c4550155080622f80aa83ff118405541fb88ba02aa0efc4530155076e22c80aa83b3109405541d1884602aa0d2c41f0155063621080aa828f107405540ff882613a207dc413051503e622780aa81270db404940f1887213f2077c0cd06290056284801507f5021604281d88067000401940db860e070c27f40cb81b618fa055c0ab0f6502ee057852681571df40ff8205015502b61b585528157150c3cc407f80960742034c2230f71005e00c80af092a10f403489fd11361ad44c087b70d0217a403f812301f21c040dc89a50f4e19ec35081730c8614f43dd801709f2032c3d940698e0205cc37480ab0f6e01a432140ab87c2145424a843d037203e40578981115a051c35f86b50d42216c2f4889b09fe2c1c0f580fb08060bf4044858880d30f743d981b90e0203e403485f90b3e269403f870b0f4d01a628a870101f207ac03c813d0112259c3d640238c8621dc0ea80ee8017002c3b5401f84da2ac2005c6430f72008c3d7800b0f6202bc37487a30a4e1ad435e8833108e19bc05587ad10ee06941b88993015a007c03c80690aa60ccc38080ff01e2)))) (q (q (ReplayFast.packedGroup 6 0xafc5ad87df12260c0421d8aba857f0d2c1a4881f09b61f7a08cc1b5009609e408c82bf10720cf21b4c08b0cf10ad63db80010e21037615a80dc86b7076c1b4835b078d011e1de80470226062a1b4c1db00022d92196c54901a1076e3d287fd10be0cb2003c09b020a09b40ca8465151e23a41d6800683b30d240ed82e1049e0e941e0809905ee2682009c3690025051e0a380170a86081455940e5821a03940ec43b5816a06d2132cb5904c9042618d83c480130024084881a85d3255c13688e904ae0ba4109c2130a9a1da21d9c225059d0e361c681b486bb0d743b8438b871606d218fc143063d0eb60ac88f284e309c41d9438580f202040a08262863f087c0da423b878e1ee209bc54701a100c62a08030823707bc09b80548063046c29f80a5047600c217fc06d0f010b3e3db800b80161cc214bc1d7014d09de39e873100021be20ccc107052d055e45181571201008e43b80230a0103361dd8aa6804f022c013405b819a016c4b84147842a0e120a0c1430369049e12a86bb0c6a1af431b89c9028d03c61538276816f21ac421842b0a3a133458a82fd0722049c07888d1038605042448493138a02dc18540739056226c42381eb15e21cdc2a9406190d602bc15b8073059e0e9c1c8819900c2017a039c2f50d4a02bc47686bd0cde1acc43582b705fe0ed403985f5063d0e6e1cd80a483af13ac00c83cb079214841d6418583ae072c0b781848797086403643c98a4215243ce84eb003214f43f543c78e2600043fe43ab88ce128a043c261010e24a21c3c913153224521c0c38708110b7e16d82df066d0db61d5836c82e705cc1c0409f813e0db201cc03906d90cc6198836c878b26e41b6403f807e0db215fc2bf06d90ef638a836c85d305cc17440c7818e0db20a7c14f06d904be097836c827f04fc1b6428f851e0db203fc07f06d9071e0e3836c82db05b41b6404f809e0db20b2c16506d9009e013836c85ab0b541b640e181c20db21d8c173117d0ebe0b9864282bf057c1b640a981520db21ccc3c706d90e1e397836c86c31a3c1b641d383a60db21acc90506d9019e033836c8657261c1b641d783ae0db2023c04706d9059e0b3836c839f073c1b6416f82de0db218dc4ab06d9012e025836c82d705ac1b642f390920db20c4c18906d906160c2836c830f061c1b6404d809a0db2155c4bf06d90756260836c8307060c1b6418b83160db20e5c4a706d9060625c836c82e312dc1b6411382260db2086c10d06d9046608c836c82d307541b6414b8076052a061c3590f69029e3bf805d0f6902760b4836c80ef06041b6401386360e9c155851b02e2148c26886b30d6a1af443581cb106619bc15b83b5145a0cac5818061077e0bcc31085c50026029c03b859101860272011c36d0286008a197c0570e010aee13582ba861f12444174177908e05da183c4a5096a0292153c4b306d90a361cc876a84b314744b04117875e0c1c213806d0f0223b43c2830f0a3a045c3b882e1119a0d241d88259051a250400e865d132e0d84153411780da1e04222844b0efe045c396430f80da149c3c0430780da14ac3c042fd899a210c43581938aca10d42668301060e0bf41d4830f07c626dc27a819283b3076419781a4822304441b64007800e001412940fd81fa110c0dc8301070d045608a836c87772b3443042fb8ef610fc3b8423785f6183411b43b9839a2252137c36d0e3202a45a1833f04de0a721dacaf700c20be2092c3e5024a2c021d9c9af06d90ebe1cc8776858b1b2c35086d90aa613dc2b2836705890eb6007873e8757075c34743a396861c62036c5210ed6003c3c2806d0f061524556406d8a4201b43b5439980021bf21cbc10b0a710e561078afc872707341a24391874e1592195c36906550e3e29f8541003a0cf21a3c10f068d0e1e24a86c713490e16497876a87072d142ac417983d201ec11a83fd06ea05e2193c4eb112211cc2814263839a0ce204dc105064d004613180130022026a00dc0010035023e02180cb011d051e2438405028e13da1c0c5590a7e131419b437f815e149c35a88330aa217d45aa856e86f703b4535436f88962982031c48109f213dc0c7806306210db61b6836f0a861d9a1b7c75104321d321b6c8bf0ea10d961148406827704ec27c429781760a5a1aec217042a086439087570fbe0e7c00b89bc80bb086402e881a86b70004190890f0196006a1acc70f00021fe21abc3a50575002e005871c80c30efc03083ba86a706ac20741b58e3206d42a1850080b3025402c809686a314b429880b0869f0404248837e869b005c165434788da22a2119c22704650a9e15382d305490b161d282f705890d0e06a8054846708cc1a0c13303490cce14181d886630754485432f849e11da055c0ab0ad10cb62a1879280d701ac02a423b8476055c0524329894620da193c1e3104509fe127827f15c10c9613183238c460bd2171c62104c50ab608581070a69051e263814680b3016414d419f8ed607c405840cb85c6067c48785430646032c08882ac8647243c171819f0a860464156c2ad0f0e1d44106876a819714fc2a082b1014901ce03980ca863301cc524431780e627ea18ac0730f1d072603981c882f301cc0bc419d80e60672189c073113d0c4603988aa861f01cc426430d80e61cd214dc07305350c2e03988828613) (q (ReplayFast.packedGroup 6 0x1dac00c802500d606ac43b405f804a0d2c0354019804a01ac1a5805f00321dac012806b0242018c3d8405f804a01ac3b58019021604843d8805f0e62041c0f88396803300940358071055a1dac03880b10032079a01fc2df1539006648785430ed60064038802500d61e9c1aa80af007e17cc435828a807f1dac3c381dd004a01ac06587b102020e540f5818500f20e3a00cc70100320c043b580cb0f62040421e890f004a01ac3d186e900ea01dc040819b035e26942f186a1007e13fa040c04d120101de01d8101087a0204064891f127a0e1c2dd85bd06ee226c3358a2f16a6123a038c0cb0f621dac012806b003208040fd87310f4e1c04038807583ae088407e81850216041c05a407180e2041c0ab407183f61e9c1008731004a01ac380803b0ed6032c3d88101084e006418080710a861e1c0ee834b12ce0cdc03c825512c501c61b3818500e203241c3406380be1cc44b2805f0e620fa44bd802500d607c45ae80cd0712046202fc05f003210a401f8a030cf61a8433b886b108600940358185015e1e8c374892f1146041c4bd84cd0326234201fc02500d6061400c8487092a1564480835106720134051803e80bf150c1ca405182de072a012c0d9004a1e9c03b87b1028a1c0403187310ed6022404b87b90032021c3748051044a084443b811f0aa20d9c01d8089086a02bc03a832d099a038c162805f048621c405e835680a300943d3870100c61cc401d876b011201420a2c7b9004a1e9c031873100ee1ec43b583710e02022401d8051023f20cc574837b1309025e3dc81d7012e051c3b58211065a1e1a04bc7b9004a1e9c00c80630e62021c21a80770f621dac05786e90aee1c0426680890076089432080e300be025c2dc85bb0b7e21ac419859f0c6a26941bd848081c723142dc886b023d017e0d981c300be0a6c4e28ab9122900963b58025075e036603b80cb0f61009603b87b10196227403b87b108d2153401240bb82d6198a012c1c7004a09c4331408780ee1ec4114876b019621dc1d7854d038e0094132836480ef1c0403187310ed6040400c843d0f461ba404488dd0f4e02ec24884930f72150c06c878703ba07ac2f9808703320f7454a890f108606ec03b80e2810f018c398876b0202022405d801909221ee42a1878703ba07ac2fd865701b2237421e87a30dd228b445d808706320fb40a28abf032d0516190876b038a281a05dc76b00c61cc446e87a702020c8405d87b9038a0364501825e81b30224143868081771dac031873111ba1e9c0448101017603640f585f9106a280c14040d980c61cc43b58101003214540ee875f0f0e19dc0fb832c8177051412a80630ed61cc446e87a700320d3c05d8089020210f406c8a030ebe07ec1278515054a06340f5802f0f290366031873100321dac1a7854f11ba1e9c05786e901b105160318731003210f43b5834f0a9e23743d380af0dd22bc406cc6770cf61a84108887710d602ec21e80d90aee14bc44a8481049e131c0f681d081b302ec12f88950659018e380876b03e2018c3d381f90f620c8400c819f028a08ac06c81c504d214e42668075060205fc43a848703fa156206cc25b0f72088c24880d9026621dc157812f036905160cf80630f4e07c40fc87b1003205443dc8491052217540a2415183e2241c331876b033e018c3d381f90f620c8400c81c5016214e41348075033a0c0443a804b033605440f7419f80c61e9c0fc87b10032069c0cf41b583a6198a0cfc1f10369018e3b580630fce11d40cf406388ea1dac19080630f7207144934063840a00640fc87b10ed602bc3d186e90a9e0dc424885530d8a1b4436586cd0d9e1c04435885b0ca618d433780890422228415b8a2d110a2a2c06083af07ee1e2c0318566840b02ec5ae41f983f211ac03a884483f3032c0eb81f9028e24820fcc0cb03b71f9c3b541cb871a23f20d3c1a7121e1ee20dac57705b9067600c8495085a19ec35087891429066e3b5819b038a07f4451419b8ed6061445183510672061445180a30aaa062a01cc1cb007102ce05981b481ab03540da404b809606d2045c08b036906161cf81b4809b01340da4173873a06d20b7c3a10369028605081b482c7156c16541478ab60b420a1c55b059904f62ad823c824b156c2c041198ab60b1a07fc55b01fd044e2ad84e681a309040684073820201ca071c513033901664fa805881af147c17e401587ba005205ac0cb02e5008e1d780228153111c14f407f84920c9203bc51f024900960888380804300940104071800a04f2027c169009d00261f4800880df0bec17f401b8036076a019c03303b501ae0ed87ac80bb0d0c0da402785560c6c1774005800a150c03780d1001e14840028217036a0d6c1cf8215040a07e41a6814700ba032c29f87970872058c35f86b510b6226c2a0855505de013401381bd033602d419a82e4804f01341cf869701da00fa002c217036a21dc10c821501520f1c1b486790096038c45b811900fe0cf4131802504ea035c0028071030a02a41b48679009601fc40d811300ee009c04e806a8227259c40f867901da2d64089833f0d260d2416b87de8233085443b8219078e0c8410b894d02de22dc0da8143019e0d9c05483690cf20464407804b01c60eb45ac811306760afc1b6881a875b033c025818900ee121c0e581af1036) (ReplayFast.packedGroup 6 0x8943dc820f11f1000e06b80f7039a003c0218129014e02e4001803f007204e400280d7065e146c22085250d7e17a42d2814100ee01cc1ae801d067e01d407a805d0166073c04e80a106c100760948079074624540b58245003a03b41764073828209ba01cc1cd007e00e43b54031902e098a007c1cd0086050429080d7007e153c27581250172124400184410272217400786b30d7e1aec3b588430c3618d40e0803109fe0bdc15180bd01aa091c0f9822b0235010e01f821f01c900fe0e680d700421ee408e833900f20cbc02180d700421d4c00140318172110406b84cd0a1204ec58a401d82520cdc01f80f50311003e00180b90882035c31d86b51136040424880730ebd000e06b80030e622da4010400381ae03dc001801d0062003a03bc6410ed100c629080d709d6153c09280b9092210e428d81050c7621a416284c7099a07fc1a0400f8006035c01080430f71000e00e812901ae02e40018021001e015c248800502fa087c10583670ed200c409780fd04c5000e3b580770f7204740948543072a055c04b812901ae000c03840778ed6073401c4063876a012c33140398a9e008a018c0b901ae146c4c083b90d65007607180a70072035c14b82f1019202e413f842b07ba11cc082819501ae146c09481690062018c00281170d66210c18f801d02a5018e05c827f08560f742398105032a035c28d812902d21dac112808f02821acc10888430f0e00762a5801d05061064091839904a60434031401d820a2b84150826b003900e606b829705e2032409480a702d200c401c8077026604a41138169039a024400280e9044a04bc0a083990cc502460e6813302521dac1058769025e0c7c1cc865c80ef01dc05c842b01ae146c19785230d661afc2d2886b01f604a40e68345074a09ac2b48af701ce0244002822500b2152c03c80a30149024619781290ed602442a580a5009a028c19580fc81cf035c0748769045a1daa03bc0fb037a05d41a2403981ae0a5c17880a7007208cc03b81cd01d602940f182ba80ef029c064829701ae0bc401c8133025205a403b812901d2089402e824b0472055203bc1cd007204cc094822702d200c4037876b02a6039c03b831f0732094a01cc0b9085603ec0ac80d7025207340758345074a09ac15980a5098e00e40bd811282b302e421580fb025205a40734155813a06b20a9ca1f0ed5039e09480d7039a0d141d281b704d60acc26385070072039a0a8c051028a035c041c01b0252019c3b5405180d6035c00d876b01ae006c3988145014e035c28d80b9003601444d986b51066020a0a3c3a50565020e09480b90f720cbc0b8801701120e0a028c0d7003605140948891014e035c3dc87a7065e05c400b808911da020c19382b90ab2014407684850305051606b813d8036033209ac2230ed504b6111813482270cdc1698a9c81ef003c06640b5851202d407b81a90225032606b80210049020e04180c906e623b435f86b50d7a1694419866f02c104a6094812d026b08743b5412d8252035c010876a8253088c06b8021125e1ee2090c30b05f20b8c53c411f81a2069208cc26102170774352874a80bf017c3dc40fd81160a72056c52b0d6a211c056889b0d7e169411a840307fa0dd41ef8323002103161bc80c9088214ac35e866f07861ad442381a110661afc2d28083128e03f40bb8093018a0c5a083c0b90872029a07ec44106fa0c3a075c15902b903a62a7887680db001403640e783020292072c2250ed5038e39880050e59036600280a705ae1dc206bc0d3121e017c03280d3921e076a039c515039a01ca043c087019b00643db40b98ef600143d840b588fa0a22058c0d709f9028e0b9804d0769016602c80b911fd023e0eb852505e1023622287df0862109c07b84470e9210c40994075837e0ed2010c02100bf00143c140498a2a0972010c01b01460014037805f004205c4183854d0761008600780310a36149435f861b009200842a183b08043150c3b485cb045a01342a18057019e091c0d7808d030e062c0b380210561017e007851b000a01bc29286b310d6006c29080a7016a150c3b4822d040e29142b384c7019a02c40b185cb011e0134045865d00ea039402f8188819b00142a18769040e07542e540b5800a0122058c5590a8214fc1cd40a3803600142a18769041206141a4833704ce172a04bc33d067203d404b408f830a156419c808f012f06f41da408d8a7e0bca043c00505fd02062ce852680eb003c29081f3000a01d403b876880eb08b403a4077800a04bc2a1821d0f0501d6002800f0a36148409a81f503e6045c359820b10d61e0c2b38209098e06940a981550a7e172c075820702ce075402682f280bf039c07481ef034604f2001c76b00321edc02f87b50f4e1114380851b025a028c0b6800300f2023429186b30d7e21ac2d280630f0e293406982110f7220e40b2816300b1017e09680a302da1dac02f878700c705ac075405f8006023410888390f72005c0b240258f6a00c43dc401980321dac43b871f00c6017c012806b0ce20cda031c76b00320094035807500c600742a6887680c701d43b58019004a01ac03182d911fa1c7c1c5406380be0094035812900c603d413e82db0ed6017c00c802500d621dc1d7866302d606240518a8480eb00643b5854b10ed01c6045866280c7))) (q (q (ReplayFast.packedGroup 6 0x87c067802b0ee20074008844b0602136c5bd855109fd003e010800e802f000c3b586fd05fe082c3b480170a9a1cb4012802705ce036407683528057000c13682e704ae027c088838b07460cf2012c00301f2037437e872d05fe23b435f85e9004200943b8844b0296048c13d82131281009600180f905d1008600186bd0c6e1afc2f480f90dfa0bfc09f82a701e21dc420380ed0076112c12a836f052a048c161401d80061dac17f81170272057c00880a68037000c17381df027e02d200bc003040623bc097865c802b000c12b81df01da27e40d240138006026c04f82e68023000c3968771018e053c2228301024d003e00182a7018e1cb2001c0d701ee000c06b800f043e0082001c76b065e000c06b851b0a4e1afc2d28aff001f035c07b800f0f4600143b6400f801e01ac001812901ae1484008854f030a00844518163002e1daa008c011000a004401a8043002a035c197801302f90056001800b0dd2004401a80d7008602e4007806b02520cbc476817d0d7e1ad443b836706d6216c2d2889b025e01c403180bd002a007400d81790129007605c80d7000623b435f85a5001e00e405640158172000c06b832f11da1af433786bf0b4a003c035843f020e07643d340118172007421583dd0ed600d4021800301ae015c06788ed02fa1afc35a836b06ea169444d801507f60044569801d0086035c3b580570006033c01a817d06d60dd405c842b11da1ad444d801507ba0fec00886bb0c6a1e24359886b1652146c421802b0d7a19bc35f85a50c36009401782b30782134c1818314805f02e406b88ed0d7e169435988430ac6037c12c402581ae015c001812916ea02ac1d4821b0391004605c80d711da1afc2d286b31086003c03f801109a6187c12c861d050900763b580350086003c035802f01ae015c00188ed0d7e16940678ad301ae015c05c800311da1ad444d8441019e1afc2d28a5b0d7a19bc359886b02fa0dd41b5800f015a00740818231045e00940778120805f00d405c804301ae000c3b5805711da1ad406786bf0b4a296c35d8635113605f41ba836b02521cb4099803f008a00dc118822f047e263c10d8099077a029c185802f044e0f7c46a815a806f000c06b8057019e23b435f85a514b61aec31a86bd0c6e186c359886b008605f41ba836b0a362dd4055856703220ea42638037014e238456d4037800604a4275812b03920a0c01b404581ae015c05c800311da1afc2d280cf001e04a4056877101da07fc04c83bd1701007606b801d015500fe08380d70ed6015c00188ed0d7a19bc35f85a5019e003c03581d900dd00d601a80050172121c01a80430922029c01f842b07ba04a4001800b02d2126c24680d70a42050c28d85250d661afc35a86bd042221dc421886b10b6226c33780450aa2097419781290dd2121c00180d7017201840f0807b03d603b40c58183009602ea01fc1290006002c29080d702860a3c125800b025221dc0978055008e198a01ac0430ed600d402180b90922029c01f842b07ba1dac246848701ae148400181430a3604a402b80cf0a4e1acc35e884310d619bc0158b290aa20efc04082f713a21cb41988770807f1dac021803f006b0cbc06b851b0172110429286bd0cde1afc2d2861b0006033c52d8551077e0e9c01a822f03622b5201fc0030ed6035c02b80cf0172146c29386bf0b4a296c359886b00861244053849b091a121c290814302521cb4147803f098e159c1c8821b0629011605c849b091a121c06b851b000604a43d38327098e096427a85648087035c01087b8807f035c28d800f00d604a414784c70aca00761d2801c807307a404a40358172035c28d800314661ad4423855309361acc43586bd0cde0adc0d086bf0b4a0d7c185402581ae146c05c800314661afc2d283a5076e2b4c00ec2e10ee1004e05c80d7000623b41ee851b0d66210c215802b04221ad444d86bf0b4a21ac1b583750aa200540bc804500260acc2b48af709a608da00dc0490109004e00183b711fd003e00180b90642003c01c801300a2110400d8865065d006e06b83210036003c3d180030026014401c832f0a3602e451986b50d7e16940124013800600e406b851b0642006c05c84390a461afc2d2832f0ed62bfc05c80d70072146c00184390a461ad4419832f0642003c01a801b0f721dac04480c10dd21aec31a86bf0b4a007402d801311f100d6126876c8027035c01c851b0172000c21c85230d6621ac5148a4d002600d435d86350642006c094831114560c2a01ac0d7001e0c8400d87a30dd21ee447c80d70072146c05c80030872148c35f85a50d7618d4359832f016e004c35a8695113620cc2f4886b149a28a401a8309007e03cc186831d00fa079406d869901820c1201ac5d705f200d40e18130807f02fc184403981ae0c8409e400f81ae0c8400d8019001e04e42a780d70642006c00180b9010e0b3c3d180c5065d003e06b8321000602e40a281510a361dd2001c0d70006006c0668003001e01aa012c76b0172040422080d70a3604a434a8089029227d4085400f81ae003c0018082801f0cbc06b800300361ee4012800f11f1007606b80b9087218ec35a88330d7e216c09483130a2e0464486400f81ae000c00d876b011202e421c863b001e1afc2d286b310d6146c5268058801f035c001801b0ed6) (ReplayFast.packedGroup 5 0xec11d80f701860cbc1b186b5108e29bc35d863510661acc4358431099a00cc37487a30a3e02240498211001209dc007848080130174001803304221e1c2a5854d008e029402683bd0315000e000803b000e03dc0538431000618ec35986bf0d7617a431a80090002147c07b80a7099a10c4421803d0a420b3c002802916f602c439640038002001c05380030013002407d8001099a03dc218802080070cbc01d8007014e004400280028023000407b83630d7618d435f85a5099a10c415983a902721ba40098023060213f410d80110621004e02a8071003d001e003806b00660a34005801b01ed001e003800b8076017a003c0f7065e002c003802300260054002831f00621cb200ac0f7000e008c3b58731070a0b02009c00b002a0c7c00084eb0026001c07d8393039a0a4c135801d0551005609a84eb0026005c02180150031002e07b854f0a42050c09680250016001410f800382a6152c00180370059002e2a7876b044a002a012c00109d6004c00b8045008601740b4803f004e018428182c900a603fa011c771000a1e9a010c1cd028e0d1200ec02f009d00660128250802300040c78040800700440b9838b1282000c15e401580b60082008c3a3002a1a42004c011020a050419b40018012007400082eb00310006004806b003a000400c401d8012007415a87fa803b00ec00e400180022ce200ec00900d60a34002800900d61ee43b5801b8446019a007c37f09160bd2004c0350076003c1d7800f000a1ee41d980090266012c02e811f026e0072004c03b05e2003c00481cd004500260078009000a23b43dc87a7044a088c167805700ba00ac0534015804a022c19e4009803600440288487000a00e447686bb0c6a02bc1118749041a1e7c2a68009011a06e405484c7002900e6034805880570c04222804b0055004e00980a6806b01b400c402b8092018c01a401d80720294015801c800704240014007800e000a004c0090005018e093800280c30eac001401f803e000a02ec1150005016e088800280b3053c001405782be000a02ac347000501461738002809f0ca4001404b8406000a024c2990005011e0e38002808b013c001404385aa000a01fc0e1000500ee065800280732004001403786b2000a01ac40d000500be087800280570aac001402784e6000a012c279000500862048002803b103c0014017854e000a009c467000500461368002801f1e0c3b5821d00061dac08b86bd0c6e1afc2f486fd05fe005c00780a70022004c09b8771004e1114063872d16f6036401d80ed029a103c091825510020a54068833280230bfc3b58117001e029c35d86350dfa)) (q (ReplayFast.packedGroup 1 0x192001c0d30003001c05380010006002400281170d6621ac522800d0ed10026005876b044a000e001812d0015000e00180330ed60004001806b000e) (ReplayFast.packedGroup 0 0xec02f80030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2455741 : (runProg 6 (evenMask 217) (s2455741,get4 s2455741 0) p2455741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h58 h64 h75 h90 h91 h96 h107 h122 h125
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2455741 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4148,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u125 Z1493 125),(R Z2566 u58 58),Z3591⟩,⟨Z452,Z1763,(R u101 Z2736 101),Z3783⟩,⟨Z879,Z2028,Z2887,(R (R Z3945 u76 76) u96 96)⟩,⟨(R Z1123 u94 94),Z2353,(R Z3312 u96 96),(R Z4031 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4167,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u30 Z1517 30),(R (R Z2644 u113 113) u123 123),Z3633⟩,⟨Z635,Z1865,Z2778,Z3828⟩,⟨(R Z916 u90 90),Z2117,Z3052,Z3968⟩,⟨(R u71 Z1165 71),Z2375,Z3337,Z4064⟩⟩,⟨⟨Z183,(R u30 Z1609 30),Z2662,Z3666⟩,⟨Z765,(R u101 (R Z1904 u69 69) 101),Z2799,Z3866⟩,⟨Z976,(R u107 (R u75 Z2203 75) 107),(R u125 (R u121 Z3137 121) 125),Z3993⟩,⟨Z1200,(R (R Z2460 u44 44) u64 64),Z3437,Z4090⟩⟩,⟨⟨(R u7 Z343 7),Z1732,Z2683,Z3754⟩,⟨(R u1 Z821 1),(R u101 Z1940 101),Z2839,Z3899⟩,⟨Z1023,(R u101 Z2304 101),Z3230,Z4011⟩,⟨(R u57 Z1245 57),(R u57 Z2497 57),Z3509,Z4115⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z4153,(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73)⟩,(R u30 Z1503 30),(R (R Z2589 u113 113) u122 122),Z3602⟩,⟨Z456,(R u107 Z1799 107),Z2754,Z3789⟩,⟨Z885,Z2033,Z2910,(R Z3951 u76 76)⟩,⟨(R Z1127 u94 94),Z2361,Z3317,Z4051⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u30 Z1525 30),Z2648,Z3644⟩,⟨Z680,Z1870,Z2784,Z3832⟩,⟨(R Z938 u27 27),Z2135,(R (R (R Z3076 u28 28) u44 44) u58 58),Z3977⟩,⟨(R u71 Z1174 71),Z2392,Z3359,(R Z4068 u96 96)⟩⟩,⟨⟨Z287,(R u37 (R u1 Z1666 1) 37),Z2666,Z3690⟩,⟨Z771,(R u37 Z1908 37),Z2807,Z3875⟩,⟨(R Z992 u28 28),(R u107 Z2251 107),(R u125 (R u121 Z3144 121) 125),Z3997⟩,⟨Z1205,Z2470,Z3446,Z4096⟩⟩,⟨⟨(R u71 Z363 71),Z1750,Z2687,Z3759⟩,⟨(R u65 Z849 65),(R u37 (R u7 Z1971 7) 37),Z2858,(R Z3909 u96 96)⟩,⟨Z1051,Z2330,(R (R Z3234 u61 61) u64 64),(R Z4018 u90 90)⟩,⟨(R u30 Z1305 30),Z2541,Z3515,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4158,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u30 Z1507 30),(R Z2593 u122 122),Z3614⟩,⟨Z557,Z1831,Z2764,Z3803⟩,⟨Z897,Z2051,(R u57 Z2922 57),(R Z3957 u76 76)⟩,⟨(R u7 Z1139 7),Z2367,Z3322,Z4055⟩⟩,⟨⟨Z155,Z1563,Z2652,Z3653⟩,⟨(R Z702 u94 94),(R u101 Z1890 101),Z2791,Z3854⟩,⟨(R u91 Z948 91),(R Z2142 u58 58),Z3097,(R Z3984 u96 96)⟩,⟨Z1187,(R u107 Z2420 107),Z3386,(R Z4073 u96 96)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u101 (R u65 Z1692 65) 101),Z2675,Z3708⟩,⟨Z778,(R u37 Z1915 37),Z2815,Z3879⟩,⟨Z1003,Z2260,(R u30 Z3178 30),(R Z4002 u96 96)⟩,⟨Z1215,Z2480,Z3488,Z4102⟩⟩,⟨⟨(R u71 Z368 71),Z1754,Z2691,Z3763⟩,⟨Z866,(R u101 (R u71 Z1997 71) 101),Z2866,Z3929⟩,⟨(R Z1075 u69 69),Z2341,Z3291,(R Z4022 u90 90)⟩,⟨(R u91 Z1429 91),Z2551,Z3550,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z4162,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u30 Z1513 30),Z2618,Z3618⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R Z1844 u44 44),Z2768,Z3823⟩,⟨Z909,Z2059,(R (R (R u57 Z2929 57) u58 58) u61 61),(R Z3962 u90 90)⟩,⟨(R u7 Z1149 7),Z2371,Z3328,Z4060⟩⟩,⟨⟨Z160,(R u91 Z1590 91),Z2658,Z3660⟩,⟨(R u7 Z714 7),(R u101 Z1896 101),Z2795,Z3861⟩,⟨Z970,(R (R Z2166 u105 105) u122 122),(R (R Z3101 u122 122) u123 123),Z3988⟩,⟨Z1195,Z2444,Z3432,(R Z4077 u96 96)⟩⟩,⟨⟨(R u7 Z339 7),Z1724,Z2679,Z3715⟩,⟨Z811,(R u101 Z1936 101),Z2824,Z3883⟩,⟨Z1018,(R Z2275 u76 76),(R (R Z3210 u94 94) u122 122),Z4006⟩,⟨Z1227,Z2486,Z3501,Z4109⟩⟩,⟨⟨Z440,Z1758,(R u37 Z2703 37),Z3776⟩,⟨Z875,Z2022,(R Z2881 u64 64),(R Z3940 u76 76)⟩,⟨Z1105,Z2345,Z3301,(R Z4027 u90 90)⟩,⟨(R u30 Z1450 30),Z2560,Z3568,Z4136⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4149,(R u65 Z22 65),(R u65 Z22 65)⟩,(R (R Z1494 u89 89) u94 94),(R Z2567 u58 58),Z3595⟩,⟨Z453,Z1765,(R u125 (R u101 Z2740 101) 125),Z3784⟩,⟨Z880,Z2029,Z2907,(R Z3946 u76 76)⟩,⟨(R Z1124 u94 94),Z2356,(R Z3313 u96 96),(R Z4032 u90 90)⟩⟩,⟨⟨(R u65 Z70 65),(R u30 Z1518 30),(R Z2645 u123 123),Z3635⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1866,Z2780,Z3829⟩,⟨Z917,Z2122,(R (R (R Z3073 u44 44) u58 58) u64 64),Z3970⟩,⟨(R u71 Z1169 71),Z2376,Z3338,(R Z4065 u96 96)⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1614,Z2663,Z3668⟩,⟨Z768,Z1905,Z2800,Z3868⟩,⟨Z982,(R u107 (R u75 Z2205 75) 107),(R u125 (R u121 Z3138 121) 125),Z3994⟩,⟨Z1201,(R (R Z2461 u44 44) u64 64),Z3439,Z4091⟩⟩,⟨⟨(R u7 Z344 7),Z1734,Z2684,Z3756⟩,⟨(R u1 Z825 1),(R u101 Z1941 101),Z2843,Z3901⟩,⟨Z1038,(R u125 (R u101 Z2310 101) 125),Z3231,Z4013⟩,⟨(R u57 Z1253 57),(R u57 Z2499 57),Z3510,Z4120⟩⟩⟩,⟨⟨⟨⟨Z35,Z4154,Z35,Z35⟩,(R u30 Z1504 30),(R Z2590 u113 113),Z3610⟩,⟨Z484,(R Z1814 u67 67),Z2755,Z3792⟩,⟨Z889,Z2034,Z2911,(R Z3953 u76 76)⟩,⟨(R Z1128 u94 94),Z2362,Z3318,Z4052⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1553,Z2649,Z3645⟩,⟨Z682,(R u37 Z1875 37),Z2786,Z3833⟩,⟨(R Z943 u27 27),(R (R Z2138 u44 44) u58 58),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),Z3978⟩,⟨(R u71 Z1175 71),(R Z2404 u43 43),Z3382,(R Z4069 u96 96)⟩⟩,⟨⟨Z290,(R u37 (R u1 Z1672 1) 37),Z2667,Z3696⟩,⟨Z775,(R u37 Z1910 37),Z2808,Z3876⟩,⟨(R Z994 u28 28),(R u107 Z2252 107),(R u125 (R u121 Z3149 121) 125),Z3998⟩,⟨Z1206,Z2471,Z3469,Z4098⟩⟩,⟨⟨(R u71 Z365 71),Z1751,Z2688,Z3760⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 (R u7 Z1973 7) 37),Z2859,Z3915⟩,⟨Z1054,Z2332,(R (R Z3235 u61 61) u64 64),(R (R Z4019 u90 90) u96 96)⟩,⟨(R (R Z1312 u28 28) u58 58),Z2545,Z3519,Z4127⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4159,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u30 Z1509 30),Z2594,Z3615⟩,⟨(R (R Z567 u11 11) u28 28),(R Z1839 u44 44),Z2765,Z3811⟩,⟨Z902,Z2052,(R u57 Z2926 57),(R Z3958 u76 76)⟩,⟨(R u7 Z1143 7),Z2368,Z3324,Z4056⟩⟩,⟨⟨Z156,Z1568,Z2653,Z3654⟩,⟨(R Z703 u94 94),(R u101 Z1891 101),Z2792,Z3858⟩,⟨(R u91 Z952 91),(R (R Z2143 u44 44) u58 58),Z3098,Z3985⟩,⟨Z1189,(R Z2432 u79 79),Z3388,(R Z4074 u96 96)⟩⟩,⟨⟨(R u71 Z321 71),(R u101 (R u65 Z1698 65) 101),Z2676,Z3710⟩,⟨Z782,(R u101 Z1932 101),Z2817,Z3880⟩,⟨Z1011,Z2261,(R (R (R Z3179 u58 58) u61 61) u64 64),Z4003⟩,⟨Z1220,Z2482,Z3489,Z4105⟩⟩,⟨⟨(R u71 Z370 71),Z1755,Z2692,Z3764⟩,⟨Z868,(R u101 (R u71 Z1999 71) 101),Z2869,Z3933⟩,⟨Z1076,Z2342,Z3292,(R Z4023 u90 90)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),Z2553,Z3563,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4163,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u30 Z1514 30),Z2619,Z3619⟩,⟨(R (R Z572 u28 28) u44 44),Z1847,Z2770,Z3825⟩,⟨(R Z911 u90 90),(R u57 Z2070 57),(R u57 Z3000 57),Z3964⟩,⟨(R u71 Z1158 71),Z2372,Z3331,Z4061⟩⟩,⟨⟨Z161,(R u91 Z1592 91),Z2659,Z3661⟩,⟨(R u7 Z725 7),(R u101 Z1898 101),Z2796,Z3862⟩,⟨Z971,(R (R Z2167 u105 105) u122 122),(R (R Z3102 u122 122) u123 123),Z3989⟩,⟨Z1196,(R (R Z2456 u44 44) u64 64),Z3433,(R Z4078 u96 96)⟩⟩,⟨⟨(R u7 Z340 7),Z1726,Z2680,Z3733⟩,⟨(R u1 Z814 1),(R u101 Z1937 101),Z2829,Z3884⟩,⟨Z1019,Z2276,Z3211,Z4007⟩,⟨(R Z1233 u96 96),Z2487,Z3505,Z4110⟩⟩,⟨⟨Z443,Z1760,(R Z2722 u61 61),Z3778⟩,⟨Z876,Z2023,(R Z2883 u64 64),(R Z3941 u76 76)⟩,⟨Z1108,Z2346,Z3302,(R Z4028 u90 90)⟩,⟨(R Z1473 u61 61),(R Z2562 u58 58),Z3569,Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4150,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u30 Z1501 30),Z2579,Z3599⟩,⟨Z454,(R Z1787 u43 43),(R u101 Z2742 101),Z3786⟩,⟨Z882,Z2030,Z2908,(R Z3947 u76 76)⟩,⟨Z1125,Z2358,(R Z3314 u96 96),(R Z4033 u90 90)⟩⟩,⟨⟨(R u65 Z71 65),(R u30 Z1519 30),(R (R Z2646 u113 113) u123 123),Z3641⟩,⟨Z652,Z1868,Z2781,Z3830⟩,⟨Z921,Z2124,(R (R (R Z3074 u28 28) u58 58) u64 64),Z3971⟩,⟨(R u71 Z1171 71),Z2382,Z3339,(R Z4066 u96 96)⟩⟩,⟨⟨Z247,(R u30 Z1620 30),Z2664,Z3670⟩,⟨Z769,(R u37 Z1906 37),Z2802,Z3873⟩,⟨Z986,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R u125 (R u121 Z3142 121) 125),Z3995⟩,⟨Z1202,Z2463,Z3443,Z4092⟩⟩,⟨⟨Z360,Z1735,Z2685,Z3757⟩,⟨(R u65 Z840 65),Z1957,Z2853,(R Z3903 u90 90)⟩,⟨(R Z1044 u5 5),(R u125 (R u101 Z2316 101) 125),(R (R Z3232 u61 61) u64 64),Z4014⟩,⟨(R u57 Z1254 57),(R u57 Z2503 57),Z3512,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4155,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u30 Z1505 30),(R (R Z2591 u113 113) u122 122),Z3612⟩,⟨(R (R (R Z487 u73 73) u76 76) u90 90),Z1818,Z2758,Z3794⟩,⟨Z891,Z2048,(R u57 Z2920 57),(R Z3954 u76 76)⟩,⟨Z1129,Z2365,Z3319,Z4053⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1557,Z2650,Z3651⟩,⟨Z693,(R u37 (R Z1888 u5 5) 37),Z2788,Z3835⟩,⟨(R u91 Z945 91),(R (R Z2140 u44 44) u58 58),Z3095,(R Z3981 u90 90)⟩,⟨Z1177,(R u107 Z2409 107),Z3384,(R Z4070 u96 96)⟩⟩,⟨⟨Z293,(R u37 (R u1 Z1677 1) 37),Z2668,Z3703⟩,⟨Z776,(R u37 Z1911 37),Z2811,Z3877⟩,⟨(R Z995 u28 28),(R u107 Z2255 107),(R u125 (R u121 Z3150 121) 125),(R Z3999 u90 90)⟩,⟨Z1209,Z2475,Z3471,Z4099⟩⟩,⟨⟨(R u71 Z366 71),Z1752,Z2689,Z3761⟩,⟨Z864,(R u37 (R u7 Z1974 7) 37),Z2862,Z3921⟩,⟨Z1056,Z2335,Z3246,(R Z4020 u90 90)⟩,⟨(R u91 (R u75 Z1375 75) 91),Z2547,Z3545,Z4128⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4160,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u30 Z1511 30),Z2615,Z3616⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R Z1842 u44 44),Z2766,Z3816⟩,⟨Z903,Z2053,(R u57 Z2927 57),Z3960⟩,⟨(R u7 Z1146 7),Z2369,Z3325,Z4058⟩⟩,⟨⟨Z158,Z1569,Z2654,Z3656⟩,⟨(R Z704 u94 94),(R u101 Z1892 101),Z2793,Z3859⟩,⟨(R u91 Z958 91),Z2158,(R (R Z3099 u122 122) u123 123),Z3986⟩,⟨Z1191,Z2435,Z3390,(R Z4075 u96 96)⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z1712,Z2677,Z3712⟩,⟨Z799,(R u101 Z1933 101),Z2819,Z3881⟩,⟨Z1014,Z2263,(R u125 Z3186 125),Z4004⟩,⟨Z1221,Z2484,Z3495,Z4107⟩⟩,⟨⟨Z386,Z1756,Z2693,Z3771⟩,⟨Z871,(R u101 (R u71 Z2000 71) 101),Z2875,Z3935⟩,⟨(R u30 Z1087 30),Z2343,Z3295,(R Z4024 u90 90)⟩,⟨Z1447,Z2554,Z3564,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4164,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u30 Z1515 30),(R (R Z2641 u113 113) u123 123),Z3620⟩,⟨(R Z620 u5 5),Z1858,Z2776,Z3826⟩,⟨(R Z912 u90 90),(R u57 Z2074 57),(R u57 Z3001 57),(R Z3965 u96 96)⟩,⟨(R u71 Z1161 71),Z2373,Z3333,Z4062⟩⟩,⟨⟨Z164,(R (R Z1603 u79 79) u96 96),Z2660,Z3663⟩,⟨Z758,(R u101 Z1899 101),Z2797,Z3863⟩,⟨Z973,(R (R Z2168 u105 105) u122 122),(R u125 (R u121 Z3132 121) 125),Z3990⟩,⟨Z1197,(R Z2457 u44 44),Z3434,Z4085⟩⟩,⟨⟨(R u7 Z341 7),Z1728,Z2681,Z3735⟩,⟨(R u1 Z817 1),(R u101 Z1938 101),Z2833,Z3885⟩,⟨Z1021,(R u37 Z2278 37),Z3228,Z4008⟩,⟨(R u57 Z1242 57),(R u57 Z2490 57),Z3506,Z4111⟩⟩,⟨⟨Z444,Z1761,(R u101 Z2729 101),Z3780⟩,⟨Z877,Z2025,(R Z2884 u64 64),(R (R Z3942 u76 76) u90 90)⟩,⟨Z1112,Z2348,Z3304,(R Z4029 u90 90)⟩,⟨Z1487,(R Z2563 u58 58),Z3570,Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z33 65),Z4151,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u30 Z1502 30),(R (R Z2588 u113 113) u122 122),Z3601⟩,⟨Z455,(R Z1791 u43 43),Z2753,Z3787⟩,⟨Z884,Z2031,Z2909,(R Z3950 u76 76)⟩,⟨(R Z1126 u94 94),Z2359,(R Z3315 u96 96),(R Z4050 u96 96)⟩⟩,⟨⟨Z87,(R u30 Z1524 30),Z2647,Z3642⟩,⟨Z653,Z1869,Z2783,Z3831⟩,⟨Z924,Z2126,(R (R (R (R Z3075 u28 28) u44 44) u58 58) u64 64),Z3973⟩,⟨(R u71 Z1172 71),Z2385,Z3351,(R Z4067 u96 96)⟩⟩,⟨⟨Z285,(R (R Z1631 u28 28) u64 64),Z2665,Z3689⟩,⟨Z770,(R u37 Z1907 37),Z2806,Z3874⟩,⟨(R Z991 u28 28),(R u107 Z2250 107),(R u125 (R u121 Z3143 121) 125),Z3996⟩,⟨Z1203,Z2464,Z3445,Z4095⟩⟩,⟨⟨(R u71 Z362 71),Z1749,Z2686,Z3758⟩,⟨(R u65 Z843 65),(R u37 (R u7 Z1962 7) 37),Z2856,Z3907⟩,⟨Z1050,Z2329,(R (R Z3233 u61 61) u64 64),Z4015⟩,⟨(R u30 Z1293 30),Z2511,Z3514,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4156,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u30 Z1506 30),(R (R Z2592 u113 113) u122 122),Z3613⟩,⟨(R (R (R Z490 u73 73) u76 76) u90 90),Z1822,Z2760,Z3801⟩,⟨Z894,Z2049,(R u57 Z2921 57),(R Z3956 u76 76)⟩,⟨(R u7 Z1137 7),Z2366,Z3321,Z4054⟩⟩,⟨⟨Z141,Z1562,Z2651,Z3652⟩,⟨(R Z701 u94 94),(R u101 Z1889 101),Z2790,Z3839⟩,⟨Z947,(R (R Z2141 u44 44) u58 58),Z3096,Z3983⟩,⟨Z1182,(R u107 Z2414 107),Z3385,(R Z4072 u96 96)⟩⟩,⟨⟨(R u7 Z305 7),(R u37 (R u1 Z1678 1) 37),Z2674,Z3707⟩,⟨Z777,(R u37 Z1913 37),Z2813,Z3878⟩,⟨(R Z996 u28 28),(R u107 Z2257 107),Z3158,Z4001⟩,⟨Z1212,Z2478,Z3472,Z4100⟩⟩,⟨⟨(R u71 Z367 71),Z1753,Z2690,Z3762⟩,⟨Z865,(R u101 (R u71 Z1988 71) 101),Z2863,Z3927⟩,⟨Z1058,Z2340,(R u125 Z3251 125),(R Z4021 u90 90)⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u123 123),Z2548,Z3547,Z4129⟩⟩⟩,⟨⟨⟨⟨Z61,Z4161,Z61,Z61⟩,(R u30 Z1512 30),Z2616,Z3617⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R Z1843 u44 44),Z2767,Z3820⟩,⟨Z906,Z2054,(R u57 Z2928 57),Z3961⟩,⟨(R u7 Z1148 7),Z2370,Z3327,Z4059⟩⟩,⟨⟨Z159,(R Z1574 u27 27),Z2656,Z3658⟩,⟨(R u7 Z713 7),(R u101 Z1895 101),Z2794,Z3860⟩,⟨(R u91 Z961 91),(R (R Z2164 u105 105) u122 122),(R (R Z3100 u122 122) u123 123),Z3987⟩,⟨Z1193,Z2439,Z3397,(R Z4076 u96 96)⟩⟩,⟨⟨Z334,Z1723,Z2678,Z3713⟩,⟨(R (R (R Z809 u76 76) u79 79) u96 96),(R u101 Z1934 101),Z2821,Z3882⟩,⟨Z1017,Z2266,(R u125 Z3187 125),Z4005⟩,⟨Z1224,Z2485,Z3500,Z4108⟩⟩,⟨⟨(R u1 Z392 1),Z1757,Z2699,Z3775⟩,⟨Z873,Z2011,(R Z2880 u64 64),(R Z3939 u76 76)⟩,⟨(R u30 Z1091 30),Z2344,Z3296,(R Z4025 u90 90)⟩,⟨(R u30 Z1449 30),Z2557,Z3566,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4165,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u30 Z1516 30),(R (R Z2642 u113 113) u123 123),Z3632⟩,⟨(R Z621 u5 5),Z1861,Z2777,Z3827⟩,⟨(R Z914 u90 90),(R Z2086 u43 43),(R u57 Z3010 57),Z3967⟩,⟨(R u71 Z1163 71),Z2374,Z3335,Z4063⟩⟩,⟨⟨Z179,(R u30 Z1608 30),Z2661,Z3665⟩,⟨Z764,(R u101 Z1901 101),Z2798,Z3864⟩,⟨Z974,(R Z2169 u122 122),(R u125 (R u121 Z3136 121) 125),Z3992⟩,⟨Z1199,(R (R Z2458 u44 44) u64 64),Z3436,Z4086⟩⟩,⟨⟨(R u7 Z342 7),Z1729,Z2682,Z3746⟩,⟨(R u1 Z819 1),(R u101 Z1939 101),Z2837,Z3886⟩,⟨Z1022,(R Z2299 u61 61),Z3229,Z4010⟩,⟨(R u57 Z1244 57),(R u57 Z2493 57),Z3508,Z4112⟩⟩,⟨⟨Z450,Z1762,(R u125 (R u101 Z2734 101) 125),Z3782⟩,⟨Z878,Z2026,(R Z2885 u64 64),(R Z3944 u76 76)⟩,⟨Z1115,Z2351,Z3307,(R Z4030 u90 90)⟩,⟨(R u125 Z1489 125),(R Z2565 u58 58),Z3589,Z4147⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2455741 ok2455741)
