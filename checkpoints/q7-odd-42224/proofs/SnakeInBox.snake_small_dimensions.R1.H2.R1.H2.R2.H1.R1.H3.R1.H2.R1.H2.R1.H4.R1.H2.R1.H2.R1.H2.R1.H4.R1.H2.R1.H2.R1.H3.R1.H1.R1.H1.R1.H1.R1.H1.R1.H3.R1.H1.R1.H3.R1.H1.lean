import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1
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
private def s2462511 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 864788446912544912) (lf 68725718556701) (lf 3408169)) (node (lf 1220629) (lf 139100906021037) (lf 13208400242012121219142) (lf 3359083)) (node (lf 35736342732825) (lf 112713432342661) (lf 974899) (lf 102265050841116)) (node (lf 8560118009301034107016) (lf 123709085556937) (lf 1153060608667254972) (lf 109964048269376))) (node (node (lf 10000375941) (lf 169328347856916) (lf 139103053717709) (lf 3506485)) (node (lf 117110136283269) (lf 35738356244527) (lf 15638012073) (lf 3449251)) (node (lf 12013854883) (lf 1477224663142154248) (lf 17248887001) (lf 11274838056)) (node (lf 1053944579064422562) (lf 119311307530437) (lf 17249067261) (lf 1835203))) (node (node (lf 110512261111941) (lf 1515687) (lf 141302345474257) (lf 3342663)) (node (lf 10404224882845128286226) (lf 17114325179) (lf 8389501035) (lf 11274616839)) (node (lf 95119098552453) (lf 1053962173398220994) (lf 8255266875) (lf 11543371820)) (node (lf 4228259887) (lf 15101272277) (lf 3416479) (lf 1835087))) (node (node (lf 1187857) (lf 105016045559979) (lf 15772442787) (lf 3473749)) (node (lf 103914654638229) (lf 9445602264933327044768) (lf 8523735143) (lf 12080021528)) (node (lf 11745435815) (lf 15906480269) (lf 1711436586065690716) (lf 126455917625396)) (node (lf 3288719401) (lf 14967087323) (lf 3490067) (lf 139653412798566)))) (node (node (node (lf 13020446852) (lf 3557187619) (lf 123709890978005) (lf 3522857)) (node (lf 46732801122323) (lf 139101174472885) (lf 131407277777095) (lf 3285391)) (node (lf 106113677893777) (lf 117111747289221) (lf 811091) (lf 109961632350236)) (node (lf 58827831877675) (lf 1728595) (lf 14093884496544902529118) (lf 15033958464))) (node (node (lf 13221798021) (lf 103915996995749) (lf 9298167940976811344076) (lf 3522875)) (node (lf 116560313360516) (lf 69823350956063) (lf 7449960491) (lf 3391869)) (node (lf 29140078338083) (lf 8560262142083443753096) (lf 17181769944) (lf 13892911144)) (node (lf 11068532859376786292748) (lf 119311307415701) (lf 17249050849) (lf 16913031292))) (node (node (lf 42334217805837) (lf 1515701) (lf 9445746397716005126304) (lf 3490121)) (node (lf 14631010459) (lf 35738356162593) (lf 7315497005) (lf 12885426183)) (node (lf 11342749829) (lf 7315529805) (lf 16980599003) (lf 126455380754476)) (node (lf 7449600047) (lf 1777865) (lf 3547567) (lf 16912449615))) (node (node (lf 5435957257) (lf 9224227824150620029082) (lf 15906709701) (lf 3244381)) (node (lf 6936696433977169445004) (lf 581699) (lf 140203773485287) (lf 1597464)) (node (lf 15503581351) (lf 647239) (lf 141304224768221) (lf 12482797626)) (node (lf 4362477613) (lf 14967070931) (lf 3473689) (lf 4362477613)))) (node (node (node (lf 4630585349) (lf 12550840499) (lf 121510733455517) (lf 3391789)) (node (lf 46730922074117) (lf 103915996946589) (lf 1071984270166769830) (lf 3457393)) (node (lf 123158188531868) (lf 1630279) (lf 2056419) (lf 15033663516)) (node (lf 96218878664867) (lf 14698586323) (lf 14093884494345342271550) (lf 13422362691))) (node (node (lf 581639) (lf 846777897163571364) (lf 1576312102422429726) (lf 3375425)) (node (lf 153933305774088) (lf 11732696719620923834398) (lf 16846266603) (lf 3506557)) (node (lf 29140078338053) (lf 1695949) (lf 2056315) (lf 138549740404776)) (node (lf 130304812884133) (lf 972894631594852500) (lf 3187075) (lf 13893173320))) (node (node (lf 95118293049477) (lf 106115288703145) (lf 7181492323) (lf 3244363)) (node (lf 10477894764999764770828) (lf 1441187619047604256) (lf 139104127639725) (lf 14227767303)) (node (lf 12148056197) (lf 6241755149) (lf 17114816699) (lf 105565196386356)) (node (lf 12819226795) (lf 15101272265) (lf 3326221) (lf 15034122324))) (node (node (lf 10805715081) (lf 106115557187765) (lf 129757943185572) (lf 3318163)) (node (lf 2214846491) (lf 1630403) (lf 7315529777) (lf 14227767320)) (node (lf 1333091880732508196) (lf 1695943) (lf 141304224653533) (lf 13893058618)) (node (lf 4362477585) (lf 16846119067) (lf 3244315) (lf 4362477585)))) (node (node (node (lf 4630683653) (lf 12550824099) (lf 123709890928797) (lf 3375413)) (node (lf 46732801122309) (lf 9298023808194401697964) (lf 15638257865) (lf 3391859)) (node (lf 11208532131) (lf 1646665) (lf 1859763) (lf 94569274638376)) (node (lf 129205167038635) (lf 1531274456545771540) (lf 1153061709118554302) (lf 1695939))) (node (node (lf 40133852274697) (lf 846777897163456660) (lf 17114587355) (lf 3506497)) (node (lf 32437673631771) (lf 140200686117051) (lf 16040943787) (lf 3408255)) (node (lf 99517413499043) (lf 1925327) (lf 8389615675) (lf 105564659515436)) (node (lf 8707709976289488486540) (lf 1777875) (lf 3285391) (lf 138551887888456))) (node (node (lf 1433745) (lf 1531963) (lf 1925347) (lf 3178833)) (node (lf 88521223397517) (lf 141300197728433) (lf 139104127393965) (lf 17046683655)) (node (lf 56628003282983) (lf 14832738501) (lf 2072701) (lf 12080242740)) (node (lf 16040583343) (lf 8255152219) (lf 3260687) (lf 15436873830))) (node (node (lf 7674638256168252833928) (lf 103916399665325) (lf 1892455) (lf 3359079)) (node (lf 1318945) (lf 46734412161093) (lf 202317522141232) (lf 17046683672)) (node (lf 6789194545579406164104) (lf 5436448841) (lf 1153060609606910172) (lf 138550948364346)) (node (lf 106114751766697) (lf 51133398294557) (lf 3178785) (lf 106114751766697))))) (node (node (node (node (lf 1335429) (lf 864788446912512144) (lf 68725718491165) (lf 3424553)) (node (lf 29138736029715) (lf 139100906021021) (lf 13208400242012121219110) (lf 3391851)) (node (lf 35736342732817) (lf 14295834821) (lf 1007715) (lf 105563585773596)) (node (lf 1400875) (lf 123709085556881) (lf 2089087) (lf 12885549120))) (node (node (lf 13221601413) (lf 1387137825643986964) (lf 121510330736797) (lf 3522869)) (node (lf 98966516703364) (lf 35738356244511) (lf 15638012073) (lf 3187075)) (node (lf 8338730055520019054755) (lf 128106595147973) (lf 17248886969) (lf 13087604776)) (node (lf 1417261) (lf 121510330785989) (lf 141304359002337) (lf 15435874371))) (node (node (lf 109960827576452) (lf 104465954128038) (lf 9445746397716005191888) (lf 3408201)) (node (lf 10404368998033204142098) (lf 17114325167) (lf 68726792478765) (lf 11543085063)) (node (lf 11611218085) (lf 1679437) (lf 8255135803) (lf 13892943916)) (node (lf 4228243499) (lf 14564368585) (lf 3449251) (lf 1835215))) (node (node (lf 1140957193) (lf 138001260044443) (lf 15906709731) (lf 3490133)) (node (lf 121506840682637) (lf 9445602263833815416992) (lf 7449927727) (lf 12482723864)) (node (lf 15503532199) (lf 8707854109071898083468) (lf 1711436586065690716) (lf 138550545711156)) (node (lf 4362477615) (lf 14832853203) (lf 3375385) (lf 139654889193596)))) (node (node (node (lf 1089541) (lf 3557187603) (lf 139103322218715) (lf 3195179)) (node (lf 29139004497941) (lf 106115557073053) (lf 1071984270166999238) (lf 3375473)) (node (lf 123705863938193) (lf 13758931077) (lf 811059) (lf 10469629980)) (node (lf 58827831861283) (lf 6107603027) (lf 14093884496544902529086) (lf 126456722931776))) (node (node (lf 7231862348606289805445) (lf 103916265447589) (lf 9298167940976811278492) (lf 3277119)) (node (lf 18143619751945) (lf 69823216705583) (lf 109412288176133265261609002) (lf 3416479)) (node (lf 29140078370853) (lf 745549) (lf 17181769912) (lf 116559507521576)) (node (lf 11068532859376786243596) (lf 121510330671253) (lf 17249050817) (lf 17046683715))) (node (node (lf 9887797112474236461060) (lf 12953526441) (lf 9445746397715736690848) (lf 3539273)) (node (lf 14631256219) (lf 1441187619047604256) (lf 13429788191944845393964) (lf 1597447)) (node (lf 99517413499013) (lf 6241755205) (lf 16980598971) (lf 138550008840236)) (node (lf 11879702695) (lf 123709622493385) (lf 3383707) (lf 16913129596))) (node (node (lf 5436088337) (lf 9224227824150619963546) (lf 15906709669) (lf 3277149)) (node (lf 8117288054694580748428) (lf 680003) (lf 1076488969238724782) (lf 13422362648)) (node (lf 1035923583082487970) (lf 778319) (lf 141304224768189) (lf 13087752250)) (node (lf 35737416572945) (lf 16846151899) (lf 3490073) (lf 35737416572945)))) (node (node (node (lf 1409392645) (lf 12148170915) (lf 139103053766813) (lf 3440941)) (node (lf 46732801155093) (lf 139100905971885) (lf 1908967) (lf 3482023)) (node (lf 2617548835) (lf 12027628456416746422278) (lf 2056403) (lf 126454307012636)) (node (lf 102816082665643) (lf 1794259) (lf 141304358985951) (lf 13423370312))) (node (node (lf 1122313) (lf 846777897163571348) (lf 15101321435) (lf 3408193)) (node (lf 153933775577096) (lf 11732696719070832476190) (lf 15906726059) (lf 3539325)) (node (lf 95119098552483) (lf 1679555) (lf 8523849851) (lf 139649252048936)) (node (lf 6936768500368374268044) (lf 990909030104334484) (lf 3195139) (lf 116561655005256))) (node (node (lf 112711552966797) (lf 12953526453) (lf 6913024035) (lf 3260747)) (node (lf 10478164982626875818004) (lf 175926222913568) (lf 16980484301) (lf 1835015)) (node (lf 6641602578041397330052) (lf 100344827939109294114897932) (lf 16846250171) (lf 12080144436)) (node (lf 16040452267) (lf 1794139) (lf 3162383) (lf 126458065109076))) (node (node (lf 11879456905) (lf 106115557187757) (lf 127558517031076) (lf 3342687)) (node (lf 4228128799) (lf 1728707) (lf 202317522370640) (lf 1835032)) (node (lf 1333088032240467976) (lf 1827023) (lf 141304224653501) (lf 116560715481146)) (node (lf 97318524526761) (lf 9224371956933029675162) (lf 3277083) (lf 97318524526761)))) (node (node (node (lf 4630814725) (lf 1482805) (lf 139103322218701) (lf 3391797)) (node (lf 99516339626117) (lf 9298023808194401632412) (lf 15638257833) (lf 3424627)) (node (lf 11476967587) (lf 44535120453641) (lf 1728691) (lf 98967321215016)) (node (lf 129205167022243) (lf 1531270608053633044) (lf 1153061709118423230) (lf 14227767363))) (node (node (lf 40134926016521) (lf 1515699) (lf 1144037465621479630) (lf 3522881)) (node (lf 32437539397651) (lf 12953575599) (lf 15772442795) (lf 3539327)) (node (lf 11611185315) (lf 1794243) (lf 8523833451) (lf 11543273516)) (node (lf 8707709974640019669132) (lf 1827033) (lf 3293443) (lf 139651399532616))) (node (node (lf 1695889) (lf 11585104751532957909034) (lf 1859747) (lf 3211601)) (node (lf 103914386186389) (lf 7121298999747529801888) (lf 1957999) (lf 10469212184)) (node (lf 10846892702916925472774) (lf 15906480325) (lf 1711436586065690716) (lf 13893009460)) (node (lf 1450033) (lf 6241869851) (lf 3293455) (lf 16913268860))) (node (node (lf 1812111379) (lf 103916399665309) (lf 61029808365607) (lf 3408231)) (node (lf 18144022470681) (lf 46734143692805) (lf 202317387923504) (lf 92369446043676)) (node (lf 8560118009301034123428) (lf 5436448785) (lf 1153060609606910140) (lf 139650460008506)) (node (lf 97318390276241) (lf 68725718605853) (lf 3211559) (lf 97318390276241))))) (node (node (node (node (lf 1597573) (lf 1466419) (lf 12839352759550854397980) (lf 3457321)) (node (lf 46730922074131) (lf 106115557138605) (lf 13208400238163494748198) (lf 3457387)) (node (lf 35736342700049) (lf 13490495621) (lf 1007699) (lf 10469531676)) (node (lf 32438747504683) (lf 1008921229322191048) (lf 69826975227967) (lf 13893107776))) (node (node (lf 11074183301) (lf 1387137825643986964) (lf 139103053717661) (lf 3359035)) (node (lf 116558702747780) (lf 69823350956091) (lf 1925227) (lf 3219847)) (node (lf 1351717) (lf 128107132035271) (lf 17248755897) (lf 109962437656616)) (node (lf 11068262641749675245580) (lf 117112149942421) (lf 17249067233) (lf 15436636262))) (node (node (lf 24740957921293) (lf 12953526453) (lf 8302034753247350751392) (lf 3424585)) (node (lf 10404369013426501148690) (lf 1144019871287689390) (lf 8389501005) (lf 12080021511)) (node (lf 99517145063557) (lf 5436448837) (lf 17114833147) (lf 116559775957036)) (node (lf 7449468971) (lf 1777877) (lf 3482023) (lf 15435874383))) (node (node (lf 2214731789) (lf 7010609527555859234970) (lf 15638225093) (lf 3539285)) (node (lf 121508719763613) (lf 1597507) (lf 8523735087) (lf 12885426200)) (node (lf 11745419427) (lf 1695823) (lf 208915598770268) (lf 139650057355316)) (node (lf 35737416605737) (lf 16846135515) (lf 3408153) (lf 35737416605737)))) (node (node (node (lf 872488965) (lf 3959840803) (lf 123709890977949) (lf 3244331)) (node (lf 46731190542357) (lf 139101174472877) (lf 1071984270166999206) (lf 3408241)) (node (lf 105563922071696) (lf 14295801989) (lf 679987) (lf 13892812828)) (node (lf 10994520702001000833058) (lf 5704933395) (lf 14093884496544902398014) (lf 138551351017536))) (node (node (lf 73735) (lf 103916265447573) (lf 9298154428528259072156) (lf 3309887)) (node (lf 1261025489527668744) (lf 69823216705567) (lf 16040960235) (lf 3441021)) (node (lf 24741763391493) (lf 876621) (lf 17181638840) (lf 15033761832)) (node (lf 103915728511147) (lf 990910679573217476) (lf 17248821441) (lf 17047249022))) (node (node (lf 95118293082253) (lf 1581241) (lf 9445746396616225063072) (lf 3162443)) (node (lf 1286173) (lf 175926223028272) (lf 16980484331) (lf 13422362631)) (node (lf 12148121765) (lf 5167947789) (lf 17114816747) (lf 139649520484396)) (node (lf 16040468655) (lf 15101272277) (lf 3178765) (lf 17046683727))) (node (node (lf 5436219409) (lf 9224218816401005428890) (lf 15637979301) (lf 3211615)) (node (lf 8117414157133615939724) (lf 811075) (lf 1144045712696787118) (lf 647192)) (node (lf 1384489) (lf 909391) (lf 139105067180221) (lf 109963645616186)) (node (lf 4362477609) (lf 14967070875) (lf 3522841) (lf 4362477609)))) (node (node (node (lf 2483134469) (lf 1532083) (lf 123709890928845) (lf 3457325)) (node (lf 29139004465157) (lf 139100905971869) (lf 15638257865) (lf 3539313)) (node (lf 2885984291) (lf 15503794375) (lf 2056371) (lf 138548935098396)) (node (lf 102815948431523) (lf 1744981) (lf 141304358887615) (lf 1695811))) (node (node (lf 22541666164741) (lf 828761849185206420) (lf 140202833862875) (lf 3440961)) (node (lf 1261025489527668744) (lf 12953575611) (lf 16040943843) (lf 3359103)) (node (lf 99517145063587) (lf 1925325) (lf 8389615723) (lf 98967589650476)) (node (lf 8707709976289488486564) (lf 990910679573102740) (lf 3227907) (lf 15034024008))) (node (node (lf 918820095555379332) (lf 12416622761) (lf 13060772241828601151522) (lf 3342667)) (node (lf 10478164980977407000588) (lf 141300197744801) (lf 16980484269) (lf 15435874311)) (node (lf 1368103) (lf 14027432133) (lf 16846119099) (lf 13087703092)) (node (lf 12819226791) (lf 6376104027) (lf 3211535) (lf 138552693194836))) (node (node (lf 14027071633) (lf 106115557187741) (lf 129757540286628) (lf 3514795)) (node (lf 6375596059) (lf 1859779) (lf 202317522370608) (lf 15435874328)) (node (lf 1333091880732508168) (lf 1958095) (lf 141304224522429) (lf 15033909306)) (node (lf 106114751783085) (lf 1810525) (lf 3391773) (lf 106114751783085)))) (node (node (node (lf 10000343173) (lf 1387137825643986964) (lf 123709890863261) (lf 3424565)) (node (lf 117108525670533) (lf 9298023808193998979228) (lf 1908937) (lf 3539315)) (node (lf 12013838499) (lf 12101424440460528091144) (lf 137454121795762) (lf 102265856147496)) (node (lf 1053937981860438178) (lf 12544200348022960848916) (lf 1153061708313116862) (lf 14228676692))) (node (node (lf 40134926082057) (lf 12819308711) (lf 141302345490653) (lf 3547567)) (node (lf 50031738724379) (lf 17114341567) (lf 16846250155) (lf 196615)) (node (lf 12148056227) (lf 1925315) (lf 8523833435) (lf 13087637548)) (node (lf 8707709976289488437388) (lf 1777863) (lf 3326211) (lf 14227767375))) (node (node (lf 1695919) (lf 11585104751532957909018) (lf 15772475619) (lf 3391829)) (node (lf 121506572230805) (lf 9445602264933595545776) (lf 7449960551) (lf 11274616856)) (node (lf 10847144907794593103878) (lf 13758931085) (lf 208915598884972) (lf 116560312827956)) (node (lf 3288719405) (lf 6376087579) (lf 3326223) (lf 17047486590))) (node (node (lf 5570207763) (lf 139100906021045) (lf 65428391780391) (lf 3506535)) (node (lf 35736342749213) (lf 11953832472922519257092) (lf 1007735) (lf 94568469331996)) (node (lf 8560118005452542083208) (lf 5436416017) (lf 1153060609606779068) (lf 12885450816)) (node (lf 106114751766673) (lf 68725718556749) (lf 3227943) (lf 106114751766673))))) (node (node (node (node (lf 1597603) (lf 3959857203) (lf 12839492372788972978204) (lf 3506473)) (node (lf 29139004465171) (lf 106115557138589) (lf 13208400242012120989734) (lf 3195245)) (node (lf 10625473221738958618640) (lf 14295867589) (lf 1007667) (lf 13087506460)) (node (lf 32438613270563) (lf 941365585509941392) (lf 69826438225983) (lf 116561118134336))) (node (node (lf 13221666949) (lf 169328347742228) (lf 139103053652125) (lf 3440955)) (node (lf 116560313417877) (lf 69823350956079) (lf 7449976939) (lf 3375485)) (node (lf 29139809902627) (lf 8560262142083443769540) (lf 15638143161) (lf 11274936360)) (node (lf 11068532859376786292772) (lf 121510599237829) (lf 17249067201) (lf 16912449603))) (node (node (lf 24740957888517) (lf 12416622761) (lf 9445746397716005191840) (lf 3457353)) (node (lf 120409073885339) (lf 1581121) (lf 8389500973) (lf 12482723847)) (node (lf 12148088997) (lf 6241787981) (lf 16980599019) (lf 15033794604)) (node (lf 4228243495) (lf 1843417) (lf 3514795) (lf 15436734566))) (node (node (lf 2214731785) (lf 9224227824150620029098) (lf 15906660549) (lf 3359067)) (node (lf 121508719730837) (lf 565315) (lf 69826438324327) (lf 548888)) (node (lf 15503515811) (lf 663631) (lf 141304224768237) (lf 105565599039546)) (node (lf 3288703017) (lf 14832853147) (lf 3424537) (lf 3288703017)))) (node (node (node (lf 2483101701) (lf 1482931) (lf 139103053766869) (lf 3309867)) (node (lf 29138736029701) (lf 139101174472861) (lf 1044962122311188646) (lf 3441009)) (node (lf 123156108116112) (lf 7822338331541218279556) (lf 13651140118577370775602) (lf 116558702215196)) (node (lf 10994736874783114616866) (lf 1745107) (lf 14093884496544365527102) (lf 139650862661696))) (node (node (lf 319495) (lf 101716973625493) (lf 1826911) (lf 3350935)) (node (lf 153933775577108) (lf 11732417495893935505438) (lf 15906726115) (lf 3473789)) (node (lf 29139809902597) (lf 12175328519692063703106) (lf 15571026104) (lf 126455112319016)) (node (lf 130304007577771) (lf 990910679573217428) (lf 1157564759124213952) (lf 13422420040))) (node (node (lf 112711552868493) (lf 1515689) (lf 1859683) (lf 3195211)) (node (lf 51129237069845) (lf 175926223028256) (lf 15906726061) (lf 1695751)) (node (lf 11611185285) (lf 7315628109) (lf 17114816731) (lf 102266661453876)) (node (lf 11745452199) (lf 14564368585) (lf 3244301) (lf 17047347326))) (node (node (lf 10805715085) (lf 9224227823600260169882) (lf 129757943185604) (lf 3277151)) (node (lf 8117414157133615890572) (lf 1614019) (lf 7449976881) (lf 1695768)) (node (lf 26940786663461) (lf 1712335) (lf 139105067049149) (lf 12482895930)) (node (lf 3288670225) (lf 14698569883) (lf 3195163) (lf 3288670225)))) (node (node (node (lf 2483200005) (lf 1466531) (lf 139103322218709) (lf 3522861)) (node (lf 46732801187861) (lf 139100905906333) (lf 15638257833) (lf 3359091)) (node (lf 6644129827) (lf 1035941177416278210) (lf 1859795) (lf 139648446742556)) (node (lf 129204227498147) (lf 1531274456545771588) (lf 1153061709118554334) (lf 1597519))) (node (node (lf 22541666230281) (lf 846776247694688404) (lf 17114603743) (lf 3473729)) (node (lf 1269787) (lf 106115691405487) (lf 16846282987) (lf 3383707)) (node (lf 11342749859) (lf 1794255) (lf 8389615707) (lf 102266124582956)) (node (lf 8707655931444491223180) (lf 14967054547) (lf 3252619) (lf 126457259802696))) (node (node (lf 9961593105864873607174) (lf 12953526441) (lf 1892579) (lf 3457357)) (node (lf 10478164982626875768844) (lf 106115557171361) (lf 15906480301) (lf 16912449543)) (node (lf 56627600613411) (lf 15906513101) (lf 9372081034554964132026) (lf 109963242962996)) (node (lf 16040452263) (lf 6241869907) (lf 3244303) (lf 139652204838996))) (node (node (lf 14027202705) (lf 139101174472891) (lf 129757942939812) (lf 3228003)) (node (lf 6375858207) (lf 1613893) (lf 1657385143260282928) (lf 16912449560)) (node (lf 1333091880732491784) (lf 1712209) (lf 139104127525053) (lf 126456320278586)) (node (lf 106114751783081) (lf 68725718605909) (lf 3522845) (lf 106114751783081)))) (node (node (node (lf 13221568645) (lf 169328347856932) (lf 139103322218653) (lf 3473717)) (node (lf 117110136348821) (lf 1564735) (lf 1908905) (lf 3252619)) (node (lf 11476983971) (lf 1477220814650114056) (lf 8523800679) (lf 105564391079976)) (node (lf 1053944579064430763) (lf 1531274456545656852) (lf 1148555359906676926) (lf 1835075))) (node (node (lf 92918464454789) (lf 1564857) (lf 141302345490593) (lf 3178821)) (node (lf 50031738707987) (lf 12819325103) (lf 1941613) (lf 10469212167)) (node (lf 99517413531813) (lf 1925339) (lf 8523833403) (lf 109962706092076)) (node (lf 1433647) (lf 122060287918278) (lf 3350935) (lf 14228774996))) (node (node (lf 13825851536) (lf 11585104749883086422042) (lf 15504007331) (lf 3424597)) (node (lf 88521223348365) (lf 9445602264933595480224) (lf 8523735147) (lf 11543085080)) (node (lf 11342766243) (lf 15906611405) (lf 208915598884956) (lf 15033860148)) (node (lf 35737416622121) (lf 104576584825608357357961242) (lf 3358995) (lf 138553901154406))) (node (node (lf 10109185075051814354963) (lf 103916399599773) (lf 61029808136231) (lf 3539303)) (node (lf 35736342749209) (lf 13758963909) (lf 974931) (lf 98966515908636)) (node (lf 8560118009301034123400) (lf 12396576851988690042896) (lf 1139548160517701820) (lf 13087801408)) (node (lf 106114751733905) (lf 51132995575837) (lf 3375401) (lf 106114751733905))))))
set_option maxRecDepth 524288 in
private def p2462511 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x187445c855e927f12e40ce493d840e089249dc5330b1924e612a8238926f200c2ff49358442208e4118398926718ec1674931811620a232ac655065d24be1c783b0925b084413c8236925716bc29649298166249e46d82d2905302d44148220924b10641e583b492470ec428d8236924308d428d83b0923f14141cc491d8a1a0e6243dc8d10c0b21ec30245638ac622ce4598398923716b448cc3c70a59245e0aa81749133157442384fa8bdb127c23941f583fa07d402f45e78d42179a070c0e1014517262e485ec906f0f141d745d58baa015a3fdc5450b821f5c3d687cf11320c1c2a287ad0f9e17043eb85470ff6144c1e283ac8b8f0f1429445c18a2a170441b85c7049208c22e3c5450b8e1eec2e0856b0492210248ac4990a51244e02981ba906f17042a287ad106d17162e286048cb3015c32c86a30ba5244625183c90a5d243e0b1824292030a4c09f8900921b16ac295490b848a08c246bc0250149217e2d582530a5521061e4852c8b8f171c2a289048c0720040bb45eb8d42180a2e3c5450b821eb428a82490b8e1e3c14488408b8f151437c85450f5a1f3c44c85c110be127c39981ed0492134c28a803d11ae0a5438b8101011a237405a81550bd605d42e3860691af15143e787ad11ae1f7242fc4d30a2211c4237852b0456217a400c8010c051946328832e921304041674901848e08c23f4c7ad0fd123f60f6803d02ee02d4413c6050d2617a232ec8270cb923d62a385450a2223f22e0c9010b8123ce1e485288fef0f1c3ee461b893e093c29545cb853e090a2e0c5450eca152c3bd82070b96087c30d85c10c021f3c3d6854711e61e3c2d587dd0fee23dc48187bb0e9a23fc24f88f50e6523ce2a287650a961dec10385cb043e24143ee861b0b82180447b87bb11fe127c39981ed11e523fe1e3852891ef0f44470c49d0a51172e2a287650a961dec10387ad0f9e22642988511024a11c423a849d093e0d643dd873302561d34481878f11ee088430c861b0b96170431285e50c6623fc38b88e10df2241e01e80b4920b16a43ee4903851a16ac2c049018a8a1eb43e784d3113123fe14b8053037606f40c181db04be0b4c05b80f901d923f6247848b03ae13b247dc49708e123e6049839a91ef024c37c48f583ce23ce0bb803d0df123c626c858091df134c23848ed82be090a475c30708e904b609681768ca719ac2dcc32f0b72194a474c0530379239e0e7811f0341239633a85ea91c7144422c87f70af1238608086f891bf0c1423948dd84860a7c05782cb11b720042f348d9850206640dd4149840e206200fc8c5029205f4238847306b6007c18748d78b0215ec2a387f6892b115c18a8495091d235640382cc90d3141c280886891a7099c1328555019123460498226919f085415a8268919b09c410882308567015c159862b8bb21a2431548cb829205f2464c3070759231e22b8303092a11ca462c149061a11ca461c43307260efa460c3910759193622c846e8b6316c4326832e917f14cc2ae48bd840e089445dc80f0ab922e635086ac8b23024c110850d0735163e2c884fd0b1d22de29f825a916b1404283858c82ff075c0e6817e91671ab432fc6a10cbd22c6283855e9153017c0c988a8915f0c0c23748ad87160fdc1ce48ab897e06aa327c64f065d22a615f8266914f16842be48a5828e08d2451c155024522862d1889f886e166a44ec19504d9226e141857c9133151c2a48340912f20fc35348958b4214a2449c86d05a5224622b846e911f1354238488d8272221a2fac6ab0be9222e169888990da089a443c293046122162a285789107151426a857891031544137487f8a72157a43cc1ab10f2157243ec30308e521ee2e2861e8bef17242fb48798d5e1856349861483ef07dc02f4877826a08c243ac213046121ce1c883ae90e310042b145ef8d4a17ba308c6ab0c21184e30e86a10c2521be26a857a90db1fb4319460b8d4a182a404c8090be91e763ce80088ed71dac004486b8fa216943eb4869905e0b32433c2490a59219624985288b8718d42e185e7015d218e107823090c3134c23a885f86b2160242ec45b08e5216e02b832f0baa2166352864e90af092442ac3c50a59214e28b83a108e5214620c83ae909f10942be484d882e0eba425c4930a55212640382d2908f1aa4346484589ea1624421c83f0d1520be2c586b5905e1ad2420c837046120fe35b86b4907b152c28e46798cf2120a41dc4e109e920e608082d2906f04f40a88008906b0e3c28e4833878a14ba418c3910a3920be35b86308c471724311482d871e0efa415c0b11053186c413c6ab0bc9209625f855c9047198c31048218802157a34bc6970a1d207e0928470806700cc059481d813e08da2eec04d037916fe02b85bf0bb9206e026805e903304ac10f48178212017a40ac2f70735204e103856310230884407c7f10d59198e2e38662901b081c110480b900e0b3a404c6ab0c65201e31986a98d561aa2402c2490a55200e35b867890031a8431a47ff8002015c2d986a50ba916de00085b58b6e16d23fec207043d18ee2e4863a8ff7103c21083408ff31aac32e47f78816106c1a047f580020cbc2da869f0ca11fce20b85788fe3170c30e47ef8a7215723f6c6ab0c351fae085805e8fd304d40a28008867b0cf400447e786060eb23f2c1e90599) (ReplayFast.packedGroup 6 0x27261e38774911b22340a449c589a613344ccc75b133126561078177024a08d404080b0911b07b44468995138a18dc33389c90b8215e43af898b878e262a4e4c1ed13721d843af89c7878e21924e2c2cd053e0a943af87650b82227a4cac1ed04920a5429683c70792261c16986350bce1ed4388808d120d261e0808710911b07b42c0857d097e14543fd82a5111a261c39a89850c6e199c27d875f06ee0f1c22649878eb615f42a485470b02263426c8994911b09244da852d046604941e383c9004a223431a85eb02ee00f43da488d911a261a0b4c1690b521dd20b4c1690f41270e21d83be9383054434c416982d205224dfc457092611c24d9c2490a5d05a60b485a10b5226cc0f685a10b520b34318883f0fba1f644dec53f135126ee120848e936f0b344d9c2a50fb905a62d4845709261ec40b489b3024a11c42b989b50ebd1ec64d68495848212520b4c4930f621d5c1248168936b092443149b383da16842d4803d02ee171431b875f0fba092410782a5130e053444349b18916123c0eb84ec82931b8c4d889b702921b9412689b4839b07342754149936e05224c9c4bf137505260f6820713661bd44dc86f90b8215e425f84d50dbe264c0a4829f0c46166434a89bb89b613d24dcc53f054a1ad616686b5135126ce4d98864936f081c2d585a10dca1be429f82a503da0b344c986310c6620fc3f689a90ffa1bd4092888f88ae124c44749b1936226da224c377089126de3708249136b14b44d9c3c70de526c62d486f2935f0f2447ac49d0a5d05a629783bd0926115c2d0820f11ea123c245851d02ce05a427682f3095a054423849ad879226ae24c852e9353147c270858a934f0f2447049a5811a1c52454c0051151268e01e817693431efc14687ff931a1ffa4c4c0051311267e0f38176933b0e341cc499b8b5616843c74999800e00143494997800e001434c464b8c12192a4cac0070d2522f63b888bc93271b7c4c289918c661fb440c498f8126088245ec98d117922363af888d00110006000860f031d26362be85810a8e152426c8004931712fc226837709f526260038680930f1d1c4c2c1e50599251e003869a917b15f42c085470a921364454c0070ed5220600386868fff15f42c085470a9213643d6c0070f3919be33784308f5306143ff47a585f60e7a3d0c5ab0b521e223ccc8db01691e5e144879384a608ca3bfc513075d1d563cf87c10da61ffa338c1e30982216a172c2e50ce21ffa39ec19512e2001a391c55507e51c1e22c851c8dd3085416088808d97086419d46b7818e15544a346ab8412082c2db46a5842a0b042a8826680f300fc03c46a38aca15741fd84030a6a1942350c21904d901560c981950cea017a011c02300a91a7e13f88a886d314e445e434183b2261218bc371062d0c4e1b482e90625001e0038340800b00141a040098f42002234ec7a900111a6e37480088d331dfc00446938eaa0022348c7a500111a1e38380088d0b1eb400446838e460022340c73d001119de3c980088ceb1e6400446718f2e0022317c6cb00110cee19d800885e30bc400442e585ca0022179c2f300110cce199800885df0bbc00442f585ea00222dec62f0b79174631785d080af19c402b40018ce2000222ac69f08a917f634f85fc8c9f1a9432745b38d4a16ca31ec6a50d0d174e35185d28c1318f430446178c7a185a32bc6a10cad191635086448bc31aac2f045db8d56176a2ebc6750bad192633a86488bbf1a4c2ef43538d260d4a333c6930d21191e349864689571adc25543df8d6e0f7a03fc6b700fd143e34e850e8caf1a6c28745e18d32143a255c6810955177e34284aa8bb71a0c25544558cee11521efc66707bd0d4e32b835280ff177c03f45d78bc201fa02bc5db00ad174e2e980568b77175c02b40018b7600022dec5bd000126162ca84ad09d9007e002801e9153085445448e385ea238a4a3c2b5128d236626888d882bb00bc0ae415b805e056a22ac2ed08a90bf617382fc88630dac218431380620c4a1bfc36706fd25fe160897e911b084c446430f85de0c3a1c3c36f070d0e161b7838489d70dd4275443b86e610ea276c37509d90c5e1788316927f074c49f497d86e60dbc4be4983886e111a4c0c2b505b509ae13580568d131004344497f8aa2167a2ecc20b041204bc2db42af8b1613d40f0858909ea03dc0f785d9055d2166049880c865f10c419788590cd916ce2d9800092fb11143e1497b90fe02dc359825d0c5318f431446258d6e18924bcc45b024525de1ab80788d2f1adc34b49758186097a4b9c19504cd25c62a9826692df065c091496d818616d600085b50be125ae21783be92d31794057496787ca0f842cd491d923a08824b2c55f12c7203c11348b39166157a4b0c21512bb09fc4ae495f842a25762a9819904cd256e0f981fb00bd256604986e492af050c0de45f980ae174c35185f892ab050c23b4689812e2502315c5330abd10b6198833708591766315805684d71a242ec426584d61454132442986be10a24a9c3e507ce09a216fc27305720b7a33cc6b70cf12546111860502e1253e1ba837109211876299861c929b136c2c543e387c60f841df494b8576017a4a4c2c300bd251e10a827504d125160ff805e9197115c24540418082232a4a1c50109fe24d24a0c61d044122e62a8889e8c3b)) (q (ReplayFast.packedGroup 6 0x28fe0468401147e2932535c859101e21fa32ec65d016129a610782490ca61d1c4da8233027228e2533c08d0202241a4c1c5a5078e260a532c4c703ce2262531c49d07a226ca530c24d1235297e3a3828b0e21297648d87d894b7246c3a34a598e26026c3484a578b4a23da52ac249041e08d2519c291146520e60f6883894a702e407d80d29467092410789b5046600945194a519092157a527c2f7097e11ba51fc6ad0cbe0e7a2eec7c1147d07f60fe85dc948f28f45234a4b8546292c1674a4d8a722082525c0f104b9292635f870510b525d6286838d12e9291e0ef885b01fe0aa416741df83be0a9c1664a4588be059c24642fd807a0bf2521c42f088929060c881b4947f1b4c3cf885a947b07ac51dc10505a5194e38882910e8d1016329840494731c4404d8008946f0ff4262855a946b05440a6813d0d0128ce09c8698917b22f4175885a9463135438c4a2f843a152426989ec945b1374240412d806a04b2515c1050b7528a622d82f4944f116c23a411382ee044c0ba4a0f941e123232cc65906fd28963e58007000a1a72511c2a5144307b41664a1f86ee11123d6c7bf0f59251e2a485470dde00144a34a1d82aa120a50dc5470a92266250cc5c10af9285e0f381ed0e71285635586509217083c4854a138412082c09785b7136d284601b81050169057601e89a302ba05d24a3c6ef0a8e15244a34a0f82aa04940b8415d822605724fcc9f9073216e650185b8941b15240654a0b80a21a123c9c20f0f250d1e1b3836d09f10d161a38345073d28262e480ae940f0bcc17a851c940b00d400d817694070e641a5839a8b7316e433584068bf717ec0ae4a0193f210c2122c20f048a08cc46b823085d70bac173839a93ff03fc15182ce93fb077c15082cc93f713542bf466f84d619ba4fcc38b07aa0e624fac36d06d616220b4c53f055613942c54149829205a439849ed8e5227d24f4c093124d05a638e89ed13d21c6c124816893d31cac4f486dc93ef0a942c649f5800a001c34149e993d21c7c4f687210d821c9c4fa87250e5a0f1c223842f13ee10dc39949f7812620343f686330c42198c30c883f0c4a081c29f82a5124e0b342c6858f04ba03fc08281e309fe250c26f83db0baa0e6c17c864e93eb27b44d349f3854a26f24f6c5a90e5927a62d5824d02d314b41e3872c829305243bc89e902d2092429688f3878e1f6a0b4c9ed02d2079c0f6874b0f1a0a144f989b482d3160c12486f711e61e342d782a5059a26e431a87df0bce17ac4d581690f7126ae1e889aa93e7052c09c869c93e309244d749ef84660464012869c93d31de437b87d50ec6024c4f4880d0c4223943ed88f70bae1ee24f4c9e913db1f8c4f5c5a50fb527a637b87d50ec6024c3bc88f30f1a22360f6880d054a2232479c5ad0fb521162fe815c9077138428f8588903f023405747ff89c2211210ec547099a15fa0a4c1490ee61bc4479875d040e207c3ff878713c61d744d0874503ce04ac249849d0fa61ecc4d186010bd61fb4347821d1076022c147870e8fff1dcc3ff86f093cf21b410f47ad800a1eb24f2c2a512111ffe3ae81ed0ffe1d1409589d510ca23843e987b31372268c3fd87d70b8a17ac2bc86370d1e12fc16684f5053e278626d859893bb268c4d387b293ab0f1c3e847ff8f7e1ffc14b870f011604044ef49cd852a15f2479c6f1103e23cc3a282490a5a2734144829503ce1e1c387810105a618d42f385eb132a00f41e487b291e71efc14987fe903f16a43e84169807a26520a4c14902d1175e01e80b0808f04ac468861f0c2a18840d581a70092011c2eb450f849a07d417141498292207c2874841849a2102287c9d513ba23cc249850f03b6079c39c87370e92081c126898f05c2186414f82bd107e2792287c8f3093a024c287812b0e6e278439f49e5937a1d32287c8f309261274049850f0eda268c30087ed044d143e0498207131e254430c86210c3e188c0aa883f0b8a185433389a302ee1cfc3c087af0f221edc01a824d10760a3c384850f097e15e428a87fb04860a7c4de450f805e081c0d581a709ea01242eb847b08fa150c1c5850e907716042be84bf10761fea479c9e70256079c468861f0b8a268c47989e48baf024c1038187031219442db838d0176175a4f3c9e30e7127963c089e3849a14aa4cbc785132d27764ea89dd0126127426a89030ece1e044f0c207007a20ac4c7490d849a24324eec4d51206262e4e78528924f203415289dc911b21b41664881800a220240fc9d5111a207a45ec02d016122360f68093093a22343b6803d13c622f43808101124e241a446c1ed0126203430f87ed0cce18cc166829f054a17042bc84bf09ea136c2cc898b1119207e0f689d50126207c08089e10eea1c0429483d10eda00f445e89e38e6e04ac468860502ed22f614b88bc93c307b4049880d0c3e1fb42e28633059a0a942e0857909aa269c29483c70e8e1ed44e9c12b1345207e4ef89d309aa15e44458511103d277e449880c93bb21b416749d593aa1e824edc62113b3239405749d782761a624eac5a10b52024c0f6888d0ee9274e39b89d18256222a4dbc2a7055216ea446c80d0fda18cc4db416982d222344e88751049a14b41e3875e93a32234124852d139a0a244e7c3c70f112736124852b0b0211ac4da488d911a272e3a782490a5a) (q (ReplayFast.packedGroup 6 0xbca57ec49b0a5d2bee2a58555144907560e881d5024521d609e887495f300140514af7923e156a57ac29110392bbe270848288db19441fdc3fb08d92bae283855c95cf035c1ed80c4959310dc1df4087810e08824e5c38f106d130e29a84c30ab91dce2d28a868ce307c426286708edf088457a855e8edb10643f345c98b921aea21dc3e1087516ce04280910b651da61fb885a8e3b1aa430046c7893e14ba236c5370abd10fe249852e816702cc4e5843f0e3a093c575443f95ce1d9c21f877b016611b43b986e30d8e1da43b78aef03da1dd43b683cd007a14a4432838f159217fc30c863102ee044c0ef82cd147a04bc1548af0887f11b43b980b3078a14a45778775086e10fc5484af581020fd41d74af3844e087c04786aa95e317542dd85b30d56020c1104ae98c7618245744aef88da1dcc0598775079a2382576c3cf11c12bae236877301662152573c46d0ee602cc568c24d10a9291e084894b15a127261278ac288db272423648238126208c35986ad0c46197c48e4823812622c42af898f0a0a208a3bcc2bd0776166a2f4c23f113d11b657386e3012611b43bc824d0ece093c38e80b30d8e1da43b788e10eda00f42eb81ed0bca17a42f386a90b8a18d45238ae982ea28f416982cd038e03fc1594ae7816614b2564c83f0eee147c23687790a6613842c48ac912d52b9618188c7076a0494571c081044d2b861538adf8552216a271c4e309f12b762518acc95ab130456a4adb83c619c442d8ad58a6a1572566c3cf0a5d139627284df10b5276600e802502f9250e24f814302f51d3e24d84908e6f157c358c9d90d6102ce05987670b5a1dd2197c093128502ce371846d0ef21b1c3b4876f01661dd42d283c70ef614bc4d9824f0e9e1c740f6832f059a28f441c89b70e021cdc3b98093148e1acc3118ab3844217641134a478a66290e45f855f146e13041fb8a468ed721ec54f473783da0e3c428809d0ed62acc22d8a7f097e131c2388ad50e6d0cbe0598775078e14bc127871d13661d3c23687790b4a1dec29982c70dc618cc31a832f0fda1aa42f581250abe2a7c46883f50eda1dcc1c787e6816702cc3bd85a50ee902ce24e876d01660a7c56682c70dc607b41668635065e17ac509c125153d02ce24e80b3087f124c18b40b38dc61484291858308da0b1c2d780b30486146c10b83bf0ed610fc21e8acd08da1de45098607861a0eb2059c6e30a42160c23682c70b5e12743b68155159a11b43bc8533007a07b40ba86010c0e182424986a911ca1ddc2af80b309c2147c1fa80f914852b66217882c865f18cc3548631107e1d9c23687790ed21dbc29988bf0abe12fc1a784c1137e1ddc28f84e11352162415483d5065d2b5e2708a7e95ab04ec0a7876a95a7093415e85a715a307d416e494d907e2532562c457066a13342e9c9bf158a11ba2e6c5d30b9a012a567c3bd091d14f629d853c959b127c38e4acb871e0eb229ec53d10b52b2624e8316958f070c1594ac580520c3a561c49b0a552436436822085c70f3c48a41ff893e24320fbc1ff129607dc16e41ff821207fc171446d88da1dd2560c24d154511b62d48919049a11b255fc3cd151111b62d4846d11fd2af6436898e88db16a42368918956304ac46889218c0a268a236c46d0a4e2484249849d062e230a551c5a9123128262d488fe91fb0404504839891bb1a5c30c446d8b5211b43b988dd150e1c72236c5a90ee2238c1e684170af2144c55883ad08da14a246ec6e30b521d9c46e88f70ed923761ca816d0b522a8c3b888e30ab223743808295083e0a5c3a78737012604ac47e80f90291237601e81ed011a040453388fd0bca17a409287ed0ff2171423a817505ee05542c888dd0e9d2aee186802508ed2ae61e187e6956f0f342964ab5885e2a4254aca9509e92ace26d84e1148a1dda558c7710a92151c49088eb11512abe01382f4955b151428e4aab89b62aa62d08598954f127c2954aa58c6a0b2a551c771154615242a389211152106c2c04aa38afa15ec2058920954316842964a9f83da268a54ec3c507612a6e0a7833c92431dc426684d31151211e11a89210426211a301c60305a52a661238234952f0f0c1d84847861a0bba2b0c561108e13da32bc6570d592a56333863695270b3c4368858946728cc39c4a91878a20b2547c5a512312a36047888b05a6003c3cc419d839e0672545c01b11f125ce10c8972833b047c0ce4a89849a14b2543c24f123118e631c849f0e612a1609f821104f208c218dc6310c6a18dc40185e70cce120405a831b09f12a0e3f687f90b21298653385e70c6a20e231cc49d0f7218e4472803d011a02c231cc7db0c7220e453048dd841e092446e4a6194c21e32504ca090cc92a06045822094f7085c1774a75860629d42394a79886e20b253ac51707612126424856494271dcc3ba8a750e9e1274249876d0eee29e43ba81ed0ede1da43638a7b0ef62a0431d86090c4628f416689a31426263a540c51f09c20f1c5214a7f917e29f642384f494f7260c3ba4a7594ea29da53cc53313061dea53bc249123129d60f685210a4616943bd8533093a124c3b68777007a138428f8a430c7618242e48623059a05d44ca829f02aa1d3c1218205131d290e34a86bb09f216241bb8a4294e7157442384f294e31574407821e94df0534536c2911369) (ReplayFast.packedGroup 6 0x38c0d28b7886cb16943e141a596061fc40d2875b16de04bc46587c703da0cc419b83390e1a26443e587950d9e0d942708a7f098213143778839011618cc11086a90d5611b2581c331066e0ce4386863516052dbe0d2875b03da0cc419b833916dd26464c880e2834b038c0d28b758f9626462d487c2834b232c3e381a513221e140f680e3066e0ce41988b7504f609e43868743098e2c0c31b866709ea13845bcc7c30b4a1f3a5bbc13d02a20bca5bac77111961f1c4c8878503da038c3e185a513721f3a5b2c37306ea25fa581c8390ddd0696124820f136a0694119499181c613262d687c2834b00940d240e381c61f0a1b7c1250c05038e0718a770eb5069643a867481c7038c3c28a89078e1f0a071c7950d9e0d941b9837501c61f3c2ce897f16060a7c3b885310a8a081c3e580e5944218c431986250fda1aa412e825b0ffa08842ae855f15aa0454097807b098a0f6c3fa40e396e2038c0f684e1034a1d0c28f882f0f960cc44dc80b306ba03920d2c86913220b32071cb7109c207b419b833906620a9405980e30f960d7437781a509ea12fc2bd828105061d0c386812b1695069614f82a50166038c3e58b650dde060c198835d05520a9c0f686cf06ca1a5430b860906de2dd401a80e50e8604ac0d284c916961732264c4c916c52dd601b86ee86df07b40bb812b0e860396140886e81c707b45b884e114fe131c3a184bf00b605b402e82c704060dbc1b987c3078e112c2218b69021a039407181bc96e714cc345868d107e1aa42c483d50abd2dc646587c696df1c345a586ee9197124c46545d98bb223425b6c12b044d2dae20f82830b012da60a7813b0ce906d613e823280ab09fc0da81bd00a20152496c14d12592bee0a08afa848b0a241224b67877214725b2c2150a960cdc133826f05060322465c37106ea232a431c24710c52d8e0f2812b034d2d8604d867482f7093c0bd4b5f8b52107c2be4b5d878e14ba5adc25510ed2d4e01e8175104f209c058482f8a6620bc510496b8d72162a4a6c94d0c3122761268814908b20ec188896a8cb721144db437f8cb60dfa0ddc27f000622740ca8b5303750d062a5884e85c712641718341091906ee09d881b03752d660f6871a91d704ec26b88ea96af07b43964b558dc21d5c4d1871a80830e3c1e280409037133c40d4b5380062274029804d000e154c34f4b5189b213440034af582722bd240dc4d7000d07564d4876080830654001889d04fe0864020813b08b607545a88307000e133c40d81ba96a3116c09d83ad08ea108c26780068083000c44e827f0082108c4644b4f88de2d3601482ee9697022c080888a969316842a28b478af60d7c2be4b458b4a1d325a1c6d90b4a1b4a5a0c78f0b4a1e22458c7ed0d5222c41104b3f842208ca04ac0950d55227613f80c70aaa1b2c44e4b3d81260e6259dc08513390ade15b82649433107c50c4b3987120e6259bc05303712cd604089ca8d4304c4355419b83361a82588c0c701d92bf60c385b695f701440de4adb8c1205da569c45910f91a862a986a092e3064c0d944b38aaa031c134442d896625c2162c42d12f90746121812303a20b122abca07067a0cec2ab4abf8b5a2afa2fcc12f024e16da083c5f9020d0e0e26b838306c5291e26f836a8e47031c39149f98a2e11ba1b5c2eb06d523f604688fc8fff0e2c3ff484d871e2132157c9f5055d25d60f88ada86d70dac4fc47ff8a0a25d2272c28b148d0db61b684e48c5f147c3ff42e58c5e0b92557c517155d09d6125827483ef092c0fb4a4985162b4a39ec70b1491010610c873c803f010400f4a8189422c42271c1e109c528be1038a80945b093c57e417f849e05fa0fec28b03f926263a1898891531dc4454435d8aa62bea011c35d0045282e13f8a0b01dd19063e78005145d0c4e1c5838d0b7a0c4a08fc11f02d50c4e3208655062628b20b8c1ed02e123f620088fc9667181410f4b3186060ec2597c4d10af52cb640785649657102420a8006945f1f3c003868493b7276c42c4445849e24421c3c3ad088a0d541c34815856a08541214041894201022e9c581145e15f2245c4cd0af50afe2278509102a11ca0d0c1a1036d05f622b848b13620cd425685d280e701cc021817c82c308540b082bf04852abe1d68aaf075d2ca609d814f0d252c9e14784270b012c9624f8832912f225c4de4b23803a0602590c3c50de12c7e2a882c10b312c3e13d8b0e963b13f42ae4b1b87ea260a58ac0a10d352316462830d162a1164211841100092c3e587855c963305841618242962f12d428e48ed842e23b258ac8c5013a145c1d94b13897209ba4a2c4c7117d09d610a82b5048605844a282749623051c43e4b0f8a7202ca43bc21310ed24e604d8938840308040c04939828a24e257bc6630d5a2bda13ac275102e0b6a586c2170d312c2e3c385ab0fa92c2617783ac960f1e843ed4b058a5e14ac1e885ae96070dd41b98596960313843e9484d87822132567c4350a9e166a561c21705e101ce0bd807302f92206064826c8b2b025c04586f082ff126c297803f91022b0c01f817f02c62b3c28c845d04861654276488182c60ef43a7403f893614bc1de81630936253c3a7848f0a22146422f8243140e076401f805e8e1b1c344404aff842a115c249848f1362122c0b38553095a14744df846f0052)))) (q (q (ReplayFast.packedGroup 6 0xa4516872b0e62124c22b839a80531ca428f8041071e160c180831900521cbc18b824f152221541f0843d138500a639483f5008213f42808a2d0052105c20c8731070e1bea014c5830e520e3c24988330a5209342d785690ae2115c4df889100521472394c51f00821ca4377476d901e22fa394c7290082272c1c783ad004e02042808493106614a402d85a90e62115c4dd82210fe21ab445f84bf098e26fc38c813b05e11ca628f80410c3a1cbc391c24f16491876249804100b61cb2180c7290c3a1c8c419805b06021c92394c72f0f6e093c56e47238c3a20cc02d83150e491bbe3978647849e1b1a30ec49b09321c92276c3eb0a3912de28083318c3a087a18ac331062a26ea25ac5ab15a10e1e0458940808312d4020851f0c8e1e2c22b8493106626ec18a864700821e0401e851f0f1612d42498833071e115c2c186ef0e46090411d848d0a3a12dc2768059070e10542048996870f0e3c1e2850113960e1c04080f910511c8e1e2886508ae124c1c78433087a272c1d68081004e0c1c53d89970a3a12c42a984b7137e1d9c2468125101a055430f85c502e51bbe02087890c8f12d428f8abf049a1f642498832896b147c25a86470cb7093452e46478b0612d412689ad092610fc302c3bd02f9177e25f89be8993093429744b58082147c3c5878701261e241938781007a20ac280822087030e4c3914375824a26fa0fac05503e90cbe26484768083015428f850100820c641c08395065e1f6418b83c7071e230c25a864706ea2b2c1108027060e0bbc3f88a7b08b6001c31a851d0aa61bba25ac51f065e1f641c08041007a140420c871308bf0404498432f89260e04020832f08be12d42ef861f0fe2171435688bf097e284c4df45df8a022cd411044b589fa14041fa8419082a10242af86b30c46087c1108819024a022c37e89bf099e1c32248c65b02e9117e1638583065e15641c083c50b5e14a21c0c381008200f418c832f0b06115c249817d062207b433a8125137e11cc25f82f7117e1ab4322831e873713fc2808093131e18843f886630d5a0e6c52788be8703147c3e287a30daa0e02020c51f00821f143d186d50fb21edc22f838187021f4a22fc3c7071e132c3b68712808301542ef832f0a020c9c3d786cd0f22132c38483810f6610644e58081013a088433b87f10c6a1ab451188bf0166131c020873e87030cbc27e8501131e1fc431a86ad14850c9e24c83c70a5e0c061208055078e0c5446184990922123c25a845f05ea00141808381064d177e3d887b4865f147c2c18501065e177c3ed87df11e6132c38a87290672088c30287f10f7218d4511875b81661d0e18a8afe8673020404983388e5307b4092812b0e9610fc22b8493137e12fc26784d7144a10cc1c98723048202cc2468a2309b62a522efc32f0a3e177c3ec85a90c8e23dc3db8605099604ac3898749052e13542c046ef944602ca323c08101260dd22efc5df0c8e2b2c37787d1012610fc24a8457092611cc3da81250c091bbe2ef86470cb9181628082230c0a2a7a323c3c7078a0f243e887b508ae124c23981250ed5177e27f850105ee177c1e383c50fa223e43328623131d177e17b85830bbe19743d8839509fe1ed401e88f908ae124c56286611362191c188831e8bbf177c32ec5a910c9177e3e8838f139602040138009042e117c28e854b111a1dd2264c2f711f10cbe19783f509fe14041e383c50bbd0cbe1fa851f0cba0cbc3ef84cb0e2a10643ea843f092a1ee401e84c8865f0fd420b851f0b52219419787d28ceb140459981768cbb0fd427f85010fb6132c38884250bbf1f440498934805300a453d44cb8a02022c4868838899313fc049865d16790f0e1c7862b07ea2ae21bac9cb0fa50dce28089e705a50d96212840f08421c3219cc9cb0fa90cde26584f48663117c28b8315078620b44e183e1155d016e127852e80ab015402d8b7480ab0cc4127805486632a9c02a42c584ae2a9a0d6c5ab04ee15ea0cfc5a90a5905e626f85de82c707c4169405b80aa016c3c2825709922a9a02ac0550e51016e5b880550e52058c1238339066e0cc402d88a9150a1d0c26381e906ea0dcc4bf8ad70f9d01760f484c714fd016e2ac82c702c6096410780550e52091c0a3823500b601740af8b61021a19d405087c3078e0b1202ec20f00aa1ca41238147046a08c402e833902f20a4404d819f12f219d20bcc20f00aa1ca41238147046a08c4163829b02f2127c4ec4179841e01543948247028e08d4118805b0cea029422d8123150206b4021817882c72dc40b180550e520d9430d4371879e29d20b1c6ef0ee21d6c3e782a513e6058c1b846ef96ca1bba3a7c24f0c361b1c1e385ae8ddf0b1c2ac80550e521bbc2d7861a8ddf01543948497849e0f1c363437192661aea0b1c7cf0a66015439483710dde18ac353883f13521f1c0b18497129d0dc629980550e520dc41ba88bf0d4e20fc4d487c702c61d3a377c3f501f2131c3a180550e52050c25f87cf0a661f0c4be849f11960f3437784770f8e1efc17b89a915061ae23cac4c50ac9069626284030ac9038e263855c812b02541134055834a038c0b6805d00b60d943e787c30b5216b43e58785040607b446587c709c226e453f80b3097e131c3a18b6900a91b3e2a5857e834b038c0d284c90f0911b60aa889c834b) (ReplayFast.packedGroup 6 0xbac293808f13160bac126845f0ab2149c05f85b10481071e41486210c3e1fc41fe83f7020a03fc47286630b8a18d435682cd15aa071a22fc527011e262c05f89d507920f1c3da845f0edf04ac3b5463f878e1ed22d8c3c706fd0bf609581e50ce90bae175808f0482238443283170bd211f2175c08f04820bac4708865062e17a439642eb811e14a405f824109261dbc470831709fa14040f68851131e188430f87f111ca198c2e286670c6a1ab41a38a3d059a0b4c2af8ad5146e03cc1fb81c7812613fc47c82eb117a28142d881c70c7e0bf40ba48518fa217a621b83bf0a2617a23b7c1ed0ede00f433a812b08bf00f405f808f048213fc280845f10a2024c49a882907ea03e44c187db1107220c3a348518faa1d1438785450fe70a5c437445f8a02117a3b7c08f11c21ee428080bf0f66263c3f886350c3e199c1208545012607b404784ff126a0fd42bc84bf0fe502fe1e2876f071e023c12088e1062e0efc21b80bf08f9213e21089968edf023c432447d849a1e2219cc0810e5102fe12783c5011e0ce412088e110ca0c5c1c783bf086e132c31986010d1a1cb403fc02909fe14040f686d30f3e1f043da87d9007a19d4097812705a60b3451e817501fe071c159847d15e21d5427c84f50c32020c03f8349098202fc42d44cb89fa14043f683658d521dba0cbc197114605d219cc24f011e090428084cb0442087c040808b06ca1f6c38a841906710d9609288510a4e0d923f9c545059a13d414f8aaa89971fc431a808f04821fcc39887db03da132c169871501f210644c147f38fe218d430f86670a8a213c16982cd053e2aa426d84f5097e15e43f98425130d213e5ab81ed03d228c43f946878a8a0a5c42743658a8a23142128365099a238c22c870708ea085c186868691c7145c1d18474918b0ed4429c4690af12146294885310a20e9c1b284cd08ed21462a2857907660c342338a7b1559023e127808e8e530fd44e5408f8482169429185a70b42023c1bf802916810dfe39684fd0a021b4c3cf87c10fa21f6c5ab898f0d121fc438886350d5a28f451082d30aba157c56a8a37053e03cc25f84c707ee216c3a389fd016608542a881bb12c209fc1348a07018e1874002408f8482169c0148b410482169439682410b4a148c29285a1005213f428086d30f3e1f043ed8b5706fe088410f8081011e04940938a750f6a00f442886a70d66189431d8ae9147a1ca2428c501043e049427e876f0aba145c412c4bf08e10dfe27e861f0fe21714356855d0abe12fc1fa83010f6a2a7c092847708e20c3422d800886030c0c4fc8ab8848300a428082410e9a0c043ee824f0e6604ac40c861f0b8a09343c781e502ee00f4193c8f70f750c06127802904821d3427e85010e6620643f886ad0fba16a407187e28483093c12680290e660c9c41287fb0fc60dfc4e387e1060200a41e385130a2a14443c788f70f760c5c465803d118607b438b82410cea10640928607075a1a141838007097b12f40914825864e1444014878f0e661f343d586d909fa140429285230ff61f8c46288cb03da1c5c41287d7131e187c3f885c50c6a1ab451e82d3144215742af8ad5146e03fc25f83f710b611c40e3812502e12096289851109fa140420c88510c0e020411086850fe204ec356882508e1231601487fb0b5d1bbe0a78684864f00a439986ef0fc60c9c4628717119700a4265878e918b00a41bf89c70fc223fc27183018fae14044c787f10d5a18d430f85c50c42198c472809300521e3c3e684fd11ee1eec01e8907060228f40f68ad5146e03fc1fb817502b222f2271c3c708320e3c565860714f6119428e437f80521f72193c0290f1e1ccc19384cb0e2d0c9e01486ef0e660c9c01487e10a4614943f1878f0f9a14042d781ed09c602cc1bf8317118a1f5c049898f14d60fdc4ef86210fe20ff408280ff11ca198c31a86ad13fa2b5445e48c5918610641c78acb04760c1c383864086ff00a40f6889306fe1f5c082809313bd138e01481ed0f9a1b6427e8259042a1a7c0dd806102160dfc3dd803d15d219d435981250aba157c25f83f508ee282c0138a0686ff00a40f687cd0f561b6427e85010632224c3eb898f0c3e1fc433386350d5a2884169855f15aa28dc07983f710b6193c1bf84e291271064446c38f1571015602a8b509037015440d481780aa2caa0ddc05503751fae02a8af884eb015413a47cf80aa23120fbc05503ed139602a84e48f97015452447c780aa205a287c0550a1d001602a80048f8701544c647bf80aa256a003c055000d1ec602a894a8f0b01544a4477180aa238a34fc0550d3d017e02a805e892b01543f5432780521bbc3f1878f0e661f343d586d909fa140419380b303da12543dd803d0cea04940978127137e12fc58e88990d4e1acc1be86250c76188c394ca4b13fa2bc2193c0290dde1f8c3c787330f9a1b6427e8259064e1eec01e81ed15d219d435981250bbe1572193c029064e1f72377c0290f1e1bbc43782970e2e00a426587328ddf00a4482465d89ae1872184c09d06120ed230ec14f061611da1a0c05512a60d021cdc05512be0d060028a06807f0a0c1a040298052147c01f8041878e1f6201fc029078e00a4020849b049e00fa020c0410e590e1e0f48893131d00a6020851f00521bba180c4ff167900a630e865d0082)) (q (ReplayFast.packedGroup 6 0x18fc1218427049e15fc39684bf16c510b62a58267085a12ec367851d07ea2ce2350c98f0d422342334c093123a0fd42bf84cd09a618fa0b4c6f30da61f0442886690eea2164549853f040e186408280ff0c4a20fc12e81690b1a0f743374851930e0b3c3188633107e1fb44c788d10a0e04944d487d902fe1cb4095888f0e8d19a6066854b0ab222d43a384d90cd217944284669819a024c369879f0ab21fb43fc891d131e234428682090416049447c8a0311b2006c1e985b70cd2101a45ac09303d21f943188633107e1fb43fc898f0a1a22d4523886890a31c442a584d90376024c34f804d015e03e4428863f153623660dd863f11b2014419e485188262c422edc65109be176a1cdc54b09b206ec10a839b10a12a5622c847089b3109c26c857e8947128c02d4a438416290a1b5c58f0a0a14ec1b54a858b7a19ca540c5f90be31aac10f40c58be20312514c49d08ee11c41828a2892470c0c4918b77076107ae31d862305a6021c0f545198a3208d2535c53f13e626e435d81f103c618ec3118629059e08845258097020d0d9631183649487022452141f383e625c252ec6ab0252087a21dc9cb07620c0c18b843b15210c260dd827f0a36144c1c882f304ce0c240cc8004949f1274457415f89c2057a4cec0891339292614a82970e69290e1c68934917b103c45e480b901618aa0dac2110369264611c8875132128c60358106945b11ac2bd4a19842220f2281c4d512910986406877b03762db43a6415f900620fc24185031075048e0af88ed08b607441308122861f00141874a13880225fc359862a926f24dc2434a0584f2052c4fcc1390aad27ae51a89b493cf07b44dc484f881e213a4c6c6b312ff18ec311897e911304ac444898492ff2634043c97f0416021a4c6c1df13160b3c4c682d293ab09f4118496b901a1d9a0f5c1eb0b7517860a8813d0011139e22884e70bc225aa4a4c54b129124763f687f91239073e10a82670486047e0e7811e93a3019c08349bb83ca0b4a4c8c1510d3926360f589b6931703f408185ba92ff17e404ac095043d25f6511886d0ff905f6249817c92bf07944e8492b849224aa4adc0a1140d254e210894f800a001c34d48b38a9a153c00347f3899e11d2330c7170fe61d322adc0811165112e1868373829e11d2014c3730ab600a2192c44b03af0c9418b402980521984126893103ae2a22330c24d1095156e1b980290b4e156c49846058fc6147c3ef455b86e6169c1268493087e26bc4198604870310e41c0439789fe13f43578661072e156a4a5c411060d2526140857a921b1d1c268863e920b151455447f780ce05d22f4c54f060d0dce1b9890d0fee0f1c2d288f712320c5c2f447f7878e169443246758e0e0c1a1cbc397097e1fda265ca7d0ab90dce26583728937126c280c3c700b5132e014817f12610dce4868373005224c425bc3c7087d0dce4a4890d00521b7437c86e512621bdc1e3886500520f1c35e86e70dda148c0f684cb0de20dcc09289bf097e22fc53f86b30b0a18ec510437383da140425b821f06e619d41fb83fd0fe2019c31a86ad1442077c56a8ade899700a422b81ed071e132c3198a2314421b8c2c2821514fe147425f85550aa624124a4c90d005224c44a0c493141124c637c851f0de9243601486f2920b0c1c44848e38a8a168c2cb48178812205a465c5a3143123162a68706917b108431f48a394f6220e28e845b05dd0e6e063839a90a30a0c134484d8842103c3204817882a0f0440b800505e220b2412c3c1060e2b2a3fbc2f7112118fe0028007001116c60028152860f0c34183800705dd139621084d3110907f60fe869e89c7116c28e430988460c22070c5a30a8a10dc1c783c1082e2134303857d01c2111a197c01d0145071e2a882150a39023e514851c80ff0f1c56440298052023c03f852d038e0cbc3fb89190f12075e15e87790a2a153412183bb0b3a075c27542fd89ca143a0e3c08f00fe14b417e88f309c60f1455383c70a021f043e8872d16ae024c411898f007a071a271c3c90c7d0bf6047807f154e023c03f852d078a00a43fb84e3078e13fc28087d10e5a024c49a803d07ea0bf444144e3811e01fc296802907921ed454787ba88bf1f4420f870e86ff1f7420f8716865f023c03f884a848309045a0407f89c6169403f837f005213fc27e850108be21ac4c786210fe2198c356855d097e131c3a38143093e0cba271c02909c609043c744e386fe01fc01484ff09fa140427187d7131e1f7431087f10cc61ab42ae84bf093e131c5a28143065d138e03f808f06fe0b1c2ac85af079a1b1a22fc08f164a01fa120c5ad0b4e1f720cbc45709260494412407f80521404120837f032e169c2d28b410e5a1ed43e08b57007a01fc22f886a80ff023c419852109260e3c26586330c021a3403f419786fe090404780290a021f3439987dd0f7616b401e878f11961c5c0f682fd168a065c3eb845f8126263c0e38822832f1ccc33a8125079a1064297843f062e138c1c78acb1186144428a84cb0c0e0c1c3008685032e19021bfc02905d50906047802904820e54175855908be169c2d28b41093a0dfa22fc2eb0ab21f742d6849d16090bae17589050fc50906014824110d50bae2d089ea8483127456640bf8fae16843ea408f849e0bac293808f017e23fc39640bf849a) (q (ReplayFast.packedGroup 6 0xfdc1c58999083a014c2ad80ee82d707b439a873b0d861d04100406983da138453f84c5098214cc44b86e10d7a1b9c37681df0c6618dc35486670abe13e41fb8ae10ca201ac034816b0c05077e0f68a7f098a130450982d311b201ac03384f90d2a1a345b986090ca205dc0b5c12f0bf202244034039808a1a0c0b586c10e421c9c398872f0a66077c38d809303961c9441183fd07ee0bec35c89a9092200e217dc82307fa024c54182fb100d124615482c90d6225d201cc4e10a6629fc260803915c21ad201cc105007224a20efc4e10a66083c2bf855d0d4e20fc4f980b30976017438c416b8d0601140b586d50f8a1e8c3ef853303da20841b687610126072c3db803d0ed6208c097812707fa201c319860103be288451e8490900f1aa456a819c86db1c4c1b5827b052202cc3a482a5130a201c4a2436b936a10b409e8a5882d71a0c02281ed09c226e4059821502d60db43b1809303961ee401e88f3019a2d4c05881550bc61794121883f0ff20a7c1b589a891e7298438a436d91e626cc31c871504f6264443a836c82d7085427081ed008a14cc410805d123e1c2c0e5816b012620bc53f829f054e0aa4121815516a61ebc3c886cd0401072e1e888f482d7138402e873504fe06ec299821503da29fc44b84bf053e090c4b081cf02d615540c981cb166e2662385c533104207b437f86bf0e161c144178a7f054e0aa4100c197025e049c100491f842a12ec37e827b13d5208641c880710411a0e34186dc9203081c1528a6a8d071a0c37b48d983da077c51082d30552041a341c6830de922d60f6894502562b6c35946838d0607b427089b9016608540f686bd0dce1bb43708a13105e1b6c53f829f097e131c12186df037609fc4b0816b039e064c0e585550372014c4a7489783da1ad2341c6dd041e1bdc37a813583da279c27086e3026a29fa340c9d900e515fe299820f098e1c6453784bb0df602cc41082a5112d0bb653187b685d30ba41768480836b0fdc2af414b9432221c0da802505e504d625d84c70dbd04a62638ad68093012409f8135028a1a02024c71902961a0a022c583058e0e54019875f00921f6c022857f0e590126022872d0b060b1c1ca80330ebe09543798049116a04a4066820f028e048c51c8a54916b0a943ba827d04f61f6c38889870a661cde200808d0e6d01262c182c7072a22d402487da916b2364022872d0b060b1c1ca80330ebe1bcc3b48128808b0b1c2c186f3072a00cc3af88b51202247c3a3816d12d61f6c14a871102220234022496b8b060b1c1ca80330ebe1bcc45a8901123e1d1c0f2812912d30b3431986a9098e2c3a49cc1050ba9247e149829102521f6a480c583058e0e5445a80490fb614cc0718583058e0e5402487db0de622d409480cd00661d7c48087470b060b1c1ca80330ebe04e44da40e3930a18cc35480e2920328e421648b5858e160c379839500661d7c152877511b209f413c827b0fb61d1c38889870a6622d246cc583058e0e54019875f054a1dd4108829f113522d60f2840114a1226e12489b5085a090c012811900110db61b68714911f16bc402488784222752428c51108ae073a404c291046208cc01289f88d9f084413d89ef04611a0e09c86828beb084425dc279029a08c201ac09100690db604d869c80931bcc25d86cf019a04441b680490aff15fc0bf87470fb207a44dc80b304fa176e0a389b486db0a7c15280b3041e152c13e85cc809302340668809008b0334405827d0eea14fc080872d03ca0b2c31985f50c6220fc369879f0ab205242c583f50bb6294c06b80bd008a01241b6480b885a235c4da48098492083c3a38293110e235c216476996b624e400446cf89761c4414a842d136a04f451c4669841e091c43b8a39046516e62dc891e8b9b099c21689b5004a046c503400d801a17322edc2d31012034a2bfc20f120112ee019875e885b083c1248232806700cc3c44407898a0db21ffc73909aa25244b543f98a96226a019c0330fa104a638889870802202a05ac5330c321fc441f86350d5a162c16781df147a22fc31580ff0baa0d3c25383f70c9d00d601a80b4806700cc09482a9054e1bcc2d787db0c361b4c3cf87c10e5a2d5c1cdc197024e04bc10088bf0d6618ec3118a3d15e1080604984c5098206743198a3d15e2216c3f883f70d5a18aa0cec7ed116208841fb8a14832f14cc04988d111161fc408286ad0c5628dc56a8768825300cc37985af0fb604a40b0c61b0e5904a6510882f0c6613843f686a90fb202de4688197117d00ce3e886f3006602da061c38b071a030a019c03305020a5c3ba82a510a100ce049874703d2067405982830e22261c4288b4b070e257c16982a9054e0494094813104161cb431a8755049e179c24f806102c200cc100419d90b20a943f886350fc905a650183db080d02de3798169053e0a9405982150a9609a413380b7030606741cd8711130e024c369879f0f8225a404985f50fda2474068898f11a20fd41fc83ff002a141c2858209041615fc2db84bf0bb5067614f82a50166152c10a8269016e0a9c15480930e8e07a40ce8711130e2d2c1c382d3025204c410586330eaa17d402280d0833b1d1c0f482a50166152c14f821504d2031c3a382670306024c369879f0f8219a431982d3020a26dc35086210c3e198c30a842d033a) (ReplayFast.packedGroup 6 0x1bea034c045001e16a447b8068843b279c3a4419f8492067a034c045001e16a42ac823d043a0d243d787910d9a271c03487b6869308f4022800f069208720a4c41f02910d2601e80930b520d24059882b10b10d261a3850314c21dbc37e421d847a011400785a9043a1d5c4e38b590ec216a44dc8a61069202ca10ec5a9138e08743db81ed137202cc40282490a960dd210ec5a9138e10c425d80b3071a0f7c20f8b5f043a16042a484d3000a001c0f689b90d210e6e26a814d073621bc3b884750a8e152418744bb8a960d1c2bd857d168e13342058a610e1910c614a827d01660e341efc9e70e250e6e20d88f0871b299c46d89e4871716a453b42e583da0b9211ec00f047a01142d489c70dea07b437686e70d7a16a42708901016608541c584bf09a6133427a894f0d2a102c4bf83f90db50e2e2a586ed0dce1af41ca877116d615e428e86db07ea0e242ca897f0cca0e621bac88704fa28b21a4c6ff068f107c1fc423d808a003c2d48a770dc105ae13f823c82bb12fc45f40c18bca02c201cc1010e6d003e00780390e6203040b5815d0926115c510819d0c66049423982f715050cde07f8a2a833b288443688d082bb05ac06080390e62003c04987c90f4e1b5c0ae86330c6a1fb42f3819d142226da0aec6d70f921e9c2c182a501660a9c0f68479147a26dc2fe819d0c3e17143a1815d0f7105ae06080390e62003c022876302d60bc60f6824913561ee401e82e5832e18d416641978bce17ac4ca416b8ec607b414f82a50166084412482431356055436787b9134a2d4a060c0390ded02de4df8993091900e6299800f007202dc36087210e4e05ac38d8093032e124c22b80c107fa0fdc1728ad5117e194425f89bf024a2bcc30c87f1107e18d42c584ef0599065e04987270e421b0429982a70552124c22b80c107fa0fdc17288bf12ea12fc1ba819685cb115c24986b30d5a188c32f88d1024a11cc17b859082d7011412484b6816f14cc0f682e70072003c19b816b144218cc3f686a9016d05ae29984930126115c06083f707fa0a9405982a9054e0a7c10d882103da160c10a82e50d66251456a88bf02d612fc4df8125029e04ec44581050e7a258417889b085cb115c24982a501660aa4153829f0a66208431d8623147a263c468820904160494095812f137e11cc1ad8347099e0d240dd827f0966001417243498d7e1c1457843478e761b0c1cd40ab8d661ab435786090cbe199c0ba80ab09f50cde007833703bd08f60dd8215047a0d1219bc039066e003a1a2c9610966266426b861d0d250cde02282a9054e12dc1248337097e131c4df8b2902d50cde299845709260aa415381ed0aba1acc31d82d30a661574356865f0d66182453f889909b602ac48b848c815700b40558345068d00e637686dd001e00e40efc1ed0a660b3431886330c6a20fc35485eb0b1622fc26d8067897e124c22b8a0f137d00e635e82a9054e07b4299800f00721b9c509806707fa1314424810700d62262060c55f0d661ab4311865f044e0884092850d08e60bdc1ce40678dce11e41c680990112019c1fb83490fda1aa456a8a810ca1019e19b8a1305520a940f685330abe1a9c35986a90c7618241a481df05a60e2c2c3806707be044c2da80c0871b1b9c19b81ed0a6611e41c683f706921fb4403812f044d0d2619b82a703da18cc300834903be0b4c26f80670c9e044c2fd438d8abe22c435986330c460b4c113806b024a177c44c43498c6618043fb82d2866f284c29988d90c661aa42af8ad507ee2b8201cc03904921b8201cc00f096e0112007c039001e1cc436b87a70f921f7c124876300d21bda100c03d02e901a627081ed00d20b344348abc80d3024c27081ed054e0aa40c689b7033a187c33384f509f20d2429e8068833b17644c7418d820a28f401b879880d307b42708093054e0aa40348127025e04ac4db85d50c7a17e43558af1071a186430f86970cce114419b4069844e1fb4100400f807214cc03486c10e421c9c39784e104921c6c36e8093001e26a435d86b90c76188c35488b1059a0b3c42c8a3707ee078c07f818c801f14cc15382a9001e07c44db85bf0ce6067433888bf0d4e20fc1bdc4311075063633881f10baa182c0f489750c9e1a9c35984510956188c0c68209131d067604983f7033a2592007c2a9054e024c2708533001e0cac1fe84c51162158435c837b0cde20ea007c2a9054e065c04984bb020a0b4c3198635100e179c00780ac89770aa4153819709c214cc4db819d15c2130453f419d81260fdc2af86b30d5a188c32f898f115a02d600d86aa80d314cc01c824900d21b543e287a30ec21bd4049839b016a20bc51088d109be18cc09786a9146e06721cdc1ed054e0aa41cd4069807209240f689b900d202ca0b8c1ed02e205dc0ac8347806e00f432c42018c021a344d1817709f200dc32c40698a6607b4173820100d10b9e4fa8843068d08060f684e109220804173875305d22a0c33d4491806200b4017893702e90806299889705520a9c0f684e114fe08040f684e114fe14cc44b82a705521c2c14f805d02d6258413f84c5098212fc24886330c6e1aa4333855f09f20fdc5708061020a00dc1be869f0c061d5c2888125093a11c2248c4e100ba07b453f8533112e0a9c154816b0e161314260804505a628f407c8ae107a6))))) (q (q (q (ReplayFast.packedGroup 6 0x1c4a1b1c72f00621c62178c02900650b9659180a4805b00b403bc1670fa1019e124891e805b017403380b3054a01dc014800f005a125c395402d854a00b203bc49702ce1214395406788c6125c014800f0e5601dc016c029001e14cc0f6802d1442225c26d86330c6a1f4c35485eb00ce22fa03bc029001e01dc3d942038c76188c51e89b702072bcc2fc8083156501de153829f042a00a4007872b007a1e6c3de86d1058e07b41cb88b5024a1d14081870f12c206ec13f84b30f5a135c20e8053122623a40c9820300ee0bc41b141038052003c3cd87bd0da2040c58082e4890b14cc3ae8249112e12dc3e94463892e118c0b3872a88c712140808463024a059c3d9875d007a295441c80810f3112160b3875d0e1e092413d84b7123e00c41b5446382ce07b441c87b31002268a203c72d0fb2093c48743978c0605dc19b86010fda2bca1b6c30906d90dbe04e800886db06ec1a7c419068b0eb430382ee863f059c3ae43158a6600a44bf86b30d7622fc2af83fb0b160d3c2538651010e1fc431a8a2085e30c2c199427d8b5223da11ac62315c5077e28985530aaa04d618383ac80bb04d411a805d0c8e1b7202ec6e1046a017437b86f30052003c37885a9082e14a424986f513ce1b8c10a854b0af2118c26984cd1062253a02ec2350dc209f402e81de85a3126418a405d80ba15642c182c7045316bc43241df80ba15642c182c703be1bac2d788e083bf00a400786f100ba160c18c8317071e20b44e183eb047614741f0845b155d0176014800f0de20b4402e81df0dd60c0457284bf0ed9077e01481df054a1b8c10a82a705520a7c00786f105a21bb437386bd02061b6c11486df12c209fc2598824845307b429984c70256299445a887906f20032081c2a903da25fc17286b307f622fc20384bf020600ec1b789be80bb00a400786f103da0b4437a84e100ba29fc37584bf0601017637a85330dda1b9c35e889709c2279c14f805d0dc61b7c17286db03760c2411483ae85cb07b453f84c1098a25fc34a86b309f20fec1be8ae085a314cc37686e70d7a0fd420c855f131a1b6a13ec559046a160c163852d0b5e1b84299802904fa077c44b86f484fb1b84014800f0de208d4297852d053e0a94371843f093a1bd418b80310dbe0e3c41688c3087a272c412860712c2028a11ac6e10052003c5904229813a1a6a09ac2490269067e1198229046904d609a81670de22c9436e413582ce04d437886f70de60f340cf4135826a059c37886f50ab2160c163827d0b5e212a13ec3cd087d04d6107813482ff2ad449d403189c20172017c031005e12120b3c17f02961d7c0a5800f0a3e1d844a0816682ff00a4007414b8296059c00782490a3e2a8c3ec817f0e5905ae0028007140d052e0b3800f0492147c0b58aa3135a1ed40b3800f0a3e052c05982a505c9052e124827d02d6115c43a814a82d72a8c3ec41678b060b1c00780290a3e059c3b0816b0e36272424d85ae82d7003c0b3851f00521d843b181ed02d602cc15282cd063618cc39a86a9163a12fc59489be82d7059c007802909fe13f43b188210dfe07b40b685830a3e1d841ca82f1068a0c6c39a84930e86115c0be8757062200f43af83c702d6123426d82d109ea12fc4df8891024a0bdc5aa864b063d0b4634586950d1e199c41f863b0c8a0e5c2c782d106420fd421780f9143d0d16007802902ce085427f84fd0ec6208437f851f0ec20a7c2c2849300ba1cd40dd827f06890bc6007802902ce147c3b084b70ebd059e2c182c70492059c42584b70b5d059e0b3800f0a3e160c163874f0e5d059e00785830492083c27e84ff06da059c05982a505e226b417287090f72202418d873e85cb13fc124803d05c9059e1b684ff049226b40b3853b04f626d42168125013614f43dc8677063606ec39f453d810200f44138a9e8a77160c27f800f09fa0db40b382f104921c5418d853c85e30b1c410863905e2223a0b3c36d049213fc4d681ed041e0a7c121815502ce14ec13d842d0102026c5a986768a7713fc00784fd06da09244d6820f053e090c0aa853b0b0a1c5402e853d8bea1bf229dc1ed104202345a987b886db13fc007851f09fa160c302882106d913fe00780290dc209242c18931096e1bca1b3c195110105c61b38170824704dc09144e78a76139a016c029105d0036016800c862713fc189422984522812091c2170245074610b81d089cf147c273415f86ce28c2031c51f02bd0036031800c8a3306ec5054501841e226a26cc29709b10c0624e830089df116c47544df882e22f20d6c54b035912ee1098af481130224218c20b04410e6e0f68174871b032458940d182060b4a04ac6230bee025411080d1002a1aaa1c3c4bf09e90dd6080881e829308240a44349827e0a44431431b83d223544a240738a0a16e2022c02d13a1003e007849f0a02011200fc49f04aa051c03986810a32007a149c5a9150d08f61e8891482c703fc49c41498d562bc419b816280d30f44251400f80d2003c2ac8045072a08f438d86dd052602cc4f480f902020522149c069072a0114007823d0e361b7404985a9068e140c37d8719020207a41c382d30a1623dc39289c70e5e138418d423d8b52269c2d482930166271c11e872e8527152c13e85d30af62d1c20584cd13d908f64dc81e90e320a4c1cd41498292) (ReplayFast.packedGroup 6 0xb41e48583058e24ac034802d0066059c0bf87d480d302dc016814900d205761c783c9093a269c181888d11260ec4220832f065101a60a4802d0b060c7c014800f0e5601a43e9815d0eb501a6014800f0f361b443de853300ba05c40f684e10d661aec53f862b15aa20ec26283d500d105fe1e4849d135e269c4468923087a205c1178ad28293298c016406982fe1012019c02d029201a416381cb02ce00cc0c689a6839727c4016418d8ae615d4180414980d202de0168583012b0b1c2d789a680d300b413e802d00d200b424e818d016e086c16380950e62072c20c8ab90602145c43e814903620a620a4c4191572146c1818925010209fc3a58889053e05220e5c1ed005a0c0c10d805d058e0a7438a822d10722d2c3ef8637024a1384333838708ed0526181849d07a210644928ab903be027406d851704de281c08d887c812b06340168303093a02dc01483d10a660f0c35386b3107e27d40e58149054a025405941498a660c6c4d48719045a1cba04ac259005a0f4405b818d00ba0c0c1e186b3005214cc353883f13ea072c39086c10bee188c31d82a9054e075438c827f0df6040404582d3044e08840f8820b029226dc2ea8015012a17bc57341d5893a086c16381a303d20a741698419066e2ae45798517024a21f20e5c63b00ba00b40e58a21144620e414f80b303aa080c361836d0d7d0756382836d0e75072e10d82c703462514095829d0d6608d4492418d816e00a400787d5016e00a4007802d031a01a4395418d8a661e6c3de86d1005201740b886b30d7622fc4a2862b15aa13143a2817f0e1e101413f83d513ee02ca0bfcad510720fec319817f0ca105c631d8203144102de016827d005a01a401680b7031a12743b18533058e1c6c0b8841903962ae418082990a2e06c443e417196b21c6c01683030ec614cc362805d058e1bfc14e88390c6220fc116876103aa0aa40b8422d8606231c0d8889082e318dc33386350bd6138427a84f9097e131423b812502e1072e1e883970606127420c892515720c0404e80db0a2e146c349887d02360464137829f05c6225c3b0418d805a063411581ca831b12741e88a75045a072a05bc0b70059056e13d82790df902de531831e805b02dc39180b7005a0a4c03b40b7805a02dc0b3872b033e1cb205bc02d00ba160c0ad83c5033e02dc10480b3062e1ed40c68a22833f0f142d48a09082e2b2c09a885282b700b402e82e702b602cc163819f02ce00ca0cfc5a9138e059c0cf42e7805a0e2c03b40338eba00a40194229874e193209ac5130a8e152409a419f93ce1f4a019c58300661d7205bc38f078a152c10a883d08ae0c5c0cf8417016d056e0ad8029063d056e0078583058e1cac3ae80330b520d1c281870f0e8a0404045895e810b08440ad4035920e00d404285bc843b154c383417f8fda040a0adc27b103900b601687db005a059c3ea83cd0c8e00b4398802d02ce1f541e687b900ba0874059821502b605fc18b415b871e230c0ad8415144a0d74383421d83da0a944f382cd0fbe063631a86370bd6199c033402f81420022016c02f005a06342c182c7041208a418b4209871e2a444e183e107d62b2c30388a2833f0e3c10a83171522270c1f085551596181c441418d878a00b2018c555060d00be01683cd0c8e00c4016805d005e02cc0cf818d09260a9401483cd0a66057437d8419071e272c1a78081148a2534406419f8202022c493415d854a28844be8633024a1aa40ae89be831b0f3410382a5005214cc0c680cd033e1cbc3d186d5144225f43188633024e04bc312883f0fda097449d880d01ea0f74041896c833f081c29989f30d761ae41c78364805f00c401683cd042a00bc0bfc45710ca0e3c28e855303be10f440b402f862e085402e83cd005e05fc0c6c18d0e5e1f143d186d5062a1c4a0c6c533112e26a437d86bb020224ca017c317042a0f3402e802f02ff10640adc1df016f0e3c4618707104900be18b802f0e5e1f143d186d50e26022c41c818d0c6626dc3f68086805f0a9c01483950a66138405b86310c66200c41f87ed0d520ba44fa883b117e18ac56a84c507aa194420285fd011608842858209090600bc043815a816f0aa429980b70e4e1b0439086fb0202022c1698a91085e20ec35c86a911620fec2018974816f1384014853303da20e451e849105ce29fc38284c50982080c57086b30d7618ac1ea883a806300b41e686470061019e0f68457092600f405b8a9e806300c405982a5005a0f3402e80670eae1c6c5ac803d13ce0b343b086350c6e124c22b85eb0cce2d5405bc175024a055405b406781660a94299805d049210fc033872f06c626a453786bb0df618ec4f24067849210fc18b8583058e083c05982a5005a0174033821d14de05340cf83df014224242ab863508b617ac0e8815502fe1edc01e839a82ff0a9402e890902fe18c2033c2a50346019a0bfc83f0a3e05fa018c02d00ba0f3410a80310e362d641cb82ed08ae20d2176c5330ec20bb414f8896872f154c2aa81df082a2662176c3cd0a660c5c3b082ed0e6a0db437f88390c620dae41f8ab510750bb629984c7156a18ba018c3cd042a092421f85f506c600c40aa8243053e019e299889706361d22018c2490bea0174033803d05da00c439f406783da05d42f586351072019c018836b04f6)) (q (ReplayFast.packedGroup 6 0x1b143ac85a5007218cc31a86a90bce17ac0a4815d15aa193c32a861b0e362d6401a8a570ead00d601e811302ea00d40ac816280730034166861b16b1009e2d2891900fe144c11f81b48043042c3c240158eee1a7c3a44011804e004400a800d028a0084059853901c629a2010c20f0aa20b0413d8267136a10b408d815a8023004400ac1450e2100460068011028a194c0f4896880230514334872c801b059c00a82eb02ce003400a87e30b8200443b287dd1232093c39980210af200e43a6812b0ed60c9a01cc167001a005426a87e2804300340b380150fc60fd41bf8167001a00443b28093123a17941ba4011801a059c53b87dc801b0a7c0108039023202cc15082a301560b24082810110b2187c30a86210cc6239430c8625120a059c2e085a10b36228421c86d30f82261c0b08163052e17bc0ea80af0f82081c049800d0c7e12b42bc80b107ea290c49a839f0ffe00440c38754801b003405840ab8072046405580b2801b03341a18427001a22ac44241618b422d242bd84ad0c7d04660b3829f004217042d088a1042a01e414081d5053e00840b385c10b42085403c8039015e234431088e505060dd438840af82560582010c0210a9e00542a68a250a260a7c0b387db05d623fc0eb8639083a1c52055c09313b502a611e875680f316642be896700a72d1c2bd84ad02d5013e25c81d309d500e614f816700721704450875f053e059c2e085a102e100e600a8763002a009e0a287da8043005414f81b50fb500560b38021002a1b643e687650f5601e400a802102ce1d943ee877b078e009c2a985550c82024c3d587cd0db2208c32383f508021ccc38b8039009e1d3407c84d7037609fc02980ed04c61bbc489402782ce005401087650fba0a7c3bd83c701261eac3e686d9072a085441183f508021c5c32387330072013c3a680f912c209fc34f8519009a12cc05480270706190200ac0ab002a15440f880930f821e7c3698775101a0a841518118802b02ac0f887c10f3e1b4c00a807985420a8c0d4404f83da0b4c44580498c6604bc354815d100d00e6263809302ce257c0fd80ff020a2b1a00ac0ab03e202cc41183f508021c4400a8039070218fa01cc20b015607c441184010e220ff41fa86d30f3e1f0402480b301260a7c0b382030b3e08343a3869f009e06ec13f80090016201c2f280af0566070401c80f901de009c012807909ae197423a852310a101e602787bf15f60d5c03c420d81561b4c3cf87c10092059c0f484c7007203fc15981c303f61cb412783bb0d8d082e00a80ab03e20a7c2cd85990872080c31f4015815607c441184010e220ff41fb86d30f3e1f0402480b3053e059c25289610ca2195432781d50d4217440f484c70c3e00e430a816303860052101c0ab1046100438880b3042a0cd410187470d3e06ec02c84eb0012124c32e420381561b4c3cf87c100920a7c0b381e9098e00e407f82b3037e070c27581fb08f2101a0fdc12b16c6184c46841f1804202ac3af41d78b4a10dc1e388ff00fe1674221848903ad072e2d289c88353216408cc7f102231ab40a486350d5a0442057c0f3015d02ae14f80ab0a26169421b88ff00fe16742448a57062d02ae14f81b48073208c1fe80930071012641183fd012604140f88039951a0b4c403863280430a7c0b381190042145429880390ef60a8415181670fba09241218155009100e608c80b305460a8401085310a2a0a7c01c81450492090c0aa80ab0e59068622484f6828b09245474039853e1dcc12388ed028e295401c8a3882232b540ae885b12ea28ea010c119053e02cc15082a30042059c3ee820f0492090c0aa80b30a7201260b387cd0ab22d74088882103da1c5c40480490e9904460b3849f0e65008608c80b305460a8414f81b50042083c124824302aa14e4055c0ab034620843298500815714e40f687c10e8e0126263855d0d6618ec05582d2804306d40a281a30492083c1ca82c7009226d452a8291014a0444010872d0006244458c805f03f601e41c28357066a06820a2c1b50ab20e5416381450536202a0a2c72d0492083c4768a0702b6051452a41718b360eec4334119853e04643e0816702e21f320bfc3ed0191056e04d8a068233072c08080f9053e059c08c817f0422056c2e6417f8aa2154c2aa87dd0e9a1c5c32081bb083a146404d86848233072c164810501fe04040b3829f023209640bf81a90565046610885510e2e0924121827b136a08cc01281190d0906a60e181c9053e08342638a7d0292130c0ae86550ba20054308868d09e900560d481a7002a012a0e5c0390396080c16986330d52131c2ae853102ce082a106c79f036a1eaa105c211053e173413d8717036a1c42101c1e9039700e40e541d58e8e2d1444f40398072141447e41cb853e059c0e5874d02e21d1a0e5c15b029a26d20dac5a5113d05fe36c86d3168622e20b8c5a5117105761fe8794829314dc0da40b5816a234205bc20d030e22da04ac20711ba2032046ca5d0b6d01de04685c3059d00ce314825a805b00b4222803280d3116c4ad403380ee00b4034858300660b444d6403380ee0e3c01683cf00d200cc2c1849d134e2234104843b1366108420784250ae215a455d87eb15861c1a03bc07700d300cc13e802c8067160c016809500d200cc3b18029001e1f540ae802c8067) (q (ReplayFast.packedGroup 6 0x186a00ac65b04b203843ef86f50fb21e2c00687d3002a0fd420c81d70e25005602087d90dea1e2c00687d3079a09643b0825f01f201e408581ed12be277c3bb81df002901e63ec86f50f1600343e9802d0fc207c403c425f8f1600b43f089830fb107c63ec85ad0b4a07c212cc6f500821d8404987d301021f6404587130832272a070c6f50fb2010412c878b001a00b43e980e10fc1096656087d8847b1de454441f3851a2cba0a0c14103e508e614689fa846f093417e423588b6085c28e422d8b4e2a22106c54b04ee16ac2be41d780821d843c581d7116218cc41c420b87ce233a101c7c702b6064c06c81b883f7081c12f405980b2043a0a5c0a1047100461c883a50021010612487d900821f4c55f802103e101063ec824902960104296414b8b4a16b43f0814b0f1507c63f0802d0f15078e2d3859a83c309fc0ad80ec83af00b401c87e083ab12741b841d39036289a008c51700220bca0e5c303152d071604184308383115c47d418991a21b920bcc53f031205e205cc53f04ba22dc05c80bb0f5104762a288a680f7047400b88b704ba162c254811500f600020dac54d162e16620d8c5a5086e227c565854d102d034656a83fb034a216c4ba80d08343001c002819f85de0bcc1d6419d802e2bc201dc03b03de05d20a2c4f509c20902061c19d0186105c2d481350af2051426981a08187030c0cf41a1899a11a42bb88c1132d067e0ce8493093a06820cec8950362067c0ce81a0836306c428b8459109e2ae20d8c303115e21f426680db109e0ed20cec3c5071e219422b8493041206742d7851d1586181c186857108dd06a626b84cf132d06760ce886511c2068618b8208833b16bc2b48134831b16a42d0818c820b027418683b4818716842a28105061a29ec061889508ca11a428e83a31109030e2d083a9074e0e8406184671109024604887a4832f093c38f418d85e21e3a018c553006106160f781e110b505c6263856482d31544133804f0b3103d6156825d01ea16320b0c40f12a5056e13f87c703260ada09bc20f048e2292098c49f12a904163c484170209046e39c8a1713a5044e01687d7001a1be2088c09301161e1c212870281b7036c09b871f02221d44040812515da089c3c0861f0b8a056a06dc1370e3e04443a88081024a089c30f85c501b6056c3c040db8102044c0888751024a089c3f886ad004a06343c683c30f1e036c07380a281b7009455c830105e606c4051811b0532036c374411d8556096c0e2858a8233258c45f411382c21e0424e8169023a046c22d81610f0222bc25f8119022613342698130823304443a88081024a1e3411387f10d5a22fc1b4811882d3009434c416182221d440408125044e187c2e281370e3e056e01281250dca1a644d1813b142d05162be857b168e103c266899680ab16042be854900a904de01281370d3104c6418899682331e3c3528766822714442a38549060e265c21084d3026a11bc29085808223009409e8698821b0f14565410587822b2a071cb4d046d032e2a58a0c81870ecc46285e90a3902a61c780a8816b083c50340a9841e027c46283c5015102ae1c880ca806b00d40988af2810b08540dd827f12c20d14211834080d3084413c814d125a01a4042895b10620d9a034c21100d224b2054c3b112960eba04ac4cf1529023643f880f101901e61e084370886111c03a810c80ef0f143e8403980ce1cb4006872b0b4a0f3452b88650071019e391806680e7108c208863e80cf00342c1886b0c35014e0d3804983860cda01ac6ab0442020c0464027878229e2010c5a5156d004640d8474801b00440b387dd0022059c0108765092e1ccc00687e305d623dc0b385c100221ccc3dd876b14c204ac330400d812600440b387ab0f9a1b640068a2100920672010c01102ce0f1c00682490d8e1ccc0f68a210c6a008453187ba804300f40cb4011802204040068076802300442d080210e22008401a8167002217042ac80270166014c3a3829709b215ec2be84131219014e00688590fe218d436987c10f3e188433186190c4a024c0f482cb01fe0414029402785060b0410a80788043004401080670836102c386803502ce00442e0800d114210dc55182c111c6093c38084e90df6216401381ed0fe203e4552406782ce17044508437078e260c3c28075088500860b380110b820082029c20700a6096c12e818504d617cc33580c302d224d2010c41f114200844c140538a82150c03940358022168401a875f006a1bfc0088167119629240f4841f001a014c16580f91305014e0b388cb149207a420f8885097e18dc33389c5083e10d456788e30586136c24a81a0806b051438880110b42083c14a81670b8227342bd8b47082605ac02984af0b2e14741db88668023004401a87db0ec6019c52b87b880cf16944e3800d0ee61cc40f6803d012a019c1654095812618d42f380b0806b004401a875f01261e7c3e086d3012a18cc3f687f90d5223444c7815d0a1a2a2c40340958da61f043cf800d059e0b3407f81e302220cdc3f8865f131e143405a88f880ff14e404a4035802200d403f8035001a0b3c07c8b1b104501fe31987ed10b202cc2a882c10369019e07c80278b4a0f1c47f8437064a009a01cc317004d00d62d2800d006a1d840e5871b144218d431b85eb0cce019c05440358ea6) (ReplayFast.packedGroup 6 0x1ab43f784bf15f605f40d680df030e06f20d6c049007e1e2414581f90307092c16d417d897e081c007853900920a2c14f825b030605f40dc40e9801e0a7c024828b01d205f602687b081d3081c29c80ef01d20fd44bd403f807e1bca0bdc8e7036d04de1a4804881db01240a18303094211cc04a851708b601cc1b783b2815f083c54c40498092019e017875e80a7094446640498e8e012402987b501da003c26386f3015e186c544872d0f1200b40068a9f00ce1f72076c0530f6a003c26386f301da127c396812b03ce268c30087ed0d522bac40c40ed80a61ed400784c70de61564297805b08fa093439681e9001a16bc09589a300cf1c741534053801e131c37985590f821e7c369849d11c214bc251847d049a1cb40f4800d0b5e04ac15386b30c76188c30b87e5137600d402940498e8e0124033849d0f69019e29080af0de6127c39681e7134618043f683c511a21f42024c3c9001e1d1c26386f30f821e7c36987b500ce03b4057861b029a278c396847d142e00f454f86030c0217ac30887ed0c6a2d8c57980490fc903b603b83c5001a1e242d383bd02f9019e0078747098e1bcc01480ed026e0494095872d00ce22fc2708ad70d4e1ab40ed80771006197c0bd8093057e287209bc00f098e1bcc03b8093001a0a4c1b4878904821c443ba8ad704ea079c39640ed8de6278c3c4800d00ed019e01f80598f120b1c12082c4805f1bcc007802f0fa200343c4805901da09c414380b30e2228fc17b85e105310166076802f0fa2003c0068789050a1d1c09b806704a6131c0f3852d041e2b5c3ee82bd00b104de033802f0fa200343c4800f0482138407682850e8e131c0f38a7e81db00bc3e8800d0f1202e612988750f2602e44854067805e1f4400687890e5a019c129849f028e176c30d813705b20b92033c2870ed101661dd83b90b3a06d40e0826705c20b741438058805f0f14017403f805a019c3ee402f805e1f74016878904a609f401f81d7053900be01780cb84d226ca017c38f007e075c548843910ce083c2c9851d0cea116c01783b0807f0e3c4d7849d06060ec4117885d005d003e0658789005a0bac007875f10ae032c01f878881971f6c007875f0196094c2d588550489032e007875f0fb60a242d581ad139a16042a485470c7e0d8428082bb019603b20d6c7db084e104c31f85ab001e1d7c14485470af612bc433820f16cd02e60128008816f02dc05c41a781161bca0c3c133001105e651786f281fb0a8c07e82ce81231b4c3cf87c115e2041a02ac0550f1101e62668884808f0864004403f80aa1f42007c0290fb600fc3e880470f42003c1754047807e1f440238055801a1bca023c7db007e011c3ee823d0f11011e3c487d1008e0154059854b035a09dc5a384cd041618fa02ac7d10f12269c3798055051a0a3c3a380790e2101563c489a70f6a011c1fa805507a615242bd886f097e1d1c0578093040e1b4c3cf87c1044a188430f86630c2a0e644ce8091073e142417c81790fea0b140c3872d03ce069a02ac0550af62d1c266863e80ab1e244d380930f6a081c0238547058a18fc3968427007a1c44414807901f2143c3a340478f121b4c3cf87c1041a02cc02a857d0af208e414784bf099a134c3a387110c7e0f4c4f1849f0e5a079c02386f280ab1e2428885490a8e18fc02a84d3164e1d1c388807903cb0bfc24e846e80f31bcc0f287b4807f00fc0168b0700f1015614680550f86002203cc395005a01e43c441e581161e24162872d023b04ac5b6803d0c3e17144cf403f8fb61f7417587fb0de600fc05981e515da04743c48281007107ce0eb8a90823b0a340f984df02390a0634387110116261c14042a9871e08ec46242818f6a00f4103882883cb1f743ed82eb0de61d1c140878900722bb409581e50f6a268c15486010e221fb42128b35044d0a061ca807980ee2a2201fc7dd007e0a0415982b904ee01e2159c7dd05021d1c01f87110de61e24154803885030a044a4811d09a2137a154c08b02562db430f85c5153e2bb43da41eb8c4607ac043898a854f157429c80b30aca0f64298850715aa1f44369879f0f821bcc01c81ed05820a9c3a380850e221a8c41c886d020502161848084854f1e7c3e0812b10322d2c30f84050c2a0d440d542a58ea2246c3af429d878a0822076c7c701d906ce0fa81b2853307c41348472838f1a6c05ac00d0f3a071c34e82f305de00b434280b5053210940518a9c816b00b434281c7016a1a720e3c02d0d0a00343ce81c70d26156419982ef067609240548021085604320e3c00d0f3a0f140168685001a1e7417982f506660bbc19d833d0762068404083f5011a071a05ac5450169071e0e388a885330ccc19d833d05321a64006879d03420f3400442998b4208f62a2823c8527100404b81cd044a18843f88af6839b141c2868562838311e40e6404f88f2013a00ac1c1002905a623c8168839f11e40e7417d82fa005208fc479023d0a0e448801484fb10fc00a427b937e0052135c865002909a6249801484cf11e42754263891a005212fc48f0029096622e801483e3115c00a41d788f20c5a0a6c84b002903860a684590fe501ee312883f0c46203403d821e80830fec56a81a50fda010203cc5510b32166c03c893f02fe099203cc21902fe09a2020c0870ca1005600a872f03e2)))) (q (q (ReplayFast.packedGroup 6 0x2039c433000101c6206800080df102c000406b88120002033c4350001018621b800080b31054000405588360002029c419000101460858000809f107c0004049882e0002023c5a30001010e2d6800080830f34000403b8b4a0002011c3cb00010086010826900461bb401d8783001a171c3de403b849a008c01d403f87a2000201dc021029900ce295802f8b520002013c3c70001008e01180008043000401183c70041008e2d285ad00461f32010ca890dda1e0c006802d0f7a1f342948021004e075c191823f0361008e0168782802f0f1409a4015840a081c28e85550165003e0dd8309068900261e280c28007000c05140018092008c3c480010ebe0a1405c40018002008c004826908fa20ca000c0230f120124000877504e6003c3ee82410aa20ae40b4859903c6011c027826502fe053c0288058801f008c3c480010eea11b400780290b0614cc2708017090e19fc33d867d0c121aa43248014802f00241ca831100ee0822000c00f004614e400086210c3e1fc432485c50d5a00562af855d07ea002425f83010f6a00540eb878900120e5423e807710aa169c1044015802a1cb425f81f104f609a4092828305ee1bcc01e89a302e613c40aa831d0622097a000c7fd024a0024000880d0102012413480950de6022c38880731395000640681a70e22203404080230f12012400081bf0f8e07d40174001801e203400a872d0a72081c3fe8711024e005c01187890092068c3cf86d3006601f401d87cb0fba0ab44d4807b0d762b543148001116d00ce019803b801e20340408009002a1cb43fe812503aa1ed438880230f1201243e0879f0da61f2c3ee86f309c2049c00b8029038a06740f7837d15ae13e426284c116e61fd2019c00f101a00543968539040e1ff43888127002e00a401187890092068c3cf86d30de607143e587dd09c20ab4273858b000200cc35d402f8092068c011878914be1c44074847d05b5008e00a872d001e1f043cf86d316ae008c3ba802f019a00fc3af804105420a8c02182d300761acc31180528077003c00a872d00461dd4017803f0ebe0154346860116ae010c16986d30f3e1f0402082a3054214e41038029019a00241ca804903462b542af855d07ea12fc2628301080a1ed41ed83d700c21864312869703f6045c0c7860d0c1e115402b806b007611ec27c406180122cd44064055801e008c3ba801516ae010c16986d30f3e1f04396802f007e1d7c02082a3054203343f68053901a1ff400b8127012228f4379404380461dd4007802f007e1d7c29c80090c661fb4354880d0672157a020c2070a72039201fc009015200b43ee402f801e008c3ba80150e5a1f043cf86d30e22019c015c02b0c6627f407e81eb0d660342011c0150e5a003c3e0879f0da600bc016875f0fba00fc388802b0c66008a01fc2c10aa2002402483c5010900ae3548040804720e437940098fa2002402a401d956617e404c85f08013008c3ba803f0fba15440248273057225cc004802f007e1f742d3801d0ebe010c0118775009200fc3ee82df01f21bcc053810f00e201bc0a7801d0e221f4404b800f008601240118775080209cc00a872d005606f425f83050f6a00f40e68828808707d4024401d80461dd401f87dd0aa2012402181fd00461dd4024803f0fba154413982b912e60024028804300b2064c0cc8053001e15640d7801d0d6e10a202cc2730365014e13987c703ea25c2021c0230eea00fc3ee8551009209cc15c89730012053c024403f80461dd43e8804902ce1e24139803f0086014c38882b503ea080c16d4053805e1d7c01487d102ce1e24007853300461dd42008689012e142c28680530c55010e017875f00521f440b38789001e14cc0118775097e010c38884010d12025c438850b0a1a014e45886b30d5a19ec44e86230cbe0554113839d024a0bdc57782988087008c3ba821500461dd43e881670f12012415a827312ba12cc26b863e807f1f440b3847c803b0124028827301de078400e80c700be25dc31f40238de61f4400780150e5a1f043cf86d300461ed401e802f0ebe024c17d80c080471f4401187dd02ce11f44d740238de6003c3e8802f0ebe081c29c86890e22012400687cb0f11005600a8583007e016200ac7dd00861c440298775005e1d7c00a86b30c4605e200ac00f00861c440298775009200fc3c481f910fe1fbc1fd81a515aa12fc0a18015019e0ab415585dd04960184098849f1286008c04a817a819f081c29c89bd0d76188c314880d019e097203dc207005214e4353807b0d65014e01f8789009203643af813f00a5036602180d9021e010c388806f0de6022c01f8789009209cc12581f9056a0b7407c82410d62012400788bf097e255a06cc03f0f12012413981f901bd010e024803f0f1207e414580430eea036406fc2571301036602481bb05161f1c0ad80d902820022021c049007e1e2414581f7008604dc3af40438de600fc3c4820701be189c3f8898f101a1ff43e88081024a042402140df807e1e2406f80ed02130b5407440ed840e003c37981330fde1acc311898f0ffa1f440928043809200fc3c4828b03f203b412b849f05b61f3c0c08109008504ce024803f0f120a2c0fc8183009200fc3c4828b03f212fc57d87c7001204cc52040df801e012401f8789051607e4040880d0fe2) (q (ReplayFast.packedGroup 6 0x2a22070c0e1015105de1ea80f482e727ec0544115822a063a0b5c23101b608ca0b4c4c714e1059e01d8163804e09aa09dc13b015105860f3812882b700e436e415789c20aba0a9c45302ae2bba0a1c0270a51048e013812282830dcc054412382821d9401681230ea101d603a80a882831b84013822d0ea2050c01d814106321d44006807b0eb9050e1e281430eb90546033806b0001052e13980a8828305043a8802d0eca00ec47087568287003437040df8b66037a0a0c757093a132209fc28d015101de2a3848a8093014c03b40238046012209ec04709c904e629a8537016d04de0d283fb010e2b5405b4109947a042209ac49d079e0754491822b159904b613482828247010c54440a98152093452d40a98e7200b43a6803b01521d1408ec04115da01ee13581d700f5044629a84dd09950246048837a81df2cec5428a0080e701cc1f940cf88c212f428e407b80820e3c03d40c380820ed2000c0010f0a166a05fc1f108e102be04586f880371fa412386f9014e00343eb801b058e02bc05081230169029e3c78241014d006e43b87e902961a1200cc01b0032089a05ec0610177009c1df404b847e012a028c05100bd02e6160804a8107009c433407d817602f4096407b80c20efa03cc7d7005a1e1a03ac28b046d013e29c8812809701842cd4049872201ac3f3403780b201ac320402b81160472009c013097e00bc0028025809215e2009c017004a00340168559005600dc3eb86d10f3602fc3a280390256013c3d9837906fa268c30086110fda2d8c0d582270026022c041807d0e1e012c1fc85cf15fa02ca027c02d001a156405f89a6806f00b401b802f06ee0014024804100f615e429484d3099a11a403a8640806f0f142d0837709ca012403c807b00ce0682015c017000a00ac01b85a1009e1a5430480b909ca2bb40eb8a9108720aa411d816a81730094006874502562772027c02509f500de0158025005a1d3409580370d2a13ea01bc02d001a1f5c30489a3008200bc47087ba8057003401680390fae1ccc24f8041005e14a2012c02d03da07a401c874c802f005c004c0090f0d005e3a886e5072a03b44d38781002e135439c8959023a065a00bc005002e03b42bc802502221b92012c01701da009c13580050af20fd43c3824f0e3e009431086630a5212740eb83e300aa265c22c8399071208ec28e402596da0ffa00bc0050186149429385790452213a002c005093e093c01940058ff600b401b8025027a270401b802502a2001400b85150b561e5c1448581009e0292012c7fb005a005c012875d0e561e1c0678017000a15643fd802d16161e1c2a385490f5a2c9c387802b0f661444237835913421bc42ca811d0e89009601280b9006e053c3fd802d13ad02e601b8025027603bc00285490a8e240c05c805513d903be00280370a2212745a740b98172009401b814f0276049434d854b0166081c04982230c4223942eb867681730094002890300aa286a012c7fb004a151c2a48037017200ac3fd802d026a03bc38f4135802e1fec01680ed0267009c54440ef8ff600b42a580b3040e00dc0928a170f0203bc372402b800a14440f24021804200aa098c021030904b601087f4822f00840b1404580420112087c0211315041e010810682170084189410980422bc207ec02110b503d6010840481cb008432740df8042175202bc02100ad02de0108650800f00842dd40058a8e15243fd803708d6134c0028007002e1eb40b38699016e217c4e240b7806e15242a384d3000a001c3fd80170f5a059c34c84d50ace086c1628152806f15242a3854b0a2202cc06f820701ca02dc01b84d309aa001c00289ed13120bbc09581e708e6127433b894701df024c4908224806f005c3fd802d01be03b401b85490a8e144423a84710b0212741ac830e81db16ac0c640b7806e1fec01680170a92151c28885590f5a2c2c430403781ca037c3fd802d002e14442b68471006e033c3c34037804214442b68471093a03942a580b301be081c3fd802d0a2a03b436687910f021c94147828d0e121cfc04b812b03ce1bac11286190c3e254431285c502aa05dc0968037049a172c05b40ed8a2215b423a856f0ad603943fd802d0a92151c07689ed0e3e0d54013852d05ae01da076c0df0a2215b423a82f70ade15ac2a580b30ff600b42a4854701da03bc372870315060a5c300811a81df0a3c14686db0dfa2a0c09581e70c02268a076c027012e081c110862111ca2a2404b89970dca0d5448380f900ed03960ff87fb005a15242a38511132e127c47740df81be1fec01680170a92151c28889b514aa15b4144829508ea265c18580a481bf1fec012c02d0ea2093415240178a92151c288830701ca00942108016804b151c2a48307004a001c06f40258a92151c2898025000a10841d940e9800e00140e340e588ea134c003800501bf071c25a86988147033405140cf819e15242a387ad0e56134c2d5849d164e1ecc3878595023a1d1402a8902819f1bc42a48547060e058408640b9800e16c204dc0a9019e026c05c869881b30fa427640d187de0fc428e40cf8152026c006869b017304e453640a98dbe003439c407587c20fa41d64001800201d403d40a784a60256013852c812314fc07a407f805201fa03ec04908bd0006223800080f7110c0004077889a) (ReplayFast.packedGroup 6 0xdc00187b905d62bb2001c00d006e00b400280390436014c02c806b014a000c512802b08b201e405a40b9801a043401b40af8a2e0e9423a40a980820542053c439000901860c080a4806f00b44358163005a001443589a703ae009c05e80610a5a144c01b409f8aa202e2047c2c10009022632b855c810f04ec5a64085898e046203ec21b0067005c0194079832602a203ac12b02d101be20880a480d30164464405580aa0882033c30502810156040808b000e272a024c041009100d60308004800301ac033854f000100960378055132d007601d861a80370e3c0e540138c321a9c00e400780a60292002c0050e66093c003878f164a044a007c50d0a0a22ec1104007800a027c399400580361d943d586d9004a00d437c800d03da0014095800f0fc6131c00985070aba1acc31d86230c2e1f944dd8a3d16c603fc0e180068027131c10f81690c3e1fc429b85350c2a1ab40d5856506a203d2007c6f9001a1f5c16380410025001600687d7014a01a403c80a5001e1eac00687d7000a1f8c03481ed0c3e1fc403a85c50d5a1454289853115aa2ae42ae87bb098a010454f803d01ea0d141d6812502ea0f4c183815502f501d600786d90f56006c3b2800d0fae00143f1806903da186430f87f10c4a171431a86ad147a28841698ad5053e03cc02080850ef614e43f789fd097e131408b80fd0602182c1ed87bb03f6045454f400f801a1f5c00287e300d201d43f886350d5a288443f829f0ef601040074075801a1f5c00287e300ea1314034801b0eca07b43d586d90206023c09c855f0d6618ec07082d30ef603e40cc407580d2006c3b2800d0fae00143f181ed0f561b642b288490d6603e431d862301c2023c0cc877a80d3003402987d6800b0634002842502e50196354801c80af05940c88978806b1e3c01280a500361d9437c8065048200fc02080750f761f5c0f38ab0804b01a401a87e3004a1e3c4cd813f0df2006c3b2884100561eea012c0250082044a012c2c70fc6044c009c00500361d9401780250a5a09ac0c280130df100d600d87650f561b6402b84010fae010401a80658f1e0904544405780361d943d586d9010e00d426084c5098e006c3b280690f561b643c7814b0166081c29c887f0d4e1acc04486250c4617dc49e812f024e01f40fd825d01a603540e180f300ca0ac402b862c810f01a400d87650f561b642b286b30d5e18ec31186670112021c3c7808d16da052c059408783da2884169808709ea07240874089803602bc3b2406980361d9403487e30f561b6404480a7006a1e3a053c0cd02da006c3b2824d029a038c05982070a721a2442a87d6811301a4120801b0eca1f8c3d586d9006b01dc319803480ef1fb409b40698ab201a417580050afa01dc4264069800a01a45a3857d00ee01bc320406980361d9408980ec806b20e437c401b8df2029c0898089014e01a405281010016010400d8733058e079c3dd803d10ce00bc17588390c0618cc09286a9136a05c40c383f50069022624e813506062b34044822f10b9038e10a82b501c62052070c7fd025e049c4fe89ff021100d60ef838f139608d40444007820e00d400340a1808e0092044c0a1016a2c5200ec0890292057456a801d016d029607086db014a1c0c016800d0e2e1c3c01d8854814b038405240e3823e234a070c6db049a1c0c006870f01c200ec08e40e18e2e00b41268702814b010c04a409f80860b1203cc0790219026e09d8178811f020404e809f0eca09843424079939602041d483a5013e0d14130876480d3014c04f89ca806f08fc2cd4031893a237a005c249001600ec04a400b8106010c00580b3006200dc3c38183042209240b540378492010c1ca800b0166060c1088b3f0462026c46b403180f2002c059802d005e1f8c3eb8037006201a2005c02f01c2002c01687e3011e1f5c01b80a100621a141c7821309c5023e0058079872a044a005c0e10102010c017878f0dca1df4364878d0a660924519870300f20e5452684010d4e1acc3568803107e17dc32f8a53004e09f4363851f10761c7c0528153001603ba03cc20f008601e401880a1071e023a070ca3514a902b60d08470806f01040bf803700a6027c0ce851b01c60ed201bc053013e20da018c513015a1c5c00d82410df21f5c3998839008218d42f58a3500620eb407080368063090400d873303da01042898511008600c4181830d0f7608040aa824914aa07441d58b08815b010c01687030f0e02b402080ca815b0104021802d0a26036438f80ad096203ec4cb802307d607ca07dc35b06be0eb206cc2550d8d02b601686c90efa1b9428a8511146a11d42388a4f015200c429181d70f02211c01e80810d3207440aa8a91085e036403183070bc617fc35384a5015a08040d280fb07f604c2009c1a3002502a622580a8801f003c0544085810a02a2008c011015106a60d480a88237068c08d417b82f602a2034c0690151069e32e80a88343206c054419d897602a20ccc5190151065e27780a8832b068c50b404d809a02a20c8c1910151064e26780a8831f0654054418d852e02a20c3c1a30535061626a80a8830709e4054414f829e02a20c0c27f015105fe14880a882fb0764133417b88c225ba0bcc1d3015104de35481368097009c0bc86e5005e00b43fd86f900962a820bcc027005e))) (q (ReplayFast.packedGroup 6 0x34009802b0e3e01a428b85ec802f002c0514011801a004c4e780531595001604586e48003003c3c0802500021acc311800b0ea2003400980550dc90006000835100350006002801700121e34262800106a61abc2b24001800200343948012800b0de40084001800a002c3a88081003e1c7c09586e5044e187c2e280010023003c3c040058102007c00e800500161d44408801f003a001424e81d7001a004c06d80090f1a069400c805d0021001624e878106f200243c684c500161d441028507040e1d9c53984db09c2008c0028039011e148c0e7824300c2047c053806b04dd0096283837900121e34262802504821384539402580161d4410387670a0e0de4004878d098a29cc011c4db09c200e40478048803b020400f871f00121e34262800b0ea200a44e786c9003a1a9c35986af107e188c3338221101a141c3b38157008d007e4e78646803b131445f82410a51006604080090f1a1314005875104421fc435688bf005d005e372834d069600243c684c50656002c3a8877d0d92005c045804f00321acc00d40198116188c2fb81c50032088406a80d70d5603c4062401b80121e543c64017869600243c684c5165a0bdc4e7800d0026006c00b8057125d006e0058751139e003400983b5075a020406d805d0a2e17b40088b6d0e3d005e17b8343139e0034009806f132e24bc0058751001a004c040805d00be203434c819b0ecd002e4e7800b01b21c7a005c00f002e075c005819500121e3426389cf001a004c43382410a662b643174017939e032a002c039011e0012004c00d0011003e24e800d00260c0c011888d0036016406d899708b211ca006c77d0d92007c3a88029009a1c7c032800d089e145c00b878100621e3401f89a704821384299800f00ee19ec35c88450901003e00f8751009a1c7c03280170f0200c43c689a7048205844ac80170f02003422d82f5060a007c3a880310f1a127422c8517089e069c0a789971452016c25f8051001e1d9a00bc04d0e3e007c3a8801700e21b9200bc6e5002e1e3400f804d0e3e00f43a8809300ca0c640eb800d0a2e00a400e84e10a66009c1df842f016217242c4401d80ca0c640eb800d0a2e00ba00bc00d08b2144400f8751072a03b40c280250af1003600f8751072a003400b80ed01290036026871f003e1d443c6877d0d92003400e87810dca013438f803d003e1d4404980c08067080401084f902b20df407e401d809a1c7c032801d00621e340b0804a80631274019401d893a007c3a8807d003a1d9c3c68539003e1d44103849d0062049423884bf0aba1acc311806c80631e3400e801f0ea21d9c18c80650efa1b240188539040e00a419684c108a22b5426e836901121a9c04c88030956062c01b4031803e1d443fe8539003e1d44103806500521df430c87f10c4a20fc356815d029203944d3866d0122090200ec01f0ea2019c04b8031093a007434c85550d96063c09d847308e20bdc25f81850f1a100428e80d1071209bc1ce865f0d5a22fc047406780621274030801d0aaa0144365826d031e1a62018c14f006100760d4801d00ce1a62032c269028609a400f875100fa1e340328125017e12fc12088bf0d66188c026871f025606a40f88393002a01b64c786e480cb058c134801f0ea201f43c680650fe21ab43728093048222fc04284bf025a021c13d4065803e06243a8400f801e01fa02dc47308ee14440d4806500e5013624f802700b500ce00f8032809709044d3401f803e01b201ac04d02fa012a00fc01f00e900be01a80ba803f01e430d800b005e1e34263801f117d01e6013871f00160654433802f02521e32036c269004e26ca00fc6e500161abc33386ad0cbe1a9c41f88030efa1b2404182410a6613840b0851f135220ec38f824901ee127c0a389af003e05140aa84f3090601b40ee82bf08a6037a03ac241010501c6000812b10f501ae06680c880cb01c4052405f81ba029202ec09d0149015e07380a480a7108c0524051818e0292002c59f000901362cb80048097166c00240498b32001201dc03b000901162a780048083153400240398aa2001201bc5090215008626081108003000408d401d827602b2009c0370f0d000e000805d000a059c000805d000a00740ad86e700061bdc35e80490166008405282070a7201d401d89a703da1bac01c80370026003431286330c02190c3468a4b13fa0b4c022815f02ea13e423f8320807300ec020803900a604140cf809b032e22cc09d8235042e0e94055805700be014402680ea8093000402e8047800a00ec04f401d8002017400e8004801b1fb40324003809600060068037005a001400085450142011c09e84cd007203a2000c049000600040068037061a00b4002854d067e29ec1c786748093000c000802d000a003401b830d060e0e442a78235067500e62a780a8800301240008039001a00dc045808d07ea030a024c039001a00dc0528053018500060598039005a003401b80050aa2010401d83b50762000402980590a360b0458f838d01d100e60068037008200b4002803b005a020400280390092203404f80b28093003401b81ed0c3e1fc43338635144220e4169829f014a03e40298049075a0ddc28989e109f1000e016800d006e000c181800500820bac03d4003801a00dc0018041125d000e05c802d001a) (q (ReplayFast.packedGroup 4 0x1143b386cb10610016003800d00260c1c00081f100161d4418680090f1a0fd41f2806f10621b2c3b380050119001e000800d00260964003830d00220e8c586851c802300041348259001a004c00784ad04c620d40908698801f0004006801304f6036c4e5400780161d442a984b100821d9c10380090f1a00040058751139e0034009827b024a036c19883f50efd0006004878d139e00340098001001e001c28985310efe010459883f50c56075c1b586a6801f00044e7800d0026003c1da83b1072201644cb400f8002273c006801306060c1c0eb887307c22a42003c001139e0034009838f07621c1c1868b0c8003007c38f800f0f02001c1e9833f01020004004878d00161d443be86c90dca004430c861f0fe220fc2e286670d5a2b5400b8045014e090401a40178a66138441d89a901ee04c401940118052089c1108ab30a1602dc56a802109ba1a9c0b78678800f00340098017139e001c565800d0026005c02e86990022129406d80810002002c3a880090f1a1df41d28b0d046a033c10e804102aa1d9c406861900c605dc046401780221164006801301b6006418680168033003c3c0800b0ea211d42f681a90e3e00ac3724011801a004c06d89cf132e0c1c00881a9015e01a2008c011001e1e04006801301b61b940058751139e) (ReplayFast.packedGroup 2 0xa00ec0418003000e0002002c005000f010c09940038006048a002c02d000300340098005139e24bc00680130002001406d8298800b001c00080090f1a002c3a889cf001a004c0f8830d060e0e4400a800510e6003c04084bf04421fc435688bf0fde))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2462511 : (runProg 6 (evenMask 217) (s2462511,get4 s2462511 0) p2462511).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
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
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2612 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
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
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h30 h44 h48 h50 h52 h56 h58 h60 h64 h75 h91 h107 h114 h122 h124
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u76 := (R u107 (R u91 (R u75 Z529 75) 91) 107)
  have u73 := (R u107 (R u91 (R u75 Z535 75) 91) 107)
  have u79 := (R u107 (R u91 (R u75 Z538 75) 91) 107)
  have u27 := (R u91 Z1341 91)
  have u37 := Z1871
  have u101 := Z1872
  have u43 := (R u107 Z2170 107)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u124 (R u121 (R u107 Z3028 107) 121) 124)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2462511 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z1232 u120 120),Z2348,Z3509⟩,⟨Z440,Z1535,(R Z2615 u52 52),Z3801⟩,⟨Z770,Z1751,(R u57 Z2922 57),Z3964⟩,⟨Z1022,Z2048,(R Z3210 u122 122),Z4067⟩⟩,⟨⟨(R u65 Z66 65),(R (R (R Z1311 u28 28) u30 30) u58 58),Z2372,Z3569⟩,⟨Z486,Z1555,(R u114 Z2689 114),Z3861⟩,⟨(R u65 Z851 65),(R (R Z1843 u44 44) u52 52),(R u124 Z3095 124),Z3985⟩,⟨(R Z1075 u69 69),Z2145,(R u124 Z3291 124),(R Z4090 u48 48)⟩⟩,⟨⟨Z183,(R u91 (R u75 Z1375 75) 91),Z2475,Z3651⟩,⟨(R Z620 u5 5),(R u91 Z1592 91),(R u56 Z2755 56),Z3899⟩,⟨Z902,(R u101 (R Z1904 u69 69) 101),(R u57 Z3123 57),Z4006⟩,⟨(R u7 Z1137 7),(R u107 Z2250 107),Z3331,(R Z4118 u48 48)⟩⟩,⟨⟨Z334,Z1475,(R u121 Z2532 121),Z3712⟩,⟨Z690,Z1657,(R u56 Z2811 56),(R Z3942 u76 76)⟩,⟨(R u91 Z948 91),(R u101 Z1941 101),(R (R Z3182 u30 30) u64 64),Z4029⟩,⟨(R u56 Z1189 56),(R u101 Z2304 101),Z3408,Z4161⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),(R u57 Z1244 57),Z2356,Z3515⟩,⟨Z450,Z1539,Z2626,Z3823⟩,⟨Z798,Z1756,(R u57 Z2926 57),Z3968⟩,⟨Z1032,Z2064,(R Z3232 u64 64),(R Z4072 u48 48)⟩⟩,⟨⟨(R u65 Z71 65),Z1319,Z2376,Z3596⟩,⟨(R (R Z490 u73 73) u76 76),Z1563,(R u37 Z2716 37),Z3874⟩,⟨Z869,Z1870,(R u124 (R (R Z3099 u122 122) u123 123) 124),Z3989⟩,⟨(R Z1100 u30 30),Z2158,(R u124 Z3302 124),Z4100⟩⟩,⟨⟨Z267,(R u124 (R u91 Z1424 91) 124),Z2485,Z3658⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1614,(R u56 Z2769 56),Z3909⟩,⟨(R u114 Z906 114),(R u37 Z1908 37),(R u121 Z3137 121),Z4012⟩,⟨(R u7 Z1149 7),(R u124 (R u107 Z2257 107) 124),Z3339,Z4128⟩⟩,⟨⟨(R u7 Z341 7),Z1496,(R u114 Z2579 114),Z3745⟩,⟨Z699,(R u37 (R u1 Z1672 1) 37),Z2843,(R Z3947 u76 76)⟩,⟨(R u91 Z961 91),(R u37 (R u7 Z1971 7) 37),Z3187,Z4051⟩,⟨(R u56 Z1197 56),(R u101 Z2313 101),Z3436,(R u56 Z1197 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u121 Z1268 121),Z2362,Z3528⟩,⟨Z455,Z1543,(R Z2645 u123 123),Z3829⟩,⟨(R (R Z807 u76 76) u79 79),Z1765,(R u121 Z2939 121),(R Z3973 u48 48)⟩,⟨Z1050,(R u121 Z2096 121),(R Z3236 u64 64),Z4079⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1336 u122 122),(R (R Z2404 u43 43) u48 48),Z3614⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R Z1578 u27 27),(R u101 Z2734 101),Z3878⟩,⟨Z881,(R u101 Z1889 101),Z3105,Z3997⟩,⟨Z1120,(R Z2167 u122 122),Z3318,Z4104⟩⟩,⟨⟨Z290,Z1431,(R u57 Z2499 57),Z3665⟩,⟨(R Z673 u30 30),(R (R Z1631 u28 28) u64 64),Z2788,Z3921⟩,⟨(R u114 Z910 114),(R u37 Z1914 37),(R u121 Z3144 121),Z4019⟩,⟨(R u71 Z1169 71),(R u124 Z2266 124),Z3380,(R Z4133 u48 48)⟩⟩,⟨⟨(R u71 Z365 71),Z1527,(R (R u114 Z2589 114) u122 122),Z3756⟩,⟨(R u7 Z707 7),(R u101 (R u65 Z1698 65) 101),(R u56 Z2875 56),(R Z3951 u76 76)⟩,⟨(R (R Z992 u28 28) u52 52),(R u101 (R u71 Z1997 71) 101),Z3198,Z4055⟩,⟨(R u56 Z1202 56),(R u101 Z2322 101),Z3445,(R u56 Z1202 56)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u121 Z1279 121),Z2368,Z3563⟩,⟨Z460,Z1548,(R u124 Z2681 124),Z3835⟩,⟨(R u65 Z840 65),Z1818,(R u121 Z2943 121),Z3980⟩,⟨Z1058,(R (R Z2140 u44 44) u58 58),(R Z3259 u123 123),Z4084⟩⟩,⟨⟨Z159,(R Z1340 u122 122),(R u107 Z2420 107),Z3618⟩,⟨Z602,Z1583,(R u101 Z2742 101),Z3882⟩,⟨Z895,(R u101 Z1896 101),(R u57 Z3112 57),Z4002⟩,⟨Z1126,(R u107 (R u75 Z2200 75) 107),Z3324,Z4112⟩⟩,⟨⟨(R u71 Z321 71),Z1447,(R u121 (R u114 Z2519 114) 121),Z3689⟩,⟨Z680,Z1647,Z2799,Z3937⟩,⟨Z924,(R u101 Z1936 101),Z3158,Z4023⟩,⟨(R u71 Z1175 71),(R u37 Z2284 37),Z3386,(R Z4148 u48 48)⟩⟩,⟨⟨Z386,Z1531,Z2594,Z3784⟩,⟨Z758,Z1723,(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3959 u76 76)⟩,⟨Z1017,(R u56 Z2023 56),(R Z3205 u122 122),Z4063⟩,⟨Z1219,Z2336,Z3469,Z1219⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1233 u120 120),Z2349,Z3510⟩,⟨Z443,Z1536,(R Z2616 u52 52),Z3803⟩,⟨Z772,(R u114 Z1752 114),(R u57 Z2923 57),Z3965⟩,⟨Z1023,Z2052,Z3211,Z4068⟩⟩,⟨⟨(R u65 Z68 65),(R (R Z1312 u28 28) u58 58),Z2373,Z3570⟩,⟨(R (R Z487 u73 73) u76 76),Z1556,(R u124 Z2693 124),Z3866⟩,⟨Z859,Z1847,(R u124 Z3096 124),Z3986⟩,⟨Z1076,Z2148,Z3293,Z4093⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),(R (R u91 Z1389 91) u123 123),Z2482,Z3653⟩,⟨(R Z621 u5 5),(R u91 Z1597 91),Z2762,Z3901⟩,⟨(R u114 Z903 114),Z1905,(R u57 Z3124 57),Z4007⟩,⟨(R u7 Z1143 7),(R u107 Z2251 107),Z3333,(R Z4119 u48 48)⟩⟩,⟨⟨(R u7 Z335 7),Z1493,(R u114 Z2568 114),Z3713⟩,⟨Z693,Z1658,(R u56 Z2813 56),(R Z3944 u76 76)⟩,⟨(R u91 Z952 91),Z1957,(R (R Z3183 u30 30) u58 58),Z4032⟩,⟨(R u56 Z1191 56),(R u101 Z2307 101),Z3432,Z4167⟩⟩⟩,⟨⟨⟨Z35,(R u57 Z1245 57),Z2358,Z3519⟩,⟨Z452,Z1540,(R Z2641 u123 123),Z3826⟩,⟨Z799,(R u114 Z1757 114),(R u57 Z2927 57),Z3969⟩,⟨Z1041,(R u57 Z2070 57),(R Z3233 u64 64),Z4074⟩⟩,⟨⟨Z87,Z1325,Z2379,Z3610⟩,⟨Z557,Z1568,Z2722,Z3875⟩,⟨Z875,(R u37 Z1875 37),(R u124 (R (R Z3100 u122 122) u123 123) 124),Z3990⟩,⟨(R Z1102 u30 30),Z2161,(R u124 Z3303 124),Z4101⟩⟩,⟨⟨(R Z269 u5 5),(R u91 Z1425 91),Z2486,Z3660⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),(R (R Z1627 u28 28) u30 30),(R Z2778 u50 50),Z3912⟩,⟨Z907,(R u37 Z1910 37),(R u121 Z3138 121),Z4015⟩,⟨(R u71 Z1161 71),Z2260,Z3341,Z4129⟩⟩,⟨⟨(R u7 Z343 7),Z1497,(R u114 Z2580 114),Z3746⟩,⟨Z700,(R u37 (R u1 Z1677 1) 37),(R Z2855 u120 120),(R Z3948 u76 76)⟩,⟨(R Z966 u67 67),(R u37 (R u7 Z1973 7) 37),Z3188,Z4052⟩,⟨Z1199,(R u101 Z2316 101),Z3437,Z1199⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u121 Z1270 121),Z2365,Z3530⟩,⟨Z456,Z1544,(R u124 (R u114 Z2675 114) 124),Z3830⟩,⟨(R u1 Z814 1),(R Z1787 u43 43),(R u121 Z2940 121),Z3975⟩,⟨Z1051,(R u121 (R u107 Z2102 107) 121),Z3240,Z4080⟩⟩,⟨⟨Z141,(R Z1337 u122 122),(R u107 Z2409 107),Z3615⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R Z1579 u27 27),(R u101 Z2736 101),Z3879⟩,⟨Z891,(R u101 Z1890 101),(R u57 Z3106 57),Z3998⟩,⟨Z1123,(R Z2168 u122 122),Z3319,Z4105⟩⟩,⟨⟨Z293,(R u124 Z1433 124),(R u57 Z2503 57),Z3666⟩,⟨(R Z675 u30 30),(R (R (R Z1632 u28 28) u30 30) u64 64),(R u114 Z2796 114),(R Z3925 u48 48)⟩,⟨Z911,Z1931,(R u121 Z3149 121),Z4020⟩,⟨(R u71 Z1171 71),Z2276,Z3382,Z4135⟩⟩,⟨⟨(R u71 Z366 71),Z1528,(R (R u114 Z2591 114) u122 122),Z3757⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1703 65) 101),(R (R u56 (R Z2880 u52 52) 56) u64 64),(R (R Z3953 u48 48) u76 76)⟩,⟨(R (R Z994 u28 28) u52 52),(R u101 (R u71 Z1999 71) 101),Z3199,Z4056⟩,⟨Z1209,Z2325,Z3446,Z1209⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1288,Z2369,Z3564⟩,⟨Z483,Z1550,(R u124 Z2682 124),Z3837⟩,⟨(R u65 Z843 65),Z1825,(R u121 Z2944 121),Z3981⟩,⟨Z1067,(R (R Z2141 u44 44) u58 58),(R Z3260 u123 123),Z4085⟩⟩,⟨⟨Z160,(R u91 (R u75 Z1370 75) 91),(R Z2432 u79 79),Z3619⟩,⟨Z605,(R u91 Z1584 91),(R u101 Z2745 101),Z3886⟩,⟨(R u114 Z897 114),(R u101 Z1898 101),(R u57 Z3116 57),Z4003⟩,⟨Z1127,(R u107 (R u75 Z2203 75) 107),Z3325,Z4113⟩⟩,⟨⟨(R u71 Z322 71),(R Z1469 u30 30),(R u121 (R u114 Z2523 114) 121),Z3690⟩,⟨Z684,Z1653,Z2806,(R Z3939 u76 76)⟩,⟨(R Z938 u27 27),(R u101 Z1937 101),(R (R Z3179 u58 58) u64 64),Z4024⟩,⟨Z1182,(R u37 Z2285 37),Z3388,(R Z4151 u48 48)⟩⟩,⟨⟨(R u1 Z392 1),Z1532,Z2607,Z3786⟩,⟨Z759,Z1727,(R (R u56 (R Z2885 u52 52) 56) u64 64),Z3960⟩,⟨Z1018,(R u56 Z2027 56),(R Z3206 u122 122),Z4064⟩,⟨Z1220,Z2339,Z3500,Z1220⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z1235,(R Z2351 u48 48),Z3512⟩,⟨Z444,Z1537,(R Z2618 u52 52),Z3806⟩,⟨Z775,(R u114 Z1754 114),(R u57 Z2924 57),Z3966⟩,⟨Z1025,(R Z2058 u120 120),Z3229,Z4069⟩⟩,⟨⟨(R u65 Z69 65),(R (R Z1313 u30 30) u58 58),Z2374,Z3589⟩,⟨(R (R Z488 u73 73) u76 76),Z1557,Z2700,Z3868⟩,⟨Z864,Z1850,(R u124 Z3097 124),Z3987⟩,⟨(R Z1097 u30 30),Z2152,(R u124 Z3296 124),Z4094⟩⟩,⟨⟨Z261,(R u91 Z1421 91),Z2483,Z3654⟩,⟨(R Z625 u5 5),(R Z1603 u79 79),(R u56 Z2767 56),Z3903⟩,⟨Z904,(R u37 Z1906 37),(R u121 Z3132 121),Z4008⟩,⟨(R u7 Z1145 7),(R u124 (R u107 Z2252 107) 124),Z3335,Z4122⟩⟩,⟨⟨(R u7 Z336 7),Z1494,(R u114 Z2570 114),Z3715⟩,⟨Z694,Z1659,(R u56 Z2815 56),(R Z3945 u76 76)⟩,⟨(R u91 Z954 91),Z1958,(R (R (R Z3184 u30 30) u58 58) u64 64),Z4033⟩,⟨Z1193,(R u101 Z2310 101),Z3433,Z1193⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u57 Z1253 57),Z2359,Z3521⟩,⟨Z453,Z1541,(R Z2642 u123 123),Z3827⟩,⟨(R (R Z805 u76 76) u79 79),(R u114 Z1758 114),(R u57 Z2928 57),Z3970⟩,⟨(R Z1044 u5 5),(R u57 Z2074 57),(R Z3234 u64 64),Z4077⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1326,Z2380,Z3611⟩,⟨(R (R Z567 u11 11) u28 28),Z1569,(R u101 Z2729 101),Z3876⟩,⟨Z876,(R u37 Z1876 37),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z3992 u48 48)⟩,⟨Z1104,(R Z2164 u122 122),(R u124 Z3309 124),Z4102⟩⟩,⟨⟨Z287,(R u124 (R u91 Z1427 91) 124),Z2487,Z3661⟩,⟨Z652,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u114 Z2784 114),Z3915⟩,⟨(R u114 Z908 114),(R u37 Z1912 37),(R u121 Z3142 121),Z4016⟩,⟨(R u71 Z1165 71),(R u124 Z2261 124),Z3372,Z4130⟩⟩,⟨⟨(R u7 Z344 7),Z1498,(R u114 Z2583 114),Z3752⟩,⟨Z702,(R u37 (R u1 Z1678 1) 37),(R Z2856 u120 120),(R Z3949 u76 76)⟩,⟨Z970,(R u37 (R u7 Z1974 7) 37),Z3193,Z4053⟩,⟨(R u56 Z1200 56),(R u101 Z2317 101),Z3439,(R u56 Z1200 56)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u121 (R u91 Z1274 91) 121),Z2366,Z3531⟩,⟨Z457,Z1545,(R u114 Z2676 114),Z3832⟩,⟨(R u1 Z817 1),(R u107 Z1799 107),(R u121 Z2941 121),Z3978⟩,⟨Z1054,Z2117,Z3246,Z4082⟩⟩,⟨⟨Z155,(R Z1338 u122 122),Z2411,Z3616⟩,⟨(R (R Z572 u28 28) u44 44),(R u91 Z1580 91),(R u101 Z2738 101),Z3880⟩,⟨Z892,(R u101 Z1892 101),(R u57 Z3110 57),Z3999⟩,⟨Z1124,(R Z2169 u122 122),Z3321,(R Z4107 u48 48)⟩⟩,⟨⟨(R Z295 u69 69),(R u124 Z1435 124),(R Z2511 u50 50),Z3670⟩,⟨(R Z677 u30 30),Z1642,(R u114 Z2797 114),Z3929⟩,⟨Z917,(R u101 Z1932 101),(R u121 Z3150 121),Z4021⟩,⟨(R u71 Z1172 71),(R u37 Z2278 37),Z3384,Z4138⟩⟩,⟨⟨(R u71 Z369 71),Z1529,(R (R u114 Z2592 114) u122 122),Z3763⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1704 65) 101),(R (R u56 (R Z2881 u52 52) 56) u64 64),(R Z3955 u76 76)⟩,⟨(R (R Z995 u28 28) u52 52),(R u101 (R u71 Z2000 71) 101),Z3200,(R Z4058 u48 48)⟩,⟨Z1210,Z2329,Z3452,Z1210⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z1309 u28 28) u30 30),Z2370,Z3566⟩,⟨Z484,Z1552,(R u124 (R u114 Z2687 114) 124),Z3841⟩,⟨(R u65 Z845 65),(R Z1841 u52 52),(R (R (R u121 Z2945 121) u122 122) u123 123),Z3983⟩,⟨(R Z1072 u69 69),(R Z2142 u58 58),(R Z3262 u123 123),Z4086⟩⟩,⟨⟨Z161,(R u91 Z1372 91),Z2464,Z3620⟩,⟨Z609,(R u91 Z1586 91),(R u101 Z2746 101),(R Z3895 u76 76)⟩,⟨(R u114 Z899 114),(R u101 Z1899 101),(R u57 Z3117 57),Z4004⟩,⟨Z1128,(R u107 (R u75 Z2205 75) 107),Z3327,Z4114⟩⟩,⟨⟨(R u71 Z332 71),(R Z1470 u30 30),(R u121 Z2525 121),Z3708⟩,⟨Z685,Z1654,(R u56 Z2807 56),(R Z3940 u76 76)⟩,⟨(R Z943 u27 27),(R u101 Z1938 101),(R (R (R Z3180 u30 30) u58 58) u64 64),Z4025⟩,⟨(R u56 Z1186 56),(R u37 Z2291 37),Z3390,(R Z4152 u48 48)⟩⟩,⟨⟨(R u1 Z396 1),Z1533,Z2612,Z3791⟩,⟨Z761,(R Z1735 u50 50),(R u57 Z2919 57),Z3961⟩,⟨Z1020,(R u56 Z2030 56),(R Z3207 u122 122),Z4065⟩,⟨Z1222,Z2346,Z3501,Z1222⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u57 Z1242 57),(R Z2353 u48 48),Z3514⟩,⟨Z446,Z1538,(R Z2619 u52 52),Z3811⟩,⟨(R Z780 u48 48),(R u114 Z1755 114),(R u57 Z2925 57),Z3967⟩,⟨Z1028,(R Z2060 u120 120),Z3231,Z4070⟩⟩,⟨⟨(R u65 Z70 65),(R (R (R Z1314 u28 28) u30 30) u58 58),Z2375,Z3593⟩,⟨(R (R Z489 u73 73) u76 76),Z1562,(R u37 Z2703 37),Z3873⟩,⟨Z866,Z1865,(R u124 Z3098 124),Z3988⟩,⟨(R Z1098 u30 30),Z2154,(R u124 Z3297 124),Z4099⟩⟩,⟨⟨Z264,(R u91 Z1422 91),Z2484,Z3656⟩,⟨Z635,Z1606,(R u56 Z2768 56),Z3907⟩,⟨(R u114 Z905 114),(R u37 Z1907 37),(R u121 Z3136 121),(R Z4010 u48 48)⟩,⟨(R u7 Z1146 7),(R u124 (R u107 Z2255 107) 124),Z3337,Z4123⟩⟩,⟨⟨(R u7 Z339 7),Z1495,(R u114 Z2573 114),Z3733⟩,⟨Z697,(R u37 (R u1 Z1666 1) 37),Z2817,(R Z3946 u76 76)⟩,⟨(R u91 Z958 91),(R u37 (R u7 Z1962 7) 37),Z3186,Z4050⟩,⟨(R u56 Z1195 56),(R u101 Z2311 101),Z3434,(R u56 Z1195 56)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u121 (R u91 Z1265 91) 121),Z2361,Z3524⟩,⟨Z454,Z1542,(R Z2644 u123 123),Z3828⟩,⟨(R (R Z806 u76 76) u79 79),Z1760,(R (R u57 Z2929 57) u58 58),Z3971⟩,⟨(R Z1046 u5 5),(R u121 (R u107 Z2093 107) 121),(R Z3235 u64 64),Z4078⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1328,Z2382,Z3613⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),(R Z1574 u27 27),(R u101 Z2732 101),Z3877⟩,⟨Z878,(R u37 (R Z1888 u5 5) 37),(R u124 (R (R Z3102 u122 122) u123 123) 124),Z3994⟩,⟨Z1106,(R Z2166 u122 122),(R Z3314 u120 120),Z4103⟩⟩,⟨⟨Z289,(R u124 (R u91 Z1429 91) 124),Z2488,Z3663⟩,⟨Z659,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u114 Z2786 114),Z3918⟩,⟨(R u114 Z909 114),(R u37 Z1913 37),(R u121 Z3143 121),Z4018⟩,⟨(R u71 Z1167 71),(R u124 Z2263 124),Z3375,Z4131⟩⟩,⟨⟨(R u71 Z362 71),Z1499,(R (R u114 Z2588 114) u122 122),Z3754⟩,⟨Z704,(R u101 (R u65 Z1692 65) 101),(R u56 Z2863 56),(R Z3950 u76 76)⟩,⟨Z971,(R u101 (R u71 Z1988 71) 101),Z3194,Z4054⟩,⟨(R u56 Z1201 56),(R u101 Z2320 101),Z3443,(R u56 Z1201 56)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u121 (R u91 Z1276 91) 121),Z2367,Z3534⟩,⟨Z459,Z1546,(R u114 Z2677 114),Z3833⟩,⟨(R u1 Z830 1),(R Z1814 u67 67),(R u121 Z2942 121),Z3979⟩,⟨Z1056,(R (R Z2138 u44 44) u58 58),(R Z3258 u123 123),Z4083⟩⟩,⟨⟨Z158,(R Z1339 u122 122),(R u107 Z2414 107),Z3617⟩,⟨Z599,Z1581,(R u101 Z2740 101),Z3881⟩,⟨(R u114 Z894 114),(R u101 Z1895 101),(R u57 Z3111 57),Z4001⟩,⟨Z1125,(R u107 Z2197 107),Z3322,Z4109⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u124 Z1438 124),(R u121 (R u114 Z2516 114) 121),Z3675⟩,⟨(R Z678 u30 30),Z1644,(R u114 Z2798 114),Z3935⟩,⟨Z921,(R u101 Z1934 101),Z3155,Z4022⟩,⟨(R u71 Z1174 71),(R u37 Z2281 37),Z3385,Z4139⟩⟩,⟨⟨(R u71 Z370 71),Z1530,(R (R u114 Z2593 114) u122 122),Z3769⟩,⟨(R u7 Z725 7),Z1712,(R (R u56 Z2883 56) u64 64),(R Z3958 u76 76)⟩,⟨(R (R Z996 u28 28) u52 52),Z2011,Z3204,Z4060⟩,⟨Z1213,Z2335,Z3458,Z1213⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z1310 u28 28) u30 30) u58 58),Z2371,Z3568⟩,⟨Z485,Z1553,(R u124 (R u114 Z2688 114) 124),Z3854⟩,⟨(R u65 Z849 65),(R (R Z1842 u44 44) u52 52),(R u57 Z3010 57),Z3984⟩,⟨(R Z1073 u69 69),(R (R Z2143 u44 44) u58 58),(R Z3263 u123 123),(R Z4089 u48 48)⟩⟩,⟨⟨Z179,(R u91 (R u75 Z1373 75) 91),Z2471,Z3632⟩,⟨Z618,(R u91 Z1590 91),Z2753,Z3897⟩,⟨Z901,(R u101 Z1901 101),(R u57 Z3118 57),Z4005⟩,⟨Z1129,(R (R u107 Z2217 107) u123 123),Z3328,Z4115⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R Z1472 u30 30),(R u121 Z2529 121),Z3710⟩,⟨Z689,Z1656,(R u56 Z2808 56),(R Z3941 u76 76)⟩,⟨(R u91 Z945 91),(R u101 Z1939 101),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z4027 u48 48)⟩,⟨Z1187,Z2299,Z3401,Z4160⟩⟩,⟨⟨(R Z410 u11 11),Z1534,Z2613,Z3792⟩,⟨Z764,(R u114 Z1750 114),(R u57 Z2921 57),Z3962⟩,⟨Z1021,(R Z2033 u48 48),(R Z3209 u122 122),Z4066⟩,⟨Z1225,Z2347,Z3508,Z1225⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2462511 ok2462511)
