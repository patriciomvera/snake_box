import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2479316 : Store4 := (node (node (node (node (node (lf 286739) (lf 11879702701) (lf 140202833862815) (lf 3342661)) (node (lf 7674638256168252833928) (lf 35738356162593) (lf 7584161865) (lf 117657945423896)) (node (lf 6375612447) (lf 1679555) (lf 132507192090855) (lf 14362894422)) (node (lf 1324114368627269666) (lf 47834326425623) (lf 141304224686305) (lf 1324114368627269666))) (node (node (lf 1368199) (lf 507926) (lf 1013431976446263456) (lf 3277139)) (node (lf 1243039678521868306) (lf 55530505183301) (lf 7449960491) (lf 123155772080156)) (node (lf 8191210140627843104918) (lf 13758931085) (lf 508967238280806448) (lf 14227767375)) (node (lf 129205167038635) (lf 123709622509721) (lf 3293443) (lf 129205167038635))) (node (node (lf 95118293049477) (lf 106115557073053) (lf 486445941139456068) (lf 3285391)) (node (lf 18143619768329) (lf 8412634141899923931268) (lf 68726792429645) (lf 126455380754476)) (node (lf 88521357631641) (lf 62128917192777) (lf 2072795) (lf 117661971955796)) (node (lf 8707709976289488486540) (lf 14967070875) (lf 3227925) (lf 8707709976289488486540))) (node (node (lf 1433759) (lf 4228341807) (lf 495452590436827174) (lf 14362402902)) (node (lf 981886983952621714) (lf 468418346611146760) (lf 132507057627309) (lf 139650460008506)) (node (lf 1335331) (lf 6107603027) (lf 141304224653501) (lf 138553498501216)) (node (lf 11745452199) (lf 105181121517887267174711324) (lf 3211559) (lf 11745452199)))) (node (node (node (lf 1335429) (lf 132504104607919) (lf 9371954918371161129118) (lf 3342663)) (node (lf 679955) (lf 4362469408) (lf 132506789404873) (lf 131951596797976)) (node (lf 4228112407) (lf 1925327) (lf 132507192058031) (lf 16107724912)) (node (lf 1035923583015338118) (lf 47834259308566) (lf 1157564759124345056) (lf 1035923583015338118))) (node (node (lf 145137145610249) (lf 1531963) (lf 1153045214162190496) (lf 3293533)) (node (lf 5838675991) (lf 1459221260487163973) (lf 62129722712165) (lf 138548935098396)) (node (lf 53328528793625) (lf 647239) (lf 132507191877809) (lf 15033172047)) (node (lf 3288703019) (lf 119311307448473) (lf 3211529) (lf 3288703019))) (node (node (lf 253969) (lf 864795044787617948) (lf 15571132612) (lf 3187075)) (node (lf 972865490711134344) (lf 1468220762757857351) (lf 110016824868412175078228012) (lf 105565599039546)) (node (lf 123708011454623) (lf 101553901283135817486237712) (lf 2089147) (lf 131955623329876)) (node (lf 3288719403) (lf 68725718605909) (lf 3277079) (lf 3288719403))) (node (node (lf 2214731785) (lf 69823216705567) (lf 127558852591782) (lf 16107233392)) (node (lf 414348759850500108) (lf 7969930299079227113608) (lf 139104127393965) (lf 13893107776)) (node (lf 2886000675) (lf 12470404365078758055954) (lf 8523726942) (lf 138553766936676)) (node (lf 8781505959783715651750) (lf 69825498701911) (lf 3244331) (lf 8781505959783715651750)))) (node (node (node (lf 1597587) (lf 106114751766673) (lf 53332690051105) (lf 3260747)) (node (lf 10335994003) (lf 141300197744801) (lf 16175145189) (lf 102265050841116)) (node (lf 10805829787) (lf 6241787981) (lf 9372026984762365821102) (lf 13893173320)) (node (lf 127555161342088) (lf 999917878962077846) (lf 3162371) (lf 127555161342088))) (node (node (lf 110511187370117) (lf 3959767066) (lf 7181492323) (lf 3277151)) (node (lf 87421443301523) (lf 125908377215173) (lf 59930565189677) (lf 13087637548)) (node (lf 35736342732817) (lf 1695943) (lf 8892402629997261095088) (lf 15435874383)) (node (lf 7315267629) (lf 977398781112287384) (lf 3162383) (lf 7315267629))) (node (node (lf 647199) (lf 35738356244527) (lf 61029942616135) (lf 11543830572)) (node (lf 10404369013426501148690) (lf 7896134315035445444742) (lf 139104127639781) (lf 13893058618)) (node (lf 106113677893777) (lf 132505178579089) (lf 8389492828) (lf 125358687682646)) (node (lf 3154468903) (lf 53332555767837) (lf 3277083) (lf 3154468903))) (node (node (lf 5436088337) (lf 106115691405487) (lf 62129454243941) (lf 94568200896536)) (node (lf 103364831715482) (lf 8560262142083443753096) (lf 69826572574827) (lf 125357211287616)) (node (lf 368675) (lf 50583239802948) (lf 140203773386943) (lf 139653412798566)) (node (lf 62126769446959) (lf 69825364418591) (lf 3211569) (lf 62126769446959)))) (node (node (node (lf 13221601413) (lf 16174686353) (lf 53332622835744) (lf 3211601)) (node (lf 696339) (lf 9445602264933595480224) (lf 7449976939) (lf 10469629980)) (node (lf 10671579287) (lf 7315628109) (lf 62129856946225) (lf 126457259802696)) (node (lf 10994736874783114616866) (lf 123709622509781) (lf 3227907) (lf 10994736874783114616866))) (node (node (lf 1207006484530069517) (lf 106115557187757) (lf 7047258211) (lf 3244397)) (node (lf 963857191877664902) (lf 117111747289221) (lf 62129722662957) (lf 116559775957036)) (node (lf 53330676293657) (lf 53331750395977) (lf 811091) (lf 16912449615)) (node (lf 130304812884109) (lf 6241869907) (lf 3293455) (lf 130304812884109))) (node (node (lf 1302673) (lf 4362592287) (lf 495453140528414790) (lf 13422878792)) (node (lf 102814874558611) (lf 468418346611163204) (lf 132507057823949) (lf 125356808634426)) (node (lf 123708011454617) (lf 132506252353681) (lf 8389492828) (lf 139652339056726)) (node (lf 7449468967) (lf 68725718556749) (lf 3178789) (lf 7449468967))) (node (node (lf 10805715085) (lf 140200686117023) (lf 62129454243913) (lf 109961363914776)) (node (lf 1302559) (lf 876623) (lf 69826438324327) (lf 139650862661696)) (node (lf 1368103) (lf 1745092) (lf 141304359002305) (lf 1368103)) (node (lf 62126769446929) (lf 123710025195735) (lf 3350935) (lf 62126769446929))))) (node (node (node (node (lf 17314365458) (lf 106114751783085) (lf 140202699612375) (lf 3211591)) (node (lf 1204243) (lf 4362584112) (lf 132506789404901) (lf 123155503644696)) (node (lf 2080595991) (lf 1794253) (lf 140203907735787) (lf 15033983072)) (node (lf 11745419427) (lf 52232641372183) (lf 141304224686273) (lf 11745419427))) (node (node (lf 1630343) (lf 311318) (lf 1153045214564909216) (lf 3178845)) (node (lf 1237015) (lf 55531042054213) (lf 7181459499) (lf 125354795368476)) (node (lf 1318945) (lf 15906480269) (lf 508967238012370992) (lf 14228774996)) (node (lf 1053944579064430763) (lf 119311441666201) (lf 3326211) (lf 1053944579064430763))) (node (node (lf 112711552966797) (lf 139101174472877) (lf 130307766132933) (lf 3309935)) (node (lf 2214797321) (lf 8412670172895966150788) (lf 68726792429613) (lf 131952938975276)) (node (lf 106113677910173) (lf 53331750363153) (lf 2072763) (lf 123159530176596)) (node (lf 1062952877763674252) (lf 53332555817045) (lf 3326229) (lf 1062952877763674252))) (node (node (lf 1695919) (lf 4228341791) (lf 130857454854342) (lf 15033491552)) (node (lf 1286173) (lf 119310502125765) (lf 139104127590605) (lf 13087801408)) (node (lf 319523) (lf 5704933395) (lf 140754468831420) (lf 139653010145376)) (node (lf 16040452267) (lf 1826911) (lf 3227943) (lf 16040452267)))) (node (node (node (lf 1597573) (lf 12953460909) (lf 9371950412022486253726) (lf 3162443)) (node (lf 1812127763) (lf 12953575613) (lf 16175145191) (lf 138548666662936)) (node (lf 6375596055) (lf 1053962173398220994) (lf 140203907735727) (lf 16913031292)) (node (lf 1368201) (lf 51682885550102) (lf 1157564759124345024) (lf 1368201))) (node (node (lf 145140366835721) (lf 34088820228122) (lf 6913040483) (lf 3342685)) (node (lf 5838659603) (lf 1459221260487196741) (lf 68727060930667) (lf 139648446742556)) (node (lf 53330676293663) (lf 778319) (lf 132506789224625) (lf 15034081376)) (node (lf 59926672416811) (lf 123709622395033) (lf 3178765) (lf 59926672416811))) (node (node (lf 385041) (lf 1135012671898730652) (lf 15839568068) (lf 3219847)) (node (lf 1269787) (lf 1468229558850879559) (lf 132507057873125) (lf 13087752250)) (node (lf 88521223381137) (lf 101553901350691461298487312) (lf 1925307) (lf 138552693194836)) (node (lf 3288719399) (lf 68725718605853) (lf 3326231) (lf 3288719399))) (node (node (lf 3288473609) (lf 8523341871) (lf 1071984270166769830) (lf 16912539772)) (node (lf 88521223397517) (lf 8560226109437932765320) (lf 9298240007368015970476) (lf 116561118134336)) (node (lf 6644097059) (lf 1744981) (lf 8523726910) (lf 139653278580836)) (node (lf 1450033) (lf 53332690001951) (lf 3309867) (lf 1450033)))) (node (node (node (lf 1597603) (lf 132504104607917) (lf 53332555735073) (lf 3293515)) (node (lf 204819) (lf 12953559217) (lf 15638241481) (lf 105563585773596)) (node (lf 10805829783) (lf 7315529805) (lf 9372022478413690945710) (lf 117661166649416)) (node (lf 1400875) (lf 122060287959190) (lf 3187075) (lf 1400875))) (node (node (lf 13490069641) (lf 34088820228122) (lf 6913024035) (lf 3318163)) (node (lf 118207768879251) (lf 117111478853765) (lf 68726792478765) (lf 109962706092076)) (node (lf 53330676293661) (lf 1827023) (lf 9445818464107209818288) (lf 15436734566)) (node (lf 97318390292621) (lf 1008925627905540248) (lf 3211535) (lf 97318390292621))) (node (node (lf 647215) (lf 35738356244511) (lf 61029808365639) (lf 12483354682)) (node (lf 87421711769747) (lf 8486430125394151096454) (lf 130307900350637) (lf 116560715481146)) (node (lf 123705863938193) (lf 132506252353737) (lf 1024108) (lf 126458199326806)) (node (lf 4228243499) (lf 68725987057741) (lf 3326235) (lf 4228243499))) (node (node (lf 5436219409) (lf 106115691405471) (lf 7047274597) (lf 102264782405656)) (node (lf 846764701413228684) (lf 647245) (lf 69826572574823) (lf 126456722931776)) (node (lf 827427) (lf 14497259716) (lf 1153061708313116862) (lf 138554572243056)) (node (lf 35737416605713) (lf 105784551419033653416149022) (lf 3244337) (lf 35737416605713)))) (node (node (node (lf 107761535877253) (lf 132504104607889) (lf 53332488618016) (lf 3244369)) (node (lf 237593) (lf 1614019) (lf 7315742819) (lf 13892812828)) (node (lf 12819095707) (lf 14027432133) (lf 62129722499121) (lf 131954818023496)) (node (lf 102816082665643) (lf 119311441764553) (lf 3252619) (lf 102816082665643))) (node (node (lf 1207006484530167821) (lf 106115557187741) (lf 7315693667) (lf 3309933)) (node (lf 1253401) (lf 125907840311429) (lf 68727060930637) (lf 117659287601196)) (node (lf 53330676293649) (lf 62127843418185) (lf 802898) (lf 16913129596)) (node (lf 846773498580123788) (lf 6241869851) (lf 3326223) (lf 846773498580123788))) (node (node (lf 1433745) (lf 8523358271) (lf 495453140528414758) (lf 1105999)) (node (lf 120407060603027) (lf 360328107062231048) (lf 132507057823917) (lf 126456320278586)) (node (lf 123708011454609) (lf 8265082710607389065360) (lf 17249050861) (lf 125359358771296)) (node (lf 7449600047) (lf 68725718556701) (lf 3227941) (lf 7449600047))) (node (node (lf 14026940557) (lf 140200551866543) (lf 7047274569) (lf 10201194520)) (node (lf 2214846491) (lf 876635) (lf 110620845065368920025317422) (lf 13423370312)) (node (lf 3154436131) (lf 14497259716) (lf 141304358904033) (lf 3154436131)) (node (lf 11215908654132681342992) (lf 140202833862875) (lf 3178821) (lf 11215908654132681342992))))) (node (node (node (node (lf 1106053) (lf 132503030849709) (lf 140202699579551) (lf 3227975)) (node (lf 188435) (lf 4362584096) (lf 128108608659657) (lf 125354526933016)) (node (lf 4228112411) (lf 1925325) (lf 132507192090799) (lf 15302418532)) (node (lf 15503515811) (lf 51682885648454) (lf 141304224555201) (lf 15503515811))) (node (node (lf 1122313) (lf 1581209) (lf 1153045214564843680) (lf 3244381)) (node (lf 1677910035) (lf 55531042086981) (lf 16040960235) (lf 126454307012636)) (node (lf 35736342749213) (lf 1695823) (lf 508966138500743216) (lf 14362001487)) (node (lf 1053944579064422562) (lf 123709622493385) (lf 3350935) (lf 1053944579064422562))) (node (node (lf 918820095555379332) (lf 139101174472861) (lf 129757943210180) (lf 3342703)) (node (lf 17593863946248) (lf 1630279) (lf 68726792233005) (lf 138550008840236)) (node (lf 123705863954589) (lf 62127843385361) (lf 2089195) (lf 125358553464916)) (node (lf 1062952877965025420) (lf 68725987057755) (lf 3211543) (lf 1062952877965025420))) (node (node (lf 927837191354318982) (lf 8523341883) (lf 130857454854310) (lf 15301927012)) (node (lf 6241361947) (lf 128107668906183) (lf 139104127590573) (lf 109964048269376)) (node (lf 352291) (lf 6107619411) (lf 2089087) (lf 126459138850916)) (node (lf 12819226791) (lf 53332690034775) (lf 3309863) (lf 12819226791)))) (node (node (node (lf 1204359) (lf 11879686289) (lf 1843297) (lf 3195211)) (node (lf 5570224147) (lf 12953575585) (lf 15638257865) (lf 139648178307096)) (node (lf 6375858207) (lf 1679437) (lf 140203773485287) (lf 17047249022)) (node (lf 1908913) (lf 122609976533143) (lf 1157564759124213952) (lf 1908913))) (node (node (lf 84122371432581) (lf 4161232938) (lf 7181475939) (lf 3211615)) (node (lf 5838725143) (lf 117111747322053) (lf 62129722712109) (lf 102266124582956)) (node (lf 35736342732825) (lf 909391) (lf 9445818464107210014928) (lf 15301640271)) (node (lf 7315234859) (lf 1008925627905638600) (lf 3195149) (lf 7315234859))) (node (node (lf 647185) (lf 1564735) (lf 129757943210180) (lf 10201653272)) (node (lf 50031738707987) (lf 1468229559387799623) (lf 139104396091627) (lf 109963645616186)) (node (lf 106113677893785) (lf 101553901350691461298454544) (lf 1794235) (lf 139652204838996)) (node (lf 4228259887) (lf 53332555767885) (lf 3195163) (lf 4228259887))) (node (node (lf 5435957257) (lf 8523341855) (lf 130857387475110) (lf 17046757502)) (node (lf 846764701413228684) (lf 8560262138234951729288) (lf 1957999) (lf 117660629778496)) (node (lf 11476983971) (lf 6241820755) (lf 8523595838) (lf 131956831289446)) (node (lf 35737416622125) (lf 69825498701855) (lf 3326251) (lf 35737416622125)))) (node (node (node (lf 873787397950718084) (lf 132503030833297) (lf 53332622934096) (lf 3342667)) (node (lf 5704458259) (lf 12953559201) (lf 16175145161) (lf 13087506460)) (node (lf 12819112095) (lf 5436448781) (lf 1974385) (lf 123158724870216)) (node (lf 32438613270563) (lf 118761685827734) (lf 3195139) (lf 32438613270563))) (node (node (lf 13490135177) (lf 105015911211163) (lf 13060772241828668530722) (lf 3342687)) (node (lf 118208171548823) (lf 125907571875973) (lf 68727060930661) (lf 11543371820)) (node (lf 35736342700049) (lf 1958095) (lf 9445818464106941382832) (lf 16107044943)) (node (lf 130303739125901) (lf 1794139) (lf 3244303) (lf 130303739125901))) (node (node (lf 1216014783430770704) (lf 69823350956091) (lf 61029808365607) (lf 12886007872)) (node (lf 102815008792731) (lf 8486466157489704943750) (lf 139104127639725) (lf 117660227125306)) (node (lf 123708011454621) (lf 123709085524113) (lf 1024092) (lf 131955757547606)) (node (lf 7449468971) (lf 53332555702301) (lf 3178785) (lf 7449468971))) (node (node (lf 2951695242168969035784) (lf 140200686117051) (lf 57731273498697) (lf 105563317338136)) (node (lf 103364630364300) (lf 745549) (lf 62129856897071) (lf 131954281152576)) (node (lf 827437) (lf 1769685) (lf 141304359002353) (lf 139654083887216)) (node (lf 62126769446957) (lf 105785658228184424664121374) (lf 3326257) (lf 62126769446957)))) (node (node (node (lf 1122439) (lf 4228177943) (lf 123710025113761) (lf 3342673)) (node (lf 696345) (lf 1630403) (lf 7315742763) (lf 116558702215196)) (node (lf 14966579355) (lf 15906513101) (lf 508967238281003088) (lf 138551887888456)) (node (lf 129204361732267) (lf 119311441764505) (lf 3260675) (lf 129204361732267))) (node (node (lf 95118293082253) (lf 103916399599773) (lf 6778806341) (lf 3211631)) (node (lf 2214797335) (lf 125908377182341) (lf 68727060930605) (lf 123156845821996)) (node (lf 87045020344130017658339344) (lf 62128917192781) (lf 2089213) (lf 17046683727)) (node (lf 1062952877965025450) (lf 6376087579) (lf 3178773) (lf 1062952877965025450))) (node (node (lf 1302663) (lf 69823350956079) (lf 468430992672604198) (lf 1695879)) (node (lf 120409073885339) (lf 468414498119122952) (lf 139104396091597) (lf 131953878499386)) (node (lf 7084274890716363292816) (lf 8855378520966094717072) (lf 17249050813) (lf 126458870415456)) (node (lf 12819243183) (lf 68725718491165) (lf 3309861) (lf 12819243183))) (node (node (lf 14026940553) (lf 140200551866527) (lf 7584161893) (lf 13892780056)) (node (lf 2214846487) (lf 1486246157188972620) (lf 110621361578709332567638062) (lf 1597519)) (node (lf 6912532515) (lf 1761367) (lf 141304358904001) (lf 6912532515)) (node (lf 11216124835161333678124) (lf 140202833862871) (lf 3195205) (lf 11216124835161333678124))))) (node (node (node (node (lf 1204357) (lf 16174686383) (lf 8265145767599913156766) (lf 3260743)) (node (lf 221203) (lf 35738289045536) (lf 15638257893) (lf 126454038577176)) (node (lf 6375596059) (lf 1794255) (lf 140203907735783) (lf 15436636262)) (node (lf 15503581351) (lf 51682885648406) (lf 141303419248833) (lf 15503581351))) (node (node (lf 40133852274697) (lf 1573016) (lf 9445746397715736690848) (lf 3277149)) (node (lf 2080579607) (lf 1459221259950293061) (lf 1941613) (lf 131951865233436)) (node (lf 35736342749209) (lf 663631) (lf 132507192107217) (lf 14362992726)) (node (lf 1417261) (lf 123709622493337) (lf 3178761) (lf 1417261))) (node (node (lf 918828891648401540) (lf 139100905906333) (lf 15839592677) (lf 3252619)) (node (lf 14563942553) (lf 56630687899719) (lf 110016382146554406048989228) (lf 139649520484396)) (node (lf 123705863954585) (lf 62128917192721) (lf 2089179) (lf 126458065109076)) (node (lf 1433647) (lf 53332555816989) (lf 3227927) (lf 1433647))) (node (node (lf 1187857) (lf 69823216705583) (lf 1071984270166769830) (lf 15436144742)) (node (lf 6241394717) (lf 8560262142083443769540) (lf 130307497500845) (lf 12885549120)) (node (lf 811043) (lf 5839151123) (lf 69826438225983) (lf 131956697071716)) (node (lf 16040452263) (lf 69825498701915) (lf 3326247) (lf 16040452263)))) (node (node (node (lf 1335431) (lf 16174686381) (lf 53332690051153) (lf 3244363)) (node (lf 10403111059) (lf 17248559295) (lf 132506789388489) (lf 94568469331996)) (node (lf 3468267126628559306774) (lf 5436448837) (lf 140203773452463) (lf 13422420040)) (node (lf 1908873) (lf 122060287959238) (lf 1157564758318907584) (lf 1908873))) (node (node (lf 10268778629) (lf 4161232922) (lf 6778806307) (lf 3244383)) (node (lf 10256777031044749778962) (lf 125907840344261) (lf 68726792478821) (lf 105564659515436)) (node (lf 53328528777241) (lf 1712335) (lf 9445818464107210014896) (lf 15302516836)) (node (lf 3288702989) (lf 1008925627905638552) (lf 3244301) (lf 3288702989))) (node (node (lf 385055) (lf 4362592315) (lf 1892455) (lf 10470088732)) (node (lf 10404368998033204142098) (lf 127008023060679) (lf 132507057873069) (lf 12482895930)) (node (lf 123705863938201) (lf 132506252353741) (lf 2072701) (lf 123159664394326)) (node (lf 7449485359) (lf 68725987057749) (lf 3244315) (lf 7449485359))) (node (node (lf 3288604689) (lf 96114251527134608856825886) (lf 1908841) (lf 85772107743256)) (node (lf 87971467575436) (lf 8560262142083443769480) (lf 62129856929895) (lf 123158187999296)) (node (lf 11409866915) (lf 5704933445) (lf 69826371108926) (lf 138553901154406)) (node (lf 62125695688749) (lf 69825364451415) (lf 3178801) (lf 62125695688749)))) (node (node (node (lf 13221568645) (lf 16174817457) (lf 53332622934048) (lf 3178833)) (node (lf 237587) (lf 17248559265) (lf 1925227) (lf 109961632350236)) (node (lf 14966595743) (lf 6241755205) (lf 62129856946257) (lf 125357748158536)) (node (lf 58827831877675) (lf 122060220711062) (lf 3219847) (lf 58827831877675))) (node (node (lf 7379382255801213173892) (lf 855787295844155546) (lf 1876069) (lf 3342691)) (node (lf 711652314142883974) (lf 125908377247941) (lf 62129722662989) (lf 13892943916)) (node (lf 53328528744465) (lf 1712209) (lf 9445818463007429755056) (lf 16107823216)) (node (lf 130304007577741) (lf 6376104027) (lf 3260687) (lf 130304007577741))) (node (node (lf 1187975) (lf 4362592303) (lf 61029808136231) (lf 1597575)) (node (lf 120407194837147) (lf 1646665) (lf 139104396091621) (lf 123157785346106)) (node (lf 123705863905425) (lf 132505178546321) (lf 8389492828) (lf 138552827412566)) (node (lf 4228243495) (lf 68725987057693) (lf 3277089) (lf 4228243495))) (node (node (lf 9731940489) (lf 140200686117039) (lf 7584161895) (lf 13087473688)) (node (lf 103364831715468) (lf 745551) (lf 69826572574767) (lf 138551351017536)) (node (lf 160535408902178) (lf 14497259716) (lf 141304359002337) (lf 139654889193596)) (node (lf 62125695672337) (lf 105785658223678075989245982) (lf 3277119) (lf 62125695672337)))) (node (node (node (lf 1237127) (lf 507942) (lf 1153045214564909264) (lf 3227987)) (node (lf 696349) (lf 1613893) (lf 7449960547) (lf 117658213859356)) (node (lf 14966841503) (lf 15906480325) (lf 508967238281003056) (lf 139651399532616)) (node (lf 102815948431523) (lf 123709622509769) (lf 3285391) (lf 102815948431523))) (node (node (lf 112710479126669) (lf 139100906021021) (lf 7315693637) (lf 3244399)) (node (lf 1677910025) (lf 7822338331541218279556) (lf 62129722466349) (lf 125355869110316)) (node (lf 87046200935750735069642768) (lf 53331750395921) (lf 2072811) (lf 17047347326)) (node (lf 1062946280693907596) (lf 423388948615282714) (lf 3195157) (lf 1062946280693907596))) (node (node (lf 1433735) (lf 69823350956063) (lf 495453140528185382) (lf 14228185172)) (node (lf 981871590655615122) (lf 468418346611163144) (lf 139104396091565) (lf 138550948364346)) (node (lf 8265006124671624741008) (lf 5839167571) (lf 16980484285) (lf 131956428636256)) (node (lf 16040468655) (lf 105180088500219139439820828) (lf 3326245) (lf 16040468655))) (node (node (lf 11879587985) (lf 1581121) (lf 7047258185) (lf 116558433779736)) (node (lf 4228128799) (lf 1695949) (lf 110621361574202983892762670) (lf 14228676692)) (node (lf 6912598055) (lf 52232641470487) (lf 141304358772929) (lf 6912598055)) (node (lf 11216124826914795126800) (lf 123710025162911) (lf 3227973) (lf 11216124826914795126800))))))
set_option maxRecDepth 524288 in
private def p2479316 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x129c0df427b8caa1ba411e827b02960504032819b046e03ac0dd427b8caa1ba437185a50fce010c11e827b0fce21de0da8841846e037443b47e7847a03cc3f381ba84f708f40e2803d047a07140de80410336067c032801501aa02c4048411584f6093407181150d9217b62aa83c906b9166e1e78554822b077432a86e90dc6045422ac20d00c9045611e8115023603cc021884086bb0884116822f02ca022c081827d819e000c2cd85ce84f7155412686e7034e0f241ec827b06ba1b2213dc3cf0fe61bbc13d824d0caa1ba42a7821f04421694051827d0df2162c2b6856b07c617b422a460d85fa13ec306864b0c7917b61d583530841115622a83a10725115627681790caa1ba437186ed05a20d7c29d84550de6122c233435d86ba087a2d2c23d10bd09ee13d8554846b08f40798235037509ee12686e7034e0f3c1e483d9043e0d7413d86c886bb08b42a9816503a212740cc82fd0b4a17b213dc23d0fe61bbc12686550dd21b8c1ae83e3023e15b437c827b10be01921aec23d084610941d5885f01e203dc06e8235008606f418584cf06b9222604e82250ce117562ea8054827b015409e85d58b6219242ea488789b61132442c333065e109a2fbc179043d09be13785f700a916de32085b69107138429942c385360b0a440c24d053121fe24485070a6921f6091829890f700cc040487986be0dc243bc54b061521d60ba868490e71244438c4cb088d21be1af83888987130c25e876690db0d04292486b844a1a0a434c0a307c60e4a433c19f037521960cf816e90c70364078486186ca0f941c2485f807a052c07b485d8c92164400145ff8c8e17fa42dc1cb043d21660e5851e90af141c231485587ae1552429c61505f921461278836909f0e6c1ba484d874a0dea425c34305bd212612786e0886310c42198796908f029c0528596908b0d04170484387c60e5a420c54b107f153418548378152088240ec2c708b91f7e108820300c91e260fd878900a9156e08c855b0a7a1cfc386855d0e9a1f7c15b844a823314f439f870d0aba1d343ef8119107a1daa08cc53d106e1a3439f870d0fbe150c37081190a7a1c3439f87df09d220722d9c5b300a920f615b8378907710ac22c48378a7a20dc41cc2250df120de29e85430dc2209c29e870d0e7e1f7c2ae874d10720adc3b5831f0a861b8441b868d0233026c0ba8118906f14f439f870d0aba1d343ef8839056e1dac18f85630246089441b86f90ec604cc3558247103920e629e855d06f21d3241bc3a708520c6c1b94835823a0382419c193045920c62748818905f093c10f482d82660a22415c321089520a624184468c1f0d0420d455f8c1e0bf208cc6c70abe1aaa047c08f0231209e1278284904b09142b1482183ea0a2240ec1750d8d157e12388248abb14f42ae809f0d5515762af855d0ab6150c29e86e10e1a1cfc3ef881d10421b1c412c04301ea070c06581930461207641286f9013a1a340a6881c904b09fc2c7809d0d1a053c40ec0f70642010c22586c70ef705d43b5455f8a8614f4370870d0e7e1f7c04f809d0d561a3440e86f90abe158c12386c710421dec3ba4823849e0a0a410c1750ed6207e24884468abf14f4386873f0fbe13742af832309d21dd407b86c703ea048c144481d848a05342b1832301ed206e10b85368c4f13a42b146118c4e167e17e859f0c21206602181c4902f0ab41cd837282db07840b681a4823304640704815856a1122409c487088d1eae0a387aa90230b3c2428468901f12f42a945f78b6e19042fb480d896a154a405c07f00c916f600180a10b2219242de4809856212142244807857a1122402c0b507250fe61fc838e8c17096c141421b840e0192104c21b041201922c9c5930c160bf2401c1f910030d1c29247ff85aa123416847fd80d601a4143449f8932127c22047fb823a0f0420447f986be0e1a3fbc2dd00da0b623fac50b040e14d23f9c14d029e1bba3f8c26504411f9e0cd87e68fdf13cc28e47ed8c1a0bf23f5c24f045d1fa624686f284fb09ec13e80648fcf035403247e58a8615243bb45a58b4a18523e3c2710f8d1f8e1f4856c8fc3080403247df8a7e150418547dd86a60eac21447db8a7a1aaa3ecc3cf08351f5e26b84468fab083c3e9c4df0a6d1f4603582888f9f107c214811702b9181e32086068f9b0b3c1ca47cb8986154a0c1c18303211f2600a829b053a0bb23e3c27300c91f160ee811500c91f0e0ac80c88b9b171432585cc8f831f04105820f0de91f0635782170d851efe24981908dff1bfc00a47bd856211123ddc65f0e460192365c6cb0ca600523dcc2170a5d1ede11286f08f6b085c29a40df823a037a3d9c2650ad91ec627a84ef0f5f015417e85b30c9618323d6c48708c902de08c808f016d1eae0ab80648f5300f40e247a78c1216ee02a85a50b751e960b681888f47116c0bc81908a4f149c21247a182720a123cfc13305091e76001859b8b3616623cdc1eb03211e660ba87168f2f000c17e85990c8e183a3cac4a70aa51e4e1ac82190a691e4600185a50b451e3e107852e8f1b01bc3c5c05503fe1e262d886490bdd165e02a85b30b2b165c2ca80028f0f05fc27a845a8f0b02b412c82208f070cf41ea841a8f030f1c1f284168eff0ac41b9477d8efa1d9423b87668efb11f4239876c8ef7093c3bcc1f50505) (ReplayFast.packedGroup 6 0xa62479c3e90ad123c6220853906e11ec6117808b0ba708b4117849d019e174c429433d8a4a147c1a3833d0f61098e13287e284c3098c13085a087b70f6c2aa48ef8e521eba3d4c2110f5123b607e810b082d03ee12980fb050923ae1db856c81f703ec11748e989fe148a473c42d0881234605388d091cb14e422e48e38abe10bc3ce48e18426045231dc2650ad5131e26382fd0c7504d609a828891bf13c42b546118c220f7a46ec103045d236e1ec88d98976154246bc3270656105246ac327065a1472469c72d0f5d14a614c85290411006e020801a824f049c14248d184c60882467c73b0026002c008865e8df71c8c37d488b8a8214fc33e800b1115233629f85411129232e29f8541112f231c44b48c989be13a446248c789ae138c462c7370026002c0088014912f1d9c39784dd0026002c44b46778cee1aba461c13905112306136826b0b65222e33e853f0a82222a45fc8bf0eea16043b148bf8aee15d43af48bd864e0cb429148bb864e0cac20c48b98b2a178245bc12704a60a121dfc36107860f9c1df48a78216229a45ac0ff020215b2459c32d065615a2458c3ed114d22be13384f70ad522b62768464915712dc2af48a989e615a2453c2690ad91bee00586fa912b1ba444a483f801620fa452c25d04be1682451c3430672223a450c2c505b1227e279856a913b168430282ca9083002c420489b8486226626f8562911f0f9c1f687ae8fff1c8c121888f0ffd223635b86c309ba002c4464897802218ca44ac0130022002c32546778a82158c27484d50dd2223c009867690ef1b44447887691270cf43d74891894217ae00185eb0331223e2b1853f0a8213a4005488d8022004c31045cd8116033c2e680ae9117004c008865c90ef158c29f854109d2210600980110d9520fe00980110c811ffe2b1853f0a8213a437dc0130df518c631883f28fdb0ef413e47a78b9e033a3d2c3290f4e0b32386c449088e0c7c15f470b8e52165a384c1f109561eba0c5c1790446028c0c580c88e0f15b414282830aaa04041db83f300de16ec31a45f98bf2165a382c54b00251c0e2a580108dfb0c7c1bc42038472080c10886fc8e030f9c1f488530b3e16d43c886ff885e14ea37ec7c700ca035411b46fb8022193a371c29b06f11ac600c80448d2b21743ce85d90abe13040bb46778022192a00ac6690029198e33186b08cbf19ac34a465d8c9a19da325c6550c95193e32f86fe8c93198432446478cce191a320c64f0c8118ce33286328c5319b431446218ca2188230fc6590c3d195e19887a48617197418545f98cb617e214ec0230539078601081e085ab0cc416a42d186620b42169c33105a50b3619482cc85970ca416542c986520b22185c6570615004e009830a8017002c185401180220c2a00ac70900291ac638180148d2b1c2c00a46778cee0052325c6e30029192638080148c8f1c1c00a46418d2a0052319c705002918a638680148c431ac400a461f8df600522fcc6fd00290a7614e801486030c0400a429b853600522fac5f90be9179e2fc85e68bbf17e42ef45d38bf2174a2e5c5f90b95170e2fc85c285fb18cc17e40558c660152001c6330005184e31986288b3b19042ce43698c8e0da22f1c6470bc5176e32385da8b8f191c2e345c18c8e1702302c6470c0917f632587ec8b7f192c2fe45b98c9616fa2d6c64b0b5916c632485b086d3187c1b445b58c420da217ec61305f901562dc80548b6316c402a45a18b6a0152001c5a1000516762ce80028c1b0cb430647fb890e11123d2c29d0ffd13f619684fc86930c9c1a444fb865a13ea27fc32d09fd0fde19583f687e70cac1f943f586560fd21a5c32706950d36193834c857f0a6c15f4037803a00da1adc32f06b502e600f80b883c307843d2418980420622204c33308110b0614d82c08a230cd4288440b8666102a203c333080d0b5614e82d485a30a741684513866a144a169c29d05a51fce19987fa816f007c05b461587fa108a08ac09f022a18543f0c09d0cdd1f1616784628bdb0d7c05483868b6f17242d2c5b700a9045608a861506bb027433e427b8152088a11ac4870891045611a85a50c2a1f1408a8241053215fc071835d04f609942f6427b8c2a09ea3eec18703d11f1612680e30bda09ea11ac1150c2a08d22d2c59b0aaa1ca42d2427b813a19ca11ac23504f6027433b4235846a1f1a1aec73d06ba1b8231bc3cf0aa11856112811489470a8c16c407f80fe1f1221ac20d0fc109ee13d84a3086908d601e82348b23000c0bb85910c9217622d2c3d9079202641b6853b0aa6059c24d8796822b04542d1c09f0d25045608a82268b330ff41a9839f083d128e11e804310ed09ee11e81bd1032068441f411581c6045413d84a30d9114a620084250a5215ca251c6e706bb15541b6835d0a7509ee37186e90caa09ec251843500fe05043f044a3847a010c0d98840886b08f407b4205842a0814032435d8132059c00185990c8e173c2d185f90c2a0f241ec835d05fa098c25180cf046109ee373827b0d92169437a8555101a0f241ec809906da14ec2a98167086212ac00184350b4617e431b45a58b361fcc37780e30dce1b8c1b585550bda16941e483d904ca02641b6804300821be42bd853b0aa61f7421d8431094e0afc37886f30fcf120c22645a581de032c11885530326)) (q (ReplayFast.packedGroup 6 0x2586112867c911b093c4a24307860e0c244b0888d12cb05d444b4963814a088a4b0c7950e75257e2bc857290d3093414148658e8a0274342470590d215b222ac0990b2910d642e85a683bb0614432407f833e153411e807f0e0a08dc02180d5001e10d4433407f801e257c4b0807f03ba258c08d845492c708f4079495f8a9a257a4b0c54d047a219c4afc0430e09257607880f500f2011a4adc265043d145e28b84f70836105409b888e92b30f9c2b48517082909c6138823692af14d418e852e835b08c40d6855292ab085c14c45038afa140c2b94953808207124a8c56d03b615a24a7c19b0375253626c84cb119d17562ea813e915b05e4456494b89c2133c467494981ba03d24a3c027109525162a485450a8e2102487c331066a119a380c32b0e0122f60fc890e867b22f419e424b9176092a294c5870a51228e19588a2921b0cb44864893864e224a447c32b111d220e19588829277120c49a49398e7a1eba463c4e112711ea612087a8911b231c44648c9891224ea3f3c4d70fcd231e26a88c889a31344463489b8b06226a420c6d11081146e2a5851a8d630c8435846578046195a16ac02305a90b4e01182d2928708f407b80f100820364314494185060a24128813b0b41240e39f800b120524fe099860e927b083c29849038e7e004c008862891ff11e416388e28a4301c4037852091c723fc1c4488387d20f9c44148a58926111241fc48708d11ffe3ff86b885a3008c168481d830a119223ac47508562072415c4391235202e1a182e08fe70a843cb47d78fe60e5a3e9c3d70ab11f460b8879c8f9f13b4233465384ca227a30ec8c10b660fb42b6428182760a0411681650392165a172c46505ca11b230dc3a906f5186604f809b0cfd17c634d883e8bdf096c2b641118222202a235c48d059e11aa28dc5430a9a233a258c33106660e5a191c323105510e62578552885f16d429d43cb868210521e3c42d11c504b609686c901360894339434d8796155219cc2250d9104b619c812d01360c4c339424b839a106c20b8073021a1682096c6cd02e604b412586cf06990dde2f185a0869b12c41448283024a04c412b85a08497027c369817308fe025c04d85950ce6092c039806b05c20b7c14f82c70daa0e741bb424b849611fc1a581730d9e16cc12c8285024a04c41a584b10b410d2e0e781cb08b504b60b986cf025a025c04d80030b3a1e742ca85e50b920d2c14281250262216c2d9434b8db607340c081cd0ca61b3c12d825904461b842d080af03f20df436e82d1069504b641686d7051204b4339809f0da60e9c1ba4339813e1b4a125c42f04960ce4366847f012e026c21e85950b520b8401481310fa10d2e2458856867310ac36d848d06721b7c1a586d702660a1412d894086970d3436e835306950d36125842b085a11f428d863f013610ec339851d0a4a00d40e781eb09fe240c0c8434b86721b7c2f881750d59092e21c809f01361b4c339824b0d9a0c4e1d4837484970ce436f809f0da6026c339851b0c360c4c21d863f085a10ac3678341068a1b5c1d3837b04960a0c28f88a503b613fa189c6dd08561b6c18986cd091210bc13f80e3013e1b4c1a581330512025c039879d050a17cc0e681fe86971b3436b83a5066e1b7436886530dae0d342c0806708521f5c3e78147049208143e94313866e0c4a19cc43b0aa50c4e21586db02ea10f421d86ad0672122c36b85f10aa61b7a125c337053e0ce436b847f05ae09fc071843703d601cc1e381c703e207b436e86ad0bde0d2c1868313058211040048019085624f436d824b091617c62c087d48bdf18641dec1730779146e21784b1812e1e721e3c29f06721b3c1e38125096217bc28d82850aa6097c4a086de8bdf01cc1a5861d0bea07fa258c29f00e611fc19d8313088207fc04b81670b2a17c21e3c073053e11fc2d885b30bde0f1c0ff43d582e61e720ffc17503fd0f1e28d844102ce0ef604b8594867311fc3678133105a0a140e683c70c1e106c20b8339068604342d9893f05f605d41de43c788fe20b40998285039a1b3c1eb83c707aa1b7c2588341068624fc12f89418a7a1b82258c1cd08320b84086806b0f5e16c447385ef095212c249fc7af0b62239c2f784b1896207fa49ec1c50376133c0d2493782a224da49dc5010f8924e61078818926f050c032493589b6111a499c48310ad24c64948555078a0f4c48b406d80da01a420c492f892a14d2175c03305d524b60b889149257095c12c85bb0b6217bc2aa83c507a6243c42981ff125312cc2a9492780b600da384c1f909761c22492c0a701fe0312491c2c70715248631683f4923f0edc3084095812a16522fbc5f708d124761e2855491b30f4c46c491b8aaa24662a98319078a157a48bc283051223f412b813b0f5d24562d980930b29244e14f8378922312ac2a9490f8e12154a486c4f709e21eba485c34108f21fba238c47109e620ea484c3410831241e0fc8288920b0d7c1c2490382f2240612d821e915712a445548ff8a721162449c3471125077e29b852d03be144a43bc8770d591f5e3688563099a13742a088408b5b12443eb43bd8b5a17f41de803901d123f612c821b82560a1210cc219043523ee12d822091070b24302855e86a30d941b38796842b08541a8888291f30ac422448f787fa0e3a47ac2130482) (ReplayFast.packedGroup 6 0x1e6c24a84550ef21cd24dec37d0176096c142812b013223ec05781710b2a17123cdc25b12020a0c0bc879a8d6b1abc35a82811377150c35649b980ca26de100894e88ab097c14181ed03e616cc0b88454936b0fa41e545ef87d217ba19fc89309f61834322833f0b7526ce38282209363096c2aa8411882217ba4d7c90d0ad50d8e1af8363015d10d621a80289133091c44c49a7816a0e423e7c21f11ba1f3c2b74031879e269a00dc031003525be095896e935b14fc2a089ab8e5e0de24d4c0190581269e2a186f69313105c4c48414934b02cc4be49a381ba03c24d0c0710ba9265603789948faf1f5c048499f82c616f200dc2b50035261e4c68740900b20144c3499d806a0ac424982ec93371c9414086d49333002c15f49978b820282076c0d501d91e0619787810f5d0b9e158848f05cd265603984189327166c37b499186ce02141c4498f82c61172385c1630e1526362cd875692d305044b4441188220a124c5c951082e105445a898980e204f24c3c69d10aa1d2a076c14101d9261603485d493070b1c34b498183e60a224bfc28502661ec434e425f84be086a46ec3e912092276194889c900b027c3d8c59b0d511e4e46e87b083cb0e841fe8507091615ec32b87930ae60794402806492fb0364048497b85ba1fdc01449718d8a0904354414b8016004c4b8402d805a052c0644979872e1504204478f89161e3a408c18700c90cc624383a3059e00d440887cd05da0614059833092ef0e741ba49718022197219ac257066925a60a5806492c3002c00880130c6524f62a3872e926f093427683e30ae51f3e0bc82c50f9d241e05d82268caf141c245846488db11b432b8464910b120416c48698a1a11b23efc37505c60de23e3c7c70ece11fc38d47cb862e0b623e3c48108fa1c5a3d5c5470e7f1cbc224407981e203d4089807902bd1cee1cf84268c93002c00880130c911cce008800b0026198a397c2bd056e0c2c395c01100260a6a393c0110026002c3234723856e139c226461f8026187a388c09b0d491c0e00f802307291ba614f82e08da3141c23246b788360edc1fb469b8aba01fe1ba874c80c7018c03f411180c6044233ec063126d086603182188a53018c294400b80c6002a008c063002118f603187028963018c3ef420380c6080a009c0630025081603182048413018c104447980c61eaa1aec0630f8d01960318064866b07c4141433387361dfa198c2b505350cbe20b831108310c9612a82848613096c3d042ff88f20b1c05488e2834b04e4410406380c60bfc0d2851b0da104d60fc8134860f04ec48341a5834a1ba4183824f050607e40f8893c834b018c18481a50da10c26031873b06620ccc31e82250cfa20dc11089690e4d069617f851a80c70d7443486e9034a018c4b041a5865e1f2c39f4063866a1cac18388690dd20c940318309045224442aa855307a60f1425384bd10a61adc1058241037a06940b0845f81261e421aec3350e56215434d433586ba1c8c197873f10d21ba42bf83350cfa0e9c4424335865e1cfc19983350ae6093441b82210e4e028c258432f865e0d74391432f86ea1cbc18385150aca153c197858907320e94393871108be25c4399497384160452397c9730e5d25d625a8636865f0cbc1aec8690dd208941ae432f860e21a437483250e460cbc39389730e5e089433e837507320e6c3958711068212044b8873309e61fbc454889f0a4612f425d84ab07da0f9c13587890abe009c2ff82ab05c125ce4068306865f0c1c197873312e22034397497186620cd44b6c48708c50cbe22f8711060e13cc197833311e61cac1d2841e88bf0c1c2798477058e23fc22f821d113d257e2a984bb128b08bc14180fb0aaa0eec45e493180d20b82487c2c7070921a6434873f04b621a439f8307113e1ccc2a9821f096a05e43978487121d21a6183893103e207e4434893d864a0a14110821f010a03f42cbc1630b2d24c64348282911b12ec1ee85588f970bfc4a2473783a617aa31ec333066a0934132895f0e7d182e02080f6860f0cd419783070e6e18f429687cb0b0e15ec374873f066a0cbc183860b0e6d1f2e3e5873b066a0cbc18387370c7a14c44468931042e1ba2498c6b70e5607ac1928930911b1cdc31e8307065e0cd449e486985fe22323e5c63d0e6e0cd419783070a5a15d439f85830dd2182e29881eb0c1518f64b6863d0e761f2c1978307066a1cdc2c0853303d621a414147cb8c7a1cec4b687cb0a7a1cfa3e5c72b0e6e1f2c19883330a861f8c368872712d21fc23e5c333066a093412d873f0aea15ca140c8b104aa08bc1418285010e0a0231ec96d0c7a1f2c395486986660cd4126825b0e7e15ec2b947cb864a1f2c39f825b0c1615b42b585530aaa0a1424c81cf06320edc45a806f0f5d1f2e1838737065e0ccc19a857b0a6615cc0f588688c7b25b43e5863c92df04ec2dd463d8e6e11bc248848b092a1cbc399871108560c9421c88fd0aaa0f141e9891710a617f41a5862d0c7a16ec27e813b00e6116420c82c707ed1f2e206896d0a9e09fc1838737065e0cd42b2858d0a661244107872f0f961ada4b6c3070e6e0cbc19a86e90922122c10b872f0e6614cc2c385830e561cec2aa83c508560c940ba84390aa614ec0b980890d2925ae1c0845c92d3028c1cb488582b222124b3c1f30f5d))) (q (q (ReplayFast.packedGroup 6 0x49a32bc27f120d185612b81ed0505044e1cc83fd07261c0c26886150b32107c08982d306b2204432b49c789b214da4e2c9090e39254e0208953118e2524267800a80f308f403c49c389a6111a30ac3990c29063e0c78080938312541588886937b1cbc22548ed8e5e23b24d8c843121126a6494855907a626962af89a181261f4247bc1630b211bfe183892a89a30e6447b42a78dfe0a9a266c4d1112e13343b345998af6166239dc57b06a60ff439d499f82160fd24cdc47708b526562ba8898931b0ca419589049317093c36b498981461fe24bfc32b12fd261e35a879682d705ac29d49818e4a1eba4bfc329120a1c9243dc21910f525b609c88ba81bf0f0406f496787b2253e262855882d705ac111494d898215624a5c3d90aa906560ca822c928707642b545ef864217ba498c25b0e0d245e00680050cb9211e10f822102fe05f442348a5894e2292323c6c100c618f43234901898a12cc42948fb8f360de2476c4d908891f3e2a6872e8e0b0eec30846458e0a1fc22f3c3b706ca0e1227dc47b08e61c5a250c95b045a15ac0ec84a10f9e13ec2f3864491cb130422048dd81b2191a2b7c25b0ade1c1a456c84b0a4921de07e82208f9f1f3c4ad410382060882080c285050601bc080469b8a7a1a6a018c1cd00611e0645d87808a2f13c428b433f865a0cfa00ac23d0029212e19389a09077018c4a1480589be252a3fec4d712991e6e19089a88f1b07e4098c1310511146628c825b0e721c1e47d85978f360a1228cc5190e6a096c2b58607081a165c14181cf0e0d165e2aa83c907b215b42b58283050a0fc40e785970f19146612d85188fd3028c43745198ad614642a9401580c6005230fc0110016187a2eac2470ac5040608085d4802b03c407b80d90082005228cc51905051f3e116863582d206021f9c63507e51e6e07e80e88e170d7c48746b5879215522e9c8d10ba518764ad88ad0ad501e606c80790121181e2b2827f06d6013a2f7c019057d174626d85368b8f150c43b45b783c6144a027c04f0b5700b4375809d0ce9165e494896680db01b4062431586d214ea027c3150b2e013c3a14597862a00b42cb809d0d05165e184859b0d150c56016831509cb1a0c1fbc09d0e850c56184802d0cf60a0614085430ce502ae1f3856c805b0c5401686f901561ddc1b5876309ca1dac2aa83d707a60f14355873d017623f40ba843902e603a436389170bfa16f412b824f03d624ac45e85e10c5a020c04480850dc226543ba822300c60fdc0bc81810c520e2401782c70322125438f44e58ec61cf447e80e9049e127e37084558a9a152c4d543bd91fa24a44b3891681d3088404280e8862b00b43b180ab0e9a166c3bb40d181a221ba055c02d062a1d3437c80ab049e150c37040ab86ea1cf41ce875904421e1405580e8862b00b42ae428782e216542d9813b130103a61418285043e01bc0e5859681a3180c16540c785060a1419a806f024a00e2056c185032100b601686ef018e02b41ba80c6815b096c1ce874f0442240405580ad05060a140e5806f0e15031e01686ef0e86096c39480bb044224041418285039601bc07e809f0ba900b6063802d01a20dd437b86e701760e741d488550dda1b9416883e913161f8c2b4895107a60f1413680e906f21bcc27686e7053e25b4378847f035e0cfc3d789310831034606389c3018e03443f186ec835f11fc24f4141935a1bc2074c47b058e0e2c1c2821d11c903464bb802c818f02ec016836b04b6240447d879f010a267a01cc3bd0b6500c620d80730b4a16c42e885ab01a203a418a81af007100b6018802d0dd6013e4d8874a805b00b40188993100a0a1c11e8140805b00c44c980c7005a17bc4c6402d850e096c4bf859b028223ec335804f014600b2063c09f13261394063845489cb17bc4c344558f620a1c0a0860b009d05062cd8140850f096c2cd873908aa1b120a0c73905021b7a027c9a500c6166c32f40318062013c37585ef0e82096c39080bb05021b4c47d879f01461a7411f89a502821ae404284e48283018c3278005005b00bc020802d0192048c0a0828700ca07ac4a743ad937e1aba027c04f13860eb22d1c47310750eb63f183ac8823058c0c043ad8442087c05d81630dce0eb2027c0bb009e096c208404f8bde013a272c28311fa07cc0f685b7015d013e12d856f120223ec04c88ed015e013c2e4817b0b4a04ec143807308350eb604c804e806300c437587210502150c36940318062171c27283ad0dda23744e187ce89cb1b9c05d837d09ca1bc40b98099009e1fc44e0404f8b3a16542e480af009e012430e44e58b46091c27286b48b8f171c2f785431335171e1d1837d04b600c42b785c70502181a2e3c90111f6069c05d809902c6096c2b785c7000611fc2ee81768adf0cb4195856e8c0f150c36645c784b6097c05785c50b92171c2ca860702f605f416685a10ffa212a35ac4470ac612442c74031817600c437586b904b623ec3cf808502e216f2018c0bb0d6a1e6c4de83ad0dda00c44df47cf87d2087c2b787cf08ae1fa2018c3e90ff202b404f88dd0dce124c3e7826504d61b2401889888f9f0fa410f856f0f9e115c37949bd937a270e13289c18a861b224dec9bd044126fe0ba86f0937b0df405d809902e216742e480af116223b401886c88f3726f41d6803504b6) (ReplayFast.packedGroup 6 0x3b604c85ae81cf0a2428f852501fe076c425403f892224d201dc56f023100c611380310eda00fc3b7840f0e8e1a1c04d86a501da1b04073803b0db503b601f80310eda203c3b7403f881e1d1c07686c102ea173c3b2403180621d7401f815512921a9201fc03f0ee200c43ae85870d0e0a4c1ff8753042e0a6405486870fe2026c2ea43ff852600c43ae840f0e8e161c01f87710cce0e6421183e307fe082414c868701361a9411d87b30db50a4e018875d081e1d1c2c3803f0ee21454333824d05260e64214835906ba128436d42938ea6093441b8686807f00c43ae8587081e1d1c343803f049a044c41b8752807f00c43ae8687007e0554388403f80621d742c3803f05260fec28187270996133c4f3450389b213844f342938a4e15ca01fc0310eba199c29482930a8e140c20089ed00621d742c386870cce0d3c29b85330a1601940c7803f0e21140e018875d0b0e140c212834f0e4d1756352823b0db503b6018875d0b0a090c31389f2807700c43ae81550075039e343809b06d600c439885530aaa244425d808f8c220ee429d81670e6d00c601885d50ede03b43a3853d011d00c62ea876f0c8e039c352876502ea1b041238031041620c44f940318c8e1d940b980310eda1df439886f310061f4c34381390f42230c04981cd0b2a24542d48925021a242401547d38baa1dbc20687198a7a00b22eac0310eda191c4068764811f039c35286470eca00c43b6840d094e12e436082470a8617541ba858f13e615041bc8043055a03dc07a82d3029a050c070808f0fae0eca073c0e7013e1d1a073c94912ee1d4c1ba83a90e3200c43b686470eca0d043e9876f0a7a1dc44da83e901ce10623e9c0310eda12d43e9479f85620de201dc23d0075191e07687470c8e27ac3b7464781da173c3a341a9835214922e9c3a91339173e41e89f286ef03744ae40ed881e00c43b6809f0d4a1cc433382250de6173c04c88fd066a0a1c1bb86c10db6217c32380ed1371173e11286f3013e1a9404c80310eda1cc447e8335050e0ddc360823d0db516be3e888348a570f542af40cf8302087a01dc06301e2182c46e4031819e1dbc01d80310de605d444d86c0819f00ec39880cf0d0e07f604989de838319f4133819b01d6070201dc7650f3e1a9401d81fd0e8d103e04e868683fb00c4379899513e900ee01d80cf806201d611286f280771a1c01886f30eca1e7c35289950ede1cc42aa83c50076129c26d89a90d8100ee01886f30f3e1a943b289950ede1a1c03a8555078a0f4c049836b0a2a1cc401d857d0ee2154c4d084c7092e126424d849d0ad223cc1f683150b9e033c11886db0a9a26aa03ac73104822684360403b80621bcc3b2879f0d4a26543b786870aaa0f141e9809306d6145439886670a561dc42a985d3049a268436084c711ea126424d81230cfa15a447981c707da103c3a983330e320c542d785f30b4200ec01381fd00e926864d089c88ba70f141e987310ad612644d284c68a57024c35280310de61cc4295824d04ea1b6c2e985528a5700c43798667042e14aa4cac4d70b0620924a4c09b0d0d1e7e01886f301360894343403193c21dc429e88fd0e621dbc07d89490d4a20b4099879f07ae025c1a68030929303ec36d88fd0e62265434387a11186095c0f58093050e1b04323823d129227da4cac0fb0db626543a388fd13f218544f2873102e212444388287010a088c0c08449088e178c39784a7076a09c24fcc6c113f2191e36080410086153432349f9847a199c4a480ed040a27de0e284e1099e1c9a4cac8fd0e62027c352809901d2095c14386c1132a27d62cd876e90fb123c3de4551878a1542295c2990cfa142c29785330ae60f8c19b852b10fa1062173c353074a0b9a4f9c5410a7e1c9a1bbc24f11fa03a207dc731049e208c142821f045a03ec0e5806f06ee18d24f8c5490ade1dc24f7c23d04ce03ca4f5c9eb0db61f3c2a984a7089527ae41e89ed0ee227ac3b68553097a1caa4f6c5470a8a1c9a4f5c4910f2a111a4f4c2b10c35279e36089e582ea1d924f1c4cb09b2002a4f0c7311261277e1ea882a926f11ec163893693bb126c29d484d8562213239bc5551222024c2a984bb0c220eec1188737045d261e04c898693b702744ecc5550872154c18c861111cb10ec448c3b90a7520d649489670d6a157a3f9c4950f7a1bc21fcc38f07f2100c0164321878220d2161c01906420b0a059c0b307290d9629d836706ca0d443f988e48213129c22340af8446087c08480ae82630754098472b83aa0994098c7f112b608b42b5808502c62242092c335111a04c412c8124826324441a6888d0f5e22f409842b385660ab439549d78a8214fc1bc86fd00160b024eac5e503011916132864492470f8c49149d3804e04dc06249538dea1abc3e08952926f02a441b88e3126e0e2a4a9c063047a01e44a9864a8f9f152c3e7470784b619ec38349d187d20e2a4e7c2bd06f1261607f898484d309a411781070ad9273628f852509ea212a138c9290ab20f4c2af4125869a0a0c14281251179099e11e867d033609c20eac267045a07542b549cb8716159c47149c99252246a2e8c4910ba126be1bc85451279072621c89290d7d06ae2a9822d01f60a0c0e481ab0f15042e0858220920f0b1c23d845c90230cec1a289ae862f0c5c220412784b2)) (q (ReplayFast.packedGroup 6 0x4d6332803f0ebe02743a180bb04fe005c09a86d700c601e44e786628387068426981c2826b139409a872912be22dc2aa848f04a224541dd81650461123e2728911026a1ca44af88b70aa6094425d88ee807f00fc00b43f7891e23e21edc4931029080e13283db0fe2154c35a89670f25005e35e83f70b2e12443288743002e173c3b140178d7a005c1fb85970c1a174c12d82650dde080c36b45d38ca21d0c24880bb12ee1d3c01185d30e2a11ec1638171132216542d4897b053e112227ec1db09f91946272872901d918361fb859709ca154c25384628b9f21c43d545978ca21af21fbc4e50d7a203c3af43778a9200b200bc4e50d7a1ca4110880f0ebe005c2cb86ee802f1394110821f06ee05d43ad817d02f21ca410b84910322089434180a5108e1e440338553094e240422683b5002e00dc15788710e650dde1bb880f09c90dde0bc84e50ebe0fdc3b1894306ed0fde328800f00610dde2b6856b125215542a983b706321832101c68301361a8411d83f7092221c440389ab06060dda0d9c203096206cc06a85ce8ccf0b3c059465b855a03ea326c39b061513963b085410c9a1af427287610a7e1ccc0ba883d0eb5141628280648c9b193437782250d06196c332c09b0d41198613584f710b2087a32dc7610c9a1bbc29f820b048620c42a087328cb3256c3f88181014a22e232ac09b10d519460ba875a8c9f231c399464d8ec2150c320460792261102272c4e50c0e191e11286ee8c0f1d0c3b086070ab91906394898b01d1189e05487f08c3b061c03245f981320f1a00ac1c1002917562ea85430db917de04d86a68bab1e543b94005800a23820e0c0050381173e00289ee84cf001413342b3800a0aca2dbc00512d116be00289728a53001443d4331800a0cc20f2c00503c9044600281108a4f001433e4219800a0862258c00509610a6e002829a8a2700143e44203800a080a180c005060104560028114840b00141024209800a082223cc00508f10d76002835c80cb0014032450f852e03da286c2451196158a284c5530aaa06b41dd89008a0f0fb445a84168a0702743278501800a1b8a175c49506ae0baa250c50b04ee15ca227c44f0b6d00c63688030891b1874018448b903a00c2056c0ad00610cc6198803089131eb401844878f1e00c20f2c1e5006108d611a803088db11b401841dd83ba00c2235c46b0061121641f803083bf113c0ef4483927600c2234c5f70061119e3e2803088cb23240184463905200c2207c7e700610ffe4998030875f1f7401843a98ff600c21cec87f00610e4642b8030870f204c018430f901200c2185c7cd0061061e0c38030830b061401842cf859e00c2174c50900610b96287803085ab143401842d38a0200c2156c48b00610a4e243803084c7123401841fd890a00c20f0c4890061062622781e081fb113c0c440fb88ce00c2042c4650061017e234803080bb118c01840578a0e00c2011c44f05a900862278512803b113c169400f890600c2006c4cb0a59001600e80210cb6003c002800d12621524314401f84160a6200ec655001e0014006802300420074328817508aa199200ec00f010a00140068655003a1904010823b02aa152c0fe401d80be017402b801d003e027c04d87bb0c9a0e9c3e1402181f6008432a40fb801e001400686cb0cb6093c074c0e9044203f41424021801e003400280210047193c04e82250c9900860078005001a1b2c1ba8005001a003c07d836b010a103401180210cb60e9c1d28399122e196433080a910a21fc432a86290a7a15fc33589370cce154c4ec8869094e19942a389bc81f7021400e800f000a007c006809b0c9a0e9c064812302b2209c325408581f619ac0078005001a198c042859b0c9d03ee07d826283fb03dc078804301ba0c2a042c08501f708940fe4085801e0014006866301f607f41ce86610c961e141d4865906d602ec32d82630cd603a412b8293051220b409d85b30b4216e42f180a1000202144c88223058e0602149c021003a196c0f5892b032207e41a1806b08de19a416f848b061d098e38c81fd801e245c002800d052607f4131866100ba008c00f853d12f107f6156800f122e098c33080fb073619641b58005001a198c32d866b01261e542a982e507a60f144d081fd1222157c3cb816706290b96011801f1086105a0fec66901260dac32d83d3078a07f433284c71052126c24c80310a7611ec2da845b02fa1672156c00f122e02f40078005001a198c48b82210446075c09481370126058c2fc4263801e00140068663122e03ec1be83b304c60eba036c13700d9098e054802104c60ab433688f313a213b4172803108ae088a156c54706160ab41bc40fb801e0014006866301f6245c17483870d36155433543878046007c1ca866100be017402b83e90bda0dd43dd4263801e001400685450a9619b413186ca861f0b1c01842e9801e03ec48b8005001a198c3818661001e001400683750c9e0f3c2f6866b07d21572149c09d0c9d03ee00e801f0192003c006800506ea193c3318023003a196c00f812301f6026420b841b013e0f8c19b864107220534330802d06be21e41f2829f061e0ba432c82a30c1e19943348933006210c429d40fb801e003400283750c9e198c1e883cf0c8219ac0a6871880eb02141c34031806201d44f880fb0db5) (q (ReplayFast.packedGroup 6 0x12d446981fd0f7910861a98536883f044c387441d830a017a176c2ef05da0c6c0054117874e0e9408b815b00ca08241748534800b09fc002440f84fe16ba206c0ff10ed0c0e18188ec8813016429444078746199a202c20d06e910062488886805b160c01643fd881a16221fdc40d0b190ece20683b287bf10342c7435b881a0d6a1e7c40d0811005e21380168777108400b43af884a005a1d5c423002d0e9e20f8016874b10a400b415782ae005a0adc15b002d05160a28016828f051c00b41498292005a0acc159002d0e661cc801687430e8400b439f873e005a1c0c3ab002d0d661ac801686ef107400b435586aa005a1a9c353002d0d3e200801686670fec00b432587fa005a184c34f002d0b9e2bd8016829f053c00b415382a6005a140c587002d099e1d3801684bf160400b425d8aee005a128c57f002d05560aa80168497161400b420d874a005a016c5750b0200b20f2c53d02bf22cc39e414188fa147202fc2cf00bd044e0898481016a0ca419388d5094e0e1c396843f05b1044e0af801705ae02d439a82ad11661cf408982d10721044e2bd81e50226050433d415f91660ca4193815f053e08344428734841b02d4125847f0e5a0834231424b82be0a7c194832705b1083639e815f0a7a132c39c8135127a1c820afc20d06520c9c0af872d08fe128a0afc0b5052604d439c832d064e103c2228735094e120428e4135879e235a090c0a9071502d61798329064e02d421584330242005c09a870f08f60b64125815f055617ec2ff885d0c4a0bdc179832b064e105404b83e084970a7c1958327082a0f3c106c3790e4104d609a872102bf048400b88b30e7a235c1e7853d0e7104d605a842b0e5a0cb419382b1026a1cd423b88a50a3904d643e84a709ae154c39c4121816a10ac39681210e6a04d40af80b508561cb40908735026a0274106867a828302743904135816a22cc39e84330a7201341958329064e0074387847b121e1c942688721013a026421a82de8243103405a842b08660cb4193847702421b9c291851d03ea0be417b82f302ee17642ee85db10ba184c31c8099012e0f7c2aa84c8824311dc19482250cf602d4215872d08660bcc193809d08be1c84300884d05560b6438740b5816a1cb42398134816b02d439a8477026902d61968329026a118423d81790e1e22cc39e80b502821c842cc897e816b1cf400b80b50cf625b4373873d0afa005c46b81190e720f3c3cf8720816b124411286e7049607ac1038219105a1a642db8283049a07ac47c88230e421b3c4bf80d5080a02d4090424b806a0642106c491075600d41a982ef0046083439e856f044a1b9a106c3530af61fd423c873a82bf1c840a0c2e70666008a09ac329065a116203cc8bb1232092a027c08f0aa500fe132848c805b00b402786750b5600fc37b809b0d2601e412386af02ea050203cc02d009e19d401f86f70b56026c34989ad0de205d435788cd008604d407b80f504020442027c04f00f2057c03ec09b0d5501e600b804f027200fc106877700f2097c3d08289039a01f203cc03f041a00b40278777002e04e419286df0d8a01e40318503013a1d2c28d82b906f1083602780170272057c10686c70a7e1504481828903d604d2106c04f013a057c0b6c74d135a1dea0afc0170612013a09ac247106101f609c828903e622ec496404f802e00fc016868b0cf60a04346403f805a00fc02787070d19013e00b803f0f42096c00b803f027222ec14487a1039a04d402781f31259013e09a807d002e00fc09c802d11760a243d081cd009e1b1c3c58067109208f403180791076140c0af804101aa03d209ac01711fa00fa03ec017007e04e445d82890dfe1e8201fc02d009e153c2c686f90b561b9c00b867513421abc04985550aa60f1418c84a700fa1bd44a987c1011e125c21c86f10fe612442e88723007e0d6a047c52b098d01f62a984a70aaa0c641e2836b0dce203448886f10abe0e1c27988f308620c52027c54f0b1a00b400b88550d261aac0278553002e19bc2aa83c50d32230c12f87090d4e07ac3d0825d1342024c4ef868f0d461e2c033837905620adc1ad85d080f708341008064807f01ec03e81bf02da064200bc0170d4204d432a86ee802f04d4377803f0dae023c00b82410a4e099c07589b6811f005c03186ef0482218c128403f86ee1a0c00b80e3034e1394394803f0ebe154c25d84ab013a023c2aa403f807e0eec3b181350dde005c120820b091e0a6429384a102860e040ce83af0a8e101a1d7c0170806193a1c0c017026a1bbc1058241007e123c14c85270b9e1d6c1dd87630a1612841d781e908e610ac0bc853b08ba088c46381bd0702133c3a784030e65165e10f822d02f2064c0f443bb89ca04d4377803f002e0904247820b0532149c071872904ca15542cb875f0b9e1d6c2a984c1095e0eec11083c90f25173e26d8491037a078c297459789ca0994329880d0eb60a4c246448f89ca123c09a86ef002e090410587950379123e1268832807f13942a984e506ee1a0c00b81350dde0904071820b0e52129c04e848f0eb606f40c9803f04621d7c2aa84bb09561c12247c4e501c604d43778729096a1304257875f0afa1d8c1ddc555123e1eca1bbc647026b04d4320827f06ee1a0a128c60b0cc504d633281350eb6038c272872913b5) (ReplayFast.packedGroup 6 0x155404c836d07b20f2409a853a8aef15bc2a486c686df0dbc29d441d8a3e107428e4575855a14d2210c2810841157e140815505b5157628f851d039a1076039842488130e641b942b38a7e1504159837886d3098c20e408d811a02a41b4435786ae1022177c49505dd156e16287e88a730be449042ef806a0e041774537920e11d4219859089f3154c25784c70721114e106877e88231e541c341578316051e0ab814700c90fa604c81710f3a23f42088283051204ec1f444518ade157220bc21b02e21e7420884228493069c124441183e607b40af43b1888a0ec436e43e984ae057a1d8c56f0a921dd21c2c09d0e910d261d783ab06a60ec219fc35906b90cbe20583ae85b708341a983a484e70a040aa8217055209cc1ae8359075e268c20542a985022552036c06d0cde02a41118163044209b4135805506a2027434e82a9018a009c202869685530154036866f01520884111826d04d602740b1845f0c02024c2ca85e103020aa41a8869d018601c416d840513050b6e1c582db0ace1a5c471846f08e623e435142a9865e0e2c1c485670a72238c22c847305510cbe14f869d130608341bd42cb84ce0dd2036c2250ade1a4a02ac3e900aa02ec036836b065e15a442a87e304b609b413582cb07a60f142a9849905ee170c0508075811201d2197c0550fc6096c19c80fa8597105409e841680db015419c87e304b601b407dc2250ded01b602a87e304b6166c11286ea80ab1f8c135826d07d215a407d82cb0cfe02a403682230716015422b84108597166c27c40fb86fa0ecc22883e90ad219e407d83490f3e1a1207dc3e908a219e43f184f90ad22154165841504b619d413286730cde019c3ef83c504d609b4131823b09da03ec1978419024603c406a861c865f114c19f42cb84d609b412d83e9070a04f4430832f059511461f485690fc60df422844f986721f8c1f4837d0d1617b43a588f308a311441d9c2d707660dd2229c4990aa511461f480a900da0e2c1c2c26b04da22741c2845108ae114a1a4c3e90fc60e142398453043a115c1c542cb87d207f4179890d0652185c30484f906920b2c20c89d1015204f219cc5370671105620a84168a6f0fa405487e3044614dc135826d00da0154208c5e5082114de1f4833901520e2c111845711e5114e29b8222870b0fa429c8453070914de4b5853a88a7114c47943398fc6099412d8543067219ca20ac071082914b618086308a570a043dc421186120afa0e1c1a10472134c0e181bd08960844358452986a6053c1c083a48a4f00b41ef449b8936126422c42f1892a0d4c178447981321f42018c5090eee1ad404c855507b20db401887d108f100c628a855313ba00c2284c02d0231116623d82c708b1140e3698445849e03a20a9c15300c90c6e222831b0a5909ce0a182730531094e03384288437094c10d4199833217a42f1863489cb015c2434205840a14ca0a4c14902b60192271c3e10646188a26bc4950a5d0bbe1a982ee89a3008402d835a899305541d741ab849e208c142806f0355108624a8420898f0f5421d80890a75128e2a5854d0df50f3e1e083ce85a721c439f400d85a600321f5c5ff03c90d9e163838907160d9c1f5879d02bd013e276805c806300c4027408f8062023a074c03101d1080e018820281db00c407644a1806217e2092c0310249123e0188508891b00c44c34271806209c223cc0311069118e01888aa86cb00c41b244618062276a22ec031130906ae01881aa887f00c44a2443580622402218c0310f2d10a60188846818f00c406341018062040201cc03100710a1e0188286877b00c41de43c780620f1a213c03112dd04f6018813c884b00c43c444238062250220fc03110550e7601888bc872300c448d435180622452196c03106a109be018826e84c300c4130432b80622302194c0310f5d0c9e018861085fb00c417e43238062164a180c0310b3d0be601885fc85ef00c442942f3806216ea171c0310b490aee01885b280ab00c402a41fd806216c20f2c0310abd057e01885a0828300c434a4135806210c2089c3090749014e2ad85410a7e150c21b80530022004c00588410536112422588970ca60a4a029c4e308960aec1918053135a156c2a18113048a143c41241138242044a05ac619016904863f8826512b6028c117822d02f2032c0c9816f01220c02089c6d3013e1a4205ac7e10d39014e2d6855b0a8214fc2a180b5112a138c0298386816b15bc2ad40538d92194c37a40518ade2252026c4f503de148a018c0b5083e0be417b82f300a60144026803113020b3c089839f11661cf4192838e806300c44c687208227079439c8031026a1c82018c1fd0e5a00c40a087348063048405a81130e1e07840af832b065a15a445d873d0246015c1c8803108ce0b8c0bc82230e4a02a40c5867a8243107c090861b0cf504860fe872d02821cd405a88b30e7a0cac19481e100ae119c090872483fb044c38780b5061d057e0af88b30e7a0b9c211414183ca1ce41968327096a05020afc425022602d40fe870f0e6a0d4c213839d02bd109e10c834f02bd109620f8423084a0d4c1d3442586560ca41cc82670e4a048433d44238e6a07f617c82f705e6014c028804d022602d438781fd11aa11f418788d283fb044c38780b503ca1ce417c82f705e6014c028804d094e))))) (q (q (q (ReplayFast.packedGroup 6 0x71401f4345899e00fa18dc4e1007d0a9e26f803e841f083c01f4241848200fa11ec23d007d00561538689002a17da114c24d04a60d7200ac2a70d120e1418d829d047609fc11485d5068a00fc3e08014868b05d422a876682a724740b8809308be10d40a9431b86d60a7413f831b048a0654105853f0a8220c4462431b8dba1dcc1538689063600fc247817108bd0c6e14e82a70d12082c120831b02aa03c40658345087e1d521a2c837035209343ba825105310c6e14e82410416069c15386890aaa247404983d30e56154c3ba84a7011e206424b854711890b262618552854f089414ec3b10de9041e132810682030404086853884d303b40edc40f007d066e0cd803e83b307640ed821e837706ec01f425d86c20f9c17a856909ee0efc28383b304e20f2c20a815f0b7e021c153879c84870d841b185cb05ed08e63ab80530ea107ee35b841880e710ac27984710f0e0bec16480730c1218142fa84630a3a147c1a381fa8437086c01f805310e9086e29e868d034e150c395867283e30c1c10d842303e2057a01dc03b04ba092c34682158ade19d201dc03b042a1a2411c85430ac6014c08c8673048a090c342866f007e12e40ea826902ea1a140b88619012e1e7c2ca8679057612040fb83448473014c342888b09d20d9201dc03b0ce9085629e868d0ade19d444d803f0b5a21d2109c00f09b20c6a0e0c215007d06ce26d803e802f0d4c00b40d18c6e06cc25381c10229025615582d8802702a404a80d08023084c11c82988017004c005801105390fde25e851e87d7185425e81f509020494144886d1159005e0a38016878b24741dec615077a0f4c4a74371878a25642a842a189ee15ac0e6852280d30d0417c83290c060b343fb82df00d601a415087d906e10ece4a8841505750eb6443803e86cf0f8c19b83ae82ff0b1c4a3827b015205f40bf8366854312d44364233842600fa0d7c239007d0666121803e82d305a4354880d0d4505a635187db02d201b434f82250cde09b404e869c82d3099403681af0ca61fc410f87b3116222bc31d817507ce13c42e6823302d206620d7c06d0d3e099444f81030fe2087c3d9863b014a05e427684f108d61a5c0d782a305421c021c4c6f10ece1da435185830a190dc61f582aa8677009c16f80710189042e086810a86730e641c7432d8cfe0e6434042dd85ba106a17dc3e70ad10b761db841884fb04ac09d82ba84e30f0c1b8426d873219120a9c7d104e105160a2815284230d4c108423f8b8a02ba0cac0bf007e06540298798835309941174195832a06a4202422b83ee20020d4c1950f3e00fc0ca81a9109e05d43a841a98a7a00fc02a877a832b065401f407389e60b2430481a90fde147c03982f304da227a0d4c4ad097e220c2b440bf807e02fc0ca4197844a19fa0cac05302ea1d12083c7f1045e06542b688b101161fb205fc03f0672091408380bf059619d205fc03f0672041c122823f0d92038c0ba86f10b5a1bd42408171012616542f0843f0dda244c08280bf058e0e1c2b080a90af61fc437c410585f6065c118822d020a09f205fc2d905ba0cec05f832d0711041e122823f0d92038c2a783ad0cea05d437885ad0dea0d04240809302e216543ce86030c4a0ecc1be8379053e0b6417082cd004e030c026860f08320d441db83e1021a041c25f81a904550eb616b80e3017625dc37682d1137e16b437a8341090205c42de8991058e0e1c027823486730ce416b83ad00a60de43cd850e875b014c4eb856286730ce41bc88cd0a7a0c7c293856286730ce41d64345868a14921d6c05307590d960ba803e8673092c29f85410672004c008800b0a010ce637e8562807f00fc35c844311121aba081c12904da040a0e4c5150f82135a01fc3390d8e00fc29e86c4807f0724361803f0f3e157a0e4c03f07ee00fc19c86c708861abc35f81c9044a19c404d80930d1e0f541c88528807f0ce436386b30a8a00fa19cc339109e1aec02a840486731acc19c86c50a7e0d9219cc4430d5e10ec35f8553094e1cac356844b056e0af415886b3067219c404d80930d1e08ec4ae80d90c4205842c8443b8aa612bc2608555098e10ec44881e4888711142bb86ac887f0e641ba43cf91ee088a087c17f04ae087a081c0a702060fb408740c7818e1e3419a825900710ee612781ab0aa612ec21f40e1800e038208ec11d079d073e28e81cf084900fe1b286c5007e1afc1dc880d0d850ee61b286c5067219c401f86bf0a2a110c26084af012610ec047853b07721552221c5530d890d964dd803f06c906be0ec847f035e228c17082d9004e115c3d243658d7e0ce4338847f0a7a1b1c132895b0fe218ec3d9883703b21aec3228399017e0de414f82e1035e228a01fc379007e1cba139c23b04e500fe2a386c7007e1f3c356403f867219c416b82650fe21ecc41b80a307c61aec1cb801d052600fa19cc3650d860ce436284430abf203435f444392ee1aec1ba826700aa26bc363404f894e110c027851c86cb0d9419cc9770d7614f4363833905950d964bb86bb0d8a157c35f817308fe154c21c843b06c9157e36282d712ee0b4435d80bb06d615fc2c086c70abe0ffa2c0c055059515fe42a82ca8abf0b1c4c885bd02c614da294c2e70abe14a435786570ce115ee0548837126e088c174c1d7030107a617481e886db) (ReplayFast.packedGroup 6 0x2e6029876b016a20e422286e1018e05d4000814f086902de47e815e816b02d43bb82250a4e046205ac4f90a9e1dac48e80b5002a166c248874d11f2089437c83fb077a21cc2488457041e06cc24184c309a214ba05ac839123a0c1c19a88fd1222236449c408f8ed605d412380770086131c07b80f50402044203bc5410a7e240a036c09b000101a6018877480cf055400040598d1620dc3ab4001817201dc06686a7017200040b4869100b21a74034824d04ea019c355806d0d3e01ce1cc89b280d3030c047806880cf033435380c3017200040b486910d4611f413f80590d3a093413a835d0d56019c036810311be02ac114821f04421a7c05180a50c9a1a5c1a080d3096e0ca40bd843080d302e406686a7000205a434881af046e068410586a308fa09fc02c869d0a921aac2a1854d00da1aa42f8869f096a0c3408e88170d2e01cc05a8551020610742788068816b0e6420480d10f360712039c06d0d3e016434e843f019a1a9c00086a308fa02e413f806d121601ca047c0bb016e0004351808f02ea033435380b9000205a434886a300b21a7410581af0a921aac036869f07320e4c1ca83c101be0b1431e847106160dec3cd831f0389023e06686a7017200040b48691011e02d208ec1d90a3e072c0e6821e811f02ec05b80cd0d4e02e400081690d221a8c23e827f00b21a742b2806d0206047434f839707260b141cd8697068205d44a380d3096a023a069c661084a1492008c28102920042066c0010d4602e4066800108761a8a066c6a902ea0f9a061c12f00030004061404f853e228402740898aaa123c0d68171064e03343c840018aa6129c22585550aa6104400080590d3a0ac434b847b087e1a7c24d898301a5000605c81390002070c04483650a9a17c2044c001027e1a5c21b8387103e1524353834108f6016435587ef06e222a427982a111b212ac291888f03ca01ac2ff82ab108900063ca813f0d2e04e421b838708f61a4402c85530aaa247418c8001026a164429d81630a6e116c0448499060100062a98001010e05dc0ff85db072104fe02c879f0d3904e609c869f00b21a744bb81530cdd04e62a9837d02720b4434b84bd0d4e02e403686ab0afa0ffc49b80768273016434e815313d219ba097c1750d45049e1938554823705dc06bc001014102e6349844501721a42069c5e7064e0c443e540c380a61aa2047c5430d51012e25e81f50d6a236c4888283051218dc18082fd01fe175c321813f009613fc290407984c600d41b484070a2501663f0808f0d520164349807902b209a203cc08f0f61016604786a900b2026435a891111b607941ea85db01da02ec0bb804702c6087c1118259048614ea02cc08f0d5201e435380590d2615bc2cd80ed0d560b9c3ca84d2817315bc05ac5490d550246127821f03020744116408f88a21a4c1b58225016901e602c869306da11443544077844a19ba02cc2250fc1011e0b383c70b210036023876b00ee003409786ab02721be42848777013a1d340a984b101ad011e0068509083e1dda006c00d08c21daa006c0bb044e0a0404e874d08a61c7c03b8217092207cc04d86ab0236003404988730fa2030c05e89030c5e10fc11083b50eb2249416383f50715003604e874d01361aac08d8491100e0a0403b81230176011c02d805906b20e941d7800d0732102c13980b90782068c0488629030a05ba023c491100e0a0410b81f308a600dc02380ad0c520dd426a839906f203bc06981ec80ef01dc284877701360274355874d012601e437c891d0a2a01f42a9855507a6023c257876b096201f406bc491042e100412081b308ae0adc4398415037a0d6c227853080f301dc284877701260a243d0841f0ed6124403c81b3088d01e649487d100f101f649487d1072101de03b809d0e9901de20284610ed601f409386f90502085c24881f30176026c3558155100e10fc3ac80d701de011c03b819102f209ea0f9c309138d035e24881f301ae0b4a0f9c43f0922201c0aa821705020de40f683c101b61324314835900ca00dc0c141ed89220a04205872f075e132c1ac85050a55049e03e828903e607b4093817106a101f6230876b00fa1be4413849e80fb11843b5807d0237055411982810482108c26b80f1007a046c267806488c3026c28484610eed135e0aa824101ed107e04983d5083d135606d80ee86e71a2c1a5c09d0e9507fe24e8230811302242da41a788e610ac1418285069601bc0ff40d1863e0dca01fc0d1007d0046008803e832b069c0ca40bf834e02fa102c205007d070e0e1803e89a7139401f407b80f600fa267c5cf007d07760ee803e800b001401f4487890e00fa00fc01f007d131e418803e8987174401f44c1936e00fa25cc9c3007d1006200803e8963270401f4497913200fa00dc01b007d120e391803e88af120c01f406380c600fa221c805007d10d641d803e884723d401f44158f5200fa207c4b1007d0f9e44d803e822b045401f43cb90ce00fa1dfc7d5007d00f601e803e833b067401f41b5836a00fa0dbc1b7007d0806100803e8343068401f43b3834e13aa0dcc1b9007d0ec626a803e870b134c01f4041808200fa0cfc19f007d091e123803e8417082c01f4047834e011a0d1c1a7034506fe0df803e8087010c01f436589ce00fa1b1c4e9007d06f60de803e838b)) (q (ReplayFast.packedGroup 6 0x93c36f415783561da2087c44703a20eca04ac04101a100e638e80950dee195c0d283070266043c47e80390d15025604d8302807300e417986010e960d0410f8783012a25dc163875681f71c743b4849301f6017c3ab815713d200d43a5826b0702027c018830a830b0b143f480c882af061438e40fb8ed21c740c2830d030e27a407d8156861b06144f480fb07010c261b58372843f087c240871d08fa1da44f4874b08ee0cc43ab803506120e0404f803103160c2e064855b09090c26240871d08fa1da410f826b93d203ee0ae80fa843f11dc240871d08fa1da40c2c68b061e0d2a055c24d106d000e2b780030dee1c74055874b080a01544278756800715bc37b80030157027418140038156000c1be876905ae1d2c184868b012605cc3c88609059a16540ba856f0dee026c0c28301128e040c19583511286087a001c0ab06121a2c3b48757012620dc054817304d6088c00189d4861315bc07d40ab8ade1bdc0558303844a1a2a055c76902e605d43a5856f0dee024c04d859d0b2a06140558757106e0b1c054833b065502ae04d842b05ae0df4055832b060204dc1a182dd085d0c061cc806705f902ae1be842b087e02ac21742fd86f61e6c06842ed8cbe036407842eb844a1862173c1df03a2187a172c0f7067108f6120823d00c90b5624a835305021ed2101c1df03a2258202ec76904061b62005c1df03a2002c02e42c385d60a54161835685a70f9c0ba85ad0a9e145413f83890b5a03d604d80f485a30ab440d4245848a158a150c39901ee0e4a141c03d000109e601e80d084ef035411b427582ea091a139c0d90c95020606e80f0806700cc1aa803d0101086610c892e81e70d1410240e389da015c2158458808b038c022400181e60002077c0ef000103c60788000848f091c00041438286000201ec03d00010106020800082a30544000414d829a000211dc23b0001091612280008087010c00040dd81ba000206ac0d5000103ae075800081b7036c00040d981b20002138c56507bd09a62b283fc84bf15942c540218aca008212ec5650a2109562b2840a801b15cc0064251869e0032124c2510019090e16a800c848309e4006423d84ee0032116c403001908a6172800c840f09d400642018a16003202bc057001907fe2b8800c83e315f400641ed8af200320efc547001907462a2800c839714f400641c384d6216a0d7c4811089005e1c08016834f0d8413841a587a224fa0d1c7ff029d065610b8420831b083c26140c7886e031a0c2c19912e1053e0a786ea82f71bdc02880148117093c0bd822101161faa0bdc82f101e23da0b7c5230a3e0d0425e871c82db04242ac411b8cae07c42e085db023502de19a80b6828b05140004167866600320acc0970861055618283028123053c1f481590a2a05540a7816d0dbe02640484159829e055400a85190fca1b7c0f8809902b105760aa816702ba1b7c0b6c56f0fc905a6219899a82cf11440a7415d829e02640ae81f102b305643ce415d829e026420b8091812216440acc163105d02460b983d5000617cc2f2824f034e02420aac59b029f140c09fc56f02731524006412f831206fa092c23d00010446173800c81ef0c9400640f5844a1a1205fc09b013a02fc000403f84fe215401f40df86f2027c3a240d38786097201fc03f0001034607b8000819b000412080f0818f13343fe87728187014438e40b98336052400f406d8866263a02dc6d90c4e1d42028c54100da014c29e800d04be14fc0288309016a016c1568175077d016e2d6853d001a01b412f853f00a2137418481df0186150c02d8497032a02e4010818d0a6502e629e800d04be125c26e8309040e14cc276856b04aa05d436c405b84be01b429e800d0a7e014426e8563018602e421f85430612092410785330042016c030806d0a7a097c1ba826702ba0cba061c06d0a7a003405a81750186027c00040c384be125a05cc56f0dd502d62b786f080db14fc05a8225007601b412f856280db091403640b58a2a259415340b181da1a2a047c0ed0dd501fe1e2876880f30e8c01a849508ca0b3c03c83f905d901de085840d121101c624e85ea8063053c000401b84820002006c031001a10dc00d868d0136023c000400d80361a340068775006220343bb403180361a3404e80710e9a00c400d868d012610fc3ac80a9079d01c600d868d001a1dd40b6880f0eed00c600d868d001a1dd4049809d00621ddc0a9891d1222154c1c888d90282011c0b1806384f60c52018c01b0d1a026c000809d001a1dd401881a5032900c600d868d0136000412381190a4e082c2638076803702e43bb8031002a006c406876a803702e43bb8031002a10dc0618063003600bc03f826901da027c04c86f900021644222816102c61b843148223014625f2031c015018610dc05c8777016a0e0413383a10e3e1d343ac848104d203b404c86f90b221e1448886b511b60cd40b182fd073a0ca429b8643051201c4474401b8062005406180b90eee02ec00d80c9044a028c37c8221088a049412c86e100020fac21a401b806220e438f8015018602e43bb89e9077204943a686e1000203b40c5801b0f7e018c064807b016218a2061c0b90eee02d40a781590002049437c406983ce0642018c0b500d2099c018874c80d31454034807e817302d405c88bf0231) (q (ReplayFast.packedGroup 6 0xb7420d8463062e0f8205fc01b041610ac239868b0382007c0a8814300ca080400681cf0e3a007405f8757045a06720e7c27f0392129c3034085848602120d3c0f3034e08941b941c1849a094c11e419d8036110c0e281bd007a010c11e88cf003e06740a180648377028c054864d0ead06e60a1830a834f0464079407180ae01c438e418f8cf2054c38e405d80ae07c40a1820900b901c610b807082eb0984214416784de088208cc1ed0231052e04d867882930894079407980f21b92079c1cb01e501ce15181a711e20f34039413d813205cc1ea843108c60f3415288f081e703cc09e824f01d104f6030812d89f2016a079c06101e6016a089c1cf0a4901e603c86ec81e713e437b40cd823a103409e406180c2092408c80cc81c7044c02d40cd80b6018406682250d16038c04d80f281df082c0dd40e380c2093406682250d1620dc3ab8221013a0702066c05b02b60054077817500c2089410b8249037603340a48295040200341928167068a0c6c04d814a819b018412482170376016c09c8225010203341be80f7001a13b42d182c5071e026c04f832c819b018410b824903760894066800d01c60d4c1d740cd80c2020402d8217044a092400f81bb025a0f8c0c78201019a026c34086790b2e0b1c23a821d0715063e12880610102008c1128217049201941ac81d5031e038c10682c281c7016c04d868101c619e20c7c2050a6a06e40c741d586b209241d2415b901a016a079c24901e605d410540f382ea06ea077c0f300c208f40ad824903aa03bc02d41d586b20eba0e9c0cb0ce503ce030805b01e6026c02d8061051608f40ad817504f103ce145822503fe08f40ad880d002a05d407940e580ce08ec14c40cd84020b52065c22f0aae032c07280cc8383028c150874a8377019c00d82988357077c0e888ce81e708cc1248299048208f41ac81c101e60ebc0b3814a81eb0924103801e80c3072c07a865700c21a2c07a805b101a06ac03fc1390ce5018602d817500c2055c07a406180b6018403f40178222005a0d4c0570ae9069609c81a482af1114090c1390dbd047e0ba805a81eb016c0ba80f4822711f400a401786a6015c00b821881eb03d40e586f681eb016c030807f044d02fe41b827b015209340bc800d1246196a03fc0bf00b601fc077c80d002903ae17c8163047d038602b8486817f016c0a7894b02e610e4246406180c2025c1ea834d0872079205ac34d02b101861ee894c802f018400b403b80761a2a03fc26706f600c408882db02260eac12a879b058209440b3812501c203ba039c2a308fe1284220407183e2078402e405b80b6048405a811f0de203d402d401784a2005a02dc05b017e1da4038807f02a61a1202dc0eb017e1da4038807f0d0a195c378806700e60dac0ab805b047615542a982a9063212cc12688eb064d055e05f82c90ed102d611280b481d702fc3b4807100fe1a140a986850cae1bc4038824900ce21940758515042e0b6c38b811b0db2055c0b880930fa20414040863f003a067c1728750833f02a441b82c709fa238a040c217055a02020abc46f09f60202044c553098a12cc044411b80ce081c11d82a881d71d9c05f8769101e01c2040c249061901fe03882250de2020405f807e81030b2c039c745017e1da4076807180e215bc09c86d900e2020409c86d900e201cc0ae836b0235020605f815680e31bc403882970de2074c04086d9003603c406581a8810301c4378801b01020a440dd40818de2006c18f80810a962582038c1d3048a1bc403881510286019400d835d033608dc06cc0eb098101c605f876903a61bc400d80d90db21edc342809303aa154c07880cb00e208c206cc6f106421bc400d829901b2103c0cf827683a71bc40e98143081e02fc3b4801b0aa6129c0e280430405074e05f876902721b64378801b0f6e1a1404980f10196154c117823103a601c60b28070837705440a1840f00ca039e0cd823701d606ea039c2fd01ce1bc412483150e8a0a3c36c87b704ca01ca147c28f0de2019c00d80d9033e152c11b854d01aa2584207804307950a3e073828f0de10c8600d827906b90c563788067065d039e07382fd84fe02d408fc139023d036609280f101a2036418a411f8db202fc3b4808b0355039e378801b00ce007c378806701ce1b6419987450656093400d811f0ece0b6c12a8685106e09b43a8425584ce0bf208fc6f100ce039c19987450656093400d889f023e01ce342883700e61d4208fc26706f60eac07880d1023e0c841e0879b080e0952199c6f1065f02fc0ed87688657006c141c2790479039e3788067003609e41ae801e81bf195c07380e8817f02fc378856f039502fe06f824b03da09fc02a8751017e0a0a15cc4a508cd0a0e06f81ed0a86091639586d8836b0374141800106ba06d411b40df848a072c13f80550ea2037c05fc2250d0a02743a280bf109e1c5a122c27f044a1a1406f809d0e8a101405f871681bf037c1d883630a82258206fc53f01bd048604d868481bf0cac3a285430db215044b081cb048a037c15c81208657027c122432585320ddc299431f8086034218ac0410c650c4623b84f307ed0c3602b805d92ae09aa02dc6d90a9e01743a2826d00b50c2e0a8806486070aec25f84ad05f109ae02b800a84b70e8412889a6849f069412d8138834b) (ReplayFast.packedGroup 6 0x20401640ab802201960bc81df01550166113801100b2054c03e81790216020c32e848b00ae02b202cc05907ae05e40b640598056005448e891111b20c8c2ec815502f2042c032814d02ee058414d401180b2016c00840d380b2085432b805b0ded02b60bc816701e6129406983b2815703cc094811280b30894056805b0d1602ac04d877302aa03940338059047605e4085816701e6034c1d984a509160bb2072c71d009f087c1a0817902ce013c07940ab80b61a2c056809b055a03cc0788281042e1a2c21f80590eae02ac07240f1820e04dc36f40ad8056016c34580ad013603c2056c155015903c60aa81790216019432f40db894e059a056c00902f2082c0948179091602b4493825c80cb05340bc81290226082c085801b01b603c40a18151006e01940c381908007042400140fb8662000a006c00d01f5022e006808a818f031c001416d82da000a027c04f0005069e4398002834707cc001419d801a08e20cdc3a9000506661098002832f16b4001405380a6000a0c6c00d0b2106063cf800282f70f6c0014177801a05da0bcc293000505ce244800282cf0e1c001415f801a0aaa0adc485000505561878002829b08d4001414993c6000a09ec455000504de3e78002825b063400141298972000a091c4010005047e386800282271cbc001410f875a000a085c8070005040e1c2800281e7112400140e7856a000a071c3650005034e15b800281a30af400140cf888e000a060c44d000502e60d98002810b12440014079855e000a039c2b1000501c6249800280b71044001402d805a000a007c003001e0554135402d88920adc087402b88ae000a006c437000701c4001807901c5000e1128002800b215402e4003801a086c0028003001a2154345400d8136000e0018005023e003401582470ade19dc01682708057000c03c800d002315bc37b400380060304015801100b601cc002847d04fe033c0b981370252047405c80848023003402d8073000a004425b84a90a2e15a404987008057016c03980050006030423e827f023e034401580cf801a016c03980050006030423e827f020602e402d8173001a001423e811f02060474042841d01260d1c2ca84190bc2159c06740d18006016c060854f00220c6425488e509c5030608f83e70029000e02d8079001a03042398002818301cc03c800d01821b7c31d895b03b2058c32c40c1823e006c06180c1028605442608064811b02343d3407380e6034c10d811f0036053406882b311f5034e008819680e7089403c868a80ab010c2514011800a0dac00880550132003402d800508fa034c1ea813d08c610b41b788e680230dac002805b12ea01ca002c0050022039c03c874a81cf0044002814f023e092c0d140c38086146a002c00d01ce15bc00280c3023e03cc3e081150062089a079c15b01cf00342b7800501c71bdc2a186c9001a047c39540e1813a0852002c0e10186019c08f80e3000a0052071c15b01c3089406240c380220bac06140c5813a00ea061c011017f027c0a740b9823e003402d842b09e61e1c20e406181861c6a008c4050022018402d880d001a14543e3856f0dee150c364800d00b61b94132826d0fe21ecc37688a706fe0fbc1c1853b102210f416c4061844a00342b780b9017e1bdc006803b0a86018205fc05b002211f405f40c1863e146a05fc00d023e000c0cc824b0e56171a05cc15b0021010606880f1008209ca038c56f0019018603886c8802301e400a800d0ade05ec1128051023e0a04119800d0d16018406080bf087e1d5c41b827b0c4e09340bc86df002202e40f440bf823e016c028868b001a1c74060842b017e1d5c05482c708b220dc2b3838a8183026c00d40bf81360c02030c09b00c101e621d805a80e7166c02ac015023e01543a583e7029d0156006856f002a015403984a7017e01e2039c05b08fe01ca05fc22500b6027c37b802d04ea158a02ac05500f3027410d868a80ab003402a856f017e089403c40bf801a047c2b787c1044a016c239842b001a15bc08f86f70dca0a9c0168035092a072427687a2814f01940cd8236814b078c01040598dbe09941368058810b0aec0af85950bc606044b140718c4e09b4376405f88ce0ae402f81e704b90186140806705b5017604d868a805704a409b841302250036030812d001a026c0e581490d15003602d81a7039601840a4868b001a03cc0f880e30ee6047c015805d0682024c0b985950bc201c411182e9044101c60538173015202941ea85950c5e180c0fd82cd01820b7a02ec71d04c606ec111822102f2075c042820b0036024c02e80c5004a064202ec123026e04a418f80d101e20aec467804101b616540b0865e8057069c0e5805b02921a2c030800d01e607c4071877306d609fc2158787005605cc049805d07aa274c0388351017b042c4844049814602f44d8402b88561e1c0b9809307aa16542d4805d00e206740628049005501c609b812902ea059a02ec0a7017a0672006c0f3023e069c0e5814900c2016c05f805d0ee601c4091814302a20a340328229030e003423683e308d62712038c01b0506007a02ec20b003601c40d480e1055a0b5c18e805d04f20d6a05fc20b00361a2c1b5842b08e6070400f81230286054403281c701ce1b7c46880bf0ee606760b9809308be1e741a8862b068e)))) (q (q (ReplayFast.packedGroup 6 0x48c096852f06b2186400080d1034e00dc0348020801708940128003001600ac013819c8057000434084f3113e15a4086809b000209fc105847709e6006c32980170daa129c0e281bd008606842a6864880170094001800b00a610fc40783728017002c30c8003087d002e0018053087e0dcc105801b00ce09fc08a80dd001601540e24025844a002400180150502014401587570102085c012402b8012000c00a843f042e0204140805106e600962aa855312520c64253852f09da15a42b583b7021a14b2004c225000200140018015005611ec000823301720a040408123025a14bc0d1829f066e0d641708025032206240f380fd037e0024022402b8026052a002c0050029009e00084bd0622227c454855703de07dc08683b705e60fca002c081044a006c002400380060464112802700060004009847704fe00b4015818f06820134019868b097a2364488891d0456033405e832880670004009801d02a60484000815308ee05fc3ab8341009a23440b883510092274a016c039000100ae015868b0f2a006c10581bd032601fc34589110b360e441188087132d00ae00d820b005600b40ef804e805b071402181aa8057000404e855311b2244448e809307220504023817d00c5009e00a82d3044a003c0448013001e063c001802b00021d2c345847b02721b7c04981710f3a05d40138913101500ae09c815300fa19cc04381ac801f0054006c0b90102033a002c02d0019000e02982250002000c009827f001e13cc23b802b015600141a08523006601dc0e18424806701bc3ec8308801f000c044836b015600360098015042e0032002c0130e3a00fc019400380a6000c3a58005044a0212002c0010e96004c42a801b01ba082c002800d0a2a227c1348880801b0054040800c80070894001800f0002004c01cc8550071003e000851504d2004c015801b0416010438e890b0ca6129c00786de8083000400d84f305f611dc009827f113e15a446c824d07da007c0dc8005038e10742558893111e148c1bc806b053e202c019c72b0d9900ae000847709e6203c0b7871d0362242a002c1b901b200aa001c005010200cc001868a80670054040802d02a6041c09e86de805b000410b8013003602e409181c501a206f401e8189006e0642009c0530025005e08e841c8027089400b86190025005e2028225002e004c30c8071002601cc1eb8559094e030200bc05d00270894009868b03020d2a009c017002600b44078014805b1e540ca401380ce076c0008067005a005423b827f006613cc44f8569021a004c253855c8027019c0198071018201cc00980dc805b02e40ca4017844a005c2cd8308805708ec0534017830200043a5867f02a6005c369855511a2247404983d3031a04d40be81650a76088c0468230802f1d2c33f81530027128c03880e300f100464cf886e801f030c0e2400180a60002006c0b900c90006007800101a602fa005c0e3020602b437d4001812205e400680010026005c05d801100561bdc38e800b002a087c0fa882101d2037c12b825908ba129c42586e90181002e02b8111001500ae00780ed029d0046008814502f2016c37b84450dbe04940078095023d005e0098001001e0dcc09c808e8003003400780910026053c00b8031000215bc07686f6800300042b7872b0d910006007814f024a00ac28c80010ded005e007801301c2053a000c00f022a01ec06a80010bde06dc0cd4013844a004c006800f0122012c007801701da010200bc01b0f2a00b2009c22501220034009800f002e012e062874a802f08ec03380ed001e203c2a98749094e0a04154833f05a1004e11d806704fe003c105802d01c6040c0568109009d0036007809105ae004c008814500be053c09c80b1070200d407d8017002a0034025800f029e03c4045818b030a056a045c08b0da903c6376835f0aaa0f241ec8099008e14ea058c00f06e6023e007814f013a19d41dc86728097023c05d804a81130274058405f8122004c008814505ae003409c803301da003c020c0890da500ce124820b01de00cc11e4013801e0244078856f0dee004c3648265011e04c2009c00f0ade1bdc0098031011e04940ee80408027003c0a782d70ade08541b980ed00261bb40bd805f02cd03c60488067044a042c0bc80f1002a0a041a98195094e045c1cf85530eae00ec31386de81e305e407882d7001a203c0ed40f1801e1b4c33f8265106e03c43a0410b8216129c16b85530019004e1af80a902d6004a085c09105ae042c0ca8015101e0032085c06704fe003c0b3820b01c6040c00680ad0213045437d40ad847602b2078c2cf08d1036e0cb801480f301e4060401184520042048c05301a6003c0a780910dee036c31b40e5853e030206ec72b0da500b6007820b005a066a069c225001e059c253855306e502b606e81b5014f05440a1835d014d02ae002801a80bf02e4007817900be047a042c0ed02a619fa032c10f005b17bc0e2400f80a6003a008c18702e5003e0558011005a003c0ab86f680b3111436f400f801e203c14e404f81c6040c46740038006154a016c22500a6021402c868b0cae1bdc027802d00c9013e02c868b0cae1bdc04281550e3a013c3b981f100ae0ab4005c1990015021602980d280b3153c02c4081810a005202cc22701560164008802d82f2) (ReplayFast.packedGroup 5 0x4088835307020bbc1d380f700450066004802f0702039c1784013801a1c4c1af853a801f00540cb80010012002c00a80b90102083c091800f00260a6c108812d0a62044400c803507020bbc0c18023028e03241c683ba8033002c00085ef057e06fc18280a480270024000802f003204bc0c8400f801a000c005815d132500360058003029d002e00482cb001e0034005813310420034005800f002e000404b813308ee0a240fc8285039a23f40c682e302fa01b42e48169044602bc27783830f01003e004836b0016003400789770302005c0fa8289027604ac19a842704fa07f430085b90b4e0284014801305ea057c0d7871307ca01d2007c00d00160dac00b8307016e17042ed8020801b000c14e81970006003414e80250016003c000800d01d223f400d82570eae0a1c1638990804b002418981970e39002e001800b001b0034407800d0012153c189802d06d6005c48888d9123a0bdc2e185df0043035c0bb400d801a0f14007401f802e25ea006c015001a0004001800906261b9400d86ed058e264403e401b92ee002200bc0bb0011004e00081f508ee23f418383030679004600086b503ca176c03681768017014c37b40098006089a002c0111209000e1128003001200ec04d80010006002401d8013000a007402981390e3a1b7c23d800b013a024c3a5817105ca1e743ab8175058e02a419d400b80060014004803b00160924077400b83820002004c001001211dc0098003000a0074005888d12221864172814b01361a04163806d0169002e004880f0002000c0338013000a092400e801b01ea007c0ed820b049a08f401e81c5094e074c06586d3106e0b9436a400980020054001800501020024009801d0016005c01082e50c310086000847b013e026c0b8867f0d02025c16385950b52244c4bd4017802a000400982490102085c0d1801702e2046c033847b00420b1c4c887d10c7e0094082819f0b7a0dac38583e306910096000847b0ce624a40cf4021802e069c0ef8648802f000400e82e503a2077c4cc80f28017000c0028013042e09240d182e6800b08940058003002e001400084f30076000400980a911fe014c38e4005802e203c0024017800a002c00a80010006004c0408217002e00ec03080a908f60b1c4e58836802f0a042a984a70a5e13b42b483ef0aa61314494855501da05c40ac8326800b0004009800b000a000c02984f3002e00ec17f871c802f00040058005000613cc45483ef002e244444681e50bb600040bb817d02d1005e00088a907e20fbc000806709e6076c23b827f002e12ac25d8126800b005400282330172000c14080130102)) (q (ReplayFast.packedGroup 4 0x1423b837d02ba00c404c856f11b61ad4488848d026a00440b182c71336004c27a8381006a04044c480c8802b04fc001400f800615bc09c800300b2003400b80050132236c35a891101d60632001c0530005001e04f800c8007000c37b80230006001437b8019000e00040068003001211dc04f891111b61ad4018801105f20454162862d00f603e412d83f50dda1c2c3fc86e501460e0401a80c8800f000c00c80050dee145412f8009001a00042798477013e00c408a81eb11520d9c291400581b6002c010815d001e001c000800d0ade020c00a808100360074011802700c21d5c23d82c702e221742ca85a70c5a007c002829f076a031c0604007801600840ae800f000e00542b781110049009e00483a1016500960058123042204b2010c0030dee0064006801501da0034004820f022a027c0184019801a000c4c9400f802a065c005800f0042057400680010ade0054040801902c2006c011806108f6027c012875708f202641af82c70f0a243c317885d07ea169c1da801f018e039200cc001001a02042b780150032008c030865f08f6027c0b88479013218bc42e85a7004a1d5c163801f000a0a7c1da814901810096004803102220e8407b83aa804703b4006401980120e0401a80190a25008600186f7001a03b4007401b8012) (q (ReplayFast.packedGroup 1 0x7d414480ff03ea15bc00084bd0349002600380150011002e005815c8003005c4e68000801b11dc00040098006003c02c800b0002005c004800d0006) (ReplayFast.packedGroup 0 0x14c0038005001a000c00580090ef2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479316 : (runProg 6 (evenMask 217) (s2479316,get4 s2479316 0) p2479316).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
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
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h26 h27 h30 h33 h44 h58 h59 h60 h64 h84 h92 h110 h122 h125
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u90 := (R u26 Z1288 26)
  have u91 := (R u27 Z1341 27)
  have u28 := (R u92 Z1394 92)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
  have u61 := (R u125 Z3105 125)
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
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have u18 := (R (R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u10 := (R (R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58) u154 154)
  have u2 := (R u18 (R u10 (R u1 Z43 1) 10) 18)
  have u74 := (R u10 Z440 10)
  have u82 := (R u18 Z864 18)
  have good : Claims4 f s2479316 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R u84 Z1209 84),Z2418,Z3641⟩,⟨Z386,Z1614,(R u60 Z2664 60),Z3952⟩,⟨(R u7 Z714 7),(R u101 Z1890 101),Z2833,Z4088⟩,⟨(R (R Z940 u3 3) u20 20),Z2185,Z3304,(R (R Z940 u3 3) u20 20)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59) u155 155),(R Z2483 u110 110),Z3703⟩,⟨(R u10 (R Z462 u2 2) 10),Z1724,(R u37 Z2716 37),Z3973⟩,⟨Z754,(R u101 Z1938 101),(R (R Z2883 u64 64) u184 184),Z4114⟩,⟨Z1058,Z2256,Z3325,Z1058⟩⟩,⟨⟨Z290,Z1540,(R (R Z2562 u58 58) u178 178),Z3823⟩,⟨Z551,Z1761,Z2770,Z4012⟩,⟨Z785,Z2028,(R u125 (R u121 Z3137 121) 125),Z4132⟩,⟨Z1126,(R u101 Z2317 101),Z3415,Z1126⟩⟩,⟨⟨(R u71 Z330 71),(R u27 Z1564 27),(R (R Z2620 u59 59) u179 179),Z3924⟩,⟨(R Z651 u69 69),(R (R Z1844 u44 44) u164 164),Z2795,Z4064⟩,⟨Z811,(R u57 Z2070 57),Z3199,Z4151⟩,⟨(R u71 Z1167 71),Z2354,Z3500,(R u71 Z1167 71)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1217,Z2432,Z3651⟩,⟨(R u10 (R u1 Z396 1) 10),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2679,Z3956⟩,⟨(R u7 Z722 7),(R u101 Z1896 101),Z2839,Z4096⟩,⟨(R Z969 u91 91),(R (R (R Z2194 u44 44) u59 59) u171 171),(R Z3311 u124 124),(R Z969 u91 91)⟩⟩,⟨⟨(R (R (R Z162 u2 2) u3 3) u20 20),Z1447,(R Z2487 u110 110),Z3747⟩,⟨(R u27 Z503 27),(R (R Z1736 u2 2) u33 33),Z2754,Z3978⟩,⟨Z765,(R u37 (R u7 Z1971 7) 37),Z2895,Z4118⟩,⟨(R u18 Z1077 18),Z2264,Z3352,(R u18 Z1077 18)⟩⟩,⟨⟨(R u7 Z304 7),(R Z1547 u90 90),(R (R (R Z2591 u82 82) u113 113) u122 122),Z3866⟩,⟨(R Z594 u74 74),(R (R Z1787 u3 3) u33 33),Z2778,Z4050⟩,⟨Z794,Z2034,(R u125 (R u121 Z3144 121) 125),Z4136⟩,⟨(R u7 Z1132 7),Z2335,Z3427,(R u7 Z1132 7)⟩⟩,⟨⟨(R u7 Z339 7),Z1569,(R (R Z2644 u113 113) u123 123),Z3932⟩,⟨(R (R Z676 u30 30) u142 142),Z1866,Z2799,Z4069⟩,⟨(R u1 Z823 1),(R Z2086 u33 33),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z4156⟩,⟨Z1177,Z2388,Z3521,Z1177⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1222,Z2439,Z3666⟩,⟨(R (R (R Z436 u74 74) u89 89) u105 105),Z1642,(R u84 Z2686 84),Z3964⟩,⟨(R u71 Z733 71),(R u37 Z1907 37),Z2856,Z4104⟩,⟨(R u84 (R Z1019 u82 82) 84),(R Z2218 u105 105),Z3317,(R u84 (R Z1019 u82 82) 84)⟩⟩,⟨⟨Z182,(R (R (R (R Z1472 u25 25) u30 30) u61 61) u157 157),(R u57 Z2499 57),Z3754⟩,⟨Z520,Z1752,Z2760,Z4004⟩,⟨Z772,(R u101 (R u71 Z1997 71) 101),Z2908,Z4122⟩,⟨(R u18 Z1089 18),(R Z2273 u124 124),Z3382,(R u18 Z1089 18)⟩⟩,⟨⟨(R u7 Z315 7),Z1555,Z2600,Z3902⟩,⟨(R Z625 u5 5),Z1813,Z2784,Z4055⟩,⟨Z798,Z2053,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z4141⟩,⟨(R u7 Z1141 7),Z2342,Z3446,(R u7 Z1141 7)⟩⟩,⟨⟨(R u7 Z343 7),Z1581,Z2648,Z3941⟩,⟨(R (R Z701 u74 74) u110 110),Z1870,Z2808,Z4073⟩,⟨(R u26 (R u18 Z869 18) 26),(R (R (R Z2138 u44 44) u58 58) u170 170),Z3257,Z4161⟩,⟨Z1191,Z2401,Z3546,Z1191⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u84 Z1227 84),(R (R (R Z2460 u44 44) u64 64) u176 176),Z3690⟩,⟨(R u26 (R u10 Z450 10) 26),Z1656,(R u37 Z2703 37),Z3969⟩,⟨(R u71 Z742 71),(R u37 Z1913 37),Z2863,Z4109⟩,⟨(R Z1046 u5 5),Z2250,Z3321,(R Z1046 u5 5)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1528,(R u18 Z2545 18),Z3813⟩,⟨(R Z544 u91 91),Z1756,Z2766,Z4008⟩,⟨Z777,Z2022,(R u57 Z2926 57),Z4128⟩,⟨Z1122,(R u37 Z2281 37),Z3388,Z1122⟩⟩,⟨⟨(R u71 Z320 71),(R u27 Z1559 27),(R (R Z2615 u59 59) u179 179),Z3916⟩,⟨Z631,(R (R Z1839 u44 44) u164 164),Z2791,Z4059⟩,⟨Z803,Z2057,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190),Z4146⟩,⟨(R u7 Z1148 7),Z2346,Z3488,(R u7 Z1148 7)⟩⟩,⟨⟨(R u71 Z362 71),Z1589,Z2653,Z3948⟩,⟨Z705,(R u37 Z1880 37),Z2817,Z4078⟩,⟨Z917,(R (R (R (R Z2168 u74 74) u105 105) u110 110) u122 122),Z3294,Z917⟩,⟨Z1202,Z2409,Z3613,Z1202⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z1210,Z2420,Z3644⟩,⟨Z387,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2674,Z3953⟩,⟨(R u7 Z716 7),(R u101 Z1891 101),Z2834,Z4090⟩,⟨(R u84 Z944 84),Z2188,Z3305,(R u84 Z944 84)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R (R u27 (R Z1365 u25 25) 27) u28 28) u59 59) u155 155),(R Z2484 u110 110),Z3742⟩,⟨Z493,Z1726,(R u37 Z2719 37),Z3974⟩,⟨Z758,(R u101 Z1941 101),(R (R Z2884 u64 64) u184 184),Z4115⟩,⟨(R Z1073 u69 69),Z2258,Z3327,(R Z1073 u69 69)⟩⟩,⟨⟨Z293,Z1541,Z2579,Z3824⟩,⟨(R u10 Z557 10),Z1763,Z2771,Z4013⟩,⟨Z787,Z2029,(R u125 (R u121 Z3138 121) 125),Z4133⟩,⟨(R Z1127 u82 82),Z2330,Z3420,(R Z1127 u82 82)⟩⟩,⟨⟨(R u71 Z332 71),(R u27 Z1565 27),(R (R Z2641 u113 113) u123 123),Z3926⟩,⟨Z652,Z1846,Z2796,Z4066⟩,⟨(R u18 (R u1 Z814 1) 18),(R u57 Z2074 57),(R (R Z3210 u110 110) u122 122),Z4152⟩,⟨(R u71 Z1171 71),Z2382,Z3501,(R u71 Z1171 71)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u84 Z1219 84),Z2434,Z3661⟩,⟨(R u1 Z398 1),(R u92 Z1633 92),(R u84 Z2680 84),Z3958⟩,⟨(R u7 Z723 7),(R u101 (R Z1904 u69 69) 101),Z2841,Z4100⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3312 u124 124),(R u92 (R u84 Z1004 84) 92)⟩⟩,⟨⟨(R (R (R Z164 u2 2) u3 3) u20 20),(R (R (R Z1468 u25 25) u30 30) u157 157),(R u57 Z2490 57),Z3749⟩,⟨(R u27 Z509 27),(R (R Z1737 u2 2) u33 33),Z2755,Z3979⟩,⟨Z768,(R u37 (R u7 Z1973 7) 37),Z2904,Z4119⟩,⟨Z1080,Z2267,Z3372,Z1080⟩⟩,⟨⟨(R u7 Z305 7),(R Z1549 u90 90),(R (R (R Z2592 u82 82) u113 113) u122 122),Z3868⟩,⟨Z599,(R (R Z1788 u3 3) u33 33),Z2780,Z4052⟩,⟨Z795,Z2035,(R u125 (R u121 Z3149 121) 125),Z4138⟩,⟨(R u7 Z1135 7),Z2339,Z3430,(R u7 Z1135 7)⟩⟩,⟨⟨(R u7 Z340 7),(R u27 Z1571 27),(R Z2645 u123 123),Z3936⟩,⟨Z680,Z1867,Z2803,Z4070⟩,⟨(R u1 Z827 1),Z2117,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z4157⟩,⟨Z1182,Z2389,Z3524,Z1182⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1223,Z2450,Z3668⟩,⟨(R u26 (R u10 Z443 10) 26),(R u92 Z1643 92),(R u84 Z2689 84),Z3965⟩,⟨(R u71 Z736 71),(R u37 Z1908 37),Z2858,Z4106⟩,⟨Z1023,(R (R Z2219 u105 105) u123 123),Z3318,Z1023⟩⟩,⟨⟨(R u84 Z186 84),(R (R (R Z1473 u25 25) u61 61) u157 157),(R u57 Z2503 57),Z3756⟩,⟨Z523,Z1753,Z2762,Z4005⟩,⟨Z774,(R u101 (R u71 Z1999 71) 101),Z2909,Z4123⟩,⟨Z1105,(R Z2274 u124 124),Z3384,Z1105⟩⟩,⟨⟨(R u7 Z316 7),Z1556,Z2606,Z3908⟩,⟨Z626,Z1814,Z2786,Z4056⟩,⟨Z799,Z2054,(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190),Z4142⟩,⟨(R u7 Z1143 7),Z2343,Z3449,(R u7 Z1143 7)⟩⟩,⟨⟨(R u7 Z344 7),Z1582,(R u60 Z2649 60),Z3944⟩,⟨(R Z702 u110 110),(R u37 Z1873 37),Z2811,Z4074⟩,⟨(R u26 (R u18 Z873 18) 26),(R (R (R Z2164 u105 105) u110 110) u122 122),(R Z3262 u123 123),Z4163⟩,⟨Z1196,Z2404,Z3547,Z1196⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z1228,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3691⟩,⟨(R u26 (R u10 Z452 10) 26),(R u101 (R u65 Z1692 65) 101),(R u37 Z2706 37),Z3970⟩,⟨(R u71 Z745 71),(R u101 Z1932 101),Z2875,Z4110⟩,⟨Z1051,Z2251,Z3322,Z1051⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1529,(R u18 Z2548 18),Z3816⟩,⟨Z546,Z1757,Z2767,Z4009⟩,⟨Z778,Z2023,(R (R (R (R (R u57 (R Z2929 u25 25) 57) u58 58) u59 59) u61 61) u185 185),Z4129⟩,⟨(R Z1123 u82 82),(R u37 Z2285 37),Z3390,(R Z1123 u82 82)⟩⟩,⟨⟨(R u71 Z321 71),(R u27 Z1560 27),(R (R Z2616 u59 59) u179 179),Z3919⟩,⟨Z632,(R (R Z1840 u44 44) u164 164),Z2792,Z4060⟩,⟨Z804,Z2059,(R u125 Z3186 125),Z4147⟩,⟨(R u7 Z1149 7),Z2348,Z3491,(R u7 Z1149 7)⟩⟩,⟨⟨(R u71 Z364 71),Z1594,(R u60 Z2655 60),Z3949⟩,⟨(R u7 Z707 7),(R u37 Z1885 37),Z2829,Z4080⟩,⟨(R u27 Z928 27),(R (R (R Z2169 u74 74) u110 110) u122 122),Z3298,(R u27 Z928 27)⟩,⟨(R Z1203 u20 20),Z2411,Z3632,(R Z1203 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1212,Z2427,Z3645⟩,⟨(R u10 (R u1 Z389 1) 10),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2676,Z3954⟩,⟨(R u7 Z719 7),(R u101 Z1892 101),Z2836,Z4092⟩,⟨(R u84 Z947 84),(R (R (R Z2191 u44 44) u59 59) u171 171),Z3306,(R u84 Z947 84)⟩⟩,⟨⟨Z141,(R u92 (R u84 Z1437 84) 92),(R Z2485 u110 110),Z3745⟩,⟨(R u27 Z496 27),Z1729,(R u101 Z2729 101),Z3975⟩,⟨Z761,Z1958,(R (R Z2885 u64 64) u184 184),Z4116⟩,⟨(R Z1075 u69 69),Z2260,Z3328,(R Z1075 u69 69)⟩⟩,⟨⟨(R Z295 u69 69),Z1542,(R (R Z2588 u113 113) u122 122),Z3825⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1765,Z2773,Z4015⟩,⟨Z788,Z2030,(R u125 (R u121 Z3142 121) 125),Z4134⟩,⟨(R Z1128 u82 82),Z2332,Z3424,(R Z1128 u82 82)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u27 Z1566 27),(R (R Z2642 u113 113) u123 123),Z3928⟩,⟨(R u10 Z659 10),Z1852,Z2797,Z4067⟩,⟨(R u18 (R u1 Z817 1) 18),(R u57 Z2076 57),Z3211,Z4153⟩,⟨(R u71 Z1172 71),Z2383,Z3505,(R u71 Z1172 71)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u84 Z1220 84),Z2435,Z3663⟩,⟨(R u1 Z402 1),(R u92 Z1638 92),(R u84 Z2683 84),Z3959⟩,⟨(R u7 Z725 7),Z1905,Z2843,Z4102⟩,⟨(R u92 (R u84 Z1014 84) 92),Z2214,(R Z3313 u124 124),(R u92 (R u84 Z1014 84) 92)⟩⟩,⟨⟨Z178,(R (R (R (R Z1469 u25 25) u30 30) u61 61) u157 157),(R u57 Z2493 57),Z3752⟩,⟨(R u27 Z512 27),Z1749,Z2757,Z4001⟩,⟨Z770,(R u37 (R u7 Z1974 7) 37),Z2906,Z4120⟩,⟨(R u18 Z1083 18),(R Z2270 u124 124),Z3373,(R u18 Z1083 18)⟩⟩,⟨⟨(R u7 Z306 7),Z1553,(R (R Z2593 u82 82) u122 122),Z3896⟩,⟨Z618,(R (R Z1791 u3 3) u33 33),Z2781,Z4053⟩,⟨Z796,Z2036,(R u125 (R u121 Z3150 121) 125),Z4139⟩,⟨(R u7 Z1137 7),Z2340,Z3443,(R u7 Z1137 7)⟩⟩,⟨⟨(R u7 Z341 7),(R u27 Z1572 27),(R (R Z2646 u113 113) u123 123),Z3938⟩,⟨(R Z699 u74 74),Z1868,Z2806,Z4071⟩,⟨(R u65 Z849 65),(R u10 Z2124 10),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z4158⟩,⟨Z1184,Z2392,Z3525,Z1184⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1224,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3670⟩,⟨(R u10 Z444 10),(R u92 Z1644 92),(R u84 Z2692 84),Z3967⟩,⟨(R u71 Z739 71),(R u37 Z1909 37),Z2859,Z4107⟩,⟨Z1028,(R (R Z2220 u105 105) u123 123),Z3319,Z1028⟩⟩,⟨⟨(R u84 Z187 84),Z1487,(R Z2511 u33 33),Z3757⟩,⟨Z526,Z1754,Z2764,Z4006⟩,⟨Z775,(R u101 (R u71 Z2000 71) 101),Z2910,Z4124⟩,⟨Z1112,Z2276,Z3385,Z1112⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1557,Z2607,Z3910⟩,⟨Z628,Z1817,Z2788,Z4057⟩,⟨Z800,Z2055,(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190),Z4143⟩,⟨(R u7 Z1145 7),Z2344,Z3469,(R u7 Z1145 7)⟩⟩,⟨⟨(R Z360 u136 136),Z1583,Z2650,Z3945⟩,⟨(R (R Z703 u74 74) u110 110),(R u37 Z1875 37),Z2813,Z4075⟩,⟨(R u26 (R u18 Z882 18) 26),(R (R (R (R Z2166 u74 74) u105 105) u110 110) u122 122),Z3292,Z4164⟩,⟨Z1197,Z2406,Z3551,Z1197⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u27 Z1358 27),Z2470,Z3696⟩,⟨(R u26 (R u10 Z456 10) 26),(R u101 (R u65 Z1698 65) 101),(R u37 Z2710 37),Z3971⟩,⟨(R u71 Z746 71),(R u101 Z1934 101),(R (R Z2880 u64 64) u184 184),Z4112⟩,⟨Z1053,Z2253,Z3323,Z1053⟩⟩,⟨⟨Z287,Z1534,(R u18 Z2551 18),Z3820⟩,⟨(R u10 Z547 10),Z1758,Z2768,Z4010⟩,⟨Z779,Z2025,(R u125 (R u121 Z3132 121) 125),Z4130⟩,⟨(R Z1124 u82 82),(R u37 Z2291 37),Z3412,(R Z1124 u82 82)⟩⟩,⟨⟨(R u71 Z327 71),Z1562,(R (R Z2618 u59 59) u179 179),Z3920⟩,⟨Z635,(R (R Z1842 u44 44) u164 164),Z2793,Z4061⟩,⟨Z805,Z2060,(R u125 Z3188 125),Z4148⟩,⟨(R u71 Z1163 71),Z2349,Z3495,(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 Z367 71),Z1595,(R u60 Z2658 60),Z3950⟩,⟨(R u7 Z710 7),(R u37 (R (R Z1888 u5 5) u33 33) 37),Z2830,Z4083⟩,⟨(R u27 Z932 27),Z2170,Z3299,(R u27 Z932 27)⟩,⟨(R Z1204 u20 20),Z2414,Z3633,(R Z1204 u20 20)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u84 Z1215 84),Z2430,Z3647⟩,⟨(R u10 (R u1 Z392 1) 10),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u84 Z2677 84),Z3955⟩,⟨(R u7 Z720 7),(R u101 Z1895 101),Z2837,Z4094⟩,⟨(R u84 Z950 84),(R (R (R Z2193 u44 44) u59 59) u171 171),Z3310,(R u84 Z950 84)⟩⟩,⟨⟨Z159,(R (R u92 (R (R Z1443 u90 90) u91 91) 92) u124 124),Z2486,Z3746⟩,⟨(R u27 Z499 27),(R (R Z1735 u2 2) u33 33),Z2753,Z3976⟩,⟨Z764,(R u37 (R u7 Z1962 7) 37),Z2888,Z4117⟩,⟨Z1076,Z2262,Z3351,Z1076⟩⟩,⟨⟨(R Z296 u69 69),Z1546,(R (R (R Z2589 u82 82) u113 113) u122 122),Z3854⟩,⟨(R u92 Z591 92),Z1773,Z2776,Z4016⟩,⟨Z791,Z2031,(R u125 (R u121 Z3143 121) 125),Z4135⟩,⟨Z1129,Z2333,Z3425,Z1129⟩⟩,⟨⟨Z334,Z1568,(R Z2643 u113 113),Z3930⟩,⟨(R u10 Z665 10),Z1865,Z2798,Z4068⟩,⟨(R u18 (R u1 Z821 1) 18),(R u57 Z2080 57),Z3231,Z4154⟩,⟨(R u71 Z1174 71),Z2385,Z3506,(R u71 Z1174 71)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u84 Z1221 84),Z2437,Z3665⟩,⟨(R u65 Z424 65),(R u92 Z1639 92),Z2685,Z3961⟩,⟨(R Z728 u143 143),(R u37 Z1906 37),Z2850,Z4103⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z2217 u105 105) u123 123),(R Z3315 u124 124),(R u92 (R u84 Z1016 84) 92)⟩⟩,⟨⟨(R u84 Z181 84),(R (R (R (R Z1470 u25 25) u30 30) u61 61) u157 157),(R u57 Z2497 57),Z3753⟩,⟨(R Z515 u3 3),Z1750,Z2758,Z4002⟩,⟨Z771,(R u101 (R u71 Z1988 71) 101),Z2907,Z4121⟩,⟨(R u18 Z1088 18),(R Z2272 u124 124),Z3375,(R u18 Z1088 18)⟩⟩,⟨⟨(R u7 Z314 7),(R u27 Z1554 27),Z2594,Z3898⟩,⟨(R Z621 u5 5),Z1799,Z2783,Z4054⟩,⟨Z797,Z2051,Z3158,Z4140⟩,⟨(R u7 Z1139 7),Z2341,Z3445,(R u7 Z1139 7)⟩⟩,⟨⟨(R u7 Z342 7),Z1577,Z2647,Z3939⟩,⟨(R (R Z700 u74 74) u110 110),Z1869,Z2807,Z4072⟩,⟨(R (R (R Z859 u82 82) u89 89) u113 113),(R u10 Z2126 10),(R (R (R Z3236 u59 59) u64 64) u191 191),Z4160⟩,⟨Z1186,Z2394,Z3545,Z1186⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u84 Z1226 84),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3689⟩,⟨(R u26 (R u10 Z446 10) 26),(R u92 Z1651 92),Z2700,Z3968⟩,⟨(R u71 Z740 71),(R u37 Z1910 37),Z2862,Z4108⟩,⟨Z1032,(R (R Z2222 u105 105) u123 123),Z3320,Z1032⟩⟩,⟨⟨Z189,(R Z1494 u89 89),Z2541,Z3774⟩,⟨(R Z540 u91 91),Z1755,Z2765,Z4007⟩,⟨Z776,Z2011,Z2911,Z4125⟩,⟨Z1118,(R u37 Z2278 37),Z3386,Z1118⟩⟩,⟨⟨(R u71 Z319 71),(R u27 Z1558 27),Z2613,Z3914⟩,⟨Z629,Z1818,Z2790,Z4058⟩,⟨Z802,Z2056,(R (R (R (R Z3183 u30 30) u58 58) u61 61) u190 190),Z4145⟩,⟨(R u7 Z1146 7),Z2345,Z3472,(R u7 Z1146 7)⟩⟩,⟨⟨(R u71 Z361 71),Z1588,(R u60 Z2652 60),Z3947⟩,⟨(R (R Z704 u74 74) u110 110),(R u37 Z1879 37),Z2815,Z4077⟩,⟨(R (R u18 (R Z887 u2 2) 18) u20 20),(R (R (R Z2167 u74 74) u105 105) u122 122),Z3293,Z4167⟩,⟨Z1198,Z2408,Z3610,Z1198⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59) u155 155),(R Z2482 u110 110),Z3701⟩,⟨(R u26 (R u10 Z459 10) 26),Z1712,(R u37 Z2712 37),Z3972⟩,⟨(R u71 Z751 71),(R u101 Z1937 101),(R (R Z2881 u64 64) u184 184),Z4113⟩,⟨Z1054,Z2254,Z3324,Z1054⟩⟩,⟨⟨Z288,Z1536,(R u18 Z2560 18),Z3821⟩,⟨(R u10 Z548 10),Z1760,Z2769,Z4011⟩,⟨Z780,Z2026,(R u125 (R u121 Z3136 121) 125),Z4131⟩,⟨(R Z1125 u82 82),(R (R Z2299 u61 61) u173 173),Z3413,(R Z1125 u82 82)⟩⟩,⟨⟨(R u71 Z328 71),Z1563,(R (R Z2619 u59 59) u179 179),Z3922⟩,⟨(R Z647 u69 69),(R (R Z1843 u44 44) u164 164),Z2794,Z4063⟩,⟨Z809,(R u57 Z2067 57),(R u125 Z3193 125),Z4149⟩,⟨(R u71 Z1165 71),Z2351,Z3496,(R u71 Z1165 71)⟩⟩,⟨⟨(R u71 Z368 71),Z1606,(R u60 Z2661 60),Z3951⟩,⟨(R u7 Z713 7),(R u101 Z1889 101),Z2832,Z4086⟩,⟨(R u27 Z935 27),Z2183,Z3300,(R u27 Z935 27)⟩,⟨(R Z1205 u20 20),Z2415,Z3635,(R Z1205 u20 20)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479316 ok2479316)
