import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s2471332 : Store4 := (node (node (node (node (node (lf 155653) (lf 8560118009301034123428) (lf 745499) (lf 109963242962996)) (node (lf 1812127763) (lf 3691405331) (lf 9076870068535266394278) (lf 1812127763)) (node (lf 18143888187405) (lf 35738356211743) (lf 8523800679) (lf 18143888187405)) (node (lf 29139809902627) (lf 119310502109321) (lf 3342661) (lf 29139809902627))) (node (node (lf 13221798021) (lf 216197523944275980) (lf 12913288357382577635358) (lf 1572928)) (node (lf 10182836931262867980292) (lf 103366442524850) (lf 128108474212521) (lf 10182836931262867980292)) (node (lf 10805829783) (lf 1581121) (lf 69826908110910) (lf 10805829783)) (node (lf 125905424130211) (lf 5839151123) (lf 3211615) (lf 125905424130211))) (node (node (lf 900803498022609028) (lf 12819243183) (lf 1153045214564843680) (lf 1884262)) (node (lf 963870386419851410) (lf 9076626847213796245654) (lf 876589) (lf 963870386419851410)) (node (lf 53328528744465) (lf 9445602264933327044768) (lf 3252619) (lf 53328528744465)) (node (lf 1368103) (lf 4353854988144777773126) (lf 109961363914776) (lf 1368103))) (node (node (lf 3288604689) (lf 11215908654132681342992) (lf 7047258149) (lf 3288604689)) (node (lf 828750302635278472) (lf 4161159210) (lf 64877763379250) (lf 828750302635278472)) (node (lf 123708011454617) (lf 179227241136199) (lf 3227927) (lf 123708011454617)) (node (lf 819750800968704162) (lf 48934106505241) (lf 105564391079976) (lf 819750800968704162)))) (node (node (node (lf 1335443) (lf 8560118009301034107016) (lf 16846119067) (lf 139650057355316)) (node (lf 12013723795) (lf 12148170915) (lf 7047274597) (lf 12013723795)) (node (lf 87971467575436) (lf 4228309023) (lf 7986798647) (lf 87971467575436)) (node (lf 29140078370853) (lf 1794253) (lf 3162443) (lf 29140078370853))) (node (node (lf 22541666230281) (lf 846771849111306380) (lf 140202699612375) (lf 126457259802696)) (node (lf 30238650343447) (lf 1499191) (lf 1925227) (lf 30238650343447)) (node (lf 14966579355) (lf 4362469408) (lf 9445881521099734106302) (lf 14966579355)) (node (lf 99517413531813) (lf 1728659) (lf 3211631) (lf 99517413531813))) (node (node (lf 95118293082253) (lf 12819226791) (lf 7181475939) (lf 95118293082253)) (node (lf 18143619768329) (lf 101717107974313) (lf 69826438291503) (lf 18143619768329)) (node (lf 88521357631641) (lf 178125716103172) (lf 3326211) (lf 88521357631641)) (node (lf 56628003282983) (lf 122610110881943) (lf 126454038577176) (lf 56628003282983))) (node (node (lf 9731940489) (lf 106114751766697) (lf 127558718603460) (lf 9731940489)) (node (lf 7969822190145161576584) (lf 106115557138605) (lf 2056419) (lf 7969822190145161576584)) (node (lf 2617548835) (lf 15436792007) (lf 3326235) (lf 2617548835)) (node (lf 216195324652584968) (lf 5973286937) (lf 125355600674856) (lf 216195324652584968)))) (node (node (node (lf 4630585349) (lf 96218878664867) (lf 794653) (lf 125356540198966)) (node (lf 15944596496403) (lf 1482805) (lf 7047274537) (lf 15944596496403)) (node (lf 2214846491) (lf 69823216672799) (lf 17114783927) (lf 2214846491)) (node (lf 55528894308389) (lf 14027432133) (lf 3293515) (lf 55528894308389))) (node (node (lf 9740061028098951421956) (lf 4228259887) (lf 1843297) (lf 125358687682646)) (node (lf 10256777044239291965458) (lf 531458844581576726) (lf 7449960547) (lf 10256777044239291965458)) (node (lf 1318945) (lf 106115557171361) (lf 9408965512754617893054) (lf 1318945)) (node (lf 125906229469349) (lf 14564352197) (lf 3187075) (lf 125906229469349))) (node (node (lf 148437157003280) (lf 26941189365801) (lf 15504023779) (lf 148437157003280)) (node (lf 396334361072549908) (lf 101717107875993) (lf 140203773452463) (lf 396334361072549908)) (node (lf 123708011454623) (lf 13490495621) (lf 3162383) (lf 123708011454623)) (node (lf 100616656707747) (lf 9076798002144061571222) (lf 109961632350236) (lf 100616656707747))) (node (node (lf 10805715081) (lf 864788446912544912) (lf 127558718357668) (lf 10805715081)) (node (lf 87421711769747) (lf 105565801250972) (lf 1859763) (lf 87421711769747)) (node (lf 11208532131) (lf 3837319128084159971336) (lf 3309863) (lf 11208532131)) (node (lf 468400752277356552) (lf 119311441666201) (lf 109962706092076) (lf 468400752277356552)))) (node (node (node (lf 11074084997) (lf 1417261) (lf 69825498701915) (lf 117660629778496)) (node (lf 29139004497941) (lf 29140413874196) (lf 7047028777) (lf 29139004497941)) (node (lf 4228112411) (lf 140200686117039) (lf 17114816747) (lf 4228112411)) (node (lf 55528894275589) (lf 184724396580880) (lf 3227987) (lf 55528894275589))) (node (node (lf 92919001391241) (lf 4228243495) (lf 123710025179297) (lf 125359358771296)) (node (lf 100615985488019) (lf 105015642742935) (lf 16040943787) (lf 100615985488019)) (node (lf 53330676293663) (lf 7121298999747529801888) (lf 3162371) (lf 53330676293663)) (node (lf 125905692565637) (lf 1720516) (lf 94568200896536) (lf 125905692565637))) (node (node (lf 1187857) (lf 26941055115281) (lf 15772442787) (lf 1187857)) (node (lf 88520954929289) (lf 106115288604825) (lf 974899) (lf 88520954929289)) (node (lf 106113677893777) (lf 1026932878649892996) (lf 3326223) (lf 106113677893777)) (node (lf 127005875314855) (lf 1777753) (lf 139648446742556) (lf 127005875314855))) (node (node (lf 7674638256168252833928) (lf 3557187619) (lf 4353900032388126785574) (lf 7674638256168252833928)) (node (lf 119857371898002) (lf 4362592303) (lf 1040503) (lf 119857371898002)) (node (lf 11476983971) (lf 128107668906183) (lf 3309873) (lf 11476983971)) (node (lf 97318121824393) (lf 123709622395033) (lf 126455380754476) (lf 97318121824393))))) (node (node (node (node (lf 141839281831940) (lf 8560081976655523119240) (lf 16846151899) (lf 117659824472116)) (node (lf 5570224147) (lf 417827) (lf 9076843046387410583718) (lf 5570224147)) (node (lf 2214830101) (lf 69823350956079) (lf 8523800663) (lf 2214830101)) (node (lf 55528088969251) (lf 8560262138234951729288) (lf 3211591) (lf 55528088969251))) (node (node (lf 1122313) (lf 846773498580123812) (lf 140202833862875) (lf 139650862661696)) (node (lf 1237015) (lf 101167217918116) (lf 128108541542600) (lf 1237015)) (node (lf 12819112095) (lf 35738356162593) (lf 69826907979838) (lf 12819112095)) (node (lf 99517413499043) (lf 1522266157846519826) (lf 3244383) (lf 99517413499043))) (node (node (lf 900812294115631236) (lf 16040468655) (lf 1153045214162190496) (lf 139653412798566)) (node (lf 1253401) (lf 9076653869361651826838) (lf 827437) (lf 1253401)) (node (lf 53330676293657) (lf 9445602263833815416992) (lf 3260675) (lf 53330676293657)) (node (lf 30239321546787) (lf 4353854988144777773078) (lf 117657945423896) (lf 30239321546787))) (node (node (lf 5436088337) (lf 97318524526761) (lf 468429893160960036) (lf 5436088337)) (node (lf 972865490711134344) (lf 4161159194) (lf 2056439) (lf 972865490711134344)) (node (lf 123708011454609) (lf 127008023060679) (lf 3277079) (lf 123708011454609)) (node (lf 1384489) (lf 5973401625) (lf 109962437656616) (lf 1384489)))) (node (node (node (lf 10872832132) (lf 3154485291) (lf 1126021967331868826) (lf 105565330604086)) (node (lf 12013756563) (lf 12148170899) (lf 57731273498697) (lf 12013756563)) (node (lf 103364831715482) (lf 8523341879) (lf 7986667575) (lf 103364831715482)) (node (lf 24741763391493) (lf 1925325) (lf 3195211) (lf 24741763391493))) (node (node (lf 40133852274697) (lf 846773498580074636) (lf 140202699612319) (lf 1638472)) (node (lf 47830836387863) (lf 30239992635415) (lf 909419) (lf 47830836387863)) (node (lf 12819095703) (lf 106115691421873) (lf 9445881521099733975230) (lf 12819095703)) (node (lf 95119098552453) (lf 14698602707) (lf 3285391) (lf 95119098552453))) (node (node (lf 112710479126669) (lf 16040452263) (lf 6778806307) (lf 112710479126669)) (node (lf 48929945346057) (lf 101717107974297) (lf 1648378493627318318) (lf 48929945346057)) (node (lf 106113677910173) (lf 178127595151364) (lf 3350935) (lf 106113677910173)) (node (lf 56628540153895) (lf 119311441649815) (lf 1245208) (lf 56628540153895))) (node (node (lf 10805715085) (lf 97318390276241) (lf 127558718603428) (lf 10805715085)) (node (lf 972878685320454280) (lf 106115557138589) (lf 2056403) (lf 972878685320454280)) (node (lf 2885984291) (lf 1646665) (lf 3178785) (lf 2885984291)) (node (lf 468400752277372964) (lf 15101272279) (lf 126455112319016) (lf 468400752277372964)))) (node (node (node (lf 2483200005) (lf 129204227498147) (lf 191321466421276) (lf 1490998)) (node (lf 29138736029715) (lf 3557179428) (lf 57731273269289) (lf 29138736029715)) (node (lf 4228128799) (lf 106115691372719) (lf 16577781975) (lf 4228128799)) (node (lf 55528088969221) (lf 14027432077) (lf 3342667) (lf 55528088969221))) (node (node (lf 9740205143287027277828) (lf 7449485359) (lf 6510338129) (lf 126458199326806)) (node (lf 100615582834835) (lf 531454995955236886) (lf 7449960491) (lf 100615582834835)) (node (lf 35736342749213) (lf 141300197728433) (lf 141304358772929) (lf 35736342749213)) (node (lf 125905424130181) (lf 14497235140) (lf 3219847) (lf 125905424130181))) (node (node (lf 1302673) (lf 35737416622125) (lf 15772459235) (lf 1302673)) (node (lf 396330512580509704) (lf 106115288703145) (lf 131407344877742) (lf 396330512580509704)) (node (lf 88521223381137) (lf 15369609413) (lf 3211535) (lf 88521223381137)) (node (lf 127004935774371) (lf 9076770979996205891734) (lf 117658213859356) (lf 127004935774371))) (node (node (lf 11879456905) (lf 1466419) (lf 1892455) (lf 11879456905)) (node (lf 120407194837147) (lf 103915929829532) (lf 1728691) (lf 120407194837147)) (node (lf 11476967587) (lf 3837319128084159954952) (lf 3195179) (lf 11476967587)) (node (lf 97318121824421) (lf 15101272265) (lf 117659287601196) (lf 97318121824421)))) (node (node (node (lf 13221568645) (lf 3288703019) (lf 69825498701911) (lf 123158187999296)) (node (lf 29138736029701) (lf 3557064724) (lf 128108608659657) (lf 29138736029701)) (node (lf 6375596059) (lf 140200686117023) (lf 17114816731) (lf 6375596059)) (node (lf 88255274378863047984037892) (lf 114912656949392) (lf 3277139) (lf 88255274378863047984037892))) (node (node (lf 110511187435657) (lf 7449468967) (lf 141302345441441) (lf 1835104)) (node (lf 118209782145171) (lf 7010591510958326464662) (lf 16846250155) (lf 118209782145171)) (node (lf 35736342732825) (lf 9445602264933595545776) (lf 3187075) (lf 35736342732825)) (node (lf 125906229436549) (lf 1769668) (lf 98966247473176) (lf 125906229436549))) (node (node (lf 2214731785) (lf 35737416605713) (lf 1053968771944571042) (lf 2214731785)) (node (lf 119307817394327) (lf 833265998702641304) (lf 811091) (lf 119307817394327)) (node (lf 123705863938193) (lf 1630279) (lf 3178773) (lf 123705863938193)) (node (lf 100617059360931) (lf 53332287348809) (lf 94569274638376) (lf 100617059360931))) (node (node (lf 1543675923) (lf 3557187603) (lf 4353927054535982366758) (lf 1543675923)) (node (lf 1286173) (lf 4362592287) (lf 974951) (lf 1286173)) (node (lf 8338730055520019054755) (lf 119311039013061) (lf 3350935) (lf 8338730055520019054755)) (node (lf 128104984289445) (lf 1008925627905540248) (lf 1409068) (lf 128104984289445))))) (node (node (node (node (lf 1204357) (lf 8560118005452542083208) (lf 14967070875) (lf 125356405981236)) (node (lf 5570256915) (lf 417811) (lf 9076870067985174806694) (lf 5570256915)) (node (lf 103914654638235) (lf 69823350956063) (lf 8523800631) (lf 103914654638235)) (node (lf 29140078338083) (lf 876635) (lf 3227975) (lf 29140078338083))) (node (node (lf 22541666164741) (lf 792728653582860428) (lf 140202833862871) (lf 117661166649416)) (node (lf 30238247673875) (lf 103366241173668) (lf 128108541313192) (lf 30238247673875)) (node (lf 10671579287) (lf 4362584112) (lf 140204578824383) (lf 10671579287)) (node (lf 125905692565667) (lf 1761491) (lf 3318163) (lf 125905692565667))) (node (node (lf 900812294652502148) (lf 11745452199) (lf 1859683) (lf 2080894)) (node (lf 18143619768341) (lf 9076653868811560468630) (lf 200118230614060) (lf 18143619768341)) (node (lf 53330676293649) (lf 1613893) (lf 3285391) (lf 53330676293649)) (node (lf 56627600613411) (lf 4353827965996922093590) (lf 123155503644696) (lf 56627600613411))) (node (node (lf 5436219409) (lf 106114751783085) (lf 125909316706469) (lf 5436219409)) (node (lf 972878685320454294) (lf 3355787290) (lf 2023635) (lf 972878685320454294)) (node (lf 8265006124671624741008) (lf 14362935495) (lf 3195163) (lf 8265006124671624741008)) (node (lf 22542605918217) (lf 6510288969) (lf 117659019165736) (lf 22542605918217)))) (node (node (node (lf 1409359877) (lf 3020251171) (lf 794715) (lf 109963377180726)) (node (lf 14161240211) (lf 12282388643) (lf 57731273498665) (lf 14161240211)) (node (lf 103364630364300) (lf 8523341871) (lf 17114783975) (lf 103364630364300)) (node (lf 55528357437477) (lf 1925339) (lf 3244363) (lf 55528357437477))) (node (node (lf 40134926016521) (lf 3288719403) (lf 1008928926708973726) (lf 139651399532616)) (node (lf 47832447000599) (lf 34638307581975) (lf 876643) (lf 47832447000599)) (node (lf 14966579351) (lf 141300197744829) (lf 9445881521099197104318) (lf 14966579351)) (node (lf 125905692598437) (lf 14430134419) (lf 3309935) (lf 125905692598437))) (node (node (lf 95118293049477) (lf 8781505959783715651750) (lf 7181492323) (lf 95118293049477)) (node (lf 18143619751945) (lf 106115288719529) (lf 1648386740300103726) (lf 18143619751945)) (node (lf 123705863954589) (lf 13758963909) (lf 3227913) (lf 123705863954589)) (node (lf 10846928735012546469922) (lf 9076798002144061571270) (lf 139648178307096) (lf 10846928735012546469922))) (node (node (lf 11879456909) (lf 106114751766673) (lf 1044961022799544484) (lf 11879456909)) (node (lf 1269787) (lf 106115557073053) (lf 2056371) (lf 1269787)) (node (lf 6644080675) (lf 3837319128084159971396) (lf 3178789) (lf 6644080675)) (node (lf 468396903785332744) (lf 14564384969) (lf 1376296) (lf 468396903785332744)))) (node (node (node (lf 4630683653) (lf 128654538801323) (lf 1826911) (lf 139650191573046)) (node (lf 29139004465171) (lf 3557179412) (lf 7047258185) (lf 29139004465171)) (node (lf 6375612447) (lf 106115691372703) (lf 16577781943) (lf 6375612447)) (node (lf 29140078338053) (lf 13758931085) (lf 3178833) (lf 29140078338053))) (node (node (lf 92919001325701) (lf 4228243499) (lf 6510338081) (lf 1753174)) (node (lf 100615985504407) (lf 105015777091735) (lf 16040943843) (lf 100615985504407)) (node (lf 35736342749209) (lf 106115288670369) (lf 17249059040) (lf 35736342749209)) (node (lf 99517413499013) (lf 1769682) (lf 85772107743256) (lf 99517413499013))) (node (node (lf 1433745) (lf 35737416622121) (lf 15369789603) (lf 1433745)) (node (lf 396334361072549896) (lf 106115288703129) (lf 139654017663150) (lf 396334361072549896)) (node (lf 106113677893785) (lf 13758931077) (lf 3244303) (lf 106113677893785)) (node (lf 100617059377319) (lf 9076798002144061472918) (lf 125354795368476) (lf 100617059377319))) (node (node (lf 14026940553) (lf 3691421747) (lf 4353927054535982596166) (lf 14026940553)) (node (lf 120407060603027) (lf 1564735) (lf 1126035161941164210) (lf 120407060603027)) (node (lf 12013838499) (lf 119310502125765) (lf 3309867) (lf 12013838499)) (node (lf 92919941079177) (lf 15101272217) (lf 123156845821996) (lf 92919941079177)))) (node (node (node (lf 11074117765) (lf 3020251173) (lf 53332690001951) (lf 125357211287616)) (node (lf 29139004465157) (lf 103916265447589) (lf 128108608659625) (lf 29139004465157)) (node (lf 4228112407) (lf 140200551833775) (lf 2089087) (lf 4228112407)) (node (lf 95119098552483) (lf 1728595) (lf 3277149) (lf 95119098552483))) (node (node (lf 110512261177481) (lf 7449600047) (lf 1013431976446263456) (lf 1867876)) (node (lf 963857191877664914) (lf 9076653869361651925158) (lf 1126030764498763946) (lf 963857191877664914)) (node (lf 35736342732817) (lf 9445602264933595545760) (lf 3195139) (lf 35736342732817)) (node (lf 6641602578041397330052) (lf 1761367) (lf 100065759117336) (lf 6641602578041397330052))) (node (node (lf 3288473609) (lf 35737416572945) (lf 1876069) (lf 3288473609)) (node (lf 119307280507017) (lf 864792845495894168) (lf 811059) (lf 119307280507017)) (node (lf 123708011454621) (lf 56630687899719) (lf 3195157) (lf 123708011454621)) (node (lf 127005875298467) (lf 6510288983) (lf 98967321215016) (lf 127005875298467))) (node (node (lf 1812111379) (lf 450611) (lf 131407277777063) (lf 1812111379)) (node (lf 2214830107) (lf 8523358271) (lf 974935) (lf 2214830107)) (node (lf 1351717) (lf 114912455598217) (lf 3178821) (lf 1351717)) (node (lf 128104447385737) (lf 778331) (lf 100067638165556) (lf 128104447385737))))) (node (node (node (node (lf 1335429) (lf 8560118009301034123400) (lf 14698569883) (lf 1474612)) (node (lf 10403111059) (lf 12282405043) (lf 1908841) (lf 10403111059)) (node (lf 103914386186381) (lf 4228309039) (lf 7986798679) (lf 103914386186381)) (node (lf 55528894275619) (lf 22146793562) (lf 3342663) (lf 55528894275619))) (node (node (lf 40133852209157) (lf 846773498580123788) (lf 140202833862815) (lf 125357748158536)) (node (lf 47830433718291) (lf 103366442524836) (lf 128108407095464) (lf 47830433718291)) (node (lf 12819095707) (lf 4362584096) (lf 9445881521099734106334) (lf 12819095707)) (node (lf 125906229436579) (lf 1794259) (lf 3178861) (lf 125906229436579))) (node (node (lf 1206988891270258692) (lf 16040452267) (lf 6913040483) (lf 1206988891270258692)) (node (lf 13745439023113) (lf 106115288719541) (lf 1957999) (lf 13745439023113)) (node (lf 87046200935750735069642768) (lf 55530236715013) (lf 3293443) (lf 87046200935750735069642768)) (node (lf 30239724216359) (lf 4353854988144777674774) (lf 125354526933016) (lf 30239724216359))) (node (node (lf 2951695242168969035784) (lf 106114751783081) (lf 128108474179749) (lf 2951695242168969035784)) (node (lf 972878684850667656) (lf 34088216248346) (lf 2023603) (lf 972878684850667656)) (node (lf 1335331) (lf 15436677319) (lf 3244315) (lf 1335331)) (node (lf 26940786647049) (lf 6510288921) (lf 123156577386536) (lf 26940786647049)))) (node (node (node (lf 2483101701) (lf 10994736874783114616866) (lf 745501) (lf 117659958689846)) (node (lf 945853788618670227) (lf 12282388627) (lf 7047274569) (lf 945853788618670227)) (node (lf 103364831715468) (lf 69823216672815) (lf 17114783959) (lf 103364831715468)) (node (lf 29139809902597) (lf 15705260236) (lf 3260747) (lf 29139809902597))) (node (node (lf 40134926082057) (lf 3288719399) (lf 1144037465621479582) (lf 123159664394326)) (node (lf 10256777031044749778962) (lf 531458844581576742) (lf 876587) (lf 10256777031044749778962)) (node (lf 8191210140627843104918) (lf 141300197744817) (lf 9445881518900173848766) (lf 8191210140627843104918)) (node (lf 99517145063557) (lf 14698569875) (lf 3252619) (lf 99517145063557))) (node (node (lf 112711552966797) (lf 1450033) (lf 6913024035) (lf 112711552966797)) (node (lf 48930482233365) (lf 106115288719513) (lf 140203773485287) (lf 48930482233365)) (node (lf 106113677910169) (lf 15369576645) (lf 3178765) (lf 106113677910169)) (node (lf 10847144912193109418018) (lf 8191327264458147414166) (lf 98966515908636) (lf 10847144912193109418018))) (node (node (lf 14026940557) (lf 106114751733905) (lf 125909249589412) (lf 14026940557)) (node (lf 10404368998033204142098) (lf 103915996946589) (lf 1859795) (lf 10404368998033204142098)) (node (lf 3615787041520735256611) (lf 3837319124235667931144) (lf 3211559) (lf 3615787041520735256611)) (node (lf 468400752277372936) (lf 14564384921) (lf 105564659515436) (lf 468400752277372936)))) (node (node (node (lf 4630814725) (lf 128654538793122) (lf 53332690034775) (lf 109964048269376)) (node (lf 15944596496389) (lf 29140413874196) (lf 7047258153) (lf 15944596496389)) (node (lf 2080595991) (lf 140200686117047) (lf 16577650871) (lf 2080595991)) (node (lf 55528894341157) (lf 53331750363153) (lf 3342673) (lf 55528894341157))) (node (node (lf 110511187370117) (lf 7449468971) (lf 436900846807679008) (lf 139652339056726)) (node (lf 118209782161559) (lf 100617327796375) (lf 16846282987) (lf 118209782161559)) (node (lf 53328528793625) (lf 141300197695665) (lf 17248813248) (lf 53328528793625)) (node (lf 125906229502117) (lf 14497235140) (lf 92369177608216) (lf 125906229502117))) (node (node (lf 11678236816) (lf 35737416605737) (lf 15772475619) (lf 11678236816)) (node (lf 396334361072533512) (lf 101716973658265) (lf 974947) (lf 396334361072533512)) (node (lf 123705863938201) (lf 15369543813) (lf 3293455) (lf 123705863938201)) (node (lf 127005338443943) (lf 9076798001593970114710) (lf 1277980) (lf 127005338443943))) (node (node (lf 11879587985) (lf 434227) (lf 4353927054535982596134) (lf 11879587985)) (node (lf 119857371906203) (lf 4362592311) (lf 2023543) (lf 119857371906203)) (node (lf 15235063971) (lf 110514274869385) (lf 3178801) (lf 15235063971)) (node (lf 128104447402149) (lf 14564270233) (lf 125355869110316) (lf 128104447402149)))) (node (node (node (lf 13221601413) (lf 3288703013) (lf 69825498701855) (lf 126456722931776)) (node (lf 10182728842672787832836) (lf 846777897163571364) (lf 128108608430249) (lf 10182728842672787832836)) (node (lf 3468267126628559306774) (lf 140200551833759) (lf 69826908110942) (lf 3468267126628559306774)) (node (lf 99517145063587) (lf 6107619411) (lf 3342685) (lf 99517145063587))) (node (node (lf 110512261243017) (lf 11879702695) (lf 1153045214564909216) (lf 139653278580836)) (node (lf 963870386419859607) (lf 9076653869361651925142) (lf 876645) (lf 963870386419859607)) (node (lf 35736342700049) (lf 9445602264933595480224) (lf 3227907) (lf 35736342700049)) (node (lf 8412490009117514285188) (lf 52232641470487) (lf 105563317338136) (lf 8412490009117514285188))) (node (node (lf 5435957257) (lf 11215841098488869093392) (lf 6778806309) (lf 5435957257)) (node (lf 119309428072601) (lf 864792845361676440) (lf 679987) (lf 119309428072601)) (node (lf 106113677861009) (lf 179226167279687) (lf 3211543) (lf 106113677861009)) (node (lf 127005875364007) (lf 5973401673) (lf 100066832859176) (lf 127005875364007))) (node (node (lf 5570207763) (lf 3691405347) (lf 128108608413863) (lf 5570207763)) (node (lf 1946378261) (lf 35738356211759) (lf 974903) (lf 1946378261)) (node (lf 24741763391523) (lf 128107668906181) (lf 3227973) (lf 24741763391523)) (node (lf 6789194545579406164104) (lf 745555) (lf 105565196386356) (lf 6789194545579406164104))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x191e31e84890c81 0x170a324c34f0765 0xaba325c3dd07ce 0x19360e5847709ba) (w 0x193e0ad814d00ad 0x97c2a885b10aed 0x152c2a4425f80a2 0x16bc2c645498006)) (q (w 0x15de00183870a7e 0xa4a328c2750529 0x150429f465384ee 0x154a2a0c0030a7f) (w 0xc028853d0b66 0x1400481be8cab 0x19660a183268caf 0x8ac1138173042d))) (q (q (w 0x197613b82948cb7 0x193232fc1910525 0x86c192464d8a12 0x72c157466185c2) (w 0x65e0cb82928cc7 0x1562332c1890525 0x161c2a5c0510a96 0x11dc26e82b28ab3)) (q (w 0x124431446678a12 0x19ae1d483b48cd3 0x1892336c3a50799 0x72c23b466f87c6) (w 0x19ce1d283d08ce3 0x19d6228849d0901 0xf4a33bc28b0541 0x4ac05e4679874a)))) (q (q (q (w 0x162a33dc2bd0582 0x1441c385530b66 0x19fe18585228cfb 0x1a0616a82d70bc1) (w 0x23a341c3f701cd 0x13bc1d946858752 0x1a261a784690d0f 0x1a2e223848908c5)) (q (w 0x18822b9c5b30ae5 0x1592346c5fb04d2 0x1a3e2af85658b66 0xed2348c50f07a1) (w 0xa2414f4693874e 0x1a5e0cf829e8d2b 0x81a34cc26700ad 0xaea34dc26703aa))) (q (q (w 0x48c02b469d8626 0xaea34fc2410247 0xb0a350c1d1051a 0x1a7418984e789ce) (w 0xaba351c1d50d3b 0x9d414b46a584ea 0x1a9e0e881fe852f 0x1aa60e8828d0581)) (q (w 0x1aae30f868b0c39 0xf4a356c3a9076d 0x812357c3630a26 0xc7c15f46b183b2) (w 0x68c15246b38a22 0x1ade0ea80568d6b 0x1ae610381710411 0x1aee18c831b00ad))))) (q (q (q (q (w 0x148a35ec4ef0769 0xe941da46bf8836 0x188e18586228d83 0x1b0e212850f0a55) (w 0xa8a362c511057d 0x1a2c2e446c78362 0x1b262c583868b93 0x17a2365c34f08d1)) (q (w 0xc2c15846cd8d16 0x136429146cf8a0a 0xdbc02f836c8da3 0x7940b481cc86db) (w 0x14ec2c4838683cb 0xdc1a883828a77 0x1b5605a80568da7 0x1b5e0d9835708d9))) (q (q (w 0x11441a7849b08d9 0x14e42d8855a8db3 0xd0204fc003013e 0x156e0af826f05b2) (w 0x198a36dc49d0401 0x9dc33246638a12 0x1b7e09280f88dbb 0xaba370c3ed0765)) (q (w 0x8aa371c1c7060e 0x15142c746e5809e 0x163e2ce8545870e 0x11ba2cec18b03e1) (w 0x74415e46e786a6 0x36606c81fe8dd3 0x190a375c49d08d5 0xbc06b464389f6)))) (q (q (q (w 0x1bbe17a82bc8ddb 0xc9a36fc0870dbd 0x16341c346f18276 0x185627f86148b1b) (w 0xa92379c0bb0581 0x76415e46f5836e 0x1be609480f88def 0x14237dc2570651)) (q (w 0xba414f45538aa6 0x9b413280568dfb 0x2b428582b08dff 0x1c060e081ee8a17) (w 0x1952381c1c10581 0xa4a382c0a9014a 0x8c380470784ea 0x113422785768e03))) (q (q (w 0x1c2e17582a68e13 0x1c3615184f3076d 0x1c3e15d81f50545 0x48a388c377076d) (w 0x48e16082bf0492 0xeea124c39706e1 0xfb41da471387e6 0x13941d94715874a)) (q (w 0x1c6604c82948e2f 0xa9a2c9c593070d 0xe941fd471b85a6 0x1a8a38ec3b90776) (w 0x16bc2a646a3859a 0x1c7e05183c48a9b 0x15fa069c0ad01a5 0x105c1e0457f8b5e)))))) (q (q (q (q (q (w 0xf41034417873e 0x1c8626c8294807b 0x14b2391c4c30c79 0x1e2271c52f09c6) (w 0x2dc074452d8072 0xc7418f80568a5f 0xaf40ec84d28e4b 0x138c29584ed096e)) (q (w 0x9bc34c44b78a22 0x1c9e0c487068d33 0x17aa334c6690bc5 0x19a63348499091e) (w 0x1ca618a831300ad 0x15a321c4f90c85 0x2d435b472b8256 0x1c1a35bc2bf057a))) (q (q (w 0x9d432f472d82fa 0x1cc616c83428e5f 0xf5230ac4f90c29 0x15aa1e7c3cf09ca) (w 0x12121eac5510b62 0x1422a8c4510a26 0x64431e43d587aa 0x1cce01f80ea8ad7)) (q (w 0x16a239ac03901d5 0xe1c265858b0b66 0xc29f85668997 0x84c0bd453f81de) (w 0x162e07782e48427 0x16242d885a70989 0x16c42b644c5870e 0x66e001819b0a72)))) (q (q (q (w 0x5ea29cc0bb057d 0x1dc34f456d88aa 0x17b424b863c8b13 0x16c60e581ec8b4f) (w 0xaca29ec53d0005 0x63c2a0469f815a 0x11da39bc27b04f2 0xb3434d4739888e)) (q (w 0x1b3e13e86ce8d37 0x1ada369c3f70da5 0x150c00146b785a2 0xe2a380028a87) (w 0x1422a3c55500a1 0x16441c340518aae 0x15562cd83a2870f 0x15721d1c5990745))) (q (q (w 0x16cc29e45578b66 0x15762d986c88a7b 0x15822c2c5af0b09 0x16bc1d145618b5e) (w 0x150e2d585428747 0x142001c5a50005 0x16941c340518b4a 0x15a62bd8568870f)) (q (w 0xee22bdc2750561 0x13ac1db459189e6 0x112e22584e08b33 0x166e13c827b0a81) (w 0xd9a2d2c45309e9 0xf3e1e783d10a26 0x16ae1f383e50b81 0x16be1ef83e90b85))))) (q (q (q (q (w 0x16be2d7866f0b81 0x16ce2e683e90c59 0x192c31783e30b89 0x9a416c83388b8b) (w 0x192e27583b48c5b 0x19be31c84970bcd 0x82e13e820b05c1 0xd82364c505055d)) (q (w 0x5fc0f645598ab2 0x70c382473b8386 0x159e2b380ee8e7b 0x1cf2105c3070415) (w 0x95c192473d838e 0xc2ba820e8e7f 0x68c14f40038966 0x113c0b747418512))) (q (q (w 0x50406b416f841a 0x5de0bb84f4841b 0x12343a1c44708f1 0x1afa3a2c5090396) (w 0xd1423146bf8a06 0x7c40be82a28e8f 0x62414d4749850e 0x1d3617e86f08e97)) (q (w 0xc923a7c1b5054d 0xc9a3a8c25505f2 0x1d5609a875385f6 0xb723abc24f03d5) (w 0x1d6615282a7050e 0x1d6e14382c70541 0x7b23aec44f08f1 0xbf439f475f805e)))) (q (q (q (w 0x17d40db86388ec3 0x7ac00781ee8ec7 0xa1c163829e8ecb 0xc441878552853f) (w 0x1d9e0a18328861f 0x7ba3b4c3090561 0x7c23b5c1f102d2 0x151a3b6c0250326)) (q (w 0x1cf4158476f827e 0x70c0f5473d855e 0x942ce477182fe 0x1dc63b885410b3b) (w 0x2a1d5c3ab09e9 0xbc1b847738516 0x1b1618b86c486e3 0xdba2c7c58f0825))) (q (q (w 0x2a406a4775805e 0xbbc2fd4777826e 0xca23bdc5d70ef3 0x35a3bec25d027e) (w 0xa24005477f80c2 0x1e0e152828b0f03 0xb9a3c2c57904c1 0xc2c29042e78616)) (q (w 0x13e417e85228f0f 0x1e2e13e86628f13 0xb9a3c6c0b101a9 0x6dc37e42e784fa) (w 0x1e3e2b985528dfb 0x1e4612a83030649 0x7ba3c9c2570ecd 0x136c23c42ad855a))))))) (q (q (q (q (q (q (w 0x9f405487688f2b 0x1b8e13e86e28ed3 0xb8a119c2330995 0xa0c22541118222) (w 0xbec08883268897 0xebc14584f48223 0xc241838546875f 0x12c625884e0860f)) (q (w 0x164a3cbc2ef0549 0xb8c25780ef0ad2 0x106c28f479985c2 0xbb41a145038a06) (w 0xd3c343846c8f37 0x2ac05386548f3b 0xa34147800a8157 0x145c05b86788f3f))) (q (q (w 0xe7c1d085768f43 0xafc0ef86d48f47 0x1e961678729057a 0x25e012809701ad) (w 0x16323d3c16908ed 0x1bba3d4c35f0b0a 0x160c1af46ef8382 0x158c05747ab8a7a)) (q (w 0xacc1578543023a 0x150e09c8326815f 0xd5c00543018602 0x1ebe0d8871a8f5b) (w 0x120a3d8c4f30769 0xa243d647b388a2 0x1c36151870d0516 0x11d23dac1af0015)))) (q (q (q (w 0x6c073447586ba 0x115c27a47b7876e 0xece1d283b28f73 0x1c0a3ddc3470b35) (w 0x1bfc19d470384e6 0x14540ee82c48f7b 0x1cdc14a47bf851a 0xd141dc47378536)) (q (w 0xc0c182867c8f83 0x1f161a783ba8f87 0x1ef23e3c4bf0b19 0x1ef60ac814b0e52) (w 0xa52125c24b09c5 0x151c29e859b0126 0x2f416247c98aa6 0x1f3604d859a8f97))) (q (q (w 0xca23e7c29b0526 0x19f23e8c25d028a 0xca418082ff028a 0x10342c647d3864a) (w 0x1f5e0aa80e48fab 0x3523ecc2ef054d 0xd6c1e942ad855a 0xf4e15984790146)) (q (w 0x70e0e381c30ca9 0xf02079c0f30815 0x16c21b41c78f2a 0xd8c3d0405f80be) (w 0x1cc60aa87308f43 0x1f6e0ac814b00ad 0x118a3eec1870a81 0xa523efc29309ba))))) (q (q (q (q (w 0x137432f47e1812a 0xb4405a80e88fc7 0x1ac616886b081d3 0x1f1a3d2c5150f49) (w 0x27413c8541081e 0x25614d8293012a 0x2dc28b83ef0cf1 0x1f9605986828f8f)) (q (w 0x1ca402b80b50585 0x9be16c826f04ce 0x65a161c4eb0771 0xba416e47e784ea) (w 0xa823f4c2a50546 0x1a523f5c28b05aa 0x143c1d54695834e 0x139c15d43ab8a36))) (q (q (w 0x6cc0d0800a8577 0x1bce14786f289cf 0x1fb610080730409 0xb0223fc47f06cd) (w 0x35a3f7c28d03ba 0xeea3f8c09b004e 0x49405e47f387ee 0x1d6e175875a8feb)) (q (w 0x1ed234bc2890d2d 0x132429047b5833e 0x1fd23fbc5010606 0x1e541e247f5810e) (w 0x1fe61d483b88f2b 0x1ba23fdc4ef0771 0x6410346e9851a 0xc7415e47fd8402)))) (q (q (q (w 0x1fb413847ff83aa 0xa2c15142718402 0x1ed427982a29003 0x4ac15e48038752) (w 0xe5c1b9412b8582 0x201e25f87d4900b 0x20261d680bb07ad 0x812245c48b0e85)) (q (w 0x1eca102c7ed0082 0x10643d44743893a 0xde41e847a98836 0x14543a1437987ae) (w 0xe441cd47b383b2 0x1e2e17b878a8fdb 0x2022405c0710085 0x145c37948098a2e))) (q (q (w 0x1ffe28887fe8de7 0x1c620b7c28302dd 0xbb43de428384ee 0xb6401c80e08e33) (w 0x203627784688f7b 0x9d428481cb0565 0x51e1ea8146901f 0x15021eac2cf057d)) (q (w 0x201a408c18f0302 0x1f3614d82930f9a 0x12fc409c40d0cf9 0x904039872a902b) (w 0x1832039c343067a 0x1442d64241805e 0x148c11e851e8b5b 0x23604683b88e57)))))) (q (q (q (q (q (w 0x9dc172821d0525 0x20660db8796902f 0x194a40dc3570b21 0x15bc0e7481d82fa) (w 0x2742cd41cf8a7a 0x1b2618586c8813b 0x1e5a016c02d0491 0x9d428542498346)) (q (w 0x1b9e0d286e6903f 0x15ae2f6856b0c0d 0x208626e84d7055d 0xaca364c27d0d91) (w 0x19f2411c281014a 0x1ec159482584b6 0x20a60e586c8904f 0xd6238dc1a90e35))) (q (q (w 0xed4233802106fe 0x5142a544678772 0x1f360c887cc9057 0xa8a416c1c903dd) (w 0xf1a417c2870596 0x5e40f043c78146 0x7861d4800a82f3 0xa6a418c1a70376)) (q (w 0x55419c409d813a 0x20d60b486549067 0x20de049809b0a91 0x18b241cc1af054d) (w 0x16141af462d82aa 0x20f617b83249077 0x2c241fc2fd064d 0x1a3e04080ef0d1e)))) (q (q (q (w 0x812420c0930a91 0x127422884e70dae 0x12fc0c38576840b 0x1b6e27386da830f) (w 0x210e26c856b0525 0xaea210c3fd0841 0x1f22422c1c105ea 0x6b423648478462)) (q (w 0x47406a484988a2 0x213627c86449097 0x213e0c0811d0f91 0x21461d283eb0769) (w 0x1b2a429c4990c55 0x1b8242ac49b08a2 0xd3c42a8633074a 0xee2370c4fd09f6))) (q (q (w 0xa34147800b06ae 0x15641b748578c1a 0xc9c06a8345023a 0xca412e82550772) (w 0x13f427d8499005e 0x21661a9838e8ab3 0x13d41d585190772 0x13fc27b855910ae)) (q (w 0x18d41d2814307ce 0x215e37084fd08a2 0x18a431983a50ab1 0x13ec0a186e110ae) (w 0x213431083e709fa 0xa4c0c086548ab3 0x24c088877d0ea2 0x156430d82950136))))) (q (q (q (q (w 0x1f34318455989b2 0x35230dc4fd0e2a 0x1f3431346298146 0xa4c42780d48cab) (w 0xca412e8255064e 0x1c8404d8655005e 0x13641f381430c36 0x186c32f86388c37)) (q (w 0x187230dc55909b2 0x13642ac861b0cbe 0x77433d45598bda 0x195627e86348c37) (w 0x15662ac86e190a2 0x13d238ac35308e1 0xd5c38e472188aa 0x184c147828d0016))) (q (q (w 0x215431a83a509ea 0x13f406184f708a2 0x1f3627d864109fe 0x210a427c4110bad) (w 0xb0a3e6c7cd0522 0x1f3428c851b10b2 0x125c31347cd909a 0x136432f48438932)) (q (w 0xeda32fc7cd0c7a 0xa3c146800b06ae 0x13dc1d283eb09ea 0x18dc32184510c2a) (w 0x185632f84f909fa 0x18dc321c3eb0c95 0x197c30a84f909fa 0x14cc36186548c2b)))) (q (q (q (w 0x1f362ac865f0c2a 0x18543e683170c25 0xeda3e6c4ff0ab2 0x197c32a83eb10b2) (w 0x1f3428d851909d6 0x1d1c1dd46158c2a 0xfac24b819109ae 0x18fc27c84fd0c6e)) (q (w 0x135e30a865f09f2 0x14cc32a86430d85 0x18562ac865f09ae 0x185418b84ff0c25) (w 0x135e2f6855909ae 0x13d22acc2470429 0x127422886d70f3e 0xb141e585988c2b))) (q (q (w 0x146428d852510b2 0x1d0c30a848109da 0xe9427b849d08a2 0x18f21e5c4d703b2) (w 0x24c149840d030e 0x13641e582950136 0x184c42686550c76 0x14642d2418789fe)) (q (w 0x13ec0c386408797 0x7643fe879e830f 0x13ec27e863289af 0x149608b868e89ef) (w 0x166626784570909 0x8ca0c3c6e1030d 0x127436b42338956 0x135c2c480e08c67)))))))) (q (q (q (q (q (q (q (w 0xb440ec82bb0582 0x61c2e544d7806a 0xec0a980ea830f 0x18de2d288588077) (w 0x15a321c51b10b1 0x1b4084465f82a6 0x57c0a7805680db 0x1b0e10b82268d1f)) (q (w 0x6e61ab81b908dd 0x1b8628d84290a61 0x1d1e0ec826f040d 0xb023e6c1d904dd) (w 0xb440ec84d70f3e 0x1a3c0ef869c89af 0x1b0432a469d859e 0x213628d838e8ffb))) (q (q (w 0xfbc0c348558a32 0x1b020c3c6550ffa 0xfbc072465587de 0x18cc3cf47fd816e) (w 0x1edc005463389e2 0xc23dbc0b707de 0x186a018c36f06da 0x54c091436d8012)) (q (w 0x132c28f461b81be 0x14543f748578e56 0x216e21a85228fdf 0x132a04ec09d0525) (w 0xc142a1485d8956 0x150e13d87e0860b 0x151a04ec8110139 0x186a3f0c133027a)))) (q (q (q (w 0xd4005461b81b6 0xbe43c7820e90bf 0x138417182e50892 0x1e3e20c84ca8893) (w 0x2a430c4c30c39 0xee2431c1a3036a 0x6ec00548658042 0x96c1944867834e)) (q (w 0x21ae02d814690d3 0x19f202fc05f03e1 0x19f2436c40d0fa2 0xd7c23d402d805a) (w 0x5260a4865e90df 0x54e01c815301c1 0x11e232fc35d06dd 0xf0426d8523108a))) (q (q (w 0x21163da82a289b7 0x73629e856f0399 0x98e131826b00ad 0xf12135c16908f1) (w 0x13321d0c3a100f6 0xed21e2c55d0b52 0xd443f9456f89ca 0x21c603284368b53)) (q (w 0x48a439c1910ca5 0x2dc07380e500e2 0x1ab400548758a2e 0x1ab60dd81a7069e) (w 0x118a04ec5430139 0x4741e147e38fc6 0xf1e1e384da90ef 0xe0a26dc0b301cd))))) (q (q (q (q (w 0xe0e01f834f0942 0x21e624e84e70d61 0xf1e247835d078d 0x67c43dc1e10769) (w 0x211243ec0350546 0xa1c168887d09b6 0x1d4e09c875289b7 0x204a422c34f0fe5)) (q (w 0x219c152487d8982 0x21c6030887090ff 0x1afa00fc01f06b1 0x4e441548818616) (w 0x220e0da82a49057 0x71a39cc1cb0e71 0x71e1ed849306ba 0xf6e2cd81850525))) (q (q (w 0x1a5c33b88390015 0x6ac346822a8d2f 0x1f40774839809a 0x8bc0308834910b) (w 0x13c627882a2845f 0xc94193822f0d49 0x1b6441883b6845f 0x6ec15346a5869e)) (q (w 0x8ba34ac6950016 0x8be009857b00f6 0xc0426088250fa5 0x1eb42c8430184a6) (w 0xc06180883c8f5b 0x11aa20cc4190a45 0x62426247d388a6 0xb2415048258322)))) (q (q (q (w 0x12640f84831850e 0x5a43644835805e 0x222609f8552910f 0x222e3da88630bb5) (w 0x1f6237bc5150ded 0x1c0c27047d98352 0x23a245c4470916 0x17ea05cc0b901e2)) (q (w 0xbc0f7470390c6 0x1dbe09a876e90c7 0x222208ac115028d 0x1c7c2454147826a) (w 0xb5c3ec448b86ba 0x222609e83288fb3 0x5e2446c27b0529 0xe5400f4179848a))) (q (q (w 0x9261448248803f 0x1c6a1cac2d50e15 0x14342cc471b85d2 0x1b8628786e08b33) (w 0x1b9a2bdc1870af5 0x57c3de46e788aa 0x212624e88488f7b 0x2e23d0c3ed0f41)) (q (w 0xa341b640b9851e 0x1f3628a87cc86db 0x135a246c48d0e71 0xe943db44d7893a) (w 0x185628a86148e73 0x71a3a3c2cd0e8d 0x14541b641c78a0e 0x1236284848c86db)))))) (q (q (q (q (q (w 0x1d1a26bc51509ad 0x18408a45078a2a 0xac208ac327064a 0x45e08d81170da2) (w 0x19f208dc1bb0545 0xe9c42c46d187fa 0x8400547478776 0x222612e88888f6f)) (q (w 0x1e72447c3570775 0x7c112479d8942 0xff41cf83c0844b 0x204404987368783) (w 0x56c09147378f9e 0x164e26085928247 0x164a40cc2871031 0xff41194891881a))) (q (q (w 0x224e13e850a8467 0x1f8a16ec1a905b9 0xf6c2a047e38322 0x225628886e887b7) (w 0x176c2f4c4c30bd1 0x5fc0e2816e912f 0x12e412384d282df 0x116e22d84f482ff)) (q (w 0xb7615282dd0541 0x97a269c40105c9 0x184a44cc5470e6e 0xde41b3489b8ca2) (w 0x1ac085437987ae 0x10ac079406b821a 0x196c024805681e7 0x6660cc87dc8cb7)))) (q (q (q (w 0x166c14a809307b5 0x1f7604c86508b37 0x222a29cc28f0a71 0x10042c7488b8cee) (w 0x94e1298324913b 0xbdc330489f85fe 0xbdc285466184fa 0x1984309450b84fa)) (q (w 0x6543e746618bf6 0x4fc434459b8b36 0x13362d684cc90d3 0xaf22d6c1131095) (w 0x11e2425c287058e 0x228627e835d091e 0x5d60b881750579 0xc94116821b04bd))) (q (q (w 0x3e210dc2e10222 0xfea116c3a9074e 0x97e14382a30596 0x146c1ac846509e9) (w 0x7d403c42bd8712 0x1c940b881bf03e6 0xbbc14e82bf0582 0xa1c084810f0dbe)) (q (w 0xe3422d48a38a22 0x12da1c6c42d0806 0x146c20544038a6e 0x7641c6840288b7) (w 0x1c41bf82070572 0x2ec0b283fb00ee 0xee400586850172 0x200c0d7819f076a))))) (q (q (q (q (w 0xa8c08281490c9e 0xa1c16488310ffe 0x6fa038c75b0a22 0xa8415182ef10ca) (w 0xdfe39185fa835f 0x14643dc44b785de 0x20c607a800a8f73 0xe3c079816500d6)) (q (w 0x841a6884d00d7 0xb2c3ad87b90772 0x12dc1528071035e 0xed2079c2870a22) (w 0xb2c079884d87f6 0x3ce1438071035e 0x1d543e887511025 0x17aa355c6ab1027))) (q (q (w 0x17242e346cd8d9a 0x1d8a2e4c6cd0d56 0x12a42e4866f08c6 0xa1c27a806b088a) (w 0x8641a2817d0a22 0xd3442a8021037e 0x6bc165875b0772 0x12dc07982a500e2)) (q (w 0x2e4005406b850e 0xb2c035884c81e7 0x1ae0388287035e 0xc9c0d7c8610bdd) (w 0xbd4098875b036a 0x193c165871c896f 0x1b0c0df45c9863a 0x43407c80090b12)))) (q (q (q (w 0x7c1ac83890716 0xa7403884b70b92 0x5da07cc31f063a 0x130c2f9417790aa) (w 0x162627e84b78c62 0x18bc2f987930b85 0x28c36883c28b93 0x44c0e08239058a)) (q (w 0xc9402d81eb05ea 0x95c37d818d03e2 0x204c2fa462f892e 0x1e4c31c466f8b72) (w 0x19bc31785c78b8e 0x13042fb45c98b92 0x225c2e4862f897e 0x1e5c2c4c1af0b12))) (q (q (w 0x1714164875b050e 0xa1c2c445c98596 0x144416585c50592 0x924441800a8b8b) (w 0xea42e4829d0b8a 0x14443ad8287073a 0x12d439285308b8b 0x20c4288842d071e)) (q (w 0x2154288828709ea 0x3cc085810f0092 0xdfc12482ef00d6 0xed41fd8351069a) (w 0x1ae16585c50772 0x59402a80770cb5 0x1d6c14e88a3037e 0x17d202ac2cb0592))))))) (q (q (q (q (q (q (w 0x171a0b2c5b90ece 0x210c0f58165031a 0x63441a4165912e 0x18742f085bf0c2e) (w 0x5960b2818d8bde 0x17ec14ec2570bd9 0xb140e08165035e 0x1d6c143800b0176)) (q (w 0xed41f682cb0592 0x19642fa442d874a 0x19642f344b58b72 0x12d625a873f0b6e) (w 0x1a14082824f00f1 0x12d4005818d0e4a 0x1e5c21682f5056a 0xe2c1c88055054a))) (q (q (w 0xd6402280f30712 0xb24288875b050e 0xed41f6801f0596 0x11603583a50772) (w 0xf2442a85370a55 0x95c0b281c1058a 0x6bc25a82f50a22 0x18bc33740558bd2)) (q (w 0x6bc02a81058bb6 0x1141aa80210f2e 0xb2c164875b050e 0xe941dc83b507da) (w 0x1b7c084404580d6 0x70409882c500ab 0xbd412b81650652 0x17a40d78105096a)))) (q (q (q (w 0xe24082c1af020a 0x114003824906b2 0xee41da83ed003e 0x1d6c143806b074a) (w 0x1e16582c90a22 0xd141a387130be1 0x2ac26e819308c6 0x100422583c30892)) (q (w 0x1d543be839f07fa 0x125c25f858f0ea2 0x17dc2ed84fd07c6 0x1c8c2f985b90bde) (w 0xb2c164875b01f6 0x11600388510862 0x10e402b824b0589 0x1fd40ad80f90876))) (q (q (w 0x7c079810d021e 0xa1c0f083b9076a 0x1ae42882cb0a22 0x6d403583f310f5) (w 0x114124879705de 0x11ba003c007050e 0xea400581bb06ae 0x108c12f404589de)) (q (w 0x3d4342845b0176 0xd5c0058859057a 0xee41da83cb069e 0x1c2888287008a) (w 0x187c39f85ea808b 0x190c27a406b8bf2 0x1212079c3b90796 0xd940bd85990ab2))))) (q (q (q (q (w 0x115428886d903ba 0x4c61a7846e81f3 0x3e409884a508d5 0x11540d380f3074a) (w 0xa1c0038819008a 0x412003c2c90a22 0x5d418e864f0292 0xe444518071037e)) (q (w 0x1d6c00f83590712 0x8415082ef0a22 0x11614380070546 0xe941d8803b0179) (w 0x5dc18f87250582 0xa8c004817502e2 0xd342888287000e 0x81c3fa806c8077))) (q (q (w 0xae4201406d8582 0xe3403c81070d0a 0xdec03681d903e6 0xfb41fb838107e6) (w 0x2e41da846700ae 0x1edc3ff80711006 0x1141a6803b037e 0xa8417785110eb6)) (q (w 0xa1c00382a30042 0x1edc1d480f28043 0xa8c01081a708ca 0x862888287000e) (w 0x53435987f50211 0x2f409181088077 0x14441fd803b045a 0x38201dc3a9074a)))) (q (q (q (w 0xec022c61b00aa 0xbbc0df8019003a 0xa8c1d488671006 0x841dd83b9074e) (w 0xa1c28880070542 0xec38985888077 0x6fc00c801d008a 0xe7415082ef0eb6)) (q (w 0xf6440183a7074a 0xee41d488670776 0x1c15185110042 0x122c2f8401d850e) (w 0x1ac12b85f70be6 0x13dc0d78897064a 0xd94025838f0b32 0x19ec06e87f3008a))) (q (q (w 0x5c417a87250582 0xf64433801d02ea 0xe941d483a71006 0x841dc83bb073a) (w 0x1c15082a305de 0x1e143875b0a22 0x1f0a00ec2f70e7d 0xa7a010c889081e)) (q (w 0x13043ea403b9116 0x12e40683b8808b 0xc3417082370a41 0xa1c16486c680ab) (w 0x1b63fd846e80d7 0x148c29082330649 0x1e617e807189f2 0x1ad205ec2191071)))))) (q (q (q (q (q (w 0x124c43140f98512 0x41e1a78470820b 0x13cc1ce871f0581 0x48e00987c88213) (w 0x148403d81690005 0xc2c36786c905c2 0x11ba001c0550026 0x1561ab81bb09e2)) (q (w 0x39a0a4c4050df1 0xfc1f782d1016e 0x5d622886ea82cb 0x117c0bbc3ff09c1) (w 0x9dc0c384bf0b1e 0x64e049888c831b 0x6be0c082790525 0xb20dfc50d0f71))) (q (q (w 0x10742268821047a 0x71c450841708f6 0x126427e81cb06ba 0xa240cf82a4805b) (w 0x7ce0cc87ce838f 0x7c4089823910d5 0xa520f8c32503d6 0x8b60888707045e)) (q (w 0x20420080fd0f31 0xac41718111064e 0x20617b827d09fe 0x3f629182330a41) (w 0x44616382870545 0xd0c19e83150d31 0x8ce1458684845f 0x47402e800f108d)))) (q (q (q (w 0x34406b83270652 0xa5413c829b0286 0x1162cd8044846f 0x1e72124c27705c9) (w 0xfc4297424b87ee 0xa7e0cc858c84bf 0x1a8a15ac3f70705 0x1a9a06dc68f01b6)) (q (w 0x5c14c42bd8342 0xaea14cc34b002a 0x1bfc05a80e10e02 0x93e1678339049e) (w 0x2dc12f86a30d1d 0x634149425f807e 0x114c237418d84ee 0xbc2d842c1836e))) (q (q (w 0xc7e1c9839a861b 0x1292081c10301a9 0x11cc1b3435588e6 0xdee23984a286cf) (w 0x19021b4c47306d1 0x115c320438188a2 0xe2623986468707 0x19021c6c4830c81)) (q (w 0x121432043918902 0xe6e24d86408727 0x19021cec5150c81 0x1274320439f893e) (w 0xf2628986408763 0x19021e5c50d0c81 0x133c32041d983b2 0x100e268864087c7))))) (q (q (q (q (w 0x190220bc47d0c81 0x774320436386c6 0x74e0e9864083bb 0x19020ebc1d70c81) (w 0x1abc32041df83be 0x10ee36c8640885b 0x19a2224c5510c81 0x1e94320444b88e6)) (q (w 0x115e358864088a3 0x190222dc7bf0c81 0x81432044658e86 0x119e36d8640840b) (w 0x1902238c4d70c81 0x2124320447d8a0e 0x120e30a86408903 0x1902242c69d0c81))) (q (q (w 0x19d4320448b8c66 0xdb61b686408937 0x190224ec7cd0c81 0x1e84320449f8fde) (w 0x129643c86408947 0x190225ac6a50c81 0x1bdc32044cf8f66 0xde6239837889a3)) (q (w 0x19020dfc1bf0c81 0x11cc0bf417582ea 0x11ce1f683cc82ff 0x1d5409182f904a5) (w 0x9dc1498185052a 0x205c20085928247 0x48e434812284a7 0xe4217cc35f0eb9)))) (q (q (q (w 0xf2427a44d7894e 0xe7416244f1874a 0x48403b805689ef 0x15a03bc33d047e) (w 0x6240f8423f83ae 0xb4426841f18652 0x143605a82ba8a0f 0xcbe16c832f0d32)) (q (w 0x882289c7290681 0x4cc1934221846a 0x1f1a17dc2fb046b 0x14b228ac16506ce) (w 0x1ae4347806900ea 0x1ba413783130e52 0x119a034c2d903a2 0x9be0ec84830752))) (q (q (w 0x46a189c3ed0859 0x216208dc2cb050e 0xecc1b443ab8756 0x7a2216c34f056a) (w 0x13b41ea41e98472 0x6540c2857687ab 0x194c260807d0802 0x11f2233c8170cba)) (q (w 0x38223ec39f007e 0x1ef434787290e1e 0x13b614382cb0d46 0xa8a296c15f0e69) (w 0x67e144819f05a6 0x1dc40f780290a8d 0xa1c16482a28a5f 0x154600386608a6f))))))))) (q (q (q (q (q (q (q (q (w 0x8b613a81870459 0x8040ff84a10081 0x9160d68223048a 0xea2acc0fb0319) (w 0x1a8a01dc21905d2 0x36634781d501b2 0x162614382e90541 0x2522ccc2d50e9d)) (q (w 0xbec33e45b18322 0x162616385888b73 0xdc214fc29f0989 0x5d21b8c49907d2) (w 0xd8c1c645c5835a 0xfcc31d45c78792 0x5760ae863a87e7 0x18ea299c5330c75))) (q (q (w 0x56c31d43f587ea 0x55e0ab863a82b7 0x18ea212c4250c75 0x109c31d44238846) (w 0xfe61fc863a884f 0x18ea1f5c3eb0c75 0x58431d44398872 0x5460a8863a82c3)) (q (w 0x18ea0a6c14d0c75 0x110c31d416382c6 0x10fe21f863a8887 0x18ea220c4410c75) (w 0x10c4217443d887a 0xfee21883fa885f 0x8ba218c4310a69 0xb3c12f422f859a)))) (q (q (q (w 0x14d6282867e84bf 0x14b22e4c5050f0d 0xb1c01d452d85b2 0x10b61fb842c8077) (w 0x45a06cc2d901b1 0x124c18641178a0a 0xf1e28083c6861b 0x11ca001c5050005)) (q (w 0xe04365436386c6 0xfcc25a44738736 0x12d60d8870c8927 0xeaa2edc16101c9) (w 0x6fe1d281bf0702 0x13d21d5c4970fc5 0x1bfa203c4070812 0x178619e8343062a))) (q (q (w 0xaae26e82ab08f1 0xd9224dc1d90935 0x179e26781d90de6 0x2600280090379) (w 0xd240dec57f0b19 0xf241d283628bd3 0xb8e18582e286c7 0xe7427a43c984fa)) (q (w 0xbac33b45eb850e 0x17ce1d386488bdf 0x13122fac2d501c9 0xe7424d45f78956) (w 0x138403f82948937 0x61c0cc845f04f6 0x46403e853e8333 0x2094257824905c2))))) (q (q (q (q (w 0x149208cc0130302 0x18410d4249877e 0xcfa170c83d064e 0x96438243bf82ba) (w 0x41439d818b04a2 0xc360e5802f061a 0x5460a8816300ad 0x199a0b1c4f90a45)) (q (w 0x12be0e58491015a 0xf1a1e6c4250799 0x8b21e3c3df0836 0x123c23a422d85ee) (w 0x11c405984a488eb 0x5c00a829a88e3 0x54c05c8056802f 0xfd41da40b98166))) (q (q (w 0x17bc3da870a82a7 0x12ac23a44a585a6 0x139c1384475895a 0x4ac1d4824304c6) (w 0x126c1d8826f0916 0x4ae1ce81d90906 0x12fc2078543053d 0x90e2618095812a)) (q (w 0x2c42af85570141 0x161417c40a180f6 0x2b405485470e0a 0x1f7c3dd87d484c7) (w 0x21c2137c4bf0526 0xfdc07542718836 0xec42f642f9807e 0xf74138805e8907)))) (q (q (q (w 0x1cec29e405f8836 0x62e0f382610316 0x16da0f3c38108d5 0x98634085bf05a6) (w 0x20ca138c2670d1d 0xfe4399449b85aa 0xe262168388895b 0x27408082210fc1)) (q (w 0x1cfc37d81890e96 0x2a04ec5ed053a 0x115c3f281ab033a 0x121c1c4803f05a2) (w 0x17b42d8863c8203 0x6762eb83f50f8a 0x25431e81ad0495 0x6762eb85fb033a))) (q (q (w 0x59415a836908e1 0x67404e8723007e 0xfe2eb822d0c26 0x18f42f685a70fc5) (w 0xb44116861282cb 0x1f141a28165095a 0xfd401f81570fe6 0x130c04a818c807f)) (q (w 0xd7408440958c7a 0x1394168812b03a2 0x4ae04086128213 0x2c31a83df0212) (w 0x19ac32583b50caa 0xfd41908187111e 0x42604a803f0c56 0x17b414e809d03e1)))))) (q (q (q (q (q (w 0x1f4c1aa81dc813b 0x21643cf81a50426 0xeec35e86930016 0x17ec1fa888f0cd6) (w 0x214c1168613013a 0xfc04a81090bda 0xa0c2e5403f8186 0x20740ba4095807e)) (q (w 0x4260c6863c813b 0x1dba0b2c095013a 0x1d2c39b80cd03d2 0xa740c483290e7e) (w 0x6362f6803f0b96 0x191204ac0950211 0xa3c079410980f2 0x6fc1d940f38752))) (q (q (w 0x676146836d07d6 0x2c0dc818d0bf5 0xe0408480f3033a 0x8b4309839d012a) (w 0xfc148816505be 0xd5c03640f38642 0xdcc43741098366 0xe6411e82390786)) (q (w 0x31406683ff07fa 0xc9409f80cf0ede 0x164c10f82990652 0x15042c385810b2e) (w 0xa4c22e88370336 0x64c13b82950136 0x172c0798095030e 0xd7431a40cd807e)))) (q (q (q (w 0x11e41f983eb0c56 0x59c227816910f6 0x9dc1498109019a 0x17b404a80f3030e) (w 0x18ac1f98688819b 0x3cc0668487091e 0x128408340cd812a 0xe9428783cc819f)) (q (w 0x197c31a410787d6 0xee41f58345027f 0x1c541c783a70d26 0xbc1aa881d0fa6) (w 0xfc2e5836b07d2 0x33424881e3012a 0xfcc3e2403f81e6 0xfe04a803f0c56))) (q (q (w 0xfc208840d0231 0x25613b82950ca6 0x17dc0cd87090f4d 0x11411b81930136) (w 0x61c01f840d012a 0x6541a58030819b 0x1f54262857f0a9a 0x195431a847506ba)) (q (w 0x5d424780cd0b96 0xfc0c383e5081a 0x5f422e80950bda 0xc4067862a8063) (w 0xc60be80950bda 0xd3c02540cd8526 0x12e04a85ed0942 0x8c42fb81cd08ed))))) (q (q (q (q (w 0x50c3f88767008a 0x9d426e845d0cb2 0x123c206827b04f2 0xfc1f280cd013a) (w 0x18ac04a85ed030e 0x3409f40f38096 0x172c04f8655002a 0xa6c04e848f01e6)) (q (w 0x12c31583e50822 0xc4066827904f6 0xc604a85ed007e 0x12fc13781990fa9) (w 0x5c1a4404b892a 0x2760cc87de802f 0x118408087cf0b95 0x15fc3098017013a))) (q (q (w 0x130c40385fb045a 0x12c31580950bda 0x5e01f80310c7a 0x19ac32a82cf0181) (w 0x14c03a80eb01c6 0x1ff2018c3bb0fda 0xfe16880b7090a 0x7fc0d584c30bf5)) (q (w 0xa3c146800b006a 0x18f424e81d905a2 0x25601f8365099e 0x191435f83f50a59) (w 0x141c22882f5062e 0xfe01f8635012a 0x7fc06c80390a25 0x11f401f409585a2)))) (q (q (q (w 0xa3c146885e807f 0x53c05a80e0813b 0x33604e82d10d32 0x7fc06c82b701c1) (w 0x276168809d019a 0x336362843107e9 0x37415e81090015 0x33416883330166)) (q (w 0x85a066c09d05a2 0xee41ac82250716 0x2c16880b905e6 0x36c27680e1006a) (w 0x139435086a30666 0xcb4168809d057e 0x130c2f840f3819a 0xdec10441018c4e))) (q (q (w 0xfc06680f301ba 0x3361fb82d10666 0xb4419c83170861 0x382066c0cd01b6) (w 0x1a6419780b503f2 0xfd406d82d1019a 0x1ca435b856f019b 0xb4419781ff0072)) (q (w 0x1b54072409d813a 0x75434782d10a5a 0x1e5204ec0cd013a 0xf7c1ae848f09f6) (w 0x36613880d8819b 0x2d415c855b00ad 0x1a64195850c81b7 0x36411782d1012a))))))) (q (q (q (q (q (q (w 0x27406d4095813a 0x144a06dc09503aa 0x274168803903f2 0x36c070809501b2) (w 0xaea04ac2d101b2 0xb440fa80390e52 0x1a3c070409d812a 0xfa06cc2d10d46)) (q (w 0x2cc06c40db86f6 0x2540d080da81e7 0x2c0d980da8213 0x36e04a80f30212) (w 0x3ae0b083f501d5 0xb4417c410985a2 0x18fc2818630827f 0x1ca412684c70d16))) (q (q (w 0x5f409f815f0d1e 0x4fe12f803f012a 0x42409f83171129 0x7ec1a287b702e6) (w 0x1f94250809503ee 0x1ba4005410985a2 0x42429687290e2e 0x36c2d483f70fca)) (q (w 0x1a6435c40db85a2 0xfdc36980e90016 0x3cc34d868f05a2 0x3a601f851506d2) (w 0x1432079c0f30015 0x5c435c8699062a 0x402084c09505a2 0x81c0e084b7019a)))) (q (q (q (w 0x36405180b50d32 0x3a407981b30356 0x25401f82d10a2a 0x2a01fc0db0212) (w 0xfc04e80b30032 0x3741da4019812a 0x640fe806909ca 0x6601f809d012a)) (q (w 0x3da01fc48f0c55 0x23c4048127080a 0xb4405b83ad0172 0xd41f780e680d3) (w 0x1a201ac0b705a2 0x7540ec83f106ce 0xa3c379853910ea 0x2dc35480350016))) (q (q (w 0xd631a82d10a2e 0x103c44487510b71 0xd941c94069897e 0x276203840a812b) (w 0xc5439486990079 0xfac360403d859a 0x3361f586788173 0x20e04180ad0745)) (q (w 0x3660ab83f5087d 0xeca06dc3f50bb5 0x1df43e440e987d6 0x194c0be806c81e7) (w 0x7641cf803c80db 0x1de03b833a807b 0x19c2080c4990ebd 0x209a084c4ff0922))))) (q (q (q (q (w 0x4c0f641278502 0xc329400d801a 0x33628780cc827f 0x53e1d283d90769) (w 0x15ea0abc38108dd 0xe4a070c0e10146 0x4406b415f8972 0x47a008c349002a)) (q (w 0x47e0548117083e 0x16320b2c3f30be5 0xa4c0cc845f02ee 0xc4408f4167897e) (w 0xe941fd411f826e 0x180a09bc3b90776 0xb8a0b4c5fd1102 0x57c2b6417184ee))) (q (q (w 0x2c1b2835503ba 0x11bc42c834f06ae 0xea41d3886708d6 0xa1c27784e5074a) (w 0x39440580e682bf 0x5d61fe843682e7 0x17920bbc4b10ab9 0x19b20c6c0350f8e)) (q (w 0x6f41a5419987d6 0x68641d8546833b 0x8120d5c4bf0cf9 0xc020d9c5e703b2) (w 0x107443b41bd881a 0x5842998340837f 0x74624584d0839b 0x15a0eac2410bbd)))) (q (q (q (w 0x6b42fd41d983be 0x7a628483d2835b 0x7c61988335044d 0x1a520d2c1a50bf5) (w 0x14820fac2d50fd6 0x163a0fbc4f905fa 0xb042fd41f987fa 0x7f612d821a83f7)) (q (w 0xbf439f883d04fa 0x19f425581f683ff 0x20fc2078133027a 0x1fdc18180708267) (w 0x13e408a852280e3 0x1c6038813305fa 0x10d43e184ab0a3d 0x13e41928329028a))) (q (q (w 0x13e4191885a822b 0x1c42068115107e 0x4560db85fa80e3 0x4ce13e82f705c1) (w 0xcea01ec03d03a1 0x1c42df413d8e52 0x2be09380ae80e3 0x27a0a2c127013d)) (q (w 0x1ec084800d089e 0x72c248880f052a 0x8c4382407b84ea 0x31c062800d055a) (w 0x4143b287aa818b 0x41c28f863e818f 0x1134262840d07fa 0xc3412c81a0820b)))))) (q (q (q (q (q (w 0x18c40638231020a 0x113c05680a906b6 0x1234326866708f6 0x124427f88230212) (w 0x1e12082c5cb0396 0x16041a5410780a2 0x1bb41b9800d0a92 0x186017806100ca)) (q (w 0x31408383230dd9 0x72c248830d00c2 0x1dfa030c2310152 0x14f42a58025001a) (w 0x1841af85830b0e 0x72c06382310152 0x147c2d9400d8922 0xe941e780cd082a))) (q (q (w 0x5f409883d90b5e 0xd6c00680cb03da 0x19340518445089e 0x208c333810908f6) (w 0x11740e5849109fe 0x32030c5cb020a 0x113c326810508ba 0xf9c23d88230212)) (q (w 0x172c27f84af00c2 0x360e584910cce 0x143c33c864906cd 0x21b2030c3ef074a) (w 0x72c333811d05fe 0x1934032c109089a 0x5f43ab40a98922 0x31617583950936)))) (q (q (q (w 0x104403d85d50c0a 0x3406180a90c3a 0x193417a81cb091a 0x2114300407b8922) (w 0x7d432a8603005a 0x1ee03d800d0c42 0x18842eb82eb0c0d 0x1f5203dc07b0822)) (q (w 0x194414981271022 0x13740e584ff00f6 0x10da03dc109089a 0x19403d40a98842) (w 0x1f52032c4910c9a 0xf741af8585089a 0x72c23d810907ca 0x19603284ff0922))) (q (q (w 0x11ba03dc35d08f5 0x424383844502fa 0x123431e862b069e 0x124427f81cb00f6) (w 0x19440c780ae818f 0x42422782750526 0x3406181cb09fe 0x123431e40af818e)) (q (w 0xb54356870c818f 0x1ec315860707f2 0x19427f84910396 0x18d405780c7001a) (w 0x340408620801b 0x1ee17b8622801b 0x3603280b90019 0x1962da80ad0ba5))))) (q (q (q (q (w 0x1bfc03282ed077d 0x14cc2718425084e 0x143c21283d080cb 0x2be30c83a507d6) (w 0x31e20784ab0789 0x130429782590999 0x2b405780650bf6 0x131c06385cb1046)) (q (w 0xbd436486e30f16 0xacc05186630612 0x124432281cb04fa 0x13fc0e586c9001a) (w 0x63c0c0814480cb 0x1824057c65d0ca6 0x31c065c5d9018a 0xbd436486e300f6))) (q (q (w 0x6c02140cd8186 0xeec071837d00ea 0x14cc0b083f50886 0xacc05181e30c42) (w 0x124403280cd04fa 0x72c331878b001a 0x104400dc27d09fe 0x7b42bc818a8087)) (q (w 0x324028855303de 0x1460e584910282 0xc1c33e83a30961 0xab2032c30904fa) (w 0x19203ac02910e2 0x208c371800d081a 0x13fc0e582b3015a 0x198c00d83e700ea)))) (q (q (q (w 0x1e2c028849104fa 0x198c18482b30dc6 0x13fc0e5882304fa 0x11b431e40658036) (w 0x98a064c1ed02fa 0xdac0648029004a 0xd6c1b383750e8a 0x13ac34883d706f2)) (q (w 0x18d4287853109d2 0x342638065082a 0x28c33182f50dc6 0x9f415980ad0922) (w 0x162a014c4ff0396 0x13342b283850966 0xc2413e80750aa6 0xa601485ca80cb))) (q (q (w 0x168c2d0808302ed 0x10cc05680a902ea 0x208c1f3805100ca 0x3402180290b9a) (w 0xacc36486e30f16 0x6c13e86630612 0xa627f84910396 0xbd436484110195)) (q (w 0x13fc24881cb0036 0x198c03d80290186 0x1e2c310405184fa 0x1d6057860280cb) (w 0x7a422380af0c09 0xacc05183a500c2 0x143c06181cb04fa 0x198c17a80c500ea)))))))) (q (q (q (q (q (q (q (w 0x18606181cb04fa 0x173c16a87110d05 0x2bc28783a50cf2 0xf7403085d10ba6) (w 0xacc05183d907ca 0x13fc24881cb04fa 0xddc1b340618186 0xe9433c80e7076e)) (q (w 0xa8a03ac50f07de 0x7b40be88010f02 0x17443418023006e 0xb5403a85d3005a) (w 0xacc05180af0b9e 0x13fc24881cb04fa 0x2ba011c0610186 0xbd406286070186))) (q (q (w 0x8c0e5827d0cc6 0x10c03284ff0922 0x6e00d802900a2 0x1884011c0170c0d) (w 0xb600c84db0053 0x17ea01bc2ed0c59 0x15ec17a80370fce 0x5c31087d70146)) (q (w 0xed2016c02d0c26 0xb601686071006 0xce408581250d31 0x28c0aa857b05ea) (w 0x5c31080190c26 0x205c2b48884806f 0x10e44d840d04a6 0x73434c842701b1)))) (q (q (q (w 0xc2432280430a66 0x3ec2bd86cf05ea 0x5c31080190c26 0x28c01b82ed0bf6) (w 0x55407280170c42 0x181a01bc0170c42 0xb431e8037096a 0x181a01bc3f5005b)) (q (w 0x1c8a021c0170a6e 0x1f642fd80430362 0x184a021c0170c0e 0x17ec01b8043037a) (w 0x10e00b86070fb2 0xbac2fd87af0e45 0x14602186210fb2 0x7041ae83cb08c9))) (q (q (w 0x27c32281270742 0x18f40ca81851102 0xa4c31583650c6a 0x226c1fb83ef032e) (w 0xf6406180fb006e 0x181c13a84ff005a 0x188400c861300a2 0x10c406d40378086)) (q (w 0x38406e80390d76 0xbb4316873105ea 0x181c01b85fb0d1a 0x184c0aa802d00a2) (w 0xb602186210032 0xa201bc0170c41 0xb601682d705b2 0x1dec2a881ff0c89))))) (q (q (q (q (w 0x5c30380fb05de 0x14609986128087 0x5c30380618592 0xfea032c1e30c42) (w 0x33c1da817f0dc2 0xe3c31e83a70b8a 0x1b9417a84a9097e 0x19143cc829f0446)) (q (w 0x5f404987690006 0x3ec1498295081a 0x9d40c3802d0b96 0xb4c30382cd0c26) (w 0x19417682690432 0x1914299833e8007 0x1d640f817105ea 0x1d403dc0b90c69))) (q (q (w 0xc0ae810b01da 0xb42e5826905da 0xb4c30382cd0c26 0x654420400380ca) (w 0xa4c32e8253030a 0x172c00185fb00eb 0xb343098275005a 0xe03282d30c0e)) (q (w 0x1e0f1800700a1 0x1882028c0030d2d 0x18f2032c007094a 0xa7c05e84bf048a) (w 0x17ec329840d0326 0x5c31082670006 0x17ec176802d0b96 0x1f6c0ae8159008a)))) (q (q (q (w 0x19430380170c42 0x43a032c02d0b96 0xbb419c86bb0092 0x19400185fb0d1a) (w 0x9dc03a40658642 0x14404fc60700eb 0x2a6032802d0b96 0x2be260889d102d)) (q (w 0xbac016809f0b95 0x181a032c0650152 0x1943108017000e 0x43c0248728800f) (w 0x17ec34682ed0672 0x3b40b840658642 0x19417686130216 0xc07d80af0bf6))) (q (q (w 0x1c218815d0c8a 0x17ec346879a813f 0xc8407d815d015e 0x14fa054c003013e) (w 0xc2c0b88117110e 0x9dc14a80930136 0x17ec38c80648127 0x103404980750c26)) (q (w 0x27c13b80a90526 0x1c322800301f6 0x181a001c02d0b96 0x1c8a001c003094a) (w 0x1dec021861300d6 0x188400b860700a2 0xbc4001c0fb0006 0xb622c8212800f)))))) (q (q (q (q (q (w 0x6a409985370c25 0x5c30381e3000e 0x18434b40078c42 0x1c00b860703c6) (w 0xc42740078c42 0x191407f8170802f 0xbcc13483410d76 0xfd4296829100e6)) (q (w 0x58416c80eb01b6 0xc2eb80990b96 0x1912021c0070ca2 0x28c02185330d9e) (w 0x2642e582d901b6 0x1c00185d70ca2 0xa8c14587ac8087 0x6c400382d3033e))) (q (q (w 0xba42fd84c30c7a 0x10c30382d30d2e 0xa0c2eb4043800e 0x1c00c85cb0006) (w 0xec035837e8007 0x184c0f180030c0e 0xe00b80070086 0xbc080821f03dd)) (q (w 0x16643a0800a800f 0x5e17482d50fd6 0x17ea021c2e90bf5 0x9b42fd405185da) (w 0x1960da85fa80c3 0x17ea035c1a30bf5 0x88c2fd40738456 0x13e02785fa80eb)))) (q (q (q (w 0x852049c2290bf5 0x9a42fd409f8432 0x13602685fa8147 0x17ea054c2650bf5) (w 0x1242fd40af8422 0x2f637f85fa8093 0x17ea062c6fd0bf5 0x1bd42fd40c98dce)) (q (w 0x33638d85fa8197 0x17ea067c8830bf5 0x3e42fd40d985ba 0xb601685fa81bb) (w 0x17ea070c2190cad 0x12042fd40e3849e 0x2610c800881cb 0x17ea01dc03b0bf5))) (q (q (w 0x16242fd40e78bc2 0x3e63f485fa81d7 0x17ea07fc1b90bf5 0x5c2fd410183e2) (w 0x3860708800802f 0x782082c06b0f6d 0x142c312410980ca 0x47601781d5022f)) (q (w 0x2a08bc1170c19 0xa92092c28b00ca 0x782084c0dd0212 0xee2032c06500d6) (w 0x17b2035c5910212 0x1fc2aa41278006 0x4c6415889080ff 0x4ce0c981f3100d))))) (q (q (q (q (w 0x46613b81190ca5 0x51626083db0fa9 0x29e053809101a1 0x21f2031c0630731) (w 0x21c408341718416 0x19603283b682eb 0x154a0bbc2551059 0xe94189417f837e)) (q (w 0x62e2cd8546830b 0x3ca0cbc3c10b1d 0x63c0c087510eaa 0xa2439040f38ca6) (w 0x13e413b81668303 0x5760ae85d6831f 0x4c637d889f0261 0x175c08a87790eb1))) (q (q (w 0x686175884e833f 0x15b20cbc35d032d 0x175a057c1db015e 0x1442eb41a38132) (w 0x6a644085e480a3 0x9f417b81fd1079 0x5ce0598172836b 0x2fa0c0c1810015)) (q (w 0x9aa05fc1210172 0x53c2d74121889e 0x4fc32e414f8186 0x414032413f84ea) (w 0xfd416a870c80cb 0x6e60bc84bc836f 0x2ec1d28407011d 0x6fe3ad85d6837b)))) (q (q (q (w 0x175a070c2d501c1 0xe9c0a9410f821e 0xed43d8810882a7 0x4262798108839b) (w 0x7ba0b8c80502e1 0x191202dc4cd00b6 0x15640d141d1884a 0x4ce0998277052a)) (q (w 0x7e20c5c18b1131 0x1d4c43641a3886a 0xf0a0eac4bf0ea2 0x1dc15f41db8346) (w 0x1de16382871096 0xb94270824901a9 0x5ac0b6805d10e2 0x194c17b819b0316))) (q (q (w 0xa0c3a9827701e6 0xca432c8231081a 0x8dc04d81930286 0x1760c3813307ce) (w 0x104c07785690b3d 0x66c0b582e50802 0x197407986530136 0x1740c982770eaa)) (q (w 0x17609182830266 0xd92077c4230c89 0xd601a84cf077a 0x2561c084930129) (w 0x15aa037c06f063d 0xb3401e40f38006 0x2be0d280ae807b 0xaaa091c3e90dd9))))))) (q (q (q (q (q (q (w 0x13cc43f413389b2 0x5b627e847482d7 0x5ca01ac0350365 0xa3c0de4005800a) (w 0x61e10e820e82e7 0x19ca0b3c4f902cd 0x1444322418b87da 0x6ce28786448337)) (q (w 0x19120dec5190c89 0xf2c32241e98a36 0x7c618b864483df 0x19120f9c4030c89) (w 0xc7432241f78852 0x7f618c864483f3 0x19120ffc31b0c89 0xf8c32242058856))) (q (q (w 0x8462998644840f 0x1912109c4270c89 0x14a4322421589c6 0x86e29586448433) (w 0x135210ec5270c89 0x1474217421f8a3a 0x88e28e84308443 0x175a07ac0f50bad)) (q (w 0x13c2eb40f181e2 0x89617585d6809f 0x175a0aac1550bad 0x1342eb415982b2) (w 0x12602485d6809b 0x175a0a5c14b0bad 0x5342eb415b82b6 0x42e08585d6829b)))) (q (q (q (w 0x3da086c10d0bad 0x7441b240f781f6 0xe0c103821d0726 0x4b6096822081f7) (w 0x19f401380150419 0xf840694015833a 0xd741f0836e81a7 0x7440c583ce841b)) (q (w 0x8761d283eb0366 0xd8a113c23b10b9 0xe3a096c185025a 0x7c410d4185837a) (w 0xe042f542298336 0x7fc0fe80568457 0x8b61fa870c83fb 0x6660e881b30331))) (q (q (w 0x76308801d0c39 0x7320d9c01f021d 0x1bec093422f8ef6 0x8e60d983ba846f) (w 0x9060f882110681 0x81c0de81b90725 0x6d4308424583de 0xa1c19084c3003a)) (q (w 0xa24145800b1036 0xc3ac401d8046 0xc842c887b70186 0x6d6011828b0512) (w 0x47419385ad0355 0xfac207825d04aa 0x4ec1ec84110652 0x6d43bd812703c6))))) (q (q (q (q (w 0xd4427983b5050e 0xa2c14485910016 0x184200ec023003a 0x206c143801d0102) (w 0x8c144828b0016 0x71409081ec803b 0x8e058854106ba 0x2c60f8819b0431)) (q (w 0x52c0ac80bd0279 0x66c03b40e781ce 0x13fc34f407783e2 0x486027810e823b) (w 0x8bc03583f30365 0x6ae0778228827b 0xd0c19e81ff0179 0xfd411780288367))) (q (q (w 0x6f407d41b58e46 0x77c16240fb83de 0x434345808703f2 0x7c0be810500ae) (w 0x66c0a6815b068a 0x4f4035875907e6 0xa43bd81cd01b2 0x6d431085cb003a)) (q (w 0x21e31e84c30c7a 0x188404380690c79 0x1a041534087824e 0x4163bd82a681b3) (w 0x39a043c003010d 0x2fc21f410d859e 0x8a205fc1d1043a 0x2f410980b507aa)))) (q (q (q (w 0xf8408140b58482 0x2fa056c0ad01a6 0x10c03b40bf87d6 0x18f4397860680ef) (w 0xb540d940d3824e 0x40e021821102c2 0x34e04380d30b96 0x7bc0de82070431)) (q (w 0x84c0e880c0829b 0x181c21f80e10bea 0x21c0b082a90422 0x172c31e87e707ea) (w 0x21cc30340c181a6 0x21c31e810301a7 0x574028833e81c3 0x1dc43985ba8207))) (q (q (w 0x16f431e80870422 0x2d2070c0c101c2 0x66c0f882cf02c2 0x38410885df0b6e) (w 0x2d639180c1010e 0x1b8c083876d0e79 0xc8427f827d0ed2 0x7f402c82f5092e)) (q (w 0x30631e80870c26 0x40c0c88099052d 0xcfc02182da8133 0x10c0e640e18682) (w 0x38421c80990c0e 0x8440618213017a 0x3430940998c26 0x472070c4c703e6)))))) (q (q (q (q (q (w 0xd9431a838d0382 0x10fc1f983eb094e 0x7bc10d84e904fa 0x3840a88613001a) (w 0x30404c8215098e 0x26631e80870422 0x18f4108807701a5 0x1de04380b50132)) (q (w 0x21e30380f30ca5 0x18f42618077024d 0x6642d740778006 0x7bc27a409986ce) (w 0x17fa05ac445088e 0x75431e40c18486 0xd62069c62100ee 0xa8406780df0242))) (q (q (w 0x7341fb81090772 0x37c08240cf8ef6 0x7c067810f024a 0x4240e683b907ee) (w 0xc9200fc77b01ba 0x49a067c1eb0dde 0x1dcc15240d381a6 0x89406c40df838e)) (q (w 0x5640fe40d98642 0xcf2070c33b0686 0x432079c1fd0296 0x81c1c8410380a2) (w 0x49a082c1ef0706 0x2f2086c63d10e6 0x144070806101e6 0x10c44580d880c3)))) (q (q (q (w 0x36406685b681b3 0x172a066c32104c2 0x1c8c04380d3002e 0x366202810a802f) (w 0x2940e181070ed9 0x7f415882af00b2 0x118a02cc32105ea 0x135a05ac0b50f82)) (q (w 0x5e410b8247069a 0x13c090810100d6 0x13a40f481bd071e 0x1c0c1458677016a) (w 0x18f424b81e302fa 0x10c06e81090552 0x34c043801b03de 0x85a027c1270e46))) (q (q (w 0x1cc19b80a9029a 0xa9c3c1804d0126 0x1b8c3b48059009e 0x13fc06e801b04fa) (w 0x34c39180870086 0x5c093863d092e 0x5c0758612802f 0x10440698723010e)) (q (w 0x3641b1401780ee 0xe5c033404f825a 0x132a015c1410056 0xc2c37185c90832) (w 0x19e0aa82f880b3 0x1ae282830f0a45 0x59a033c2d900cd 0x1ce00b863d04ea))))) (q (q (q (q (w 0x17fa03bc18f0c79 0xbf42ff4087907e 0x1d340d183268127 0x2a600b82fd0f12) (w 0x4f205ac0b301b5 0x10e391804302ba 0x34e27b80f103b1 0x1b8c2e484bf0995)) (q (w 0x5c27c840f1052 0x36630981270c7a 0x1c8c06c80eb0c0d 0x10c30340d9821a) (w 0x1722021c10d01b2 0x182c41486e30996 0x5c27c863d097e 0x18e031809681b3))) (q (q (w 0x1d3406dc0430c41 0x10c00b80dd80e2 0x103c03480d881c3 0x1c8c3358065105e) (w 0x8411a40658c7a 0x222420780170cfa 0x19406084bf0f22 0x10c07080170c7a)) (q (w 0xfd406e4021824e 0x8600b80430042 0x5c03884bf0151 0x19631e80db0086) (w 0x24c04381a302c5 0x7c1a283ab097e 0x8403283f50776 0x49c39180170c7a)))) (q (q (q (w 0x12cc02c401f8086 0x42c07682e70b92 0x55427c872300a2 0x86309801f002e) (w 0x103436482270b91 0x7c00b80210b7a 0xfbc02782388043 0x554028801f002e)) (q (w 0x12c31240438e46 0x18f402185e500ce 0x10e00b801f1102 0x10c02cc6550c05) (w 0x33400f80171102 0x10e01086130e46 0x56435e823f0b8d 0x13c1f6839f0296))) (q (q (w 0x1c8c028801f002e 0x13c02585c0809f 0x7c44085c30c7a 0x16f42db85bb002e) (w 0x1c8c01080cd0086 0x5c11181028043 0x16ea021c723003e 0x18f4075804b831e)) (q (w 0x10e02180170e46 0x6c30940218042 0x1cc02c40218042 0x8406686131102) (w 0x13e00b8723003e 0x13c01080cd0095 0x10c00b863d0e46 0x14d411d878e8043)))))))))) (q (q (q (w 0x5c00f85c90d92 0xb9c04185668087 0x10c25984b1014a 0x13e413e85c90d9e) (w 0x10e00b801f023e 0x1aa009c01301ad 0x7c00b8141086a 0x20c03f80d08097)) (q (w 0x7c2068042809f 0x3c06a40438042 0xd7c00881330d16 0x5c00f888107ce) (w 0x1a2a007c63d0912 0x3c1a380270026 0x138413f82810a82 0x15fc2c2804b009e))) (q (q (w 0x13e42a2858d0aba 0x111c00b888107ce 0x3e00f840d0c7a 0x3c008c4bf0c79) (w 0x3e30980210086 0x1774166822301cd 0xec00b801f00a2 0x5c03b800f0e46)) (q (w 0x4012878c8027 0x180c1b186008003 0x106c219836106e2 0x215c00b801f082a) (w 0x5c27c858d0b0a 0x18f425f801f081a 0x4f 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,5638727773255976159525384912838661),(1,169),(2,65289373785582407280435347),(3,3837251554846148182041),(4,810740302977589293),(6,60480052191273),(7,125357279068188),(8,1867883),(9,125357277904924),(10,17614299425298072182278698442621698073),(11,1867902),(12,106115154387097),(13,6912663593),(14,12013019161),(15,1867872),(16,125357277806616),(17,36266609340486183654442706781542286865915007008772),(19,8412526001623065239577),(20,1573044),(21,3578997139462407987212),(22,8670771446647633502252),(24,7969934802128762831001),(26,8449509606851800801382),(27,1572917),(30,8449514115399230496870),(31,13422633063),(34,53329871085593),(36,79724055724060),(38,77524495597596),(40,106115556016156),(42,125906430894213),(45,20937592543553152504557237182979645470),(46,4362510361),(47,38387232132428803246161937),(48,9445602261630898765852),(49,831924723866438066917037252613),(54,15369535541),(55,14027391117),(56,105563317854232),(58,846773498378747948),(60,8523661377),(61,786518),(64,532535),(70,13154607251),(74,609138438864246821282439282784),(75,3246811622151735681029),(76,7379382245903326511193),(78,75566940541934164793508018),(79,128654538793005),(80,212942009174246711825828847620),(81,106114751733804),(83,3247018787734594723859),(85,26295833830209098598187012),(86,3210062261836776153096),(87,8449433042359063699500),(88,9445858996500970266750),(90,7121271975398905897056),(92,1761376),(94,106114751643692),(95,9445701339724934791264),(98,8449478081654275063852),(99,69276682010653),(100,125907840032812),(101,1031427680909017132),(103,4989928379747691700901810633252900),(105,3854110964551113968865206933962780),(111,846776247090708612),(113,3914975527545966587204890070974505),(114,1031432078149599276),(116,14430011488),(117,106115154485292),(119,122610244370528),(120,87421577486364),(122,120406926319644),(123,119857371897885),(124,55012803315553413962596396),(125,77379923325862104066211936),(126,572022030707703857),(127,125909249073196),(129,9445602261082954891292),(130,1058473466921992294),(133,103364831690780),(135,103364831576092),(136,106115154485412),(138,125906229436460),(139,7896107283533552689177),(140,405353106273173525),(141,1031424932129742981),(145,328785314934104084),(147,40),(149,1491009),(152,436884901674197033),(155,109964317360225),(159,69822679785516),(162,436878303933120516),(163,1765446791144415257),(164,14966546578),(165,106113677910044),(166,1153050709974827110),(167,13422501913),(169,14698094688),(170,106113677860892),(171,125907236061286),(172,106113677795356),(174,106113677393948),(175,1031440325426978984),(176,106113677860960),(178,125908779868256),(180,7896026217644439642164),(181,1031440325762523282),(182,58830785011785),(183,56627869065251),(184,2109610785746456650295462253019144),(185,9076816018191838273683),(186,240188780625039931406190739486),(187,3837386673830488252424),(191,7950996747800424300402180851351568),(192,75566940555438364055191684),(194,138003340689534),(195,10994736874783047458850),(197,1108007568553877654),(198,891813341801660456),(201,3556974611),(203,292185889606031205682068922396),(204,118210788573280),(205,16577388670),(206,477436542123024388),(207,69218087537905726451449884),(208,106115557138529),(210,125905155678252),(212,7895963138110584709160),(213,77380476813767555505176672),(214,125905424130092),(215,3557105699),(219,8449478080003866566752),(220,75566645434563578626900135),(222,16846250110),(223,106115154485276),(231,30829600855720030204215300),(233,92919941062758),(235,96218610196582),(237,292185889052588347771976908822),(238,100616522457190),(240,14161297540),(242,10846928735012479344649),(243,127558718095462),(244,16846119038),(247,16576921702),(248,106115691372670),(249,131403384602726),(250,1031430430157873305),(251,122610245099646),(253,1058471819668267052),(254,106115691053182),(258,122610244640894),(259,131407411134566),(261,3691372589),(262,31435871731112847029248008),(264,141300197212256),(265,122606217838688),(271,131407344418943),(272,1004422574275289185),(273,17248018529),(274,106115557138460),(276,9445858987704877244542),(277,9224403476630446973030),(278,8449437547607220232288),(279,118759402864668),(281,99516138307731),(283,4362444832),(290,71032730722493573784125542),(321,3557007385),(353,2056388),(381,4362330141),(386,69825498456095),(426,128106527785063),(435,13423403111),(440,360328107062009881),(448,15369789542),(451,27179958362),(454,9076843043636752203878),(457,9076870065234516426854),(461,128108474212454),(462,16577388646),(471,9224480046622621212819),(472,128108473950310),(483,55617339782617703767531593),(484,8523276314),(505,14564270176),(506,14563876960),(509,977398780306587745),(523,131407277252710),(541,125907571605606),(542,999917878492004448),(544,1153043564357484640),(548,8781681621611203313766),(549,109962437927015),(552,7121267469050499432550),(557,855784545454309478),(563,434221),(569,15369576550),(575,128106528039079),(577,128108473401384),(585,1031434827733975136),(591,828762947690086502),(593,968384433085423718),(610,58280827895852),(617,6107316266),(632,1126024166086426726),(641,69826371133527),(667,100617462030500),(669,26106216538),(672,218255339962372),(674,26911522906),(675,217706389553168),(677,224853215133712),(678,3252489),(686,26374651994),(688,3252503),(697,3219755),(699,477431040806371332),(713,27381153837),(718,3837138964855463813125),(722,9224480051571094864050),(725,109961364119641),(726,396351403905458184),(727,117661167190105),(756,477431043356925956),(757,9224389965831564861542),(763,61029606965292),(788,680091924392255496),(795,75566940555442764048277682),(804,125908578615497),(808,3691421716),(809,434212),(810,1761433),(818,29140413947945),(821,1769619),(830,477431041611776016),(835,15235481796),(837,56631627382820),(839,106114550341785),(841,1794264),(863,69825498636350),(875,1044961022799323269),(878,3557138473),(888,35738288889881),(893,35737148137504),(900,463925193484681220),(906,127558718431396),(913,1867821),(915,30240126902313),(916,106115691372688),(917,69826907979823),(918,11073413173),(924,7932928714642730197138),(927,35738289020969),(931,128658230149331),(932,55617340025812630112641032),(934,69823350677529),(936,4362461225),(944,69823350808617),(946,468400752277372933),(949,468400752277348360),(950,3837377657284981891077),(951,1783461189653897241),(954,31435318265738591692202009),(955,3579064697305511960584),(957,103915995889692),(958,35736879570961),(961,103366241058948),(968,69823350825001),(969,436884901003075609),(975,12282388612),(977,477429394827395076),(980,4685950429615417262151),(994,15369699529),(995,118210789040281),(997,4990002658265853808806547877462162),(1000,53330676359185),(1001,129208187396260),(1002,26575978593),(1006,30240126771225),(1018,117658147291287),(1020,1605779),(1028,999917328065290387),(1034,454916891765620752),(1035,3557138458),(1037,15369396357),(1038,1351733),(1047,100617461989529),(1050,328789163828871193),(1061,9076667383459068944550),(1065,13422633001),(1068,128658230165701),(1075,125906229436562),(1080,436900846807425041),(1081,6778429481),(1085,14496841860),(1097,47832917008409),(1103,35737819275309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471332,get4 s2471332 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471332 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x1a2c0e481e50c51 0x18041a484790316 0x13e424b83e70f52 0x180c20a863d088e) (w 0xee00b801f0836 0xbc09180a101a9 0x15f42b880010076 0x151429d83870ac6)) (q (w 0x7c20f841b07ce 0x10d43018517002e 0xaa400f80170836 0x1db42d681748003) (w 0x125c1f38723004a 0x1382012c63d003e 0x83c14282e5010a 0x1c8c34581830aee))) (q (q (w 0x18f4223801709f2 0x7c20683870aea 0x19f4438802a8077 0xec2f4802f0b5a) (w 0x148c3958025008e 0x4429d854f0002 0x13e41908027081a 0x8400f83e7002e)) (q (w 0x4c439872301d6 0x6310863d001e 0x1e443e883051029 0x49c00b863d003e) (w 0x104400f40018002 0x127c39c40018002 0xfbc25180b7000a 0x2002c019059e)))) (q (q (q (w 0x11cc000400f88ba 0x32c40d87828023 0x52009c001022a 0x82c0b8840d0982) (w 0x3c1f3802f0eee 0x44429862b0026 0xf2200ac2250c26 0x8940ae810b01da)) (q (w 0x2340a68858802f 0x224c077814905ea 0x84403786350882 0x2e42498613002e) (w 0x8940ae810b021e 0x2b200ac0150002 0x2e43158635005e 0x184c20880010926))) (q (q (w 0x560938607002a 0x37a00bc19f0001 0xe041d886d70362 0x1e4c31040198002) (w 0x1dec00c8016803f 0x4ac31040198186 0xe9c1d781808043 0x1c543e9838f03d2)) (q (w 0x7bc1c083b10dae 0x82012c001022a 0x79c0004015802a 0x3bc1d3809c804f) (w 0xc421e402b83d2 0x144085866b0292 0x3ea018c16107ea 0x79c42c824508fe))))) (q (q (q (q (w 0xee000838108de 0x172c0d081f50001 0x21ea021c607002a 0x8b41fa81bb034e) (w 0x542e582d50086 0x5601080010c0e 0x401e82cd0069 0x2c14780d28043)) (q (w 0x134024872908b6 0x574085810f0fea 0x6aa01ac0b900a2 0xe4a01ec21103d2) (w 0x882021c02d043e 0xd3c00040478252 0x12e22980008093 0x2026c4550001))) (q (q (w 0x11ac000404f88de 0x196234800080b3 0x2033c3570001 0x69c000406986a6) (w 0x1be236800080d7 0x2039c6d70001 0x3c26240778b4a 0x20e064800080ff)) (q (w 0x2042c8590001 0x1d1c000408790ce 0x24e3e98000811b 0x204ec6370001) (w 0x1f14000405580aa 0x29621d80008143 0x2054c39b0001 0xec400040ad8702)))) (q (q (q (w 0x3062248000816f 0x2064c11b0001 0x3c2fb40cb8926 0x3460b28000819b) (w 0x2069c4830001 0x57c000406d80da 0x3e007819c81af 0x206cc1570001)) (q (w 0x39400040db82d6 0x37e324800081bb 0x2062c0c50001 0x69400040e183f6) (w 0x39e07f800081cb 0x2075c1150001 0x2bc00040ed835a 0x25604a8000815f))) (q (q (w 0x2077c1b70001 0xbd407e40018456 0xbc0e087491096 0x3141ce862b000e) (w 0x214c27c8287058e 0x104406585cb024e 0x2cc11940cb837e 0x32420480b38016)) (q (w 0x3cc07b80b281e7 0x14c03581e10002 0x32c06484510222 0x5430381bf050e) (w 0x4443fc808680a7 0x84401e814d010a 0x14c0f881bf0822 0x1882029c0150c0e)))))) (q (q (q (q (q (w 0x214027407980f2 0x6f406b80768167 0x94208802b0166 0xe7405680eb0032) (w 0x7c0934019850e 0xee40de8084803f 0x19c06c40018002 0x41d481e1010e)) (q (w 0x2b4143839d0056 0x60f08000804b 0x172c00c801f0049 0xe9c2f5401980f2) (w 0x2ca012c0ad03d2 0x81c04f402b805a 0x7c05c809503e6 0x1ac0bd80250056))) (q (q (w 0xe740ee8287015a 0x6603c80190b96 0x324417806b0001 0x14c03c80250032) (w 0x80a000c0150c0e 0x564020805703ae 0x14407a810b0296 0x21405180ad00e6)) (q (w 0x5606e80b70126 0x6630987dd0b95 0x400fc13f0c25 0x9c36e80d2804b) (w 0x440e80250002 0x1bc0498084804b 0xae4298126804f 0xc2020c727024d)))) (q (q (q (w 0x462018c3f50142 0x640938651081a 0x7dc20540538002 0x1a4c00583fb01ea) (w 0x412037c1e103d2 0x2140de82070372 0x1de07680ad00ca 0x2a029c0530c25)) (q (w 0x1cc00a838d03a6 0x2fc16d8365016e 0x2940f780ad00c2 0xa414880190422) (w 0x14c00080250522 0x540208000802b 0x6639385b6802b 0x184a00ac0150c25))) (q (q (w 0x5600080150e5a 0x1d2029c4990ee9 0xe3c07884bb017a 0x14405d8173011e) (w 0x1860278069074a 0xd6c3158053024d 0x774016821f0182 0xd14030800b015e)) (q (w 0x13c4208839d009e 0x18605680e70f3e 0x2a03ac1730015 0x2074030407981ca) (w 0x5400080110b56 0x2bc0ee804280c3 0x10e1ce80ad0016 0xd94335879f00f2))))) (q (q (q (q (w 0x2b4073806107f6 0x4da030c011002a 0x11c047407980ce 0xe9403a80bb1012) (w 0x1140304047851e 0x402e86210002 0xa0c01a40618b96 0x17403080150c42)) (q (w 0x26c0e740358002 0x6bc41a829b04a2 0x18ac09380070312 0xaa400881930056) (w 0x172c0008015006a 0x394016838e800f 0xe9c0f0808303ba 0x7a404282c2805b))) (q (q (w 0x1e7c01684f5037a 0x1c1ce80ad01ce 0x114000402d802a 0x105c3e54035805a) (w 0x13ac11480b10426 0xa4c13980e90772 0x194027817d0012 0x84148839d015a)) (q (w 0x7c4108814d010a 0xd400a8007007a 0x174310802d0002 0x40a003c5cb0002) (w 0x10a004c2230822 0x1e7c00480b5103a 0x2b40738001059e 0x1c002801106ca)))) (q (q (q (w 0x160008467004a 0x2008c0eb105d 0x4ba002c005006e 0x2c0458089040a) (w 0x13d40fe80570d1e 0x7a401c81d703a6 0x9c1048201074e 0x2dc03980ed0146)) (q (w 0x7bc00380ad05b2 0x1dc1d380de802b 0x1c1fb80a9014a 0xa5420881188043) (w 0x96093840d04ee 0x194c0be81530075 0x941088021000e 0xa440028029002a))) (q (q (w 0x10430940158002 0x38a00ac0150002 0x55402880490056 0x86093841100da) (w 0x1a012c05101c5 0x1400081f10042 0x119c0004021802a 0x2141dd40218042)) (q (w 0xfd401e8211029a 0x1400381f10042 0x60008037002a 0x1772002c1a90bbd) (w 0x1e00085fd0036 0xee427780e703c1 0x86025838e802b 0x9e024806d0c0d))))))) (q (q (q (q (q (q (w 0x8941dc83a901b5 0xeea013c0270092 0x9a015c04907e6 0x512013c02b0822) (w 0x205c149807d032a 0x11400c402d852a 0xc0038613027e 0x6632a8168800f)) (q (w 0x7c33286550009 0x1c001801904ee 0x84202808e800b 0x1e7c02380bb1012) (w 0x1e409b800b00d2 0x428b83a506ce 0x1340728058800f 0xfec03c887a8017))) (q (q (w 0x9c1aa800b000e 0x1e0008003000a 0xc36e80450b6d 0x180a003c607000e) (w 0x660008601078e 0x137c35f805f02fd 0x130426482930aba 0x62428183dd081a)) (q (w 0x112c28085e30c4a 0x63200fc001004e 0xd9c16783c70dba 0x6400f8001004e) (w 0x9c16783670f8e 0x1400380090002 0x9c31540058006 0x49c00d8000800f)))) (q (q (q (w 0x61404e40098c26 0x1a43cf81e100de 0x9c005806d00ce 0x49c0f183550336) (w 0x1400480270c0e 0xb200cc4110002 0x66303801904ee 0x554013803f0049)) (q (w 0x7c42338001024e 0x6400486070822 0x6603d8005800a 0x2c02983450029) (w 0x18ac2e5835506ba 0xef42d7812703c6 0x1b7400080270032 0xed2005c1270c0e))) (q (q (w 0x1fc25483f5011a 0x181a00ac031081e 0x49c00280150dba 0x26400040058016) (w 0x154035887a8017 0x1416a80ef07ea 0x3c2ca8062802b 0x3e260840f0a76)) (q (w 0x6600281bf0011 0x3c106401b8822 0xb1c062802f06e2 0x6c0028009050e) (w 0x1ec000835d091e 0x9c2e58127029e 0x1600380190036 0x16002801b0029))))) (q (q (q (q (w 0x42f181970bc9 0x140405c8761000f 0x4038814f0982 0x14014400f800a) (w 0x540018016802b 0x143104017800a 0x50c015800e8033 0xc00c81270df6)) (q (w 0x3e0028071002e 0x3c038874d0031 0x1a1c0594005800a 0x12406883f301c2) (w 0x8dc00b400f81d6 0x10442e580190286 0x427d80068037 0x1e8c05581da800f))) (q (q (w 0x1304312875102de 0x427d877d0df6 0x61c2698592803f 0x152c2a08573050a) (w 0x5dc3b5876f028e 0x4d400f802f106a 0x95c37d859d0efa 0x1304001844b000e)) (q (w 0x14015800b0172 0x400c80170036 0x1e0b6807e8007 0x14dc08b80810c1e) (w 0x103c1b3819901d6 0x6c0028015001e 0x5e00080190006 0x150438481c508ed)))) (q (q (q (w 0xbec05380c70a8e 0x178c312809704ba 0x1bc4118840f000a 0x6409d84fb0652) (w 0x179200fc0010896 0x1e000840f000e 0x3e42b082a90045 0x3542d685470122)) (q (w 0x25c017825d0246 0x5c225801f000e 0x13ec19486f10462 0x64001813b003a) (w 0xd9c0cc800b01d6 0x1400d8015001e 0x6409d82370002 0x30c001c5cb0006))) (q (q (w 0x1e3bd8012800b 0x20bc1ae86550c1d 0x1d9423d817d0066 0x5dc0e4823d03d6) (w 0x1400080030cfa 0x1cfc3ea81310a9a 0x4e420684c10fa2 0x13ec00382570df6)) (q (w 0x6420880010922 0x332002c015024e 0xfd41178521081e 0xc00a84fb000a) (w 0x1d8400c82fd0002 0x22002c1270032 0x1e00180150022 0x340e5889f00b5)))))) (q (q (w 0x95c24883250226 0x5f406740098002 0xb2c143882f0336 0x1bec26080090c26) (w 0x49c12b8491002a 0x1400380010006 0x32 0x0)) (w 0x0 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h28 h30 h56 h58 h60 h62 h64 h74 h93 h106 h120 h122 h126 h188
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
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
  have u3 := (R (R Z3931 u56 56) u120 120)
  have u67 := (R (R Z3932 u56 56) u120 120)
  have u29 := (R (R (R Z4061 u56 56) u93 93) u120 120)
  have u33 := (R (R Z4095 u56 56) u120 120)
  have u97 := (R (R Z4096 u56 56) u120 120)
  have u39 := (R (R Z4124 u56 56) u120 120)
  have u103 := (R (R Z4125 u56 56) u120 120)
  have u61 := (R u62 (R u57 (R u29 Z3112 29) 57) 62)
  have u54 := (R (R (R u62 (R (R (R Z3180 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u46 := (R (R (R u62 (R (R (R Z3181 u30 30) u58 58) u61 61) 62) u64 64) u190 190)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have u38 := (R u54 (R u46 (R u37 Z1913 37) 46) 54)
  have u110 := (R u46 Z2329 46)
  have u118 := (R u54 Z2753 54)
  have good : Claims4 f s2471332 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1018,(R u46 (R u37 Z2285 37) 46),Z4022⟩,⟨(R u1 Z398 1),(R u57 Z1251 57),Z2642,(R u1 Z398 1)⟩,⟨Z663,Z1559,(R u57 Z3010 57),Z663⟩,⟨Z866,Z1859,Z3641,Z866⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1097 u30 30) u150 150),(R Z2408 u39 39),(R (R Z4075 u56 56) u120 120)⟩,⟨(R Z465 u42 42),(R (R Z1337 u74 74) u122 122),Z2689,(R Z465 u42 42)⟩,⟨(R u71 Z736 71),Z1606,(R (R (R Z3233 u61 61) u64 64) u191 191),(R u71 Z736 71)⟩,⟨Z894,(R u57 Z2080 57),Z3752,Z894⟩⟩,⟨⟨(R Z189 u67 67),(R u71 Z1163 71),(R Z2485 u110 110),(R (R Z4158 u56 56) u120 120)⟩,⟨(R Z545 u67 67),Z1391,(R u62 (R u54 Z2762 54) 62),(R Z545 u67 67)⟩,⟨Z776,Z1657,Z3322,Z776⟩,⟨Z917,(R Z2191 u171 171),Z3948,Z917⟩⟩,⟨⟨(R u7 Z342 7),(R Z1206 u56 56),(R u54 Z2554 54),(R u7 Z342 7)⟩,⟨(R Z593 u74 74),(R (R (R (R u29 Z1469 29) u30 30) u61 61) u157 157),(R (R (R (R u57 Z2929 57) u58 58) u61 61) u185 185),(R Z593 u74 74)⟩,⟨Z803,(R (R (R Z1791 u3 3) u33 33) u39 39),Z3425,Z803⟩,⟨(R Z964 u67 67),Z2232,Z3984,(R Z964 u67 67)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1022,(R u101 Z2322 101),Z4033⟩,⟨(R u65 Z427 65),(R u121 Z1270 121),(R u60 Z2649 60),(R u65 Z427 65)⟩,⟨(R (R Z700 u74 74) u110 110),(R u29 Z1565 29),(R u57 Z3014 57),(R (R Z700 u74 74) u110 110)⟩,⟨Z875,(R u101 Z1891 101),Z3661,Z875⟩⟩,⟨⟨Z158,(R Z1127 u118 118),Z2420,Z4109⟩,⟨Z499,Z1341,Z2700,Z499⟩,⟨(R u71 Z746 71),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z3259,(R u71 Z746 71)⟩,⟨Z901,(R u121 (R u106 Z2100 106) 121),Z3820,Z901⟩⟩,⟨⟨Z287,(R u71 Z1172 71),(R u57 Z2493 57),Z287⟩,⟨Z551,Z1422,Z2824,Z551⟩,⟨Z785,(R (R (R Z1734 u33 33) u38 38) u42 42),Z3327,Z785⟩,⟨Z924,Z2203,Z3955,Z924⟩⟩,⟨⟨(R u71 Z361 71),Z1219,(R (R Z2588 u118 118) u122 122),(R u71 Z361 71)⟩,⟨Z597,Z1537,(R u121 Z2939 121),Z597⟩,⟨(R u1 Z814 1),(R (R (R Z1817 u67 67) u97 97) u103 103),Z3449,(R u1 Z814 1)⟩,⟨(R (R Z991 u28 28) u148 148),(R u60 Z2243 60),Z3993,(R (R Z991 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1050,(R u62 (R u46 Z2345 46) 62),Z4044⟩,⟨Z441,Z1288,(R u60 Z2656 60),Z441⟩,⟨(R u7 Z707 7),Z1572,(R u121 Z3038 121),(R u7 Z707 7)⟩,⟨Z879,(R u101 Z1932 101),Z3668,Z879⟩⟩,⟨⟨(R Z162 u3 3),(R u7 Z1137 7),Z2435,Z4141⟩,⟨(R Z519 u3 3),(R (R Z1364 u28 28) u155 155),(R u37 Z2712 37),(R Z519 u3 3)⟩,⟨Z758,Z1644,Z3263,Z758⟩,⟨Z905,(R u106 Z2145 106),Z3866,Z905⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39),Z1183,(R u121 Z2516 121),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u39 39)⟩,⟨(R (R Z569 u28 28) u140 140),Z1428,Z2850,(R (R Z569 u28 28) u140 140)⟩,⟨Z794,(R u106 Z1753 106),Z3382,Z794⟩,⟨Z945,Z2219,Z3968,Z945⟩⟩,⟨⟨(R u71 Z365 71),(R Z1232 u120 120),(R (R Z2593 u118 118) u122 122),(R u71 Z365 71)⟩,⟨Z626,(R (R Z1550 u93 93) u126 126),(R u121 Z2943 121),Z626⟩,⟨(R u65 Z840 65),(R Z1843 u164 164),Z3505,(R u65 Z840 65)⟩,⟨(R (R Z996 u28 28) u148 148),Z2258,Z4005,(R (R Z996 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1076,Z2385,Z4071⟩,⟨Z452,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u60 Z2667 60),Z452⟩,⟨(R u7 Z719 7),Z1588,(R u121 Z3142 121),(R u7 Z719 7)⟩,⟨Z884,(R (R (R Z2035 u38 38) u39 39) u56 56),Z3701,Z884⟩⟩,⟨⟨Z184,(R u7 Z1146 7),Z2468,Z4147⟩,⟨Z531,Z1384,(R u101 Z2742 101),Z531⟩,⟨Z768,Z1653,Z3317,Z768⟩,⟨Z909,(R (R (R u106 (R Z2168 u74 74) 106) u110 110) u122 122),Z3941,Z909⟩⟩,⟨⟨Z334,Z1194,(R u121 Z2532 121),Z334⟩,⟨Z577,Z1437,(R u57 Z2922 57),Z577⟩,⟨Z798,(R Z1761 u97 97),Z3390,Z798⟩,⟨Z952,Z2223,Z3979,Z952⟩⟩,⟨⟨Z386,(R u57 Z1244 57),(R Z2618 u179 179),Z386⟩,⟨(R (R Z651 u69 69) u93 93),(R u29 Z1555 29),(R u60 (R u57 Z3000 57) 60),(R (R Z651 u69 69) u93 93)⟩,⟨(R u65 Z849 65),Z1852,Z3550,(R u65 Z849 65)⟩,⟨Z1002,Z2267,Z4012,Z1002⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1019,(R u101 Z2316 101),Z4026⟩,⟨(R u1 Z402 1),(R u57 (R u29 Z1253 29) 57),Z2644,(R u1 Z402 1)⟩,⟨(R u46 Z665 46),Z1562,(R u57 Z3011 57),(R u46 Z665 46)⟩,⟨Z868,Z1868,Z3644,Z868⟩⟩,⟨⟨Z141,(R Z1124 u118 118),Z2411,Z4078⟩,⟨Z493,(R (R Z1338 u74 74) u122 122),(R (R Z2694 u120 120) u124 124),Z493⟩,⟨(R u71 Z739 71),Z1614,(R (R (R Z3234 u61 61) u64 64) u191 191),(R u71 Z739 71)⟩,⟨Z895,(R (R Z2086 u33 33) u42 42),Z3753,Z895⟩⟩,⟨⟨(R Z190 u67 67),(R u71 Z1165 71),(R Z2487 u110 110),Z4161⟩,⟨Z546,Z1392,(R u62 (R u54 Z2771 54) 62),Z546⟩,⟨Z777,Z1658,Z3323,Z777⟩,⟨Z919,(R Z2193 u171 171),Z3952,Z919⟩⟩,⟨⟨(R u7 Z343 7),Z1209,(R (R Z2565 u58 58) u178 178),(R u7 Z343 7)⟩,⟨(R Z594 u74 74),(R (R (R (R u29 Z1470 29) u30 30) u61 61) u157 157),(R u121 Z2935 121),(R Z594 u74 74)⟩,⟨Z804,Z1799,Z3427,Z804⟩,⟨Z970,(R u60 Z2233 60),Z3987,Z970⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u97 97),(R u29 Z1025 29),(R Z2325 u110 110),Z4035⟩,⟨(R u65 Z430 65),(R u121 Z1271 121),Z2650,(R u65 Z430 65)⟩,⟨(R (R Z701 u74 74) u110 110),(R u29 Z1566 29),(R u57 Z3015 57),(R (R Z701 u74 74) u110 110)⟩,⟨Z876,(R u101 Z1892 101),Z3663,Z876⟩⟩,⟨⟨Z159,(R Z1128 u118 118),Z2424,(R (R Z4110 u56 56) u120 120)⟩,⟨Z500,Z1355,(R u54 (R u37 Z2703 37) 54),Z500⟩,⟨(R u71 Z748 71),Z1634,Z3260,(R u71 Z748 71)⟩,⟨Z902,(R u121 Z2102 121),Z3823,Z902⟩⟩,⟨⟨Z288,(R u71 Z1174 71),(R u57 Z2497 57),Z288⟩,⟨Z555,Z1423,(R (R Z2829 u39 39) u56 56),Z555⟩,⟨Z787,(R (R (R Z1737 u33 33) u38 38) u42 42),Z3328,Z787⟩,⟨Z926,Z2205,(R (R Z3956 u56 56) u120 120),Z926⟩⟩,⟨⟨(R u71 Z362 71),Z1220,(R (R Z2589 u118 118) u122 122),(R u71 Z362 71)⟩,⟨(R Z598 u74 74),Z1538,(R u121 Z2940 121),(R Z598 u74 74)⟩,⟨(R u1 Z817 1),Z1818,Z3469,(R u1 Z817 1)⟩,⟨(R (R Z992 u28 28) u148 148),(R u106 Z2250 106),Z3994,(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1056,(R u46 (R (R Z2351 u38 38) u42 42) 46),(R (R Z4046 u56 56) u120 120)⟩,⟨Z443,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2657,Z443⟩,⟨(R u7 Z713 7),Z1584,(R u121 Z3039 121),(R u7 Z713 7)⟩,⟨Z880,(R u101 Z1935 101),Z3670,Z880⟩⟩,⟨⟨(R Z163 u3 3),(R u7 Z1139 7),(R u46 Z2437 46),Z4142⟩,⟨Z522,(R (R Z1365 u28 28) u155 155),(R u37 Z2716 37),Z522⟩,⟨Z761,Z1647,Z3300,Z761⟩,⟨Z906,(R (R (R u106 Z2164 106) u110 110) u122 122),Z3868,Z906⟩⟩,⟨⟨(R u71 Z320 71),Z1184,(R u121 Z2519 121),(R u71 Z320 71)⟩,⟨(R (R Z570 u28 28) u140 140),Z1431,(R (R Z2855 u103 103) u120 120),(R (R Z570 u28 28) u140 140)⟩,⟨Z795,(R u106 Z1755 106),Z3384,Z795⟩,⟨Z947,Z2220,Z3972,Z947⟩⟩,⟨⟨(R u71 Z366 71),Z1235,Z2594,(R u71 Z366 71)⟩,⟨Z629,(R (R Z1551 u93 93) u126 126),(R u121 Z2944 121),Z629⟩,⟨(R u65 Z843 65),(R Z1844 u164 164),Z3519,(R u65 Z843 65)⟩,⟨Z997,(R u106 Z2260 106),Z4009,Z997⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u54 Z1080 54),Z2388,Z4072⟩,⟨Z454,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z2676,Z454⟩,⟨(R u7 Z720 7),Z1589,(R u121 Z3143 121),(R u7 Z720 7)⟩,⟨Z887,(R (R Z2060 u103 103) u120 120),Z3703,Z887⟩⟩,⟨⟨Z185,(R u7 Z1148 7),Z2480,(R (R Z4149 u56 56) u120 120)⟩,⟨Z535,Z1388,(R u101 Z2746 101),Z535⟩,⟨Z770,Z1654,Z3318,Z770⟩,⟨Z910,(R (R (R u106 (R Z2169 u74 74) 106) u110 110) u122 122),Z3942,Z910⟩⟩,⟨⟨(R u7 Z339 7),Z1196,(R Z2537 u97 97),(R u7 Z339 7)⟩,⟨Z579,(R Z1444 u124 124),(R u57 Z2926 57),Z579⟩,⟨Z799,Z1765,Z3412,Z799⟩,⟨Z954,Z2228,Z3980,Z954⟩⟩,⟨⟨(R u1 Z389 1),(R u57 Z1245 57),(R Z2619 u179 179),(R u1 Z389 1)⟩,⟨Z652,(R u29 Z1556 29),(R u60 (R u57 Z3001 57) 60),Z652⟩,⟨Z859,Z1855,Z3613,Z859⟩,⟨Z1009,(R Z2274 u124 124),(R (R Z4013 u56 56) u120 120),Z1009⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1020,(R u101 Z2317 101),Z4028⟩,⟨(R u1 Z405 1),(R u57 (R u29 Z1254 29) 57),Z2646,(R u1 Z405 1)⟩,⟨Z681,Z1563,(R u57 Z3012 57),Z681⟩,⟨Z869,(R u37 Z1885 37),Z3645,Z869⟩⟩,⟨⟨Z155,(R Z1125 u118 118),Z2414,Z4106⟩,⟨Z496,(R (R Z1339 u74 74) u122 122),(R (R Z2698 u120 120) u124 124),Z496⟩,⟨(R u71 Z742 71),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z3252,(R u71 Z742 71)⟩,⟨Z897,(R u121 (R u106 Z2093 106) 121),Z3756,Z897⟩⟩,⟨⟨(R Z191 u67 67),(R u71 Z1167 71),Z2488,(R (R Z4164 u56 56) u120 120)⟩,⟨Z547,Z1393,(R (R u54 (R Z2776 u38 38) 54) u56 56),Z547⟩,⟨Z778,Z1712,Z3324,Z778⟩,⟨Z921,(R Z2194 u171 171),Z3953,Z921⟩⟩,⟨⟨(R u7 Z344 7),Z1210,Z2577,(R u7 Z344 7)⟩,⟨(R Z595 u74 74),(R (R (R (R u29 Z1472 29) u30 30) u61 61) u157 157),(R u121 Z2937 121),(R Z595 u74 74)⟩,⟨Z809,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3443,Z809⟩,⟨Z973,(R u60 Z2240 60),Z3991,Z973⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u29 Z1028 29),(R u62 (R u46 Z2332 46) 62),Z4038⟩,⟨(R u65 Z431 65),(R u121 Z1276 121),Z2651,(R u65 Z431 65)⟩,⟨(R (R Z703 u74 74) u110 110),(R u29 Z1568 29),(R u121 Z3036 121),(R (R Z703 u74 74) u110 110)⟩,⟨Z877,(R u101 Z1901 101),Z3665,Z877⟩⟩,⟨⟨Z160,(R u7 Z1132 7),(R Z2430 u103 103),Z4113⟩,⟨Z503,Z1358,(R u54 (R u37 Z2706 37) 54),Z503⟩,⟨(R u71 Z749 71),Z1636,Z3261,(R u71 Z749 71)⟩,⟨Z903,(R u121 Z2106 121),Z3824,Z903⟩⟩,⟨⟨Z290,Z1177,(R u57 Z2499 57),Z290⟩,⟨Z557,Z1425,(R (R Z2830 u39 39) u56 56),Z557⟩,⟨Z788,(R u106 Z1749 106),Z3353,Z788⟩,⟨(R Z938 u3 3),Z2217,Z3959,(R Z938 u3 3)⟩⟩,⟨⟨(R u71 Z363 71),Z1222,(R Z2591 u122 122),(R u71 Z363 71)⟩,⟨Z599,Z1540,(R u121 Z2941 121),Z599⟩,⟨(R u1 Z821 1),(R Z1839 u164 164),Z3488,(R u1 Z821 1)⟩,⟨(R (R Z994 u28 28) u148 148),(R u106 Z2251 106),(R (R Z3995 u56 56) u120 120),(R (R Z994 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z1073 u69 69) u93 93),Z2382,Z4049⟩,⟨Z446,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R u60 Z2661 60),Z446⟩,⟨(R u7 Z714 7),Z1585,(R u121 Z3040 121),(R u7 Z714 7)⟩,⟨Z881,(R u101 Z1938 101),Z3689,Z881⟩⟩,⟨⟨Z181,(R u7 Z1143 7),(R u46 Z2439 46),(R (R Z4143 u56 56) u120 120)⟩,⟨Z525,Z1373,(R u101 Z2738 101),Z525⟩,⟨Z764,Z1649,(R (R (R Z3311 u120 120) u124 124) u126 126),Z764⟩,⟨Z907,(R (R (R u106 (R Z2166 u74 74) 106) u110 110) u122 122),Z3939,Z907⟩⟩,⟨⟨(R u71 Z321 71),Z1187,(R u121 Z2523 121),(R u71 Z321 71)⟩,⟨(R (R Z571 u28 28) u140 140),Z1432,(R (R Z2856 u103 103) u120 120),(R (R Z571 u28 28) u140 140)⟩,⟨Z796,(R u106 Z1756 106),Z3385,Z796⟩,⟨Z948,Z2221,Z3974,Z948⟩⟩,⟨⟨(R u71 Z367 71),(R u57 Z1239 57),(R Z2615 u179 179),(R u71 Z367 71)⟩,⟨Z632,Z1553,(R (R u121 Z2945 121) u122 122),Z632⟩,⟨(R u65 Z845 65),Z1846,Z3524,(R u65 Z845 65)⟩,⟨Z999,(R u106 Z2262 106),Z4010,Z999⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u54 Z1083 54),Z2389,Z4073⟩,⟨Z457,Z1325,Z2677,Z457⟩,⟨(R u7 Z722 7),Z1597,Z3211,(R u7 Z722 7)⟩,⟨Z891,Z2064,Z3746,Z891⟩⟩,⟨⟨Z186,(R u7 Z1149 7),(R Z2483 u110 110),(R (R Z4154 u56 56) u120 120)⟩,⟨(R Z541 u67 67),Z1389,(R Z2748 u118 118),(R Z541 u67 67)⟩,⟨Z772,Z1655,Z3319,Z772⟩,⟨Z911,Z2170,Z3943,Z911⟩⟩,⟨⟨(R u7 Z340 7),Z1199,Z2541,(R u7 Z340 7)⟩,⟨Z581,(R Z1445 u124 124),(R u57 Z2927 57),Z581⟩,⟨Z800,Z1773,Z3413,Z800⟩,⟨Z958,(R u60 Z2229 60),Z3981,Z958⟩⟩,⟨⟨(R u1 Z392 1),(R u57 (R u29 Z1248 29) 57),Z2627,(R u1 Z392 1)⟩,⟨(R u46 Z656 46),(R u29 Z1557 29),(R u60 (R u57 Z3002 57) 60),(R u46 Z656 46)⟩,⟨Z864,Z1857,Z3632,Z864⟩,⟨Z1012,(R u46 (R u37 Z2278 37) 46),Z4017,Z1012⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1021,(R u101 Z2320 101),(R (R Z4030 u56 56) u120 120)⟩,⟨(R u65 Z424 65),(R u121 Z1265 121),Z2647,(R u65 Z424 65)⟩,⟨Z686,(R u29 Z1564 29),(R u57 Z3013 57),Z686⟩,⟨Z873,(R (R (R u37 (R (R Z1888 u5 5) u33 33) 37) u38 38) u39 39),Z3651,Z873⟩⟩,⟨⟨Z156,(R Z1126 u118 118),Z2418,Z4108⟩,⟨Z497,(R (R Z1340 u74 74) u122 122),(R (R Z2699 u120 120) u124 124),Z497⟩,⟨(R u71 Z745 71),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z3258,(R u71 Z745 71)⟩,⟨Z899,(R u121 (R u106 Z2096 106) 121),Z3810,Z899⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R u71 Z1171 71),(R u57 Z2490 57),(R (R Z272 u5 5) u38 38)⟩,⟨Z548,Z1421,Z2806,Z548⟩,⟨Z780,Z1728,Z3325,Z780⟩,⟨Z922,(R Z2195 u171 171),Z3954,Z922⟩⟩,⟨⟨(R Z360 u136 136),Z1213,Z2583,(R Z360 u136 136)⟩,⟨(R Z596 u74 74),(R (R (R u29 Z1473 29) u61 61) u157 157),(R u121 Z2938 121),(R Z596 u74 74)⟩,⟨Z811,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3445,Z811⟩,⟨Z982,(R u60 Z2242 60),Z3992,Z982⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z1046 u5 5),(R u62 (R u46 Z2339 46) 62),Z4042⟩,⟨(R Z436 u74 74),(R u121 Z1277 121),(R u60 Z2655 60),(R Z436 u74 74)⟩,⟨(R (R Z704 u74 74) u110 110),Z1571,(R u121 Z3037 121),(R (R Z704 u74 74) u110 110)⟩,⟨Z878,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3666,Z878⟩⟩,⟨⟨Z161,(R u7 Z1135 7),(R Z2432 u103 103),Z4140⟩,⟨(R Z515 u3 3),(R (R Z1363 u28 28) u155 155),(R u54 (R u37 Z2710 37) 54),(R Z515 u3 3)⟩,⟨Z754,Z1641,Z3262,Z754⟩,⟨Z904,(R u121 Z2109 121),Z3854,Z904⟩⟩,⟨⟨Z293,Z1182,(R u57 Z2503 57),Z293⟩,⟨Z559,Z1426,Z2843,Z559⟩,⟨Z790,(R u106 Z1752 106),Z3372,Z790⟩,⟨(R Z943 u3 3),Z2218,Z3962,(R Z943 u3 3)⟩⟩,⟨⟨(R u71 Z364 71),Z1225,(R (R Z2592 u118 118) u122 122),(R u71 Z364 71)⟩,⟨(R Z621 u5 5),Z1543,(R u121 Z2942 121),(R Z621 u5 5)⟩,⟨(R Z833 u145 145),(R Z1842 u164 164),Z3500,(R Z833 u145 145)⟩,⟨(R (R Z995 u28 28) u148 148),(R u106 Z2253 106),Z4002,(R (R Z995 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1075 u69 69) u93 93),Z2383,Z4067⟩,⟨Z451,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u60 Z2662 60),Z451⟩,⟨(R u7 Z716 7),Z1586,(R u121 Z3041 121),(R u7 Z716 7)⟩,⟨Z882,Z2029,Z3696,Z882⟩⟩,⟨⟨Z182,(R u7 Z1145 7),(R (R Z2460 u64 64) u176 176),Z4146⟩,⟨Z529,Z1381,(R u101 Z2740 101),Z529⟩,⟨Z765,Z1650,(R (R (R Z3316 u120 120) u124 124) u126 126),Z765⟩,⟨Z908,(R (R u106 (R Z2167 u74 74) 106) u122 122),Z3940,Z908⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103),Z1193,(R u121 Z2525 121),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u103 103)⟩,⟨(R (R Z572 u28 28) u140 140),Z1434,(R u57 Z2920 57),(R (R Z572 u28 28) u140 140)⟩,⟨Z797,(R u106 Z1758 106),Z3388,Z797⟩,⟨Z950,Z2222,(R (R Z3976 u56 56) u120 120),Z950⟩⟩,⟨⟨(R u71 Z368 71),(R u57 (R u29 Z1242 29) 57),(R Z2616 u179 179),(R u71 Z368 71)⟩,⟨(R (R Z649 u69 69) u93 93),(R u29 Z1554 29),Z2999,(R (R Z649 u69 69) u93 93)⟩,⟨(R u65 Z847 65),Z1848,Z3545,(R u65 Z847 65)⟩,⟨Z1000,(R u106 Z2264 106),Z4011,Z1000⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u54 Z1089 54),Z2392,Z4074⟩,⟨(R Z462 u42 42),(R Z1336 u122 122),Z2683,(R Z462 u42 42)⟩,⟨(R Z728 u143 143),Z1598,(R (R (R Z3232 u61 61) u64 64) u191 191),(R Z728 u143 143)⟩,⟨Z892,(R u57 Z2076 57),Z3749,Z892⟩⟩,⟨⟨Z187,(R u71 Z1161 71),(R Z2484 u110 110),Z4157⟩,⟨(R Z544 u67 67),Z1390,(R u62 (R u54 Z2758 54) 62),(R Z544 u67 67)⟩,⟨Z775,Z1656,Z3321,Z775⟩,⟨Z913,Z2183,Z3945,Z913⟩⟩,⟨⟨(R u7 Z341 7),(R Z1205 u56 56),(R u54 Z2548 54),(R u7 Z341 7)⟩,⟨Z591,(R Z1446 u124 124),(R u57 Z2928 57),Z591⟩,⟨Z801,(R (R (R Z1787 u3 3) u33 33) u39 39),Z3424,Z801⟩,⟨Z961,(R u60 Z2231 60),Z3982,Z961⟩⟩,⟨⟨(R u1 Z396 1),(R u57 Z1250 57),Z2630,(R u1 Z396 1)⟩,⟨(R u46 Z659 46),Z1558,(R u60 (R u57 Z3003 57) 60),(R u46 Z659 46)⟩,⟨Z865,Z1858,Z3635,Z865⟩,⟨Z1017,(R u46 (R u37 Z2281 37) 46),Z4019,Z1017⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
