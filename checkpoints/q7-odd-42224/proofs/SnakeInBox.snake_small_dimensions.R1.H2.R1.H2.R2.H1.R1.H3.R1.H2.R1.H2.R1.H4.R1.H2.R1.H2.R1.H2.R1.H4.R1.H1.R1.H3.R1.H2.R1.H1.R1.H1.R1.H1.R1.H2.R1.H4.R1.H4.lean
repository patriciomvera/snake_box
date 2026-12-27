import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s1191667 : Store4 := (node (node (node (node (node (lf 286725) (lf 103366643761306) (lf 17114833089) (lf 14227767363)) (node (lf 117110136316053) (lf 127008023060679) (lf 3408193) (lf 117110136316053)) (node (lf 10625756948515482959888) (lf 119311441764505) (lf 548871) (lf 10625756948515482959888)) (node (lf 12819243183) (lf 7449976939) (lf 16912810108) (lf 12819243183))) (node (node (lf 1122439) (lf 139100905971869) (lf 3285391) (lf 15033172047)) (node (lf 1253401) (lf 6241755205) (lf 3178845) (lf 1253401)) (node (lf 95119098552483) (lf 53332555817045) (lf 16912449543) (lf 95119098552483)) (node (lf 132503030800529) (lf 139104396091597) (lf 100067638165556) (lf 132503030800529))) (node (node (lf 1187975) (lf 69823216705567) (lf 3195157) (lf 138552827412566)) (node (lf 120409073885339) (lf 132506252353737) (lf 3252619) (lf 120409073885339)) (node (lf 792726454291169416) (lf 139103053766869) (lf 123155503644696) (lf 792726454291169416)) (node (lf 103366442524836) (lf 1666398940255895602) (lf 12214460470) (lf 103366442524836))) (node (node (lf 29138736029715) (lf 9371810785588483047582) (lf 3178801) (lf 29138736029715)) (node (lf 12819095703) (lf 118761551593620) (lf 3441023) (lf 12819095703)) (node (lf 11068532859376786292748) (lf 105784551419033653416149022) (lf 15436316700) (lf 11068532859376786292748)) (node (lf 106115288719541) (lf 8255135803) (lf 15436562490) (lf 106115288719541)))) (node (node (node (lf 872488965) (lf 103916399665325) (lf 16980517089) (lf 1966147)) (node (lf 30238247673875) (lf 7969930299079227113608) (lf 3211591) (lf 30238247673875)) (node (lf 2886000675) (lf 123709622493385) (lf 1105999) (lf 2886000675)) (node (lf 35737416622125) (lf 15906726059) (lf 102266124582956) (lf 35737416622125))) (node (node (lf 1188959098322862084) (lf 35738356244535) (lf 3514795) (lf 16912449615)) (node (lf 119307280507029) (lf 14832738501) (lf 3277151) (lf 119307280507029)) (node (lf 94569275629730) (lf 53332555767885) (lf 85772107743256) (lf 94569275629730)) (node (lf 3557187603) (lf 1080994218401956012) (lf 13423247412) (lf 3557187603))) (node (node (lf 927837191354318982) (lf 96114251522628260181950494) (lf 3227927) (lf 138553498501216)) (node (lf 6241361947) (lf 5704933395) (lf 3449251) (lf 6241361947)) (node (lf 32438613270563) (lf 123709890928797) (lf 11275567132) (lf 32438613270563)) (node (lf 1499191) (lf 8523800663) (lf 15436529718) (lf 1499191))) (node (node (lf 29139004497941) (lf 106115691421881) (lf 3391797) (lf 29139004497941)) (node (lf 6509813785) (lf 12618104422856248672326) (lf 10470088732) (lf 6509813785)) (node (lf 8707709976289488486564) (lf 1843297) (lf 11544100908) (lf 8707709976289488486564)) (node (lf 106115288719513) (lf 1711436586065690716) (lf 12885450816) (lf 106115288719513)))) (node (node (node (lf 2483200005) (lf 139100906021021) (lf 139654889996480) (lf 15034024032)) (node (lf 47832447049751) (lf 745549) (lf 3260747) (lf 47832447049751)) (node (lf 1368227) (lf 1008925627905638600) (lf 14362001415) (lf 1368227)) (node (lf 132503030849709) (lf 8389501035) (lf 11543371820) (lf 132503030849709))) (node (node (lf 110512261243017) (lf 35738356211759) (lf 3326221) (lf 123159530176596)) (node (lf 972878684850667668) (lf 8707854109071898083468) (lf 3514795) (lf 972878684850667668)) (node (lf 1324083581831888902) (lf 68725987057693) (lf 100065759117336) (lf 1324083581831888902)) (node (lf 3959840803) (lf 140203907735783) (lf 15436513332) (lf 3959840803))) (node (node (lf 663569) (lf 106115691372703) (lf 3277083) (lf 17047535742)) (node (lf 990895282651824268) (lf 51132995510293) (lf 3219847) (lf 990895282651824268)) (node (lf 102816082665643) (lf 121510330736797) (lf 102265050841116) (lf 102816082665643)) (node (lf 11437512784544503578646) (lf 8523849851) (lf 105565599039546) (lf 11437512784544503578646))) (node (node (lf 46732801155093) (lf 680003) (lf 3359031) (lf 46732801155093)) (node (lf 4362313745) (lf 122060287959238) (lf 12080021511) (lf 4362313745)) (node (lf 3288719403) (lf 1892515) (lf 12886278208) (lf 3288719403)) (node (lf 101716973658265) (lf 14093884496544902529118) (lf 116561118134336) (lf 101716973658265)))) (node (node (node (lf 73735) (lf 106115557073053) (lf 3195139) (lf 17047289982)) (node (lf 118209782161559) (lf 1925325) (lf 3490133) (lf 118209782161559)) (node (lf 3557072931) (lf 6376087579) (lf 1884167) (lf 3557072931)) (node (lf 132503030833321) (lf 8389500973) (lf 15436447788) (lf 132503030833321))) (node (node (lf 112710479126669) (lf 69823350956063) (lf 3260687) (lf 139652204838996)) (node (lf 1269787) (lf 1695943) (lf 3309935) (lf 1269787)) (node (lf 127005875314855) (lf 105180088500219139439820828) (lf 13423018008) (lf 127005875314855)) (node (lf 1387137825643986964) (lf 974899) (lf 102266795671606) (lf 1387137825643986964))) (node (node (lf 1812111379) (lf 140200551866551) (lf 3326247) (lf 1812111379)) (node (lf 778271) (lf 1531274456545656852) (lf 3441021) (lf 778271)) (node (lf 1417261) (lf 69825498701911) (lf 10469629980) (lf 1417261)) (node (lf 104465954168998) (lf 8523833451) (lf 13893058618) (lf 104465954168998))) (node (node (lf 83417800140907063963435012) (lf 13691846853) (lf 3359035) (lf 83417800140907063963435012)) (node (lf 6509764625) (lf 999917878962077846) (lf 12482723847) (lf 6509764625)) (node (lf 4228243499) (lf 7315431461) (lf 14362673238) (lf 4228243499)) (node (lf 11585104751532957909034) (lf 14093884494345342271550) (lf 16107700288) (lf 11585104751532957909034))))) (node (node (node (node (lf 9518817198302440767492) (lf 104466155389082) (lf 17114734817) (lf 14362001475)) (node (lf 117110136348821) (lf 963883583378350214) (lf 3440961) (lf 117110136348821)) (node (lf 1335331) (lf 123709622509769) (lf 1105987) (lf 1335331)) (node (lf 11745452199) (lf 7315742763) (lf 17047027838) (lf 11745452199))) (node (node (lf 1237127) (lf 139100905906333) (lf 3350935) (lf 1884239)) (node (lf 1677910037) (lf 7315497029) (lf 3244381) (lf 1677910037)) (node (lf 99517145063587) (lf 68725987057755) (lf 16912539772) (lf 99517145063587)) (node (lf 3691421747) (lf 139104396091565) (lf 102266661453876) (lf 3691421747))) (node (node (lf 1302673) (lf 69823216672815) (lf 3227925) (lf 139652339056726)) (node (lf 119857371906203) (lf 132505178546321) (lf 3375481) (lf 119857371906203)) (node (lf 828755251310133384) (lf 121510733455517) (lf 15436283928) (lf 828755251310133384)) (node (lf 103366442524820) (lf 1040503) (lf 116560447045686) (lf 103366442524820))) (node (node (lf 46730922074131) (lf 1581121) (lf 3260721) (lf 46730922074131)) (node (lf 14966579351) (lf 120960574849172) (lf 10200743943) (lf 14966579351)) (node (lf 11068532859376786243596) (lf 105785658228184424664121374) (lf 16107405340) (lf 11068532859376786243596)) (node (lf 101717107974313) (lf 2072701) (lf 16107651130) (lf 101717107974313)))) (node (node (node (lf 2483101701) (lf 103916399665309) (lf 16980517057) (lf 16912449603)) (node (lf 30238650343447) (lf 972888033719779464) (lf 3227975) (lf 30238650343447)) (node (lf 11208532131) (lf 123709622493337) (lf 1695879) (lf 11208532131)) (node (lf 35737416605713) (lf 16040943787) (lf 105564659515436) (lf 35737416605713))) (node (node (lf 92919001391241) (lf 35738356244527) (lf 3547567) (lf 17046683727)) (node (lf 119307280507017) (lf 15906480325) (lf 3318163) (lf 119307280507017)) (node (lf 98967590576290) (lf 68725987057749) (lf 11275534360) (lf 98967590576290)) (node (lf 3959873587) (lf 1957999) (lf 116560312827956) (lf 3959873587))) (node (node (lf 1187857) (lf 106115691405495) (lf 3277079) (lf 139653010145376)) (node (lf 6241361941) (lf 6107619411) (lf 3506553) (lf 6241361941)) (node (lf 58827831877675) (lf 123709890863261) (lf 94568469331996) (lf 58827831877675)) (node (lf 34638307680279) (lf 8523800631) (lf 16107618358) (lf 34638307680279))) (node (node (lf 46731190542357) (lf 869299194305118384) (lf 3424565) (lf 46731190542357)) (node (lf 6510092319) (lf 12618104422856248672278) (lf 1376391) (lf 6510092319)) (node (lf 8707709974640019669132) (lf 6510338141) (lf 12080971828) (lf 8707709974640019669132)) (node (lf 101717107875993) (lf 208915598770268) (lf 13423345728) (lf 101717107875993)))) (node (node (node (lf 4630683653) (lf 106115557138605) (lf 139654084690112) (lf 1884360)) (node (lf 84022336846697872777953286) (lf 876623) (lf 3342667) (lf 84022336846697872777953286)) (node (lf 1400995) (lf 6376104027) (lf 14362402902) (lf 1400995)) (node (lf 132503030849705) (lf 7315742765) (lf 116559775957036) (lf 132503030849705))) (node (node (lf 900803498022609030) (lf 35738356211743) (lf 3162383) (lf 15436775508)) (node (lf 7969822186296669536392) (lf 647239) (lf 3391845) (lf 7969822186296669536392)) (node (lf 100616656707747) (lf 68725718556749) (lf 102264782405656) (lf 100616656707747)) (node (lf 1482805) (lf 16175177905) (lf 16107601972) (lf 1482805))) (node (node (lf 11879456905) (lf 140200686117047) (lf 3178785) (lf 16913399932)) (node (lf 253979) (lf 1531274456545771588) (lf 3375485) (lf 253979)) (node (lf 102815948431523) (lf 139103053717661) (lf 105563585773596) (lf 102815948431523)) (node (lf 11437512780695877238806) (lf 8389615723) (lf 12482797626) (lf 11437512780695877238806))) (node (node (lf 29139004465157) (lf 1613893) (lf 3424567) (lf 29139004465157)) (node (lf 6509797393) (lf 999917878962077846) (lf 12080701492) (lf 6509797393)) (node (lf 3288719399) (lf 1925283) (lf 1638568) (lf 3288719399)) (node (lf 106115288604825) (lf 14093884496544902529086) (lf 117660629778496) (lf 106115288604825)))) (node (node (node (lf 188423) (lf 139101174472861) (lf 3227907) (lf 14227767375)) (node (lf 118209782210711) (lf 128657491869900) (lf 3359063) (lf 118209782210711)) (node (lf 29140078338053) (lf 14832853147) (lf 1884295) (lf 29140078338053)) (node (lf 132504104607917) (lf 68726792233005) (lf 16107536428) (lf 132504104607917))) (node (node (lf 112711552966797) (lf 34638576148527) (lf 3293455) (lf 123159664394326)) (node (lf 32437539397651) (lf 1827023) (lf 3342703) (lf 32437539397651)) (node (lf 101716168335525) (lf 105181121531399715726917660) (lf 10201194520) (lf 101716168335525)) (node (lf 169328347742228) (lf 1007699) (lf 105565330604086) (lf 169328347742228))) (node (node (lf 5570207763) (lf 140200551833775) (lf 3260715) (lf 5570207763)) (node (lf 6375596055) (lf 120960776315076) (lf 3539325) (lf 6375596055)) (node (lf 59926672416811) (lf 53332690001951) (lf 116558702215196) (lf 59926672416811)) (node (lf 104465954168982) (lf 8523833435) (lf 116560715481146) (lf 104465954168982))) (node (node (lf 83418980732527781374738436) (lf 14228750533) (lf 3522875) (lf 83418980732527781374738436)) (node (lf 6510092313) (lf 122060220711062) (lf 12483354682) (lf 6510092313)) (node (lf 4228243495) (lf 195720318058532) (lf 15033761888) (lf 4228243495)) (node (lf 11585104751532957909018) (lf 140203706269886) (lf 138551351017536) (lf 11585104751532957909018))))) (node (node (node (node (lf 1335431) (lf 106115557187765) (lf 17114734785) (lf 15033172035)) (node (lf 116558702772373) (lf 1035941177416278150) (lf 3522881) (lf 116558702772373)) (node (lf 2617548835) (lf 123709622509721) (lf 1638407) (lf 2617548835)) (node (lf 16040452267) (lf 7449960491) (lf 98967589650476) (lf 16040452267))) (node (node (lf 1368199) (lf 9298023808193998979228) (lf 3416479) (lf 1884367)) (node (lf 1261021641035644936) (lf 7315628109) (lf 3277149) (lf 1261021641035644936)) (node (lf 99517413499043) (lf 68725718605909) (lf 17046683655) (lf 99517413499043)) (node (lf 3959857203) (lf 132507057627309) (lf 105565196386356) (lf 3959857203))) (node (node (lf 1302663) (lf 69823216672799) (lf 3277077) (lf 15436873824)) (node (lf 119859250970779) (lf 5839167571) (lf 3408249) (lf 119859250970779)) (node (lf 828759099802173576) (lf 139103053766813) (lf 16107372568) (lf 828759099802173576)) (node (lf 101167217803412) (lf 974935) (lf 117659958689846) (lf 101167217803412))) (node (node (lf 29139004465171) (lf 4362592305) (lf 3326257) (lf 29139004465171)) (node (lf 4362330141) (lf 1761367) (lf 10201653272) (lf 4362330141)) (node (lf 130303739076749) (lf 140202833862871) (lf 138548935098396) (lf 130303739076749)) (node (lf 101717107974297) (lf 208915598884972) (lf 138550948364346) (lf 101717107974297)))) (node (node (node (lf 4630585349) (lf 139100906021045) (lf 16175079617) (lf 17046683715)) (node (lf 47832447000599) (lf 972891882211819656) (lf 3195211) (lf 47832447000599)) (node (lf 1351843) (lf 119311307448473) (lf 14227767303) (lf 1351843)) (node (lf 1369121227842879504) (lf 1925291) (lf 11543273516) (lf 1369121227842879504))) (node (node (lf 110511187435657) (lf 35738356244511) (lf 3383707) (lf 17047347326)) (node (lf 828746454143238280) (lf 13758931085) (lf 3342687) (lf 828746454143238280)) (node (lf 1368103) (lf 53332555767837) (lf 94568200896536) (lf 1368103)) (node (lf 3691405347) (lf 69826438324271) (lf 117659824472116) (lf 3691405347))) (node (node (lf 139273) (lf 140200686117051) (lf 3522841) (lf 1966310)) (node (lf 990895282651873428) (lf 5839151123) (lf 3539321) (lf 990895282651873428)) (node (lf 10994736874783114616866) (lf 139103322218653) (lf 98966515908636) (lf 10994736874783114616866)) (node (lf 11437260579116744491030) (lf 7986667575) (lf 138550679928886) (lf 11437260579116744491030))) (node (node (lf 29138736029701) (lf 565315) (lf 3506485) (lf 29138736029701)) (node (lf 4362313753) (lf 12618104419007622332438) (lf 11543085063) (lf 4362313753)) (node (lf 8707709976289488437388) (lf 1585320401457348688) (lf 12215189558) (lf 8707709976289488437388)) (node (lf 106115288703145) (lf 139104060407996) (lf 12885549120) (lf 106115288703145)))) (node (node (node (lf 4630814725) (lf 106115557138589) (lf 138554573062336) (lf 1966280)) (node (lf 84023517438318590189256710) (lf 12175328519692063703106) (lf 3391829) (lf 84023517438318590189256710)) (node (lf 1351717) (lf 6241869907) (lf 15033171975) (lf 1351717)) (node (lf 106114751766697) (lf 68726792478765) (lf 117659287601196) (lf 106114751766697))) (node (node (lf 9887797112474236461060) (lf 69823350956087) (lf 3211535) (lf 16107864148)) (node (lf 972878684850667656) (lf 778319) (lf 3211631) (lf 972878684850667656)) (node (lf 127004935774371) (lf 68725718556701) (lf 105563317338136) (lf 127004935774371)) (node (lf 169328347856932) (lf 1007735) (lf 138550545711156) (lf 169328347856932))) (node (node (lf 936845489248239752) (lf 105015911309487) (lf 3277089) (lf 17047617662)) (node (lf 253975) (lf 1531274456545771540) (lf 3391869) (lf 253975)) (node (lf 129205167038635) (lf 139103053652125) (lf 10469531676) (lf 129205167038635)) (node (lf 11437512784544503480342) (lf 8389615707) (lf 13423296570) (lf 11437512784544503480342))) (node (node (lf 46732801187861) (lf 5704818693) (lf 3506487) (lf 46732801187861)) (node (lf 6510092317) (lf 122060287959190) (lf 12214255623) (lf 6510092317)) (node (lf 7449485359) (lf 892997) (lf 1695912) (lf 7449485359)) (node (lf 864792845495894168) (lf 14093884496544902398014) (lf 123158187999296) (lf 864792845495894168)))) (node (node (node (lf 319495) (lf 103915996946589) (lf 3252619) (lf 14228774996)) (node (lf 819742003801809030) (lf 1679437) (lf 3424599) (lf 819742003801809030)) (node (lf 3557138469) (lf 122060556427418) (lf 1966087) (lf 3557138469)) (node (lf 132503030833297) (lf 139104396091627) (lf 138550008840236) (lf 132503030833297))) (node (node (lf 112161729937549) (lf 34638576148511) (lf 3326223) (lf 15436791894)) (node (lf 10404368998033204142098) (lf 53331750395921) (lf 3359091) (lf 10404368998033204142098)) (node (lf 6789194545579406164104) (lf 123709890978005) (lf 116558433779736) (lf 6789194545579406164104)) (node (lf 103915996881045) (lf 1007667) (lf 12214362166) (lf 103915996881045))) (node (node (lf 3422740499) (lf 140200551833759) (lf 3309867) (lf 3422740499)) (node (lf 10671579287) (lf 990910679573102740) (lf 3359103) (lf 10671579287)) (node (lf 11068262641749675245580) (lf 69825364451415) (lf 117658213859356) (lf 11068262641749675245580)) (node (lf 101167352037526) (lf 8523833403) (lf 117660227125306) (lf 101167352037526))) (node (node (lf 99516339658901) (lf 1630279) (lf 3277119) (lf 99516339658901)) (node (lf 6510092305) (lf 123709622509781) (lf 12885426183) (lf 6510092305)) (node (lf 7449468967) (lf 130857387475110) (lf 1884328) (lf 7449468967)) (node (lf 104466222637226) (lf 17114833137) (lf 139650862661696) (lf 104466222637226))))) (node (node (node (node (lf 1327238) (lf 106115557187741) (lf 17114603713) (lf 1884227)) (node (lf 1237015) (lf 1035945575865442438) (lf 3547567) (lf 1237015)) (node (lf 2885984291) (lf 119311441666201) (lf 1638535) (lf 2885984291)) (node (lf 1450033) (lf 1941739) (lf 100067101294636) (lf 1450033))) (node (node (lf 1630343) (lf 1564735) (lf 3449251) (lf 1966159)) (node (lf 84122774184073) (lf 14027432133) (lf 3211615) (lf 84122774184073)) (node (lf 99517413531813) (lf 68725718605853) (lf 17046757502) (lf 99517413531813)) (node (lf 3557187619) (lf 139104127393965) (lf 12080144436) (lf 3557187619))) (node (node (lf 1433735) (lf 96114251527134608856825886) (lf 3211543) (lf 16107962464)) (node (lf 1286173) (lf 6107603027) (lf 3424633) (lf 1286173)) (node (lf 828759099802157192) (lf 123709890928845) (lf 138548666662936) (lf 828759099802157192)) (node (lf 103366241058964) (lf 974903) (lf 123157516910646) (lf 103366241058964))) (node (node (lf 46732801122323) (lf 175926223028272) (lf 3375413) (lf 46732801122323)) (node (lf 4362330137) (lf 52232641470487) (lf 10469212167) (lf 4362330137)) (node (lf 6936768500368374268044) (lf 9371954918370892693662) (lf 139648446742556) (lf 6936768500368374268044)) (node (lf 106115288719529) (lf 208915598884956) (lf 139650460008506) (lf 106115288719529)))) (node (node (node (lf 2483134469) (lf 103916399599773) (lf 139654890127552) (lf 1638479)) (node (lf 47832446984211) (lf 972891882211803272) (lf 3244363) (lf 47832446984211)) (node (lf 11476983971) (lf 123709622395033) (lf 14228185172) (lf 11476983971)) (node (lf 97318524526761) (lf 1941613) (lf 13423181868) (lf 97318524526761))) (node (node (lf 110512261177481) (lf 69823350956091) (lf 3178761) (lf 117661971955796)) (node (lf 972861642219094152) (lf 15906611405) (lf 3490145) (lf 972861642219094152)) (node (lf 30239724199971) (lf 68725987057741) (lf 98966247473176) (lf 30239724199971)) (node (lf 3691405331) (lf 1648378493627121710) (lf 123157382692916) (lf 3691405331))) (node (node (lf 401425) (lf 106115691372719) (lf 3195163) (lf 16913318012)) (node (lf 8117414155484147122316) (lf 1744981) (lf 3187075) (lf 8117414155484147122316)) (node (lf 10994736881380318601250) (lf 139103053717709) (lf 100066027552796) (lf 10994736881380318601250)) (node (lf 11437512784544503578662) (lf 3080310) (lf 139650191573046) (lf 11437512784544503578662))) (node (node (lf 46730922074117) (lf 581699) (lf 3522869) (lf 46730922074117)) (node (lf 6509797401) (lf 12618104422856248573974) (lf 11543830572) (lf 6509797401)) (node (lf 1433647) (lf 1925351) (lf 12483625018) (lf 1433647)) (node (lf 106115288703129) (lf 2089087) (lf 13893107776) (lf 106115288703129)))) (node (node (node (lf 1105927) (lf 139101174472885) (lf 3162371) (lf 16913072252)) (node (lf 100615985504407) (lf 1794253) (lf 3424597) (lf 100615985504407)) (node (lf 29140078338083) (lf 6241869851) (lf 15033491552) (lf 29140078338083)) (node (lf 97318390276241) (lf 8389501005) (lf 123156845821996) (lf 97318390276241))) (node (node (lf 95118293082253) (lf 69823350956079) (lf 3244303) (lf 138552693194836)) (node (lf 972878684850651272) (lf 909391) (lf 3285391) (lf 972878684850651272)) (node (lf 100617059377319) (lf 68725718491165) (lf 10201096216) (lf 100617059377319)) (node (lf 169328347856916) (lf 974931) (lf 139650057355316) (lf 169328347856916))) (node (node (lf 1543675923) (lf 105015911309471) (lf 3227943) (lf 139654889193596)) (node (lf 516127) (lf 1531270608053633044) (lf 3416479) (lf 516127)) (node (lf 1053937981860438178) (lf 1826911) (lf 13423050780) (lf 1053937981860438178)) (node (lf 855785096552431766) (lf 8389615675) (lf 12482895930) (lf 855785096552431766))) (node (node (lf 46732801122309) (lf 117111747322053) (lf 3522871) (lf 46732801122309)) (node (lf 4362280977) (lf 118761685827734) (lf 12214919222) (lf 4362280977)) (node (lf 3154468903) (lf 892965) (lf 14228455508) (lf 3154468903)) (node (lf 1531963) (lf 14093884496544365527102) (lf 15436611648) (lf 1531963)))) (node (node (node (lf 581639) (lf 139100905971885) (lf 3260675) (lf 14362001487)) (node (lf 963857191877664902) (lf 5436448837) (lf 3490135) (lf 963857191877664902)) (node (lf 3557072901) (lf 1810525) (lf 1966215) (lf 3557072901)) (node (lf 132504104607913) (lf 139104127639725) (lf 139649520484396) (lf 132504104607913))) (node (node (lf 9961593105864873607174) (lf 69823216705591) (lf 3178773) (lf 16107880534)) (node (lf 102815008792731) (lf 132506252353741) (lf 3391859) (lf 102815008792731)) (node (lf 828759099802173604) (lf 123709890977949) (lf 117657945423896) (lf 828759099802173604)) (node (lf 846777897163456660) (lf 679987) (lf 13423263798) (lf 846777897163456660))) (node (node (lf 1220629) (lf 9371810785588751483038) (lf 3522861) (lf 1220629)) (node (lf 12819095707) (lf 120960776315028) (lf 3383707) (lf 12819095707)) (node (lf 11068532859376786292772) (lf 69825364418591) (lf 123155772080156) (lf 11068532859376786292772)) (node (lf 104465886920854) (lf 8255266875) (lf 123157785346106) (lf 104465886920854))) (node (node (lf 117108525703317) (lf 1468216364241534982) (lf 3350935) (lf 117108525703317)) (node (lf 10625612833327407104016) (lf 119311441764553) (lf 12886007872) (lf 10625612833327407104016)) (node (lf 7449600047) (lf 1925227) (lf 1966248) (lf 7449600047)) (node (lf 104466222637210) (lf 17114833121) (lf 1638467) (lf 104466222637210))))))
set_option maxRecDepth 524288 in
private def p1191667 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x127e00b80068917009c00342b98a06001a143c2b9050d0a0e15c8282850b0ae4142447f8a16001a13fc2b304de09fa232c47f08c9116623f8458886311fc218403f895600fa001c4b70005115e26084568893130422444438982110a243c4c10915117e26886e08833134420c444189a21102219c4cf086510ee243845e8783135c1e044378962127a1e0c4bf078100fe21d803e886710cc01f441f886e00fa001c41f0005196e1e6865a852b0adc14a43af83561bb2049c01b012504c600e813086cf0adc1d74361856a0d821b1c2b506c500a600c802884ff007c13f409580360252019c0210065027e011809e813b008c04e42bb85760d9a39bc1850e6d1dae162808d05d513262258439887200fa235c33508d5131e1e784c70992136419583e68ed301c41a344198832000a26fc4d507c911ee243847a88f3137c23c44bd80ea10960d18425036d06460ce8191009112d626f84bc891b04340034055805a015214ac295075e123426884b48ecf1374261446388c612dc22a449586ae0bc20edc09b03b511be26684c5090e135c23784950e431c840db473f804600940ef46ef83d61cfa2ecc6ef07cd0bce04c82f289f7176427d476586de17da3b1c3b106f91b7e10786de8ec30a042fb475f849a07f2229c453007d03fe01f80ff08a710cc267845288d701d4235443f87a20f9a17cc28105f1091e123843f007d10e625b84388ebb0eac1be419b833601521f4c11502810b0e1e283c70b890156161805485b30b5416c83bb06ea0fa234bc2c50d2e0f3a3adc20f02aa07f23acc2c505a91b4636887578a36001a3aac3c30ca11d4e01880b484a3021c175424f84a2093c0244751804a009c1be425d84b60974024474f8936130a3a6c4d507d51d2e0d186768e93131c26284c909ae136424a874787ce1d161dd82d28e870b1417647418046001a39fc1d9026e012404b81da8e5b0ee41db872c88d711ac0db473d87a20f0c39dc4d507cd1ce61df83b70ce513ee27d80488deb1ce433981b7076a11ae23586f507cd1ce61dc84d50dcd0bd6043835705e91cde1c581568e6b04840a981668e670f441fa4037806e0342398c07100ea03fa397c03102891a5e34b82d28e5b06dc33ec67d05a91cae1e784c509ae125403a87210ce51ca61eb872786620f9a249c49305291ace114844c863b0d0418e44d58d661352392c32b05a91c8e1dd82d48e430efc16a471f86ae0bea377c6ef05a91a2e099868a889b02341e681d0885710ac2264435886a00fa38ec08303851c6e09c81d8891f123c14a471981320bda38bc09903b51c5611381d88e2702640f581da8e23017c068470f80e20b5a339c673079d1c3609981d889231294210c29508421242385c09903b91c2600d801d03a51c1e03881ba8937137c24d47058636030a23ec2050381092601f8249087f10e425b847c882f000c03d8417099e10fa381c3c3079d1c0608a81b48dff08d413341938326012237ec56109d21bee1b880068df30a0417846f787a20f9237ac4c909b10fe616282ea87ef0fe41da83f68de70f740fc46f187720ef41fa46ef89b2125e26484968ddb0f2c11f81d08dd70c3c05746e982a607f2373c3bd07cd1b7e36f80490dcb02fc12b81fe8dbf054436f46e3871e0fb2370c48d05291b2e04186ca8dbf09540fe46dd844207c40e14469817e0802212c42508d11b6e0a982008db301fc36546d787720f3a36ac35907e910f621e81fc8707063c024416383e2057603e81c2829f05740b18383029d1a1e2728686884b109426286d3878e0f3a368c1450216051a367c24b03b51b360a981688d970d4c16f46c986e60a6a363c3c50afa0a042bc421f824a087a362c1270332051a361c13902851b06093821e8d7f197c0e246bd85020bda34cc2c50d311aee1e886b987320f9235bc3d707cd1ad623486b3884a13141e746b1834606e2357c133000d1ab600384b382660772213c4d709650a9e0a38145021604aa146c12303810a2e2418427098e0f3a13dc28d05160a9c13d46ab881615fa354c2c505ad113e268844e8d4f147c00346a589fe197a351c31f05bd06560ca812703da04f2350c4f3000d1a7e33284808d3b13bc003469b83e6065409e469985ae1a5e33584c4843f087c0e0469583e207cc2d2469385820a3230ec50f0c3a0122348c4ff000d116e27d800688a3114425b845a85530aa413c468f821a0702346c03f052a10d4268848c8d1707640ee80e1013d1a261a482de895f12c42574477885611da05cc0b903f5137626f84dc8d0f197c0e046858992131a341c35307d91a062708473899211ca24ec4e109921272216c3cf0986131421684c68cff10ac237467d885211b225ec4bd078119ee04181c68cf3082c0e3443d82a6001a0b6c03702d9108e01f84230879015601b80548cef04740da442d885a1094213847909aa120c0fc83e502b6099a24cc66709b110a62148498868f06940db433d867a0d1c14d467589ae1352238c4df08e11076001803f0832134421a441b8006107420d4673898a109423481b68ce306940da466f834606d2336c1a3036d121621584848cd7135c24a466980060a5420d84c1091d199e213846a8ccb135c2344663809e118601f818d0866133c23046618c2604e42b9465f8246001a32ec1390289196e048835b0466196617583bf03a1) (q (ReplayFast.packedGroup 6 0xee40e64153841e1b6c0a986c902ce0e7c0b541818f4a019c20c416782a61b24107816682d7160423480050e6a065c1c140df841e037c3744167821a05aa06fc167000a080406f8191030201240cb857e90a70f4436a420182a6083c1004851834611320b3c6c902a6083c08681668d931b6c364439f874e0e7a364c03b0d91204609288108f2f1e5c2e343b5876a0f92427c23f0eed213633286750dce06da425c073055d1b6e10780c10db505c638181710989212608d82ae908f199c26c86ba908b07bc0e1417f87ea05fc1f848299052161a41bc0c103fd0e261c481fc9053049427447ed906a1bea3f0c07d1051114e229810087970f2c3f0477183e600ac05642418f5a0902345c0050d151a5e00287708cb30f1434b4361856a0d82120c2b504810f261e48836879b0f3432c4773879a1fb224fc49f0ee51f2e31587ca8f93189c3e447cf8ab21f3a3b8c1eb0ee11e3e0d2878e9087020c26b484180fa142a143c027050d0a1601382848457099c11580fd083d0a3e187828e907f0eec1f2483d89320faa316c62d053520ee14684c08507008c01382f684ab009c1414053826e09540ec403380a600ca41cc1230ead20de1ac86d507760ba2019c033028503860ee80e103b11d1e1e883f08d5f1abc0ee42e18cd619d43a342a985520b8241ac023004a077212dc13704b60762357c0250d5d20ce07a85289063048c28546a58d4a0702417c28d0dc120b609184d09057048c34e48298416070a413c123098120962a782210382208e09184e89043048c35348199032076240fc1230dc1207610a87b288cb1194249481b8246143a40cc1330a1d205e10e81be82e319d435d4107805e051a06ec0fd04ca07e408381710839027e06e809e80a704fc02981428e4f0f44393481587861c0c11a822c90270a041be42fb800e1344245802305f5204610e867a87230f4c1c8480f81320c0417b476b8dea046408f80650ed51fd619880690de90c9e19387f48e570c1c38c46d7865a1caa361c1eb0d85120624084830cca1a1436b81b6901b07ac04b80b4901707ac05b480988ae107a403c13903d60762385c1eb0e15201608c811f055e106403281b69007046420d4801820a06d23ffc3d3072a0f923f2c7e5038119f60db867d07cd1ff6031806f08311fee192868c8d13020c34447f9844e099a3fbc32307d51fd61ea83e68fe70f9c1f282a50646123a3dcc26701d608c4390c0fd0d1919f602f86a280db06ec0da806d055d138621a841f08320abc03081b688eb0cac038847509b6136433f84970e4111d603886e707ce11441dd867c88e708dc11c868c8427015c04940e384261ee204ec2f705e2038c04e443788ea11cc21b84e10fd51fbe1ec87ee8fe30b1417447ef87b61a323f6c08d089a0efc17547eb85d60eec36a47e9823a06ea1cfc39f05351a2e0f1868a8fcb048c22d42a985520b7a101c29704f1030e10181fd040e030a0c1c1830fc91f9e08f81b88fcb043c0ab41938342064a3f1c3dd0bc91f860d1823503a11f7e093820903810a261398288890f121c247428f85820a3a3eec07f05bd1f6e1de83f28fb307940ee47d7835a06bc20c47d587920d641f84681847e06ac3cc868108991f4e19a873c8f8f18843e3422d8ece0fd2069c22d01a607ea3e8c175052908f60d5808b04791f3e27385550d191f36195873c87230e441f247cb8a4a183434647c98a3a182434647c78a2a181434647c58ac608742cd44918abe08742cb433989220ce23d2c27104da0b4a2c8c70909e9163600c87ad0d1913b62c884ed0b1a1a32355c5810f4a1aac2b847a58b0215fc20487a487c303dc20f43df87760f7c1f082a109251f0e1ee81ab03f50ac601d82b0847b08f40e847c184a607623dfc5ef074217e23dec3c507f11eee157848e8f7307840e0410b82160762120c24105aa128615084a08f6f1e9c0d585bc8f6b085c11085528f6707840e147b1894a1954204864a894b0ffc1fe864685430b5415082d689431084252833a86c309042198439094212a41b082c50d520b54150833a8f5f09041b047ad84e209b416b4241858e0c4c16a40db87ba036c12047ab81ae03641fa47a9856e0ad41f847a784e212d22bac57505351e9607d857a848309041fa45ef8bde0a6a34fc69f04cd006600d801901491e8e11b8239083d1e8608581288f3f0f7411786d48f3b03b42af479b81f6191a035c06b065a0b523ccc3dd0da91e5e2e286d587921b523cac41f0f27121c13f479185920b5218cc31901791e3e03481b688a301c40db414d817a11440a6478d8c9e0dc428744b9807e12e41b3478b824a07023c4c0fb0c911e1e2a1878586e2142a3c1c0fb0c611e0607d85ae8eff03ec2ef477d81f618ea05cc0b901991dee07d85968ef303b407d855e8eef0f2c0e747758c0a188428a841c82db083c0b644ad87a2130c26684c509ba121433a873304ce0f9c06c831306c2013c21184ac8ee70ae4255841c8ee3048409981dd03b2025c12a80490056065c09e42af834e06a420d42ab855e0aac171476f834607423b6c1a3039d05460a8815308fe01223b5c41b072e123a376c3cd0ed51b8628b80068a1f148c003450b89ca001a274c4f7000d135e287800689a3144c00344cf89d2001a260c527000d12fe2758006896f141c00344b18a160a6a255c509000d) (ReplayFast.packedGroup 6 0x7ac05488928dcb1fe444142e990ce07ac37284ff0bee17ac01882e88bf313fc0f582e985d2025c2fc471586b2126c26e82eb07761c52128c35910ce07ac09c82510e051b9643386e503d61fb2372c88710ce1b9405488950db20a1c3b146e5910e219c0f580a9050a1c6441a85b10e06130c24d84dd0dca17743cf85e08dcb07ac02982110dca012401580b5010e001c38682270c7a0d643f5489583d6224e04c8719112312cc24545dd8c3e144430185dd111f016438142a981020aa2446c6330e5a193a02cc4cd0cfe016202ec44b00b901661a380590ce12226104859c90fb1664413c0df0ead044608881dc8e8f054c26b4705813202c2357c3470ba11ab60ff870505bd197639685b4832f1cb42fd40a98cba02a43284143904e13040998142831f048409e818f032e0122054c0a90cba19121d1c267009e062422940ab820a1dd2054c3a3015621f4356802301521aba35fc82d03891abe0f586be87670a3443b40ab81560e8e32e85f685d307ac2598690815702ac2084093879e130c262849b09ba19d417485190c46193c1e8873d0e8e1bdc075817f012502ae357887d03d61974356809901562224188822d0746221a116c22d06b218f21d1c35304220fb420983a307660a9a356c6af0cba1ab4444c30d0c65016600881a5045e0f7426184cd08f212140fd805904cd1ab635687bd81ea1bf2356c6af10fa1ef418881eb00fe02b40f580210d591ef60f583010966135a3a7c72d0c811abe44486af0cba0c1c043863d06b21ef43a783ce9117017c05644818902099a357c6af10f903fe1dd80fe911321f4167831101321abe0f586ae845b17841ee822f045a0f3a443c0f50ac1095619a82548e3f03d42ae40ff8e3e0fd2028c05101fd221602586de9107156c312863685d309bc138860306b20ba2440c5ad0aba1b5c317487f8ade15e43cf87678ece1c0a43ec65d0af921ee07e843890f30c1c2b9410f83be043c0fe4345868a03323e0c0f50f82156a43bc0f5099d21d60f287ec90cb0cb403a87588cbb21d443281eb0272077441a80e1015617e632e85f884a3130c24d84dd0e2a0eec12881dc90eb21941e784cd090a21d238ac1390e2a1b5243ac13910e607ac0ee883501c202ac32e861490e707ac09c8031028a061c38a82668f7f0d4c06683ed01821efa438c30d0c2121be07280f1083d084e2cb80df0dc1024e191832f06390176109809300ba19ca42dc3590fe11e5615987948793137424d826f0792180a407c01b003e1d0c288429f899612bc26184dd09360d6436a83c90cb20db41ec83db04fe0a7c24347f98dae1f0639685648f0b1fe40da4721863e1e1218ec3810e410aee2bb830106a60aec1f68413073a0e842ba80c106391e161f683a308251cb61e884c68e5703d42b3470b86b21e6424e83f88d8703d42a6469f81ea156a235c0f50a910c0e430859c84ab01d41e8846b077e176206ec0dd10d60c0c2a183c70b9209540f5809909661d5a12ac57d01bb0f1c42d82550272037438582550272037439683030a8a0ec4409853884ab1b0c06ec72d078a0c0c29f857903d604e43e083c50af204e4181853f0e5a17cc06e822704b2177434f825481bb0c0c1e280dd0a7d1b1e245880e8d871e142b986c70e551a7e09c81eb00621b0c0a28115030e1a7c33840dd878a201c2bc405980b20372436c36f0535218e0a984d080ab015436f46cf81321b3a3c2c3030f0919760c9865c90bf04e40f581dc8fa307ac3e84055833a01520edc04904ba076a3e8c83504ba1bba3b1c03104f5037607580dc8ebb0e043e8427d825a09f43ae47418bee0dc434843b5850a1c621d3c1530a150d561d3835507d90c0e18183b50eaa100c181864c86eb100c2e543038e821cb43b183b506ea0d9418184030c290dd61e283b7077219041ba862e8ec71cb41da885f076a0bf4431425584aa1d8c31f485f878a100c31f47418e5a0ffc1da472d8786217a1dac867076a0f1c39687410b92094c0f3877d8e1a1d5a3a0c72d078e1df2396c72d10b21912396c74110da03ec396486d876a0ff407d85f890ab0e9c0ab4741876a1d0442a84050c9921ae1e2863c90ab0f1c3a0877d876a216c433813904a621523a0c3b50e8217dc2fc83b10ea21bea3a0c74101f619123a0c77d0e8203ec308477d878a1df2236c3fd0c9d10a612c81de876b0f0c42f875486eb1144236866708521364387837507690c0e18186f890d30ffc329c4030ca50bc61b282f090cf15f4432c371097d218e1b88283000d1efe2fc839d0f7d1cb62fd85f100e20cac396420181be13020c8c20103210cf6100833c82a708040a940df8402037a0c9c20103251a5e10086968537080414d424f8402093a12ec20104b91bbe10086ee8dbf080436f404984020122430c20101be143a42fc371098121761b884d690b70dc4274485986e21b823a0c37105fe1d0435e443786b210da42bc22904cd21560f381d8909f041420e484b80be0d1a173c2e709691fe642581ba82530434094415d844205723efc31307cd1dde03e81c68e6b08340e146db81fa1e8a178c2fd05e11b260c387f88cf3020c33c462586621cf223fc1ab109d11a6041881c873f01f440e438383c61f7a100c62506e211fa0eac18b0d1907360d182350eed06460708053009105ae31a85b30a8a11d4323416783aa))) (q (ReplayFast.packedGroup 6 0xb4c0e880870d7a16c2169c4dd046a1bc41ab82f90b6109d60d78274803b073c00e81d084eb0efc0d682d505a609d4259409584ce03ac0c581890992025213fc5b9046a0f8c38184c308e2137400d839304fe0f240c0829f0bba1654431888084ff0b942dc80a104fe0fe4390812f846a1c0c26184dd072611c40e683cb0036131433587a50e82035404a8003089604bc43d43f98e06133433f8077023e1ac213fc5b90e06130c23883cb010e06e413f87a70d7a16621d9c0770fcd09fe3d3858e837308b40dc827f0be216ac188c31104421a7a188c1f1051a135a13fc1b9045a09fc34a85a50d4a1ed41968505062217cc0188359079e0b1426184c5093619ac1fc82d5010e222a13fc5b9037208b413f829f0b5a1c7c0f8822100fa20b40df429f846a0a7a13fc5b903720c1c128c2e5045a028413f86c3088209440f883b288831c0c262866b098611c411a83af03a20fa410680f50aa10fa60f883bf051a070c02f82d5065a133a13fc5a902bb07c40ae4251841a03d42a8827f06d6094213fc2350e06130c26e84710036131433587a501aa03f400e81cf077e06b40d782d305aa004c001401d8726007416a83bb0e8a0fcc225817d087100761c98057012a111c2258441087201e40be8013003906e61f181b904fe17c428686010c361c0c02c85db01ea1d1c2ad427f837216e41f1827f079e130c262866b0a0a17cc432855304fa08fc2e881530d21000e001844b01aa025213fc27f0b7208d40dc829f03660f8c44088630bb909fe18385b9046a06e436b8703098611c426e801b072617fc02c827e87270adc15a83f684ff0f8c2ab85d502a612da0dcc5b9034602840dc85f10a1a18042c987030ce6130c26684710cfe0f2c07a866f00ae045c08d8416837316e40d1822d01421e441f485ed0bd213f41e784c3099a1314265849b0cfe19ac21384af0a0a17cc1ac886510b60fe4048811d037209f4121805106520c84168837b04fe0e4c243427d86b209f42fb4505860e17aa1f4c505062200c41f487028a0b08d418385050c1e17fc3f1c1810e051e9e38184cd0cfe1d2a1f4c2350986133423884850cfe0734133866f025a061c1f447918b72162c11a8791060e163a3c8c29f0b290d1610883448b73014c2dd85c3045a1e9c02985bb0b8216f427a83e30dae1e44381854f0b0e01642dc815309d11e9e2d081f101ea20923c8c5bb0b8216f427a8703099a19fc0758181046e04740da81bb034e06a403b8727883203f421a4181899a121407584c309ba099c0c4818b083e10d40c0832906d61fbc1fa4181898a19ac266867f08de01dc0c08571855e045c0da444988920252116c57b045a15c233ec7910b1517e602f8672897319f42fd446b8c160f443d342e98db20ba215ec5b5097216b215dc5cd0b8a168404083cf01ea130c262854f09ba19d442981430416071c35d8828852b0d9c14a84bb057a108a116c7270bf20aec2358581045a15aa17ac47109ba074417a8732845b0204116472780a617e415d846b0ada1604393822c8fb70f4439e836b10291c9e02f807f0cda152433384d90e4d1e7e2a7807f045911ae2fc82bb0db211aa3c8c6e90d211d8e21b876e84fb11c424d84dd04f91d1616282c901291d060338790843f087c3ab47158b361be606f86a68ddf037c350427d8eda09f442d46198c3214422fcc5f90e811b5637c85f68d9b05cc0ba87db039d1a8e09286cc8bf31a8c11a86d50bf215da36ac6a3079e130c11a82bb0daa0d5c2be82f90ae51b561e784c309ba11c411a86f103a2021c2be86bd0ae50be626e847105f11b1e11a8733092b1f8c40a42f985020be404381d1092a1bc235fc6e909d11a8e029856c857715ec2b882bb08d5197e03a866c803b1d141f9401b803600740b342e981ea153a15dc57b0ae20ba41808053057615b42bc858109730d6425c42bb85d201fc18082cf06a621fc10882bb017e0332317c2210e39186600d84370e1117e614f857880a301441b644b987a22052259c003088a01e2174c2e90af50d1606083448913177c0d583dd07810ba63a080530ada15dc11a829f10f215e213ec27d07ed0a7e17287030986126c26e83c910b61b54159827f07b20f6c14f84890652117a154c8150de20fdc1ec8591056e12e2128c3dd1029050e11a822f0b7102a60088105082d014e02982510552014c05485b704a207ac0a140a984a2014c05482a980621862054c053015209441e784cd0cfe202c02f83470982179c34b87e90b3d09460298582832308042f340b180ce19ca053c1eb012f02cc058405380a6219c0548097004202cc37d80a6816700c415440a78152219c04b8031050a1c6402986450056008405386330dde089c0f58757026612cc0c880870e161782053c1eb09a212cc05386be812f014c43381eb015202c443a80968163020405981c50046197a04bc6130152219c44a828704f5014e029885900a61912049c1eb013212cc363405390ce014c2fb85eb006217e2029c2e910ce02a402988950126094438f4093812e07ac03f80b1010e024c320822d8d461cf204bc1eb0c5e217c04380938e2a130c381405385d21d8c029809706b2024a04bc6410c4a1572029c2e90ec6219c0f580a9106a223405880970f3e00ac024805304591e7e03f880a816301fc0f580b08c5f1d3c317476390ce) (q (ReplayFast.packedGroup 6 0x19cc075866f00ee019c02882310452179c043801d0b3d021e08b872680a3099c3b6804f02e6213a00ec1530981000e029822d000617d400e8649012201442d780870c760f442e382350ece1ccc1f9835f06ba0f3c39e84cd098a121433a86ff0dee013c0ba82a507021f1a028c0910006007432485f500a6171c02880a908ce134c33780ab86ee1bda054c1a307a208d423884dd0ede1ccc17a82e70c750246001801d0bea014c2e386310c920f4411a85150c4202841e787d30986133426e848507e61bfc02781750f56114a00ec003045a02442d7801d03e2020443880b28123014c00185c70bea007411680910062191c32280ab0abe02a40cc86e1024204d40a040ab861a1b62054c1b3046a14543108597023a19bc233866708e2120c0e68267025a061c0b9818b01ca050420f812b08ae040c098409180061842028c1a3046a0c041e7863b0986133423884850cfe1dbc0e6808f012219cc133866f002205cc02780aa803b000c31885f500a6171c11a822d079e130c26284790cd60144162801d0b5e07c4054805f00fa0b542af86e1051a08342ef80c90f8502a60f8873509110076001801d0be9014600185f5045a014c02885af03e202a42ef820d105d02a62e383cf0986137423c8471046a145431080a107ba06ac23f83af07e6036c0be815d0abe07ec43780bb0891014600185f50c62007602985c7079e130c23882350a2a188405081a30ede07341e784cd090a099c3398173009e035403a8452800708b4001801d00a202a404b4051800600742d280530b76014405481a3016103ce4238676816317ec1e883cf099a131433f8675097102a618685ea80a3007402880530b7602560d185f880bb05f43f74051803a014c2dd80510be60f3c266867f0986137423881a309fa17a42f68003059e028433981b5012a08fc12282430ba202a42a980f300b902a610887be812b00441ac876d0ede0fdc082808f012205f420b841901e610d2028c053003a16ec0d185f9003a000c18082df06820d3c3b285ee803b000c116805300a2007404380950fb607c4320835901ea15943f08494812b06cc15d40878602025a00ec05300a200742da87db0b410076001805300a2007404a8087018e02c2043c2cf0142068c1e78673098613343ed847108d619fc29081cd010e0f2a04ac5cd0c4a1e7a00ec301003a0af42d0401d86020b3c050809509ea16f42e085cd0b8a0f4439e83cf003a0cbc19184c3098a08e411b84dd0cea1f5418e86f680a30144001822d0152025e0f88096816702cc05b405180a21b0c00186d9015303d437e822d000602a403f86dc8153000c028830d0b51014605480510006014c36c80b1834608d41e786730986133423884dd090a19fc0e683cb0b220e4c07580f504ce19bc02b855501fa05cc0828011083902a60508003059e01441808095846a068c30c83cf0ce6130c2668471079219fc0e683cb01ea021e337805701510146029800300a20ba202ec435083e20143c2405180a6000c18685be803b0f3c266848501d6130c26e849b0b8a0d642e084f50f2e0fdc13383bb02ea013c175843900b9000e00e85f100a6170c00187db0c6d007600e800300a6065c02880a10e5a17342da8703098603d426e85650416179436381ab06d6058a028c72d0b9a1b9404a820f010d0076001822d00a6065c07a801d00a20a7c3a7405185ca007411a80a10e06130c262847109ba19ac00d80b100a219740f88127037e017c097872506560efc17c405180a21f02058c0950cba02c4396812f8aca01f406fc81b037d02c60f8865c80a30144043c72d010d025611a872d0c16148431487e30b39021e30585210c52223c2f2405181be1cb4287401d8e5a1732001c0030be208b4188822d0b72000c2f8801d06b208d402985ab0e061d8c261809101fa11c426e81cd07ee05f4154401d862208d430d86010a1a0f8c05085ab03460f3c26184cd00b211c424285db079603d42ad87470b26025402b8672800706e42dc822d003a000c34a85a50d4a08342e8823f00a21c2c04387530bd501462f985eb00621d8413d4003803a13f42f485b90142068c1e784c3099a11c426e867f00a21b5c33981b50aa601dc03382230422162c2e88117047e0ebc3cc800280a300742dc83cf099612bc262866b0986126c0d184fd0bd217b405080b1048a090c0978359058a219442d805106520c8425a83d90f26123a097c01d0b7206e4058823f0ba2089c33e86d701620f3c2628427099a19fc050811d0d6204bc168831f0dc60dea097c243048a0f3c26584af09fa17b402883570be61b542f540b1879e130c13e83cf098611c43b7876d099a19fc050812f079e133433f81a309fa17a41d980b1000504be0d18800803b16e400e822d025e08843de412f8366028438184c50cd604bc0b1832d03e20a340ae84ce82c708d438184c309ba11c400d84c50cd60a7c169412f82c60fa200ec5b9046a0284128812f09e21c0c14f84c3098a03ac07e80f508e21374335854d0422168c1ee81ab102a0dac00e412f84a216e4050812f06420ca419682350e06130c07580fd06d611c426e8815003607341c983f707ba0f640be87ef0f9e08442e9412f853e068c3398077025d09462dc81b904fe0a7c12885ac85f308d4169c0fd01d603d400e4251846a1c0c261847104a2) (ReplayFast.packedGroup 6 0x4fe1b3837b0f0e08d4113813f0b8615dc1798632827f08d4136813f02e2161c2b681f100621b1209fc22f044e0dc40f28191027e058a15bc58704aa0ada1bdc235044e14e42df8613100e15ca1b3c235044e0d9c2e6416385e615ba09fc1e502c604fc3e9834086e3089c1e183cf098a19d435d83678c9e0bcc2c0435f83ca1c5a1aec20d07d90d5609381f484830e4412040fd811a0d6407e4353821a1d5a1a7c549043a15a21a2c3410a9a083c2c24341841608242a540fd886e113407e8772867b1bdc21f82a506261d7219dc2fd0d110ca61cd839509250b1e19282c70bb10afe0f182be864703ec31042bf84161c72158c2bf074a0ac2190c0fb0b8d0c761b9833c86230d2418587dc833b0c3c0f580310e261c6c0ce42b7856e153a0e6c70d0d4d06461e181910af905f60d5847108f2137423f86f307e605f41c281cd06ce116425d42f9845e050c2a881e304421f9217ac73503c6083441181c685e7078c38d42e981aa1eac1de81d0839b06ac1ee81cd08fd0b9e3eb83c08403099c0278200825b0f4409642b7841e1afa14ac2b7052903fe1db80fe82c707940b142d381ba19ca0c7c005031d088e1118354803f007c3ca42d184121a8a164c1e90d9d0af606e876e857701f435042a9855a09e214fc02b0279019e03381a9036d09fe3eb81d08327130c2668471090a19fc1e5866d032619ba05bc30f016d058e0b1813e84fb0f3c06dc3d1098613741f984c50cea1334242805306d2036c13381750959036e21f832506660f441e784c3099a1374242873307e6099c1af817501b6198a136c3ef04c6103a128c1f1003902de01880b6825b0f641ed83bb0259090607b87fb087d05060738140845b068c228420181b2114a0eac0e707c107360fc8131821204c202ec05d0b0906fe00a82ae8373209c2b0419381aa014209fc103038104de0c98107026e04fa083c193020e012205bc07d016d067614386928323014c0c88613050e06720c8c099112206420cec30f0062065e349864c83230c1438c418b860a0bca00ec1270039060619283e682cf206c2c04163841a2222081c103024e20aa081c1030ad105760c480da82a705d4230414181ee10d209ac5cd03c61602029c3ef04c60b3c0294103824a12fa07ec49d0de10176377854c80b321842b240538822040c02980fd00b208843ce405981fa03b408180fd0e06131433584c309ba11c428a86050c42014c1f1812f0b8e08d407b80e7026a01641f983f506c205f41d681cf077e090202cc3bd077601640e782a100ba0fda09ac06f00c6028c0e88167077a06b41f9817d0ee904be2bd81e3105d04b625087228257078c0e1412183c61b02081c0fb01f9014e07e80530f0103f600180530a5e150429580fd020608d411785310a66078c1068686820714ac090805f079e131433584c309ba11c416a83bf07760b141f9853f075614e42a18813025a04e40e7853081fb000c2a0852f020614ac297883101f90486196852910820dc42a14103844220ca07ec1c70a5d014e02985f101fa000c2fa853508ea17ea07ec00300a617c429a8071079e133433f86af00a617d42f88003079e040c07e82270a6a048419685530422047433e412180e211ba081c00300a617c429a83cf099a19fc38340fd80a6000c2fa85f10a6a01c41e784c309ba03f4001853500e211bc1e740fd8ce60dac37840db8ffe075205dc6750ffe02ea064c6df033a05b205dc665109a06dc19287ba81630b1c16480bc811f1144424870680a7000c02987830a79014e0298003011e150432480710ce60f3c1df84cd098a19fc335867503761c3c1bc86f6811f03ec396854680a7000c02985410c0a14543188071079e130c26684c509ba19fc33587690bbe19cc33681bb08de0efc2e382a10e1e005415787790946145c28a862107c6031c19d83130de204743d188850b2d01661dd83d90481014e00183cf098a19ac029808f00b203ec29e405980061b5c07d8529079e000c29d80590a6602ec08e80b08177000c1e7853b00b214cc266867f036a06ec0d381a900ee106c05d80b1816214b205dc3cf0db60602058c3e3074d023e138826d0c021c3c29b405381f6138a00ec07d102d000e001864b0bfa007432b80530b9e18ac3068525016216dc0648331065e0c8c2b383cf099a1314242867507221ee42c1808f043a02ec2cf40c98006007432b80b10b6e0f3c262867507ce0fac1eb83990bce167c104808f0b0502ee0c480908163000c2fe80530b9e007432b864b01620cc42b381a30c56183429283cf0ce6130c2668471090a19fc075866f0cee01442cf8229032102c6325862b0c1a1494058407f80fe167a059c677073220f2058c1a3079e19cc26184cd098a11c4242867f0cea03ac33783e707d60e4402883d5072e021a054c2010b3d024607587ff03aa1ee2028c0110ede015c028408784ca1ee200ec003003a16dc2fe864b010e023c110872a811f07c441d40878006160a03fc6e90981007600185fd003a159c07a864a803b000c00e863900a6173c2fe807f06a6021c11485e704220fb420983a1073a0d1431640878c961b640d1862b0c1a149418083cf0ce6190c26184cd08e2126c242867f0ede196c337808f0022014200ec0030bfa192c02985cf03460f8c315860d0a4a1b5c1e785670986133423884850cfe)))) (q (q (ReplayFast.packedGroup 6 0x56407d80f701ce03b4113801904620f1c1e784cd098a10ac335867500ba1ffc06d87c70f9e1f2c072820b106e07fc0fe80bf0071039630185110d19036e19980da80730d941fd818507161cdc14d8005053a0d2c024858d00721c4201ac1130e6d003e0b0815f001e00d206fc01904661bb404683630e86129c137845e81b70e6c1f5408f858e0a8434640638cea017433583e707d60b843d283d30546108202ec3d5030101662cf8597006f100c2cd401980b20f0c1e784cd090a00dc07380ed04ce013c00c84c309ba023c09c84c50cd611e402983690a42179430583dd07e60fd40ba812103aa0504031806f0836113c0d8831903f501661e183cf099a121401b80e704ce013c26184dd011e04e4262867507a21cf437b83f3064a0ccc0ba83810d7611840c6850108c900de00c822f011e179439e83330ba613e411b823907860f3c26184dd0272131433a824080330f0c1e784c309ba023c09c84c50cd61334242805306d20064133804f01da00dc02c85210b6a182c02e8071031204b406d4059806e0f0c1e784cd090a006407380ed04ce013c26184dd011e04e426286750cd610ac1e8873d0dee0fcc192833302ea0e042c68071028613c42d3815c806f023c01b8581011e0f0c1e784cd090a006407680370aca082c305852101ce099c02784c309ba04e4262866b08e2014c1b480590b3a0624090814100be01bc051827f026a037a01bc3c3079e1334242801901ce03b4133804f098613740478139098a19d4335842b07a21cf437b83f3063e0c94199838f02ea0e042c687cf00be082c06680bf0d76082c0c3846109da040c00b803702d1006611b80e500ba1f4c11b80e5003201761e183cf098613740478139098a19ac266867f0a4216d4305807108a204fc0a381d48033039411b823907860f3c26184dd011e04e426286750cd61334215873d064a0ccc00c87ff01ee163403884f10b4e11ca00cc3c3079e131433a86f70e7a0ccc19283d101ca08dc11c84c309ba023c09c866b099a10ac33f805306d203dc0a187ad003216340ea8439070212a41f887af058a1aa425a805d028f06fc383414380e20172072c235044e023c07281430b9a04d440c414382e203b41e183cf011e039411b8239046a09b4262867501ee095439e86f7064a0ccc1c7814303320b441c184e882870e4427641398f520f4431440e581ca0f0c1e784c50cea1aec047858081cb03b404783c3079e130c26e825507a21ea404780ed044e095439e831f03660d14072805f0a9215a441b875b01a200ec2ba40e58786023c07682550e7a0ccc19283cf098a19d426680f7046e08e4335842b07221632047c3c3079e133433f8053011e051c1e183cf099a1214047814301da0be4133805301ce0da420480e482430e4c3d6815081cb013c1e183cf098613741c983e3098a19ac23886090a3a178c2b183dd04420fcc0ba815100be028c09583af0b95023e1e183cf099a121426184dd00a6039409c81210726099c02780e708120f0c1e784cd0cfe182428e85b30b36023c0c4841e824304e407283c300a6102411b83c3079e133433f86090a3a189c2d9859b011e0752072c14307c60f0c1e784c50cd6133424284c309ba11c4029836901ca03b420485630c121474313859b069a0d7409082670312013c073814102a2017c05187fd05ea06b40e84151878604b41b083f482430834113823503fa0e242e5818303c60762072c159024210242e586f9046a03942b14147833a1da40c8414387c61aaa09cc3c300a6102437c810181da158a06dc3c301b60fca078c1e3026d036e0738152806f00dc0a840cb86e60a6a05bc5710835007600e885d0c6501560f880b6803b032c00e80db00aa050c09c80f108120f0c304851d0c4e158c2bf859b04a216cc0c983ce81e3007409c84090196036c02a83c302720da428e8627079e0f0c26184cd08e2137424282e90745039626184cd08e2137424280e48197032c00e84090271032e02a857f01b6050c30a80cb097a16ca065c031078607c41e784cd090a099c0c38821028d007606d8055028604e413680cb07860da40788581079e133424283c30aca148430586290986064c23884dd0b6a0ba40f883a3003a1672078c36907860f3c1e883c30986133423884dd090a006c1c9873307e6058c13340cb87861f4c2c0864f0c2e0c3c0188693051e0a0413986410cb20f3c065869881cb0e4c00d83c304ce03c407286cd08c1036e02a8101078604e42e583cf081217342de84f50b820f0c06d41438272151420485470786138c29b853b04f90406080813908120f0c0a183cf099a12142bf864d10e618520a1c1430201058e0ba82008203058c3c383c300aa04e41b483cf0986133426e84850202160432788730c2d04061e183d102e20fcc1338175009e1eac0c6846302010956181856482c71f4c3c6405580aa08d409c81630812172a0b1c13900aa058c11384090afe201c326419d881216ca0c8c4090bc5058e02a8143827210242a2413f8e720b5a02ac05502730f0c1f782630006014c29e4055827e0dec3c38235044e01542e18577033a18d202ac235044e01542d081430b9a05c415b405584da089c0c88163045e01542c485e10ade04e40f581990e5d0156113819d0ad60954275856900aa15220c8c26d044e05c40b1c19d0b01) (q (ReplayFast.packedGroup 6 0x6e00d80370ef5006e03f807101120f1c1e780f7099a006c33f8231046602c2044c071078e03ec044877880e3100c17e83c7079e03dc26684850cfe027c07380bf0a3a182431380710b6502fe3448100817b1dec054c3c7079e133424280e7098a19d4261849b013e03dc07d86050a2a18ec04680a880371334242809f0cfe130c23880fb003616bc302862100c20752058c0fb0b5e1814310851500e1022605885df103e19e2036c0e701ee022431f406180c2046c0364089811a0f3c26184cd098a11c424d84850cea022404f80a909e2068c38440a981520acc15a82ee811309bc13882ec80970b0c2e580f701ce03b41b483ef0162178c1e784c3099a131424d84850cea027c044804a817706ac35940b187ae06ac114842c81130f3c261849b08e20da41f780890cf2089c091801b057212ac416808d015310e421184a901520f9c1f2832905960c4c17540a987760f541b182ea813f08c40c482668097139c3ff809f05220e6c41f804a813f15743e7808d07aa0b2c3ef82ea809715742ac808d0872012c17540898cf2082c091871d03fa04ec39b848b000e0df428d407f801e03ec31884030c69018615781b700c202da038c66f022e19bc08d84e08093047c4014035801600a200cc34b067e12c2007c019006a04b400c80350b0600d400c80ed0ace149c3158525001e01fc2db80dd00e202fc24083cf01120ef40d181a5030e133426280e701ee167c2e785e70cfe19d423080bb0e0e0f940b78257022a0e3c0b6804880ff00d400c80ed0ace149c03f809f043a167c04486fb0ea9022600c80350c1a18ac292800f079e133426280e7027101fe01a801901da159c306862b0a4a003c2e780890da6179c26684c501ce121433a8267026a02a201ac0ed0069016600282fa806b044c08780350212016407d80c90b5d016601a840301be16ca025c4a906c500d602c80b1021e1bf410e820b001e028401a82e5078a0f3c26184cd098a126c242842b0cd619d4407826701ce012c1eb83e7066601fc1a7868b0d3901fe172807f01ee039c02e880f0ffe06240ae858d04de028c3a1404b8ba6175c09a8588806b082c09787c50c7e178c1eb80bd0a3a15fc313860903c6096c0ed804b006904be05e80fb025e100c31d857b03c6096c0ed804b092203ec28a86210c0a0f5c01ac6b907ae003c26984db09b211e424284970d0a099c07383cf03120ee41db8141006a07e2097c20b01f6100c2ef40b1825e1484314860b0aca173410580b10bc904be37e820b0286100c097414381f6171c04485de825f178c04485ca80b3016407d812f080615fc0f1828d0d4d02f641a81e309d5016602c80bd0213016407d808901cb0dd42e3408987ae003c0d583c70da6130c26684c508e211e43db84850cea006c0e881cf047a07ec0fc80b104ce01741f2808902ee042414980e4817b1484314860b0b9a02c60d583c7001e1b4c26184cd098a11c423c84850cd607440e7823d04ce0224051817301ee0504211844f07be07ec05e80b1062e0b52072c15b0299016607280fb00b2177a072c10f02860c8437e800f01ca0c8c07d86050da6133426284850cea099c073814682871bf420185cb0806003c36984cd098a121433a826701ce03dc0a18714828f04d4109414380ba036c3ff81890f9104e6242867504ce04d606d805d02b9027e0f1883a801f006404f800f025b195c07d87b08243071c1aa81c2822703ec252410f8ca61e2204fc00f10d2027c3cd40e581f6145204fc00f10d2003c07d83fd0c91003e00c800f013e16dc0728103834a02fa072c019013e003c2db82270bce02ee00c84750c9601c406e860d0c56149437a80bf079e0c7c1928333066a069c0d484cd098a159c33f866b0e0e04fc00a8273017619a432a859f06fe0ac410788370c5902fe03882d2813f02fc072809f001e032623a85150c0a145c310807101ba0b3c05082d30dea0f3c1de81a506660cd426684c50bbe157c33f866b0cea1c1c09f83e5022a00541c780bb0b2e03240b540e5801e1e0405fc0bf01bf01c406e82d3079e0ef426684c50cfe19ac33a8707027e0de41f2407f856a01fa05fc00f017d027e00780df013e0f1c1e784cd0cfe08b43c040df86ea003c1e383cf099a19fc11680bf880616ca04fc5a108ea171a047c2e7086900e62bc8569078a0e6426f400f801e089c00c80390bce08a42e780190b06078c38684c08073089c01c808f01f602fa047c4030afe078c0e6407f85661fc430f40598806178a01cc03900b208a419040598072003c3bf4039880600e411485ca8073003c2f1403587ae052c0a487fd011d003e0078323003218ac2018626801f089c00c80ed001e0d0403f800f044e03b407d803506821ba437084030d4d00d600c8058801f099407d80f701ce03b40fb8227003200d417283c5079e130c26684c5093610ec33a880f00ba1ffc06d80df049205e401c820b0aaa003a01cc3c5079e131433a80db0ffe0174266843b01ee03b400c80390c1a003e24984310732003a01cc0fb01420b940ff809f0072171c08786e0807307fc05082e5013e0dd439f810f000d00d6076803504161bf201ac227003207f401a8113098100d601c80fb044e07fc05080350b8a027c08784d0806b089c0fe803502261b8205fc64505e615ea01ac1fd02b20d9401a83fa8073) (ReplayFast.packedGroup 6 0x17dc0f3819f005e001c2d8802d0bee09ac205864f0e061fd426684c50ac219fc33a8054805f00b42fb81e70a36093c017805b0a86067c00385b1054e066c20585610fea193a02dc613005a17dc0f3819f00621b4202ac0070b62188c3038519040e08642f0859907ae01840384053880a1942021c02d0bee102c20280b50c9d00b600385b104c60da406e802d07de000c04c402d8ca2026401685c900860964024c0df0af9010e44380c70142014c26284cd0cfe010c00385b101ba188c28c85e1034a0d1c338801100aa03ac1158443009201ec1fe805b0c9e0f5c1e04049800e16c402984cd0cfe19c4303851900ce012202ac0070b62014c266867f0bc219c408a802d0b92061c089857c80a7001c2d880dd079d010e00385b101ba0a2a016c0070b620374021828b0059010e00385b101ba188c303851901b60f3a016c65107fa193c443804f0bc2001c2d886230c0e146443e874b0932027c0d1839901661fdc1978090800f010c2fb802d0c9e001c319800f003a02fa003c02d0c9e001c025c0e70c8900b601680850ac2020c322857d00aa184a016c053010a158410580430bee01f41f1802d0b920f1c2a1800f0c6619e438e812103ea012c1e780e50ca102162be80430bee00b42e480970c66003c19a854303e21b4c2628675017a0fac02f80850389025e02185f70106191404b80ed0a85025e18580968107010c2fb8099010607c42be408380a6020c2cc820901ed020e01685c9078e014c041856104161c741cc863306561d32041c0430105001e02980430bee146c003810d0cf2221a04cc0fb0a85014e2f080530c8a010c2fb802d0b92013c073864e80a7010c2fb80f5008617dc1b4802d0b92178402783c7045206ac2b08109013218cc02983cf0ca2130c26684c508e2121433a81d101aa04042cc80d310ad026602185f7005a172402785610c9e026405fc1070ca1026602185f7005a1724027864f06d20f1c1f780030a861a0431e80990d9502d631286508087010c0f6857c8117022c261849b08e2035c06c83cc8137146c21e40438c9a047c10285e1042e193c1eb82150ac200b42e483c700860cc439d4043881a1912019c4030ca100b6019802d01361782016c02d006607843278217023d00b61eb802d10d602d41e784c50cea00cc071804307c902d61eb802d10d60f3c262867507ca15f4042c12700870e642cc402d808618cc019802d0f66207410b85610c9e0cd404282530e7a1942042c033005a078408d402d8eae00b4021803303c2021410a828d0af9026e0f0824b021611f2021c04301330bfc3094043806607843ab80990086044204cc7570066078434740438eae00cc2348561005a150c02182db01de0c743224043808609dc3094043808606f404d851b04f21934078857c808700cc0f080e0805b00cc0f0802d0c660c040408704805b00b41828645060e00cc05f86510592178428d81e10e2e093c113809903ba0e7c2b080430c9e085c0e0821f10721e82021c32b050a1ca426984d909ba125c2b980ff05aa017c3b8402d8066146c0f08717049e026405a802d076900ce0198043024702c432240e1824a0712058c4030c9901b60368756806719442fb80330c66029e007801c8067146c05380810eae15f40f18123026600cc32680e1026d029e02186450162150c18580a70af902c62fb80b10c9e03b42b08221025615f2058c5f70ca2181c38180b10bc204b40768560808717dc303836900860f0c02986330252193c1e780f5016215842f0812d857e15f2094c57d0bee010c1b483c300a618cc0f1862f110d010e0218650810703d42fb40438bee010c3198039110d010e0218082820f0ff432640438afa17dc00785430fa200ac02181e504b60da41f18415034220e428d81070cc204f2092c8390af9047e1a981c082370714085c10b0ead045e12e877c82271d5c0f58133053e1f42087c0eb00a1034e31186070a3204d4041c46d0c99013e1e386230a320f3c1eb84cd045206ac1e3848508ee11ec42b81cf03f2034c0b9804f101204c203ec08300fa18cc00785428213193c11081090eee150a084c64f044217dc007867b0c650406092875681ef1e2c3ab40e788121932072c607098a02ac33a82350d7617241c1859881bf07ac3be40db846a064a067c4cd0cfe069422880cb898a19d426183d7034a037435b839107ca0a9419c8315096903261f583e707a60c9c3b540c58ffe036c02e848e817f094c1af40bd8cd619d416c40b1845e02ae1e883c30986133426284dd090a19d439983f3067a099a054c46709a602ac0da408986b20bba038c7ff0fe501b6099818e8097006c0b34039807220d40038039010604340e24039806e01b411083ed00960e1c01c829a809701b411083ed01060aaa01cc06d04420fb433d83fd01060a5c1d4816501a100de04480710072204410e80a900da020c1718203055200dc025403980e2078c2c081e30ade0cec0f1803881530c24344407180e201b404182df05fe078c2b9408984b219e439f848c80e307940f1808900e204a433c407183ca01c4044c46910221a44370807f81f6142a038c1e30ade160401cc3d7007101b61a1835110da032c3ab404b818a033a01bc045000d006e00d80fb01c9006e00d804b07de00dc05e404b80360f1c03f83ef01520da4201804b00d9))) (q (q (ReplayFast.packedGroup 6 0xd40bf83f5048a072c07c849f001a01bc024861c801b011c0228041014a003428382d705fe187201ac03306ae0162014c00f09fe0074036822d09e5000600084f3000a142c37080fb001713fc004c4eb004a00840f68145033e147a000c0050a160004051804e800300741e383cf098611c40e881d30a0e0014370850b01f203a40bd822701de133c07d84ff0066144c00e83c7079e133421d842b0cfe130c238801f008e011402082ff09ae010c291821b009a13ec01a84f30002029402f873503da13aa000c509002e00fc22e8433085e009401084eb005206540f6800100160024277826b030e053a01ac509002e10cc217843908aa007439880a5006a1ac2026c005003a0ebc02d4043803a0f1c1e784c50cea010c074850901f2005c0bd80fb0f9a091a019c0050a1600741e380050dc20f3c261849b09ba00cc26087570ea20ec428f4033803a02341ac82eb07761f541d587510a35007e00f804d003a0f1c00280330a160f3c262866b0dc201540308513003a0724013809c80c3017c00280ef0eb2210c267405580be015400e401f803e0a0c289401f800a00cc28586e101f60014019850b003a023402683c7079e131433a84c308e21b8427f806109e6068c42881d302f6007c26084010a461adc0748509002e03e4123401f803a0f1c1e784c308e2214404681a303a605ec24d8089048a03e400f40618082011c02280610c3a0014019850b003a023402683c7079e132c25784c50cea130c26e849b0dc2140c00b806d00ca149c1ac868101fa0914121836d05d613ec11380ef07760b2c0ff84cf05be1f5418d835109620dfc14a406d800a081410b821508b6148c39484ce80cb0104023804500c21874002801d078e0f3c26286750dc210042918065099e0b7c1a883430962019e1b7800680cb011c0228041018e1ca427d824d0d59018600280330a160074046804d078e0f3c262866b0986126c23886e1001e1d6437682c509fe0d641ad84c100c210042914061801e19d400e8509002e1b9c0e881d302f603e4123806f003a140c284801704760f5c047404d800a1b84019850b003a0f1c1e782830a26013402f831f0986126c16f84d7001e0cac37684ff0a460d6402dc4010981013618f84cd085619fc261849b08e200741e38047008a0104002808d01de022c02d80a5099e1874026836b05d60f341df82cd03a605ec16f884309e61ac40058105093d016e1b586ec806700cc013802104f6141a02ac42509e500ce01080230066014e04080ae809f109400e4033803a13cc0d1804e805f07cc275401d803a13dc41a81e709d5007601781f709ee011c0228025004600741f78052803b13dc012802303ba00cc28b801d000a00de1ff84c08067001434884f709d607ac03f401d805e148c00e84ff006613cc0d280dd07ae13dc01280050046077c41a822704d2094c0f485270a160f3c169873d0986017c034831f08f202e4267403389ee078441a401d803a148c01781f709ee011c0228041004a0014011826300aa142c007861d006613cc0ef883504be00dc01840338a260f14002850b079e00cc266867f005e1e3c281850906d2033a02ac02509ee008c3ec84f301ba00bc01083cf099a121433f8671022a13ac0f5813d0d92075a029c25f03bd013e010802305a600e602f80ae803b00bc29183d709ee009c002803909e6037402584d7009e1a4400784e5003a1304263851706ca062a027c4f7004a008c02784e503d20772027c0050096135c0178039020613ca025c02700460bdc024c2ff0a0d00e601781f709ee011c0228041004e009400280230fb2077c41a850b03c21a4412f800f0c3a0bc401c88770dc100be27b8047008a010401784fa806303b4267402f800a008c01281df04961a44018850b005e00ce07d86e0805f00bc29184090a3d00c6011802503ba07ac275402f804600942148527000a077c1258691044e140c030402d808e0014108868303fa20dc1c488550961001e0168645000e014c2fb402b80ce00ba003c61300aa00b4322802b0616012c32780070bc215f4018804f0b92024c1438196805700cc2cc804b0c9e001c2f08055014200b4322801d0ca2013c2e48613061e15f402a81eb005620340364007800e00b43228055014201ec32883110039001e2b080490b92001c2d880dd09aa012c32780070b62037431186070a321ad41c883270cda19bc03980650192046419b86688093098c02580070092089402d8054809301dc2cc8033800e16c4025864f005a191402485c9034619340798032809301c4024805480f700b40914077813601c6113802d0c8a02c4328804b0c9e181c030c0ab0e05016e2be86970ead015602a85e1000e16c42a180dd00b60ef41e782d3099a01a433f85610cee21f202dc0550bc2012c32780070b62150c06e805b0732166441385610d6a01a41bb81ba80b7012c32780070b62037426f40558096193c00385b100aa00b40d282cf0a8603743118607079e0b4c03480ca809700b402540558c66150c00785f7005a1914029c40d0c9900b6016864c80870cac35b402b83d6146c0158116802b01dc09f8015037500be05b80c4805b15f400385b1005e17240d1802d0bee037420584050c9e19441e880f30b3202a402985e1008606e2029c23f02f900be309802d0bee014c02d8543005a) (ReplayFast.packedGroup 5 0x23405d83af09fe130420080cb0a450036000800508b600741e383cf098611c414185130016142c04680bb075e13fc20384c08017008401180ae801300741e3800309e60f3c266867f0346000401080230f1e1394169830b0071000e0008047008a010401080230006187400484e50616014a004c01d078e002c1e784c308e200242898041008e011400280bb09f600341058030801b00040208047008a000c30e800b003a0f1c1e780090a26130c23880bb09f600342628675000a00c429180a104c6010402380450c3a00740e4800510861c7409081f509de006c35d8526801b098c00e81c9008e011400283ff04c200b401840098082011c022800300961872001c2cf000a002434880a70006148c00280370001000e00280090d22000400e83c7079e141c00784e5004e0084002830f0006133c19a851f0e920b04144400389ca0084002802310821baa000c005001a135c001801d078e0f3c266867f0002197c2794001800a1b8400e83c7079e1314335800d09ae000c1968001003e004c02f87590a260c1c2834013800a1b8400e83c7079e131433a801300da21140004013800a1b8400180f50d21000e002800d09ae000426780130076000c291801d078e0f3c262866b0cea133433f81a30a06142400b8015036a00ac08a80250d39004e00286e1001a135c0018523065600741e385030a12005c34883cf099a13142428675002600d4263805d07d60f4c1518086806b00741e38005009a1b82009c01d078e001437083cf098a19ac26184710006148c00684d7065600040508035007e0744027804300260122027c0050dc2000c291801d078e013600684d7079e0cac3a44049817a148a021c523065602f429180a10a12015c03c8063088900fe00e8503002e09d201ac01d078e001434883cf099a19fc24284c308e2140c284801703460b4c08781b4800700d4000801d078e000c1fe851e806b00142678001006a00ee0108005004613cc15d81ef015900d600e83c703460f3c266867f0e0200d4000802589d60094010869a806b00741e383cf099a19fc277803500be0474358403580020084011802f805e02b2014c02900670344066803b018212c2014c34306a212c2006c001003e0c342834001808a0104023801d000206ac27d8005001a13040198513077e0f1c28583cf098a19d433584cd0cfe007c370850705fe135c007802900d613fc267875f049a20dc00e83c7079e131433583bf00d60ef400284cf003a0f1c023838d0962055c11184c70a4500360228041008e007400081af035a0efc1de80330a260f1c002850b079e131433584cd0856130c26e801f0dc2)) (q (ReplayFast.packedGroup 4 0x17c00884c100260ffc00e84ef09d6072402380450082140c28480170a46006c01584e500161872009c20f0065003600e83c7000613cc1e784cd0cfe068c0008047008a010401080050046133c169865f00be0032007c4ff003a0f1c00184f3079e133433f81a30042001401182d300be004c00784d68027002427f80050002000c279801d03460b4c00984cf040e017c1e383cf098611c4023804500820d2406680d10182002c285801505fa144c4288227003e00f414c81570185007e00e800309e60f1c1e780050002068c169805f09fe004c267800b0a16130c2388009002a0bf42898851044e081c1a480cd01820114014815501850056002805f0026133c005850b040e0d2406680c101a20074022804105ba0a0c1568513096200f44288155044e030a005c30b0015004e02f8047008a0104010802300ea0036034861d09ca0c2c0574009801a002427f400d800a116c00e83c7000613cc1e784cd0cfe121426184710a06142400b82290ce20d1c02880d50579002600680050012135c00e83c7000613cc1e784cd0cfe0084011800f845a00bc272400d803a0f1c001809509e50026002845b003a0f1c00184f3079e133433f800910960032004c00500120b3c00e83c7000613cc1e784c308e200041b485030a120c2c17e850b0a26) (ReplayFast.packedGroup 1 0x86fb000d000600e83c70a06142400b80050002000c27981a3079e1334262867f0cea0024007800d00ce006416981b501b6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok1191667 : (runProg 6 (evenMask 217) (s1191667,get4 s1191667 0) p1191667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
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
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h16 h28 h30 h44 h50 h52 h58 h60 h64 h66 h73 h113 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u52 (R u50 Z2649 50) 52) 60)
  have u56 := (R u60 (R u52 (R u50 Z2658 50) 52) 60)
  have u36 := (R u60 (R u52 (R u50 Z2661 50) 52) 60)
  have u20 := (R u60 (R u52 (R u50 Z2662 50) 52) 60)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s1191667 := ⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z1498 u89 89) u125 125),(R u128 Z3294 128),Z4085⟩,⟨Z482,Z1799,Z3615,Z482⟩,⟨(R u16 Z780 16),Z2253,Z3911,(R u16 Z780 16)⟩,⟨(R u71 Z1163 71),(R u37 Z2703 37),(R Z3997 u20 20),(R u71 Z1163 71)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1545,Z3324,Z4118⟩,⟨Z546,(R u37 Z1910 37),Z3742,Z546⟩,⟨Z891,Z2330,Z3935,Z891⟩,⟨Z1227,Z2793,Z4017,Z1227⟩⟩,⟨⟨(R u71 Z319 71),Z1569,Z3413,Z4145⟩,⟨Z635,Z2054,Z3854,Z635⟩,⟨(R Z1019 u116 116),Z2361,Z3953,(R Z1019 u116 116)⟩,⟨(R (R Z1336 u89 89) u122 122),(R (R u57 (R Z2929 u49 49) 57) u58 58),Z4039,(R (R Z1336 u89 89) u122 122)⟩⟩,⟨⟨Z443,Z1604,Z3545,Z443⟩,⟨(R u71 Z748 71),(R (R Z2167 u105 105) u122 122),Z3883,(R u71 Z748 71)⟩,⟨(R Z1100 u30 30),Z2404,(R Z3975 u51 51),(R Z1100 u30 30)⟩,⟨Z1421,(R u57 Z3124 57),(R Z4060 u51 51),Z1421⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z1531,(R u128 Z3304 128),(R Z4095 u56 56)⟩,⟨Z496,Z1866,Z3644,Z496⟩,⟨(R u1 Z823 1),Z2260,Z3919,(R u1 Z823 1)⟩,⟨Z1184,(R u101 Z2736 101),Z4001,Z1184⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1554,Z3337,Z4128⟩,⟨Z576,(R u101 Z1936 101),Z3754,Z576⟩,⟨(R (R Z913 u66 66) u114 114),Z2340,Z3939,(R (R Z913 u66 66) u114 114)⟩,⟨(R u57 Z1245 57),(R Z2802 u114 114),(R Z4022 u36 36),(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1579,Z3425,Z4151⟩,⟨(R u16 Z656 16),(R u57 Z2074 57),Z3861,(R u16 Z656 16)⟩,⟨Z1028,Z2368,(R Z3960 u20 20),Z1028⟩,⟨Z1341,(R u57 Z3011 57),(R Z4045 u51 51),Z1341⟩⟩,⟨⟨Z452,Z1633,Z3564,Z452⟩,⟨(R u16 Z765 16),(R Z2191 u44 44),Z3898,(R u16 Z765 16)⟩,⟨Z1124,Z2435,(R Z3980 u20 20),Z1124⟩,⟨Z1426,(R (R Z3183 u30 30) u58 58),Z4065,Z1426⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1536,(R u128 (R Z3313 u124 124) 128),(R Z4107 u36 36)⟩,⟨Z512,(R u37 Z1875 37),Z3666,Z512⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z2270 u124 124),Z3923,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1212,(R u50 Z2758 50),Z4006,Z1212⟩⟩,⟨⟨Z187,Z1558,Z3380,Z4133⟩,⟨(R Z595 u80 80),Z1957,Z3763,(R Z595 u80 80)⟩,⟨(R (R Z940 u20 20) u51 51),Z2345,Z3943,(R (R Z940 u20 20) u51 51)⟩,⟨(R u57 Z1253 57),Z2837,(R Z4029 u51 51),(R u57 Z1253 57)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z1585,Z3446,(R Z4161 u51 51)⟩,⟨(R Z704 u80 80),Z2135,Z3868,(R Z704 u80 80)⟩,⟨Z1051,Z2373,Z3964,Z1051⟩,⟨(R Z1364 u28 28),(R u57 Z3106 57),Z4050,(R Z1364 u28 28)⟩⟩,⟨⟨Z456,(R u37 (R u1 Z1677 1) 37),Z3572,Z456⟩,⟨(R u16 Z772 16),(R (R Z2217 u105 105) u123 123),Z3903,(R u16 Z772 16)⟩,⟨(R u7 Z1132 7),(R u121 (R u113 Z2529 113) 121),(R Z3984 u20 20),(R u7 Z1132 7)⟩,⟨Z1434,(R Z3232 u64 64),Z4070,Z1434⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1540,Z3319,(R Z4113 u36 36)⟩,⟨Z529,(R u101 Z1892 101),Z3713,Z529⟩,⟨(R u50 Z873 50),(R u37 Z2291 37),(R Z3929 u51 51),(R u50 Z873 50)⟩,⟨Z1221,(R u50 Z2771 50),(R Z4012 u51 51),Z1221⟩⟩,⟨⟨Z288,Z1563,Z3386,Z4139⟩,⟨Z599,(R u101 (R u71 Z1997 71) 101),Z3824,Z599⟩,⟨Z952,Z2351,(R Z3948 u36 36),Z952⟩,⟨(R (R Z1312 u28 28) u58 58),(R u57 Z2922 57),Z4034,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨(R u1 Z392 1),Z1592,Z3506,(R u1 Z392 1)⟩,⟨(R u16 (R u7 Z714 7) 16),(R (R Z2143 u44 44) u58 58),Z3876,(R u16 (R u7 Z714 7) 16)⟩,⟨Z1076,Z2388,Z3969,Z1076⟩,⟨(R (R Z1389 u89 89) u123 123),(R u57 Z3116 57),Z4055,(R (R Z1389 u89 89) u123 123)⟩⟩,⟨⟨Z461,(R (R (R Z1761 u66 66) u97 97) u114 114),Z3589,Z461⟩,⟨(R u16 Z776 16),(R Z2221 u123 123),Z3907,(R u16 Z776 16)⟩,⟨(R u7 Z1143 7),(R u50 Z2560 50),(R Z3991 u20 20),(R u7 Z1143 7)⟩,⟨(R Z1469 u30 30),(R Z3236 u64 64),(R Z4075 u56 56),(R Z1469 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z1499 u89 89) u125 125),(R u128 Z3298 128),Z4087⟩,⟨Z485,(R Z1813 u97 97),Z3616,Z485⟩,⟨Z811,Z2254,Z3913,Z811⟩,⟨(R u71 Z1167 71),(R u37 Z2710 37),(R Z3998 u20 20),(R u71 Z1167 71)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1546,Z3328,(R Z4122 u51 51)⟩,⟨(R u16 Z547 16),(R u37 Z1911 37),Z3745,(R u16 Z547 16)⟩,⟨Z892,Z2332,Z3936,Z892⟩,⟨(R u57 Z1239 57),Z2794,Z4018,(R u57 Z1239 57)⟩⟩,⟨⟨(R u71 Z320 71),Z1571,Z3415,Z4146⟩,⟨(R (R Z647 u69 69) u73 73),Z2056,Z3858,(R (R Z647 u69 69) u73 73)⟩,⟨(R Z1020 u116 116),Z2362,(R Z3955 u51 51),(R Z1020 u116 116)⟩,⟨(R (R Z1337 u89 89) u122 122),(R u60 (R u57 Z3000 57) 60),Z4041,(R (R Z1337 u89 89) u122 122)⟩⟩,⟨⟨Z444,Z1606,Z3548,Z444⟩,⟨(R u71 Z749 71),(R (R Z2168 u105 105) u122 122),Z3895,(R u71 Z749 71)⟩,⟨(R Z1102 u30 30),Z2406,(R Z3976 u56 56),(R Z1102 u30 30)⟩,⟨Z1422,Z3158,(R Z4061 u56 56),Z1422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1532,(R u128 Z3305 128),Z4099⟩,⟨Z499,(R Z1868 u116 116),Z3645,Z499⟩,⟨(R u65 Z840 65),Z2262,Z3920,(R u65 Z840 65)⟩,⟨Z1196,(R u101 Z2742 101),Z4002,Z1196⟩⟩,⟨⟨Z184,Z1555,Z3339,Z4130⟩,⟨Z581,(R u101 Z1937 101),Z3756,Z581⟩,⟨(R (R Z915 u66 66) u114 114),Z2341,(R Z3940 u20 20),(R (R Z915 u66 66) u114 114)⟩,⟨(R u57 Z1248 57),Z2806,Z4025,(R u57 Z1248 57)⟩⟩,⟨⟨Z334,Z1580,Z3427,Z4152⟩,⟨(R u16 Z665 16),(R u57 Z2076 57),Z3863,(R u16 Z665 16)⟩,⟨Z1032,Z2370,Z3961,Z1032⟩,⟨Z1353,(R u57 Z3012 57),(R Z4046 u56 56),Z1353⟩⟩,⟨⟨Z453,(R Z1653 u80 80),Z3566,Z453⟩,⟨(R u16 Z768 16),(R Z2193 u44 44),(R Z3900 u20 20),(R u16 Z768 16)⟩,⟨Z1127,(R u16 Z2439 16),(R Z3981 u20 20),Z1127⟩,⟨Z1428,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4067 u36 36),Z1428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1537,(R u128 (R Z3315 u124 124) 128),(R (R Z4109 u36 36) u51 51)⟩,⟨Z514,(R u37 Z1880 37),Z3670,Z514⟩,⟨(R u113 (R u65 Z856 65) 113),(R u37 Z2278 37),Z3924,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1215,(R u50 Z2760 50),Z4008,Z1215⟩⟩,⟨⟨(R Z189 u66 66),Z1559,Z3382,(R Z4135 u51 51)⟩,⟨Z596,(R u37 (R u7 Z1971 7) 37),Z3776,Z596⟩,⟨Z945,Z2346,Z3944,Z945⟩,⟨Z1288,(R u128 Z2900 128),(R Z4030 u56 56),Z1288⟩⟩,⟨⟨(R u71 Z366 71),Z1586,Z3469,(R Z4163 u56 56)⟩,⟨(R u16 (R u7 Z707 7) 16),(R (R Z2138 u44 44) u58 58),Z3873,(R u16 (R u7 Z707 7) 16)⟩,⟨Z1054,Z2374,Z3965,Z1054⟩,⟨(R Z1365 u28 28),(R u57 Z3110 57),Z4051,(R Z1365 u28 28)⟩⟩,⟨⟨Z457,Z1712,Z3575,Z457⟩,⟨(R u16 Z773 16),(R Z2218 u105 105),Z3904,(R u16 Z773 16)⟩,⟨(R u7 Z1135 7),(R u121 (R u113 Z2532 113) 121),(R (R Z3987 u20 20) u36 36),(R u7 Z1135 7)⟩,⟨Z1437,(R Z3233 u64 64),Z4071,Z1437⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1542,Z3321,Z4114⟩,⟨Z538,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z3716,Z538⟩,⟨Z881,(R u101 Z2311 101),(R Z3930 u51 51),Z881⟩,⟨Z1223,Z2773,(R Z4013 u56 56),Z1223⟩⟩,⟨⟨Z293,Z1564,Z3388,Z4140⟩,⟨Z605,(R u101 (R u71 Z1999 71) 101),Z3825,Z605⟩,⟨Z998,Z2353,Z3949,Z998⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u57 Z2924 57),Z4035,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u1 Z396 1),Z1597,Z3522,(R u1 Z396 1)⟩,⟨(R u7 Z723 7),(R (R Z2164 u105 105) u122 122),Z3879,(R u7 Z723 7)⟩,⟨Z1080,Z2389,Z3971,Z1080⟩,⟨(R (R Z1390 u89 89) u123 123),(R u57 Z3117 57),Z4056,(R (R Z1390 u89 89) u123 123)⟩⟩,⟨⟨Z462,(R (R (R Z1763 u66 66) u97 97) u114 114),Z3596,Z462⟩,⟨(R u16 Z777 16),(R (R Z2222 u105 105) u123 123),Z3908,(R u16 Z777 16)⟩,⟨(R u7 Z1146 7),(R (R u50 (R Z2566 u49 49) 50) u58 58),(R Z3992 u20 20),(R u7 Z1146 7)⟩,⟨(R Z1470 u30 30),(R (R Z3263 u123 123) u125 125),Z4077,(R Z1470 u30 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z1527,(R u128 Z3299 128),Z4089⟩,⟨(R (R Z488 u66 66) u73 73),(R Z1814 u97 97),Z3619,(R (R Z488 u66 66) u73 73)⟩,⟨(R u1 Z814 1),Z2256,(R Z3915 u36 36),(R u1 Z814 1)⟩,⟨(R u71 Z1171 71),(R u37 Z2716 37),Z3999,(R u71 Z1171 71)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1552,Z3331,(R Z4123 u51 51)⟩,⟨(R (R Z570 u28 28) u44 44),(R u37 Z1913 37),Z3746,(R (R Z570 u28 28) u44 44)⟩,⟨Z895,Z2335,Z3937,Z895⟩,⟨(R u57 Z1242 57),Z2795,Z4019,(R u57 Z1242 57)⟩⟩,⟨⟨(R u71 Z327 71),Z1572,Z3417,(R Z4148 u51 51)⟩,⟨(R (R Z651 u69 69) u73 73),(R u57 Z2067 57),Z3859,(R (R Z651 u69 69) u73 73)⟩,⟨(R Z1021 u116 116),Z2365,(R Z3956 u56 56),(R Z1021 u116 116)⟩,⟨(R (R Z1338 u89 89) u122 122),(R u60 (R u57 Z3002 57) 60),Z4042,(R (R Z1338 u89 89) u122 122)⟩⟩,⟨⟨Z446,(R u16 Z1614 16),Z3551,Z446⟩,⟨(R u16 Z761 16),Z2170,Z3896,(R u16 Z761 16)⟩,⟨Z1121,Z2414,Z3978,Z1121⟩,⟨Z1423,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4063,Z1423⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1533,(R u128 Z3310 128),Z4101⟩,⟨Z503,(R Z1869 u116 116),Z3663,Z503⟩,⟨(R u113 (R u65 Z847 65) 113),Z2264,Z3921,(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u113 (R u101 Z2745 101) 113),Z4003,(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨Z185,Z1556,Z3341,Z4131⟩,⟨(R Z593 u80 80),(R u101 Z1938 101),Z3757,(R Z593 u80 80)⟩,⟨Z917,Z2342,Z3941,Z917⟩,⟨(R u57 Z1250 57),Z2821,Z4026,(R u57 Z1250 57)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z1583,Z3439,(R (R Z4158 u51 51) u56 56)⟩,⟨(R Z701 u80 80),(R u57 Z2080 57),Z3864,(R Z701 u80 80)⟩,⟨(R Z1046 u5 5),Z2371,Z3962,(R Z1046 u5 5)⟩,⟨(R Z1362 u28 28),(R u57 Z3015 57),Z4048,(R Z1362 u28 28)⟩⟩,⟨⟨Z454,(R u37 (R u1 Z1666 1) 37),Z3569,Z454⟩,⟨(R u16 Z770 16),(R Z2194 u44 44),Z3901,(R u16 Z770 16)⟩,⟨Z1128,(R (R Z2456 u44 44) u64 64),(R Z3982 u20 20),Z1128⟩,⟨Z1431,(R (R Z3209 u122 122) u125 125),Z4068,Z1431⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1538,(R u128 (R Z3316 u124 124) 128),(R (R Z4110 u36 36) u56 56)⟩,⟨Z515,(R u37 (R Z1888 u5 5) 37),Z3708,Z515⟩,⟨Z864,(R u37 Z2281 37),Z3925,Z864⟩,⟨Z1219,Z2762,Z4009,Z1219⟩⟩,⟨⟨(R Z269 u5 5),Z1560,Z3384,(R Z4136 u56 56)⟩,⟨(R Z597 u80 80),(R u37 (R u7 Z1973 7) 37),Z3820,(R Z597 u80 80)⟩,⟨Z947,Z2348,Z3945,Z947⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2919 57),Z4032,(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R Z386 u80 80),Z1590,Z3472,(R Z4164 u56 56)⟩,⟨(R u16 (R u7 Z710 7) 16),(R (R Z2140 u44 44) u58 58),Z3874,(R u16 (R u7 Z710 7) 16)⟩,⟨Z1058,Z2375,Z3966,Z1058⟩,⟨(R Z1366 u28 28),(R u57 Z3111 57),(R Z4053 u36 36),(R Z1366 u28 28)⟩⟩,⟨⟨Z459,(R u50 Z1732 50),Z3578,Z459⟩,⟨(R u16 Z774 16),(R (R Z2219 u105 105) u123 123),Z3905,(R u16 Z774 16)⟩,⟨(R u7 Z1139 7),(R u52 (R u50 Z2553 50) 52),(R Z3989 u20 20),(R u7 Z1139 7)⟩,⟨(R Z1445 u124 124),(R Z3234 u64 64),Z4072,(R Z1445 u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z1543,Z3322,Z4115⟩,⟨(R Z540 u73 73),Z1905,Z3719,(R Z540 u73 73)⟩,⟨(R u50 Z882 50),(R (R Z2325 u105 105) u125 125),(R Z3931 u56 56),(R u50 Z882 50)⟩,⟨Z1224,Z2781,Z4015,Z1224⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z1565,Z3390,(R Z4142 u51 51)⟩,⟨(R Z621 u5 5),Z2026,Z3833,(R Z621 u5 5)⟩,⟨Z1017,Z2356,Z3951,Z1017⟩,⟨Z1331,(R u57 Z2925 57),Z4036,Z1331⟩⟩,⟨⟨(R u1 Z401 1),Z1598,Z3524,(R u1 Z401 1)⟩,⟨(R u71 Z742 71),(R Z2165 u105 105),Z3880,(R u71 Z742 71)⟩,⟨(R Z1097 u30 30),Z2394,Z3972,(R Z1097 u30 30)⟩,⟨(R (R Z1391 u89 89) u123 123),(R u57 Z3118 57),Z4057,(R (R Z1391 u89 89) u123 123)⟩⟩,⟨⟨Z478,Z1765,Z3610,Z478⟩,⟨(R u16 Z778 16),Z2250,Z3909,(R u16 Z778 16)⟩,⟨(R u7 Z1148 7),(R (R Z2645 u116 116) u123 123),(R (R Z3994 u20 20) u51 51),(R u7 Z1148 7)⟩,⟨(R (R Z1495 u89 89) u125 125),(R u128 Z3292 128),Z4078,(R (R Z1495 u89 89) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z1529,(R u128 Z3300 128),(R Z4093 u51 51)⟩,⟨Z493,(R Z1817 u97 97),Z3620,Z493⟩,⟨(R u1 Z817 1),Z2258,(R Z3916 u36 36),(R u1 Z817 1)⟩,⟨Z1182,(R u113 (R u101 Z2732 101) 113),Z4000,Z1182⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1553,Z3333,(R Z4124 u56 56)⟩,⟨Z574,(R u101 Z1932 101),Z3752,Z574⟩,⟨Z901,Z2339,Z3938,Z901⟩,⟨(R u57 Z1244 57),Z2799,Z4020,(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 Z328 71),Z1577,Z3424,(R Z4149 u56 56)⟩,⟨Z652,(R u57 Z2070 57),Z3860,Z652⟩,⟨(R Z1022 u116 116),Z2366,Z3958,(R Z1022 u116 116)⟩,⟨(R (R Z1339 u89 89) u122 122),(R u60 (R u57 Z3003 57) 60),Z4043,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨Z450,(R (R (R Z1628 u28 28) u30 30) u64 64),Z3563,Z450⟩,⟨(R u16 Z764 16),Z2183,Z3897,(R u16 Z764 16)⟩,⟨Z1123,Z2433,Z3979,Z1123⟩,⟨Z1425,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4064,Z1425⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1534,(R u128 (R Z3312 u124 124) 128),(R Z4103 u36 36)⟩,⟨Z509,(R Z1870 u116 116),Z3665,Z509⟩,⟨(R u65 Z849 65),Z2267,Z3922,(R u65 Z849 65)⟩,⟨Z1209,Z2753,(R Z4005 u36 36),Z1209⟩⟩,⟨⟨Z186,Z1557,Z3351,Z4132⟩,⟨(R Z594 u80 80),(R u101 Z1939 101),Z3762,(R Z594 u80 80)⟩,⟨Z928,Z2343,Z3942,Z928⟩,⟨(R u57 Z1251 57),(R (R Z2829 u51 51) u56 56),Z4027,(R u57 Z1251 57)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z1584,Z3443,(R Z4160 u51 51)⟩,⟨Z703,Z2117,Z3866,Z703⟩,⟨(R Z1049 u5 5),Z2372,Z3963,(R Z1049 u5 5)⟩,⟨(R Z1363 u28 28),(R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64),Z4049,(R Z1363 u28 28)⟩⟩,⟨⟨Z455,(R u37 (R u1 Z1672 1) 37),Z3570,Z455⟩,⟨(R u16 Z771 16),(R Z2195 u44 44),Z3902,(R u16 Z771 16)⟩,⟨Z1129,(R u121 (R u113 Z2525 113) 121),(R Z3983 u20 20),Z1129⟩,⟨Z1432,Z3211,Z4069,Z1432⟩⟩⟩,⟨⟨⟨Z88,Z1539,Z3317,(R Z4112 u36 36)⟩,⟨Z525,(R u101 Z1891 101),Z3710,Z525⟩,⟨Z869,(R u37 Z2285 37),Z3926,Z869⟩,⟨Z1220,(R u50 Z2770 50),Z4010,Z1220⟩⟩,⟨⟨Z287,Z1562,Z3385,Z4138⟩,⟨(R Z598 u80 80),(R u37 (R u7 Z1974 7) 37),Z3823,(R Z598 u80 80)⟩,⟨Z948,Z2349,Z3946,Z948⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z2921 57),Z4033,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩,⟨⟨(R u1 Z389 1),Z1591,Z3501,Z4167⟩,⟨(R u16 (R u7 Z713 7) 16),(R (R Z2141 u44 44) u58 58),Z3875,(R u16 (R u7 Z713 7) 16)⟩,⟨(R Z1072 u69 69),Z2382,(R Z3968 u36 36),(R Z1072 u69 69)⟩,⟨(R Z1388 u89 89),(R u57 Z3112 57),Z4054,(R Z1388 u89 89)⟩⟩,⟨⟨Z460,Z1749,Z3579,Z460⟩,⟨(R u16 Z775 16),(R (R Z2220 u105 105) u123 123),Z3906,(R u16 Z775 16)⟩,⟨(R u7 Z1141 7),(R u52 (R u50 Z2554 50) 52),(R Z3990 u20 20),(R u7 Z1141 7)⟩,⟨Z1447,(R Z3235 u64 64),(R Z4074 u51 51),Z1447⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z1544,Z3323,Z4116⟩,⟨(R Z541 u73 73),(R u37 Z1906 37),Z3722,(R Z541 u73 73)⟩,⟨(R u50 Z884 50),Z2329,(R Z3932 u56 56),(R u50 Z884 50)⟩,⟨Z1226,Z2788,Z4016,Z1226⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1566,Z3412,(R Z4143 u56 56)⟩,⟨Z628,Z2051,Z3835,Z628⟩,⟨(R Z1018 u116 116),Z2359,Z3952,(R Z1018 u116 116)⟩,⟨(R Z1335 u89 89),(R u57 Z2928 57),(R Z4038 u36 36),(R Z1335 u89 89)⟩⟩,⟨⟨Z440,Z1603,Z3534,Z440⟩,⟨(R u71 Z745 71),(R (R Z2166 u105 105) u122 122),Z3881,(R u71 Z745 71)⟩,⟨(R Z1098 u30 30),Z2401,Z3973,(R Z1098 u30 30)⟩,⟨(R (R Z1393 u89 89) u123 123),(R u57 Z3123 57),Z4058,(R (R Z1393 u89 89) u123 123)⟩⟩,⟨⟨Z479,(R (R Z1788 u36 36) u51 51),Z3613,Z479⟩,⟨(R u16 Z779 16),Z2251,Z3910,(R u16 Z779 16)⟩,⟨(R u7 Z1149 7),Z2700,(R (R Z3995 u20 20) u56 56),(R u7 Z1149 7)⟩,⟨(R (R Z1496 u89 89) u125 125),(R u128 Z3293 128),(R Z4079 u36 36),(R (R Z1496 u89 89) u125 125)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p1191667 ok1191667)
