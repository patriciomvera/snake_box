import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s2368828 : Store4 := (node (node (node (node (node (lf 548869) (lf 1515687) (lf 15906726059) (lf 12080971828)) (node (lf 29139004465171) (lf 175926223028272) (lf 17114816699) (lf 1638595)) (node (lf 123708011454609) (lf 909391) (lf 3424537) (lf 123708011454609)) (node (lf 11068532859376786292772) (lf 105180088500219139439820828) (lf 3424633) (lf 11068532859376786292772))) (node (node (lf 11074084997) (lf 9224227824150620029082) (lf 139104127393965) (lf 105564659515436)) (node (lf 116560313360516) (lf 1630403) (lf 1153060609606910140) (lf 14228717652)) (node (lf 29140078338053) (lf 1794259) (lf 3522861) (lf 29140078338053)) (node (lf 3288719403) (lf 9298167940976811344076) (lf 10469212167) (lf 3288719403))) (node (node (lf 109962438189188) (lf 106115557073053) (lf 1657385143260282928) (lf 13423247412)) (node (lf 10478164982626875818004) (lf 15503794375) (lf 141304359002337) (lf 123159530176596)) (node (lf 125905692565637) (lf 15101272277) (lf 3162443) (lf 125905692565637)) (node (lf 4362477585) (lf 1585320401323032608) (lf 1376280) (lf 4362477585))) (node (node (lf 9961593105864873607174) (lf 69823216705583) (lf 3080310) (lf 123157785346106)) (node (lf 1318945) (lf 1053962173398220994) (lf 3350935) (lf 1318945)) (node (lf 828759099802157192) (lf 16846119067) (lf 3318163) (lf 828759099802157192)) (node (lf 12550840499) (lf 129757741858980) (lf 11275567132) (lf 12550840499)))) (node (node (node (lf 1335429) (lf 12953526441) (lf 1941613) (lf 1597608)) (node (lf 29138736029701) (lf 106115691421873) (lf 1711436586065690716) (lf 14228676692)) (node (lf 1335331) (lf 1712209) (lf 3244315) (lf 1335331)) (node (lf 97318390292645) (lf 139103053766869) (lf 3539321) (lf 97318390292645))) (node (node (lf 11074183301) (lf 106115557187757) (lf 1957999) (lf 11543371820)) (node (lf 153933305774088) (lf 1459208065340948484) (lf 2089087) (lf 16913072252)) (node (lf 125905424130211) (lf 1531274456545771540) (lf 3506485) (lf 125905424130211)) (node (lf 12819243183) (lf 69825498701855) (lf 12482723847) (lf 12819243183))) (node (node (lf 9887797121270329483268) (lf 139100905971885) (lf 1007699) (lf 123157382692916)) (node (lf 121506572230805) (lf 972891882211819656) (lf 141304291885280) (lf 139652204838996)) (node (lf 8412526040113757855876) (lf 1794139) (lf 3342667) (lf 8412526040113757855876)) (node (lf 106114751766697) (lf 9445746397716005191888) (lf 12885426200) (lf 106114751766697))) (node (node (lf 3288604689) (lf 140200686117051) (lf 8389615707) (lf 139650460008506)) (node (lf 53330676293663) (lf 7315628109) (lf 3547567) (lf 53330676293663)) (node (lf 10994736874783114616866) (lf 68725987057755) (lf 3440993) (lf 10994736874783114616866)) (node (lf 12550824099) (lf 129757741613220) (lf 105563585773596) (lf 12550824099)))) (node (node (node (lf 1089541) (lf 11585104751532957909034) (lf 8389500973) (lf 14228455508)) (node (lf 46732801187861) (lf 9445602264933595545760) (lf 141304224768237) (lf 1867971)) (node (lf 11476967587) (lf 123709085556937) (lf 3490077) (lf 11476967587)) (node (lf 130303739125901) (lf 139103322218709) (lf 3391869) (lf 130303739125901))) (node (node (lf 73735) (lf 103916399665309) (lf 1076488969238724782) (lf 15302230060)) (node (lf 32437673631771) (lf 125908377215173) (lf 14093884496544365527102) (lf 15033172047)) (node (lf 99517413531813) (lf 990910679573217476) (lf 3350935) (lf 99517413531813)) (node (lf 16040452267) (lf 140202833862875) (lf 1695751) (lf 16040452267))) (node (node (lf 112710479126669) (lf 9298023808194401632412) (lf 2056419) (lf 139650057355316)) (node (lf 8117288054694580748428) (lf 745539) (lf 3162371) (lf 139653010145376)) (node (lf 15503532199) (lf 14967087323) (lf 3424597) (lf 15503532199)) (node (lf 864788446912544936) (lf 9445746397715736690848) (lf 647192) (lf 864788446912544936))) (node (node (lf 14026940553) (lf 12819325103) (lf 8523833403) (lf 12885549120)) (node (lf 53330676293661) (lf 14832738501) (lf 3195149) (lf 53330676293661)) (node (lf 129204227498147) (lf 53332555767885) (lf 3408241) (lf 129204227498147)) (node (lf 1387137825643986964) (lf 127008761233574) (lf 13892812828) (lf 1387137825643986964)))) (node (node (node (lf 2483134469) (lf 105015911211163) (lf 139104127639725) (lf 16912810108)) (node (lf 117110136348821) (lf 565315) (lf 141304224653533) (lf 16913031292)) (node (lf 15235113123) (lf 5704933395) (lf 3195173) (lf 15235113123)) (node (lf 8707709976289488486540) (lf 139103053717709) (lf 3539325) (lf 8707709976289488486540))) (node (node (lf 110512261111941) (lf 139100906021021) (lf 909361) (lf 102266661453876)) (node (lf 14631010459) (lf 117111747289221) (lf 1153061709118554302) (lf 16912449615)) (node (lf 125906229469349) (lf 990910679573102740) (lf 3506497) (lf 125906229469349)) (node (lf 35737416622125) (lf 53332690051105) (lf 1884167) (lf 35737416622125))) (node (node (lf 385041) (lf 35738356244511) (lf 1859763) (lf 13423296570)) (node (lf 8117414157133615890572) (lf 1794253) (lf 3252619) (lf 16913318012)) (node (lf 6789194545579406164104) (lf 14967070931) (lf 3342685) (lf 6789194545579406164104)) (node (lf 3959857203) (lf 15772475619) (lf 1867800) (lf 3959857203))) (node (node (lf 1812111379) (lf 1144019871287689390) (lf 16980599003) (lf 15302393920)) (node (lf 87046200935750735069642768) (lf 8707854109071898083468) (lf 3244303) (lf 87046200935750735069642768)) (node (lf 1417261) (lf 68725987057693) (lf 3359091) (lf 1417261)) (node (lf 846777897163571348) (lf 7449960491) (lf 15436316700) (lf 846777897163571348))))) (node (node (node (node (lf 286739) (lf 104465954128038) (lf 16040943843) (lf 12483625018)) (node (lf 46732801122323) (lf 175926223028256) (lf 16846250171) (lf 1695811)) (node (lf 105563922071696) (lf 1695943) (lf 3490073) (lf 105563922071696)) (node (lf 11068532859376786292748) (lf 105181121531399715726917660) (lf 3449251) (lf 11068532859376786292748))) (node (node (lf 13221568645) (lf 9224227824150619963546) (lf 1135037413930598604) (lf 11543273516)) (node (lf 1261025489527668744) (lf 1728707) (lf 1153060609606779068) (lf 15034024032)) (node (lf 1315075282931302404) (lf 1744981) (lf 3391797) (lf 1315075282931302404)) (node (lf 4228259887) (lf 8265136760400524181660) (lf 1376263) (lf 4228259887))) (node (node (lf 24740957921293) (lf 139101174472877) (lf 1007735) (lf 12080242740)) (node (lf 10478164982626875817996) (lf 1035941177416278210) (lf 141304359002305) (lf 15302557780)) (node (lf 125906229436549) (lf 14564368585) (lf 3195211) (lf 125906229436549)) (node (lf 97318524526761) (lf 123710025179297) (lf 11543085080) (lf 97318524526761))) (node (node (lf 1433745) (lf 11732696719070832476190) (lf 2056315) (lf 15302344762)) (node (lf 18144022470681) (lf 5436448781) (lf 3416479) (lf 18144022470681)) (node (lf 1400875) (lf 9224371956933029675162) (lf 3342687) (lf 1400875)) (node (lf 12148170915) (lf 1062975421309026468) (lf 94568469331996) (lf 12148170915)))) (node (node (node (lf 1597573) (lf 106115288703145) (lf 8389501035) (lf 1638568)) (node (lf 46730922074117) (lf 141300197728417) (lf 208915598884972) (lf 15033172035)) (node (lf 2885984291) (lf 6510223437) (lf 3277083) (lf 2885984291)) (node (lf 103915460059301) (lf 121510733455517) (lf 3187075) (lf 103915460059301))) (node (node (lf 13221666949) (lf 106115557187741) (lf 8523735147) (lf 13892943916)) (node (lf 153933775577096) (lf 117111747322053) (lf 14093884496544902529118) (lf 17047289982)) (node (lf 99517413499043) (lf 1531270608053633044) (lf 3522869) (lf 99517413499043)) (node (lf 16040468655) (lf 12913153249393756454942) (lf 12885426183) (lf 16040468655))) (node (node (lf 86321394720901) (lf 139100905971869) (lf 1007667) (lf 15302295604)) (node (lf 103914654638229) (lf 647245) (lf 141304291885248) (lf 15302656096)) (node (lf 11342766243) (lf 6376104027) (lf 3244369) (lf 11342766243)) (node (lf 97318390276241) (lf 8302034753247350751392) (lf 548888) (lf 97318390276241))) (node (node (lf 5436219409) (lf 12953575599) (lf 8389615675) (lf 12885450816)) (node (lf 35736342732825) (lf 14027432133) (lf 3178761) (lf 35736342732825)) (node (lf 96218878664867) (lf 53332555816989) (lf 3490145) (lf 96218878664867)) (node (lf 1482805) (lf 131407143526599) (lf 13087506460) (lf 1482805)))) (node (node (node (lf 872488965) (lf 11585104751532957909018) (lf 68726792233005) (lf 15033761888)) (node (lf 46732801122309) (lf 9445602264933595480224) (lf 141304224768221) (lf 1884227)) (node (lf 12013838499) (lf 123709085556881) (lf 3522845) (lf 12013838499)) (node (lf 130304812884133) (lf 123709890928797) (lf 3416479) (lf 130304812884133))) (node (node (lf 1122313) (lf 139100906021045) (lf 1144045712696787118) (lf 15436447788)) (node (lf 10404368998033204142098) (lf 117111478853765) (lf 14093884494345342271550) (lf 1867855)) (node (lf 95119098552453) (lf 990910679573217428) (lf 3375425) (lf 95119098552453)) (node (lf 16040452263) (lf 17114603743) (lf 14227767303) (lf 16040452263))) (node (node (lf 95118293049477) (lf 9298023808193998979228) (lf 2056403) (lf 105565599039546)) (node (lf 8117414157133615939732) (lf 876611) (lf 3187075) (lf 1884388)) (node (lf 11745419427) (lf 14832853203) (lf 3490133) (lf 11745419427)) (node (lf 864788446912544912) (lf 15504023779) (lf 1695768) (lf 864788446912544912))) (node (node (lf 11879587985) (lf 17114325179) (lf 8255266875) (lf 13893107776)) (node (lf 35736342700049) (lf 15906480325) (lf 3326221) (lf 35736342700049)) (node (lf 129205167038635) (lf 68725987057749) (lf 3441009) (lf 129205167038635)) (node (lf 169328347742228) (lf 130857387475110) (lf 116558702215196) (lf 169328347742228)))) (node (node (node (lf 2483200005) (lf 102816351084699) (lf 139104127590605) (lf 17047027838)) (node (lf 117110136283269) (lf 680003) (lf 141304224653501) (lf 17046683715)) (node (lf 8338730055520019054755) (lf 12470404363979179180050) (lf 3227941) (lf 8338730055520019054755)) (node (lf 8707709974640019669132) (lf 121510330736797) (lf 3359103) (lf 8707709974640019669132))) (node (node (lf 110512261177481) (lf 106115557138605) (lf 7449747505) (lf 105565196386356)) (node (lf 14631256219) (lf 125908377182341) (lf 1153061709118423230) (lf 16913129596)) (node (lf 125905424130181) (lf 1777875) (lf 3522881) (lf 125905424130181)) (node (lf 4362477615) (lf 1585320401457348688) (lf 16912449543) (lf 4362477615))) (node (node (lf 647185) (lf 69823350956091) (lf 1728691) (lf 12482895930)) (node (lf 4228128799) (lf 1794243) (lf 3285391) (lf 17047535742)) (node (lf 828759099802173604) (lf 16846151899) (lf 3211615) (lf 828759099802173604)) (node (lf 3557187619) (lf 15504007331) (lf 1884184) (lf 3557187619))) (node (node (lf 1220629) (lf 1581121) (lf 16980598971) (lf 15436611648)) (node (lf 106113677893777) (lf 1695823) (lf 3260687) (lf 106113677893777)) (node (lf 59926403964965) (lf 68725718556749) (lf 3252619) (lf 59926403964965)) (node (lf 828761849185206420) (lf 16040960235) (lf 138548935098396) (lf 828761849185206420))))) (node (node (node (node (lf 548899) (lf 12953526453) (lf 16040943787) (lf 12886278208)) (node (lf 29139004497941) (lf 1441187619047604256) (lf 16846119099) (lf 1597519)) (node (lf 123158188531868) (lf 1827023) (lf 3522841) (lf 123158188531868)) (node (lf 11068532857727317475340) (lf 123709890978005) (lf 3473785) (lf 11068532857727317475340))) (node (node (lf 11074117765) (lf 9224218816401005428890) (lf 1067481769849749676) (lf 13087637548)) (node (lf 1261025489527668744) (lf 1859779) (lf 1139548160517701820) (lf 1867976)) (node (lf 95119098552483) (lf 51132995624981) (lf 3424565) (lf 95119098552483)) (node (lf 7449468971) (lf 1826911) (lf 11543085063) (lf 7449468971))) (node (node (lf 24740957888517) (lf 139101174472861) (lf 974931) (lf 13893009460)) (node (lf 10478164982626875768844) (lf 972891882211819716) (lf 141304358772929) (lf 15436775508)) (node (lf 6641602578041397330052) (lf 15101272265) (lf 3244363) (lf 6641602578041397330052)) (node (lf 106114751783085) (lf 123709622460577) (lf 12080021528) (lf 106114751783085))) (node (node (lf 13825851536) (lf 12953575611) (lf 8523849851) (lf 15436562490)) (node (lf 35736342749213) (lf 6241755205) (lf 3449251) (lf 35736342749213)) (node (lf 32438613270563) (lf 1810525) (lf 3375457) (lf 32438613270563)) (node (lf 1532083) (lf 125909249589412) (lf 98966515908636) (lf 1532083)))) (node (node (node (lf 1597603) (lf 105565532881064) (lf 68726792478765) (lf 1376335)) (node (lf 46732801155093) (lf 7121298999747529801888) (lf 208915598884956) (lf 15033983072)) (node (lf 6644080675) (lf 6510223377) (lf 3326235) (lf 6644080675)) (node (lf 95119232770189) (lf 139103053766813) (lf 3219847) (lf 95119232770189))) (node (node (lf 13221798021) (lf 139101174472891) (lf 8523735087) (lf 116559775957036)) (node (lf 1261025489527668744) (lf 125907840344261) (lf 14093884496544902529086) (lf 14227767375)) (node (lf 125905692565667) (lf 1531274456545656852) (lf 3359035) (lf 125905692565667)) (node (lf 11745452199) (lf 12913288357382577569822) (lf 548871) (lf 11745452199))) (node (node (lf 95117487743109) (lf 139100905906333) (lf 679987) (lf 15436513332)) (node (lf 121508719763613) (lf 745551) (lf 141304291655872) (lf 15436873824)) (node (lf 127004935774371) (lf 6241869907) (lf 3227987) (lf 127004935774371)) (node (lf 106114751766673) (lf 9445746397716005191840) (lf 1597464) (lf 106114751766673))) (node (node (lf 10805715081) (lf 17114341567) (lf 8523833451) (lf 13087801408)) (node (lf 53328528777241) (lf 14832771277) (lf 3227913) (lf 53328528777241)) (node (lf 102816082665643) (lf 68725718605909) (lf 3514795) (lf 102816082665643)) (node (lf 169328347856932) (lf 130857387704518) (lf 13423050780) (lf 169328347856932)))) (node (node (node (lf 1409359877) (lf 11585104749883086422042) (lf 139104127639781) (lf 1867944)) (node (lf 99516339626117) (lf 9445602263833815416992) (lf 139105067180253) (lf 1884355)) (node (lf 15235063971) (lf 123709085524113) (lf 3178785) (lf 15235063971)) (node (lf 6936768500368374268044) (lf 123709890863261) (lf 3441021) (lf 6936768500368374268044))) (node (node (lf 1188959098322862084) (lf 103916399599773) (lf 909421) (lf 138550008840236)) (node (lf 10404369013426501148690) (lf 125907571875973) (lf 140204578824415) (lf 1884239)) (node (lf 125905692598437) (lf 972894631594852500) (lf 3408193) (lf 125905692598437)) (node (lf 16040583343) (lf 17114587355) (lf 15033171975) (lf 16040583343))) (node (node (lf 112710479093893) (lf 1564735) (lf 2056371) (lf 12482797626)) (node (lf 8117414157133615939724) (lf 12175328519692063703106) (lf 3195139) (lf 16913301628)) (node (lf 15503515811) (lf 16846135515) (lf 3539285) (lf 15503515811)) (node (lf 864788446778294416) (lf 15772459235) (lf 14227767320) (lf 864788446778294416))) (node (node (lf 14027071633) (lf 140200551866543) (lf 17114833147) (lf 116561118134336)) (node (lf 53330676293657) (lf 13758931085) (lf 3162383) (lf 53330676293657)) (node (lf 1053937981860438178) (lf 53332555767837) (lf 3457393) (lf 1053937981860438178)) (node (lf 103915996881045) (lf 7449976939) (lf 123155772080156) (lf 103915996881045)))) (node (node (node (lf 4630814725) (lf 7010609527555859234970) (lf 139104127590573) (lf 98967589650476)) (node (lf 98966516703364) (lf 811075) (lf 141304224522429) (lf 17047249022)) (node (lf 1351717) (lf 1745107) (lf 3309867) (lf 1351717)) (node (lf 8707709976289488437388) (lf 139103053717661) (lf 3383707) (lf 8707709976289488437388))) (node (node (lf 92368641532036) (lf 106115557138589) (lf 892977) (lf 12080144436)) (node (lf 1286173) (lf 7822338331541218279556) (lf 1153061708313116862) (lf 17046683727)) (node (lf 99517413499013) (lf 1777863) (lf 3547567) (lf 99517413499013)) (node (lf 35737416605713) (lf 1585320401457348640) (lf 17046683655) (lf 35737416605713))) (node (node (lf 647199) (lf 69823350956079) (lf 137454121795762) (lf 13893058618)) (node (lf 6375612447) (lf 1925315) (lf 3293443) (lf 139654889193596)) (node (lf 828755251310133384) (lf 14967070875) (lf 3244383) (lf 828755251310133384)) (node (lf 3557187603) (lf 15772442787) (lf 16912449560) (lf 3557187603))) (node (node (lf 29138736029715) (lf 35738356162593) (lf 17114816747) (lf 138551351017536)) (node (lf 123705863938193) (lf 663631) (lf 3326223) (lf 123705863938193)) (node (lf 26941055082509) (lf 68725718556701) (lf 3375481) (lf 26941055082509)) (node (lf 846776247694688404) (lf 15906726115) (lf 139648446742556) (lf 846776247694688404))))) (node (node (node (node (lf 9518817198302440767492) (lf 12416622761) (lf 9224444023324234498218) (lf 1376323)) (node (lf 46731190542357) (lf 175926222913568) (lf 2072701) (lf 14227767363)) (node (lf 123158188531856) (lf 1958095) (lf 3195163) (lf 123158188531856)) (node (lf 11068532859376786243596) (lf 123709890977949) (lf 3506553) (lf 11068532859376786243596))) (node (node (lf 13221601413) (lf 106115557187765) (lf 1135037413930401964) (lf 13423181868)) (node (lf 153933775577108) (lf 1613893) (lf 1153060608667254972) (lf 1884360)) (node (lf 99517145063587) (lf 1531274456545771588) (lf 3473717) (lf 99517145063587)) (node (lf 7449600047) (lf 69825498701915) (lf 12080021511) (lf 7449600047))) (node (node (lf 9887797112474236461060) (lf 103915996946589) (lf 974899) (lf 116560312827956)) (node (lf 121506840682651) (lf 972888033719779464) (lf 141304224555201) (lf 138552693194836)) (node (lf 8412526040113757855906) (lf 123709622493385) (lf 3260747) (lf 8412526040113757855906)) (node (lf 106114751783081) (lf 141302345441441) (lf 12482723864) (lf 106114751783081))) (node (node (lf 3288473609) (lf 106115691405487) (lf 8389615723) (lf 138550948364346)) (node (lf 35736342749209) (lf 5167947789) (lf 3514795) (lf 35736342749209)) (node (lf 58827831877675) (lf 53332555817045) (lf 3408225) (lf 58827831877675)) (node (lf 1466531) (lf 1062975421309026468) (lf 102265050841116) (lf 1466531)))) (node (node (node (lf 13020446852) (lf 1531963) (lf 8389501005) (lf 1695912)) (node (lf 29139004465157) (lf 9445602264933595545776) (lf 208915598770268) (lf 1867843)) (node (lf 11208532131) (lf 12396644407632502292496) (lf 3440925) (lf 11208532131)) (node (lf 130303739125925) (lf 123709890928845) (lf 3375485) (lf 130303739125925))) (node (node (lf 7231862348606289805445) (lf 103916399665325) (lf 140203773485287) (lf 123156845821996)) (node (lf 1269787) (lf 112713432342661) (lf 14093884496544902398014) (lf 14228774996)) (node (lf 125906229436579) (lf 119311307530437) (lf 3277119) (lf 125906229436579)) (node (lf 12819226795) (lf 15101321435) (lf 1597447) (lf 12819226795))) (node (node (lf 95118293082253) (lf 7084401006900703232156) (lf 13651140118577370775602) (lf 138550545711156)) (node (lf 6936696433977169445004) (lf 876623) (lf 141304157438144) (lf 138553498501216)) (node (lf 11745435815) (lf 6241869851) (lf 3391829) (lf 11745435815)) (node (lf 106114751733905) (lf 9445746397716005126304) (lf 1638424) (lf 106114751733905))) (node (node (lf 11879456905) (lf 140200686117039) (lf 8523833435) (lf 13423345728)) (node (lf 35736342732817) (lf 15906513101) (lf 3178765) (lf 35736342732817)) (node (lf 102815948431523) (lf 68725718605853) (lf 3285391) (lf 102815948431523)) (node (lf 169328347856916) (lf 130857387704486) (lf 10469629980) (lf 169328347856916)))) (node (node (node (lf 2483101701) (lf 105016045559979) (lf 130307900350637) (lf 1884328)) (node (lf 117108525670533) (lf 1597507) (lf 139105067180221) (lf 16912449603)) (node (lf 11476983971) (lf 6107603027) (lf 3178789) (lf 11476983971)) (node (lf 8707709976289488486564) (lf 139103322218653) (lf 3506557) (lf 8707709976289488486564))) (node (node (lf 92918464454789) (lf 139100906021037) (lf 7449976881) (lf 139649520484396)) (node (lf 120409073885339) (lf 125908377247941) (lf 1153061709118554334) (lf 1884367)) (node (lf 99517145063557) (lf 990909030104334484) (lf 3440961) (lf 99517145063557)) (node (lf 1450033) (lf 1843297) (lf 1867783) (lf 1450033))) (node (node (lf 112711552966797) (lf 35738356244527) (lf 1859795) (lf 13087752250)) (node (lf 8117414155484147122316) (lf 1679555) (lf 3227907) (lf 17047519358)) (node (lf 15503581351) (lf 14832853147) (lf 3277149) (lf 15503581351)) (node (lf 1466419) (lf 15369789603) (lf 15033171992) (lf 1466419))) (node (node (lf 7674638256168252833928) (lf 17114325167) (lf 16980599019) (lf 123158187999296)) (node (lf 53330676293649) (lf 15906611405) (lf 3211535) (lf 53330676293649)) (node (lf 1053944579064422562) (lf 68725987057741) (lf 3482023) (lf 1053944579064422562)) (node (lf 846777897163571364) (lf 7315742819) (lf 15302098972) (lf 846777897163571364)))) (node (node (node (lf 10000343173) (lf 9224227824150620029098) (lf 130307497500845) (lf 102266124582956)) (node (lf 116558702747780) (lf 1614019) (lf 1153060609606910172) (lf 1638479)) (node (lf 29140078338083) (lf 14698586323) (lf 3457325) (lf 29140078338083)) (node (lf 1433647) (lf 139103053652125) (lf 196615) (lf 1433647))) (node (node (lf 109960827576452) (lf 139101174472885) (lf 663601) (lf 13087703092)) (node (lf 18143888236565) (lf 8412634141899923931268) (lf 1148555359906676926) (lf 17047347326)) (node (lf 125906229502117) (lf 122060287918278) (lf 3178821) (lf 125906229502117)) (node (lf 4362477613) (lf 1585320401457250336) (lf 10469212184) (lf 4362477613))) (node (node (lf 647215) (lf 69823350956063) (lf 1040503) (lf 116560715481146)) (node (lf 6375858207) (lf 1925339) (lf 3326211) (lf 6375858207)) (node (lf 828759099802173576) (lf 14698569883) (lf 3277151) (lf 828759099802173576)) (node (lf 1482931) (lf 129757741859012) (lf 17046683672) (lf 1482931))) (node (node (lf 46730922074131) (lf 1441187619047604256) (lf 17114816731) (lf 139650862661696)) (node (lf 123708011454621) (lf 778319) (lf 3408153) (lf 123708011454621)) (node (lf 59926672416805) (lf 68725718491165) (lf 3408249) (lf 59926672416805)) (node (lf 846777897163456660) (lf 16846266603) (lf 11544100908) (lf 846777897163456660))))))
set_option maxRecDepth 524288 in
private def p2368828 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x876232845f03231644244418d83ca08d44108191089e015c0c682e1016e08720c8c77703221e4a227c0d9005202821fbc007024613442c58516864b0dec1b681d90dd2024c041832508d60764230857d0b0216242ce85830a7a15e42ca852b089e122c0f6810d07ee1bd20c8c23500ae06423c9c2350f26036406a8195016e100405082e1003e0bbc03b4777846a065c0ce816f00a6003a38ec59d0e39088e0b7821e8323014c0c887770446087c05b88128f2708d43c98194904f120c10f417182e2046a26bc0b3000e135c28445938f6219ba1a8c35506a212ea2a7c5890afe14f42c9852b0a9e1e640f7482581221fea0e6c505091907160e481c5039a183c032482183ca08d441048238cf219ec337879f0c0920862418173043d207e104881d8e42170240dc5df0e4302343fd4523811a07c629185930afe118422384450e4207c240cc1c30397072c032451580c213d42c5851489670244259456f88ca123228cc58d0a3113ee2b784fa8447088c22a821c902f0bdc1d04815811a16fa409c48305c12046029813303350f8e09a83d307c5203e1b286ea901b0c1c18183f29017053c101480984aa10a4256480788be1b6a176c2f105da0b12402c26b00c90e1e30483870bc1200e0e787588ddb118437687648a4b1494400c5c10bb2176c3cf85ce8fff111423047fd83ca08ac11047f1839e01923d4c0390f511fae22384450fd512ce25981ee8dd7119422f856d8b221232292c365011a14940f78447089a0ca4375854e8aa715fc230452586ca0234294856d0aa60ca429285830b2a11143f847fb8ff61ba40f7844309671494259848c8ff7111c2c887968ff310140ba47f7824a05bc0ca47f582de046a3f9c03b02bd1fc63cb86e88fdf119425747ed8b16134400344ed8af613b23f5c1ef0e431c8419447e988c215fc2c9854f01221e6437447e7863a0cda3f2c46b0a930de424642d58a920b523f1c1e1045e07f23f0c31d06860cca2c8c5910dd71bac23047df8e0611823eec08d01591f6e11881f68fb3112419447d786e61b42291c5230a9e07c43ccc44d065114163cc83288a03160c28040cb81960272274c4e90a0913de27b80608fab02640fc47d3840e1f460a882028f93092409887c88e671a7439947cf840a07da105c139041607da3e6c13f03f915162a282d48f9703ac14147c9840e07da371c69d0dc51f1e04687c181ea029a2a0c7c108ea186c22885410db51f1622883e08f7f19a40ec87bf03dd1f0e046832a8f8311d435547bf811a177a3dec2ad07bd1ba637484608f77052c10147b9856e0f9a2a3c55709b70b5426d85468f6f029c3dac5870a0715b428147b3856a0f9213fc20304aa029c13f86ff8dfe1402011c7a1027605741f083e505e6008c15e47b187a61d4a374c6e903dd1c1e38382808f5f1ba40f647a787121e9a3d6c08d03e505260f282650441051e0a3800902911eae1ab80b88a5f089c0f081f684c7018413184fb0ade14ba3d4c13b02b91e9e18f83368f4b08fc25147a387a61d823d0c13b05760f921d7c45f08c10c861d78321067d17de1ea83de8bdb17dc2f085f90bda1e7e1e98541858205441f841ab82a20fba039c07303560192269c4d30a820b523cec465091512ce2c18594836b0fec21981b50362087a258c4b3088612c23cdc47104211e662ca85518b0615423cbc44b09191e56032851182da14423c9c16d00c91e461b283368f1f0ac41ef478d88a212923c5c3d707c1150e2a182d48f1308bc110451184e2087a273c4e70a21138e14387870a6a1114271854f06551e1e3b384608f0b13043c1c3b309751e06160864c844b05bc112477f8dd21182133c26700c91dd6110877504491df611c84a28ef70e7412284a28ef309bc032477783d2003a3bac1af00c91dce3a782868ee30f4c1ef476f827e10741f0476d8582185a3b5c2870e9e07ca3b4c475093d1d9e38082868ecb11ac246476386ea03123b0c2b107c91d7e39381f08ebb09b425c475b838e053c0af451389d2144a28fc5770a3d1d660e380648eaf049c0fb475583c607da3a9c2c107e1141e2c685068ea31074250474f8dce14d2344c689001d1d3635780648caf195c00744e58a6e139428080a68e97077c3a4c32108b915962cd85648e8f077c0fe474587ba11723a1c06105aa13dc2c68542865f115c19783e48e830e4c199473f873a128a39ec39106651cee38382868e730ef429c856b8ada15aa39bc3bd0b22164c2b3473586ea03c41de459b8b3a166a399c6e303ed1cc623d845c8e5f160c2c0472d87a60fba395c31d08b91ca61ce84a4870f0e541c382e08e4f13a42954725863a0cfa391c40909151c8638685288e3f0df4246471d8af2113a38dc11d07c113ae030803509ea162c2754719813207f238bc23103f913f6027819c89c3018427084fc8e2b0de41de471381f60192388c10100c91c3e37885948e1b139c2a9470b83b207ba384c2830e0f14d4382c5930b211c0e14187018b021bfe2c185368dfb001c03084d50b1a13da26cc00709af136426b46fb83b207b229dc4e90a751be61368273049d1bde2c9854e8deb001c16a84d70af61512379c391093d1bc627285248ddf11ac24546ed8b221bae2c9857e8dd315fc373c5930a451b9607e80648dc7049c09b800e85bb0b7400746e185620cc236fc1bf0501) (q (ReplayFast.packedGroup 6 0x764046860b0c2a185c008860510d607642e08611011a186c2a0886f094614a4122870d0dd2178422288130c2609b43c1401187a6180c30081d9011a181c306827b02ee14a429386e90e1a147c222845f0eda1f0c26d861b0a821a441f882a70946127c0aa83e50326102420d811d028a17fc127883b002206fc05e834901a203cc3b943ed8c16185430b83d30ede17fc1f68605047e1e94253879508f21d2e20d883a87db06fc1f6825b10b20eba1f6c61b0a82128c24f824b082a106c2f0883b1036184c1d883450799055e30c874b0c0a130c30d845f08c2182c30a86170b121c9c436823f0f2a0f4c3d882c107da055c219487184b61c0e38183ae8e97186430a861707a61d2c300808d03b205dc29486e90e1a111422f87c30c360a9c26083e507be184c08e841d01ea1dac0df85fe8e97186430a86170e96117c238825b075e15f42c484398b3614ec256843905011d2e1e9861b0a821304309874b0492092c2ff85e1037e206a3a5c795094a106c3a5883a90df18442e085410f4a21b60bb860090d7117c374486981e61372433c3d707cd219638083ae8deb077c102826d04051aee35d800d00161732357c0f50505134e35784d28ba711e423b85d300161bd240dc0eb050e1e1c29a84451035218e2a084a290c318fc2a247cf83be1f3a42fc0950cad1bd62e9847708f21bd242ec1d90425216e078828290b3162429d82808707136c1c14857812a16c242ac367077900c601880aa90a7014c2ba485183be08140fc484f89d2029a426c2490496178a29cc7c10a0614e4141484b85460a9422e484988c2162427487c08aaf0bf417f83be89b70ca4172832a8707136c2ab83828abf20fc2af484785360a64195484581ce09641414843883a1292420c0e7014d157e17d855e907f0c5c1a58328907b0c0417f84aa853b0a6c14e871c8f1b1e341f3483b8c1e002c0068560907309142f0483781d6029a41ac1ef0a5203b4412443b877e10ec25848338a6e1404418c087014d20be04387c0905b0d1419f479588ee105425246958e9e07b2269c00b0d29061e12d87ca81a3061c0c0804702ce134c27740bb81760342339c6730f2920a6385825b10511a660058698905700c405447738ee61c2a414c74f0505209628180a69047097412f84dc903f03d414347ab88361054322c6450f55207607a80eb0be9206e37b8813810e0dd419447fd87a60f823fcc1430f651f5e03d87c0840308043d847bf87da0fc40d98432822b045422e469d80161a723bbc00b0eed0c6618c83288f570034005858c8f2b003400585ae8ddb19743764793811a07ba376c7930dd9147604a80d882d30c2c3a14007800e14740b447938946129c23b84790842002a3bbc00d0a991d6e22b833e8deb00342d846ed8946129c23b847908421a7600686568d3300342bd4695801a1a222afc55f07550af61f283e105e60af2348c42f07d91a360dd840b0e8513f611a84fc8d0b13842b14407885e0f642034423857600b4211819c8d0705bc413800c8d030f5422e466d83d20b6a2c1c0b7090a160a31fc1db03ba1362312c2f705e60cda304c45f100e05542ba45eb88a60cd2183c45b066d0c0e14f833685c308d418342c386060b0a006c00d05c1002e00582e0801f1a3400745cd8d32003a2d8c5cd001d16be336800e8b1b18fc007458b8d2a003a2bdc5eb001d15de348800e8aeb1a7400745618c12003a2a6c625001d150e340800e8a7b1a1400745318b5e003a16dc2db001d0a86150800e852f0a5c00742a38546003a16bc2d7001d0a7e14f800e854b0a9400744df8a62137a286c5310a1913ce29884f2800f1584003431b8af60c6a28dc57b0a3514862c6854289ab163426a44f18b1a13c2030c58b00c113e629e852089eb15dc2ba431b8a9a0c6a030c4f500c1137627c8060800f137400344df89be001a2cec3d308b9008e0058022860f07943ca41b5860e06d2275c03109d5160e13287fc870f183c1c3451183ca14422c0c2090eb50c6e14d831a85530a6415443ad85fe0eb21d5c2ff075500d60188034861f0bf4187418d84e60632039c30700e50af614f82bc88630c1c21842bf853e0afa219c30708650b0e15082c289f706c43fc40c981921eaa259c7d909190286050832586fa2092050c0a10bd90c1616083ec85f713ec030426b86fa12ca050c82301420c1c18282fb060616c4341826b0cba0c9435f826d097e1adc22883ec84d70284411824104ca0a34104860e831b120425f40a1904609040f583230a4a0634050828d04121bb414984c504d614ae22f861a84d7208c12081eb064614940c680a1051a08243768293098a11842c085890b0614f42ca852b0f7e119430181d90e16122c0f6807b011a102408e80d90b9a065c02780530b3905de046870a814309041358805009e035406c80a10176002401482df02ed0d761ae80ba8ddb063441182410dda117c37a826d051a08243bb808d0fd60dcc30947778bae0dcc40f46f58fae206a376c6f50dda19841b9881c8ddb11842c4853d0a561bb43858373011a175a37ac241090e082414a828d04da13220c6c8230482149419181eb04ca063414682090c11135626a800682ef05dc0ca459d80ca05ac007419186e606422bcc591091514b62ce852c83e30dcc0f844d186e61baa227c3d702350c9622f83250dd5) (ReplayFast.packedGroup 6 0x25c16d493d8f120fa249dc01f067124e62238824926f0cc4015833290070894401493587a61e24011815c92670f4c3ca87be926313a43e34835810a20d2412c8250a5207ba497c70b0c0524b611b891486b70d6c22e492b85720cda26fc07d09bd24a604683730fd5249e15a87708d2b1a5414349258d8e17ec1cd838b0d75248e1ce8389073217c2490c0f7123f0704143491d8392028235bc20703fd183e21e8280844b1adc112860e8a2b103c28a491b881e123a48cc40f06fe123a48bc411091523ee47d81f2922b11ec2524913825e050c151491181c20042487c0f50f0d243611981f889570fd41d5c3ab0955242e07b84e0912b04cc44a490986f21baa427c25b05052036103884e8fef06f43a146838b221e7226ac72f08c10fb607a87de844b054440641cb82520494212419b87da020c26a416f9212072c0cd816e83d30e6c06c419b829a07a20b7c235001208940b7819b0c29072e11a8009044a072c34180570c2e20643fb41cb921208d430b81cb0fed0be61cd82f8833704b4483819a8f7304b420f87b8920f105c48349098012089402b804f001a120c1704907883e0032482c2b3012e0cd2481c3df120300b414f476b810a03ac3b548ff89420bdc25148398c2618641ba883891fb1b9c382879703dd23ee047863e844b08d405b84850cda0892431c39710c5234e15d8306916b009c183417b83b215f42c4857f0a5a1c9c382821503da05ec24547ef84aa1fba3afc75f0b11225e1b9832c912b014c0ce488b88a212ea43fc16d0329209e24280b704411fd620088268a2b0ddc24742798406046c0d7827881f3145407c41e983d20f6c09287f48e7b08d41104555816e035a211c0870aa9075615c842283a30c7439e406383a2018c0ea4875838222d22afc2ff0abd214e2ab88948847009c211442b860210aa0b4c2fd02d1057e104815e8f53115c44b471384121c4a3acc2090eb1088e11a82228d0707a434140238f52008a01fc209007d1ef60ec888a8eef0f4c3de46b38d6621fa34ec09910e9101e23e84068d230f64348462b8c561dda32ec65d0d391d4e24188d28d7f08d442980d881731afc00580b88aab0df42aa418b826e07ea0c4c0710079031e1c2838f001902e635f800d0ae90136026802d0042062c0c4818f044201dc17c80c7017117de0a8889282bf200c0a8815f0ea516060f3858c82bf11640a8815e838f0ac42fb414f882a128201fc581029e071c01f802102b500fe031803f0b01057646a803f02b923e6094858a84e307940a78271040523de04b858c912f0cc444b833291eb119425548f3824e04dc2e648f18886122a477c09b0b6123b6476845b03f523b60938137054523a63d082bb11d20f541cd838b0015074e0ad88d503a523ae0a7827704051eee0f387ba91d31e8404b88e788ae0cda3f8c4110f39057e101815f00762012389c1e504ca080c0a787f10e25239607885be8eaf078c3ab48e388f60784119822091c308f442848df8cf606fc319471384561c4c14648dd85820b1a46dc1bf0b851bf607b827d0422042c0d086fc8e7b0d0439e48d986e6123246bc1e7054123560ad806f02b9072e0d481ca8f130f4c09d812905420fc234cc1e10f1117c62f8869891a711ec24286ba8e9311fc3a44755825e1d52468c00b01390dae1b583a70779233e1bc80850ff523361b788be8f6f1edc23048cb86ea1fa2464c5350a6e1b9c39781ef088e1182454c06704c522560d183c1077a01ac06f84dc8cb322a432c486b840e21aa1f9c2c107e521ae44a886a80e709b41488073051d231e08f88b8918b119c206848a918721ac093885e8d1b0704207868c91830da41bb85208acb12bc2b283bc80ff01fc04584d4917f11a424648bd891a122c17483690a8922ee0f981ed011218fa45cc4f709ba135431f807d03dd22de1b987209167097412f87428817102c45948b583761a343a188b388ce122a215c42d08561d0a39bc73709191c560768714916312344128596915f02343f548ad8c3e04b40a086569157018427780469153054430148a7883a229a450c46d1141229e09a87fc914b09740dd828491470c7419848a188de1d0a44fc3d908b922761c4833282d30c340b4489b88f20e2425146ed8dda187a3acc89b100a1d64147489b81f6073c14a455581d61554194489986861b8244bc02b0549225609b81270cad224e1e983f09123081c0fd488f86860cd2439c2bb053d1d3e07482828a0b021c1be850510e506b6141874f02ed045e0d68116844717340bac1e90445045e08b8174909f04c40f0822f03ed15564278554911b0cc4199802b057d222e04281ee9113079c14f4885856222141f2488787661c92442c4570669220e12082949103114c19f470f89161c3c0f6487f8bca090430e451f8286147a071c5f9012a162a058c0b101c6030243ec37d0dd521ee1b9856c90f3050c097829e8cb3198c3d8865890ef014c2c64875812a1a22439c46b0e3d21be04a853c90db0f6c0aa83ee90d707dc0ff81e310bd216606c80530b61206e07982868edf043438e45478a8e0e02359c23d0476178a314c5f5012a003a244c37b081e1222293c143027e147e097854c87770bf417f83ba87db0a6c14c8326849f18a42d286230e85055e359868f0b6e1d0a068c12f0ac1004630185c10c2218640ab83ed0c02))) (q (q (ReplayFast.packedGroup 6 0x15f42c4852d0a76084c427807305010c0e15183028fd72324140409186fa0242177c47b05dd1ea62f989090d8d034e1c680d28e7f093439f479981ca03bc26e408183ba0204374475d846e210a3a7c25f0e9d1c3621089148e0323ec0f646fd8e02216a37cc4cd09451bc6232887a84d711ec250409181221194135844d03991a8e13580910f31031e1ed80c688b3026c425403980721a8c2ed402388b20544011883880e701e403946a3807217040a885d90f62173a015c02b07c917ae12187508a53002c00685b0888f11f423f800c87430dcc3b242f185e20e82203c2bb07d705041f343e9801600342bb432182e6101a177c237094109de22188d8835b11fc4a840c782aa0fc2025c13b009600ba039c0e90df900e60d6807300721d7426280c70bd600e2063c3b304da082425d84bd08aa11f44758430807300e4369803900e6201c1d981ad03d6111422380c70db209dc36287930a521bc438685950f8623c4153840907d204ec47c427786820c7439282c3056223a444c8335071e0e1404e88d107aa1e82063c03900e6201c1d981eb08ea130406580c70f061b1413b808d0fd60d942188415093d031e23a84c1096d00e61778321007206b40a8807307661d6c35486a5035a111422386a10f2614a4378870d0b2a1f0c47882a7081210441f1862680730c840d6807307660d0401c87250d4610bc1f586a5063a0d041d987250f4222bc06382a08d4701cc0d6815106820fbc43683d90f5218261c2895e818f11fc063892686430bbc0d6815108be111422386dd06421b243c985290de21c342ca87c311e20a9c204893d0dad0c8622f81ad02a201cc355834105820fc419083d907b602e41c787a885df06b40a880730c12209441a83b30eb61a843378445088e1e4c294870d0f860a9c04687eb06ca06b403983b308ea130425b842f04ee07ac24f84a311261be417781510d45224e04684470f2614a4281824d106e17b23adc34505821d6c1f8483580e607ac065482580e6130423a878285df0934157842505de0f3a304c45f0c111a8e1e9878907c9182636b86090d5512d61ed87a8867b13044314073835a1d7419e84b50d461b14366808d04121fac1b983750db217e412284c308ea01ca351c4b50bd706b40a8820902be209225ac1ad096a164e36681510d961ec435144b5867a12d436289430cf512d60d68151096a250c2c98678896b06b40a8833d0cea1b0c3d88948867b17ac36985eb0eba0cf43668835096a1b6241ac44708ea1dec41a85f8904b24d435245eb835a1d7419e85eb00721a922f5c3d30f42054413682091072080a19ec75d035a0cf433d80390cdd0cf6412833d0bd51a0623e86808bd71b4c25ac6a7063a0d0c1588952867b06b43ae80390d4606b401c80f50d4a06b40a8831d112622bc23e847f1272254403d833d0bd500e60a8831d06860b041f9833f07e21a441da84b508b20f6c42580390015209641281ad0cf60c743ae867d08ea19e4457c3d30f4222ba412c8d70d9a1a9c41286d291af1d740d688d70d9e0544351831d06860b0419f83f10d220ed41ed87a912530e644ae48d781ea1d7446b86a5035a05441a182c107e21a441ed87a9127202143b448d7835a05443ae83d30f420fbc41c842f12721d2403d808512a21da43f348af88ba20e60a888d711251da619189231249088611c82208ebb117c36b845f035a201c0a887b10d5506b622f81ad0c3609b43ae84c507661e0c229852b0c151d763ae86110ed218523aec61312521d723b4c6170c261d7446785e112ae182a3aec615035a117c30d86170c32130c3ae826d08ea12ec1da883b0ed223fc3088839115d257e1c78341018e002c15087248ebb11f43ae49278682254445147bf854e1dc2304c80707a61ec416087bf0c121054493495d80160034007495b853e0f923c8c57f0e0a162439384530e161d9403d879092b3002c0a2495185760adc4a6c00d053d251e18e895492830034005858a8ed30e6420d87688ebb10bc3ae477b89861dea488c3d708b920b61cd8940835b11142238617129a18440d687930a521bc438685950f8623c415384090ee21852295c76d105906b64a68611011a251c29586050c3211d4260878304aa09cc30187eb035a0d94488494d928e14ac1d983410e4a1db430540cb898211d41d9831d06820e440e889370946032c1e649478c2618144a3894d0c32185430b89510c152556240895492af0c74158834305820b1c1628905031125560f2845c92a7226419a836500f61fea4a8c443088e0f4c3d1878f023a1024387494d929a182a4a7c24d1085253629581eb0eda185c18e8343067e0ed44a68614904b03d41a1831d088e0ac419a807b104925361608343063a0ac444c833507320e7434888d080e701cc3ae473f8a821cfa4a5c6d1072e17f24a4c9430d41251e4a18610928b06fc40f4943888e1e4c29485030f8d241e20a83e886970f041a583ac918f0484463454988861522474c393044b0c7444c415f844a057a46ec225120d031e11280c682df08940b748d1844a2342389c2250e25206611288e88eb308943ac400b844a002a402c22510310036112800c8ef308944024775844a1de2388c2250e211b96112877485c308941704267844a099a032c22500c90abe11286e4807300e415788dc9283025c15c8338927f) (ReplayFast.packedGroup 6 0x19e254827b0646019a1b5c13f03ed0c2e095856080cf0124009830b06d60e9c12a825b09d6019c2b283730ade166429d89448acb199c1d7858909d2081c3dd87c10b9a01ec04381370bf608c40ff44eb84b613ac378825b0c6a174c333813106ea081c11785fb03fe05bc04a85cc89d717742e185c710fa04c4103822f0b7e07fc0b78856874f129c033436b80260dac03386190c1a0dcc00a436b8026019c07a84eb0c32181c306846506e611840c885650afa16242c3840f074e166c29d856b06d50c2e378864e83570e7c363401380260c2c0d583af0b1214ec2d3824b046617d40c386608b4f06ac2d386c1875e162433bc0eb09d220c22d3c0130616184c277c1df040e1d5c31481f887070e0c3ec40138616004c0d5824b04660d9c1b8c0f510e2179a0c2c5e10bfe05bc04a8560811700a442540138b4e06ac07a830b09d61b0433b837106ea0d9412e825f04b6095407a84610b12161c27484f90ad6155c48781bd00c213bc04580ad002606142f3886b0c05022e12d825500f6022c02381850c061c260ef820703f1061623d81e1043e12940b1840903091c0e46181f88027004c45546c18b4e096c33b8365099a1ade251847b0dd919de0d585d30b4d19d60ef87c88ba703d423085870ad6155c00a45a7894e06aa194c07b065113ae01887b508c10c2e0d580490c9203d418587030f0e096c31c8237037e1872185c0490c9206ac07a83af0b0e15ac41c85890a7615f42cd86430c7a169c185836b04b618e423d8015061b0d9437c401584be03d41d785890a7622942c3856b09d20f0418680ab014e0054275436b850a07041b544a781ea1c0a1b3c4610b1213a4417435784961d5c42b4329840e1cc2184c24b11ca1c0a0d5c0490bae17142cf85cb099a11842be85890b3614ec194867503560d941b883670946129c23185d30612108446c85c28653095412d85c703ca11ec11988e30942128c47f83570fea14a20d5c4610afe1bdc2c4853b0afa166c2e286750cee0ca422484ad0852176c2ec83d30356170233bc07b0bb217142e081390bd119d612488db050117a62e086b70b89012602485c90cee19d42f488b70cf917a602486750b92023423085890e4e215426686770d820d941ba85390bd11b1e20d84a48d83172432fc08d0be7153c230453988f61df2184c4ad061212ba255c8c50fed0c6e31f831b0e3910ee2b184aa87ab17d440e837d0e110eee37388fd03de0db443043a981ea023429c430b86e20c2c1e041d382a2074a1b5c8a5050a23e41d4843a86130ea421542e3837e0a1a0cbc3d507c105fe1cf80c388421292024c0490186175436085b30d0e1ab436380f5075e1e1c3d485890afe01cc0db853b0e4e13a4382865f0d5e1e74184840902fe04743168235032e13f40b6874c8187012406185d70d621a2c2da86cf053702340cdc6e90e42118422681db03ba0db41bd85890afe1c9c37b870503e61f0c00e863f0fda151428b88c50245030e06180678de21772024c0490bae1ac434585b50d82023423085890afe14ec39384e90dee05dc33086e903e6153c22687c3003a18fc0cd881d05061e1c05680671045066e1b2819a809311842c4857f0a761c9c27486f705c60a643a7804906ca0a6c2ea86ad01ea1abc039878704ba197c184819b0be6021437480ad03b60c66033801711710c2607a88bb1046019c055429b9196030c2df836508c2174403985c7033711ec11c86f8809311842c4853b0e9e15fc37b829909d20b8c2c3856b0a261c9c1dd807303360a6c2ea85f301ea1abc040878706d60974024429b919620542a7419b88c215fc37b82990b1213a417185870ad60eec039853b0e9e1c9c0cd85d50cbe03d4357847b04721e1c1e0825504ba06dc429806b0612079411080b7102218b446388ba833711842bf86f70532162427482e30b0e15ac1dd80730a9e0c6403d808d0126171c2e087c70336170c11c829b02de216438680e104aa1c0a0cdc11f09b2066a3e3c4610a9e02342c484e905c615fc37b82990b0e15ac1dd80930b8201cc2e3823908f61c9c0f6863f03361f1c2e1419b88c2066c41180f7037a1e1a061c0c308c11c360f2847b1042088405b870d0a5120460f2847b0a221d340b78821043e134c3448421009a13f23e3c6f9053705bc1cf838d0a5216c420c817310210a6614d82990d0e1f0c2e542e38b661f1c2cf40c39262162205ac453090a120c44c408f863e2272024c3c110a601ac38082fb00c2142c27780b50182030c04782e302fa012243fc13703fd0bfe18082ff0961034e11c80d28387070c43f419b8b1214ec3a7857d0b360a0414181b9037a137427b819b06e20ee445084ae833715fc37b85890e4e153c049819b121318fc08f81ec91f705bc11a845b08a60c7c151821f105a05cc00548f988562284256431981060c6246cc0f7037a0a1246bc13d03f9234609781430b1523061c4892881d303a448547098e1215ba44cc951066d009e01382be8e63078448640d3816e034a178c1e10e61033e02980d9019e00bc1ab82f081a3050c0684279918213da10bc1bf0f0d046e0a587bb07ae09e410b811a80e71624393870b00e61bea449c22f0c6921ee11981f690ab1c2c3294839874e2152372c7530dc90496092880502b120d609381370b5d209609084d880e7006c0ec825b08e2)) (q (ReplayFast.packedGroup 6 0x81c3ed43178826103416a41cd86da0c5c0e642ff83ca081c17f44ef890a2542258c0eb010a20a2215c3730e6d10a604b80d887070e6c41d4329866224dc14f42ff84621f52142c1bb0bad088623d875c836b079411a8821104e14a2098c0970b61034e400813101a6023424482fe81a704c406981b50c7211c422f84610afa19342cd84ad085218040a8872d0c9504c606981b51002097c12e825b0c7219542d4865b00720fca069c1b50262200423d860f08be118400985890a76088417f807b011a179411c839701a618742778511055d034e11c847b037e0a1407080d30651088612f825d0706200422f84610b1213a4046882b064615fc37b82990e4e15f42cd879304420fca1c1c1b50262117c009860f0bca0e5c23d823904aa079441383298962192a110c44b107906d6098845f08c2162429d81b50c1e088419482ff00f61c2436f884c8653096c2f381df040e092c38142218c1e06d422f84610b1214ec0098131090e0c8c2f0860304960e5c12d801105fe038403d82850e8e06fc00a41b58262183c11081b506520bfe22f880108c215fc37b858909d220ac42382fe836b117c23085890a7608843078649026208cc23d81e1002612a42d186070bc20e5c25281b505fe01ec3a385d3037e0a1407080d9004a21b42b042ff9002117c23085890a76157c2be859b05fe15fc37b84e900260edc1c1842a8443183c324813103c2117c00982550fa60882324c131046607843078617040e07e43ab80e28117081c0fb81f90eae022a110c1e10441183e36088008abb157427680348beb002c006884a805707f401582bc8263117c09845218a42187206ec239046e178a034c283050201a406e404d85b2013208dc129023516461be86a282f711ac0bd456f88ea1dea1c1c4650705046e0f3811a891300e4244456580721fa2277c23509dd020601c80808ab705bc35f404b80721ba201bc037009505fe126817e8a670f5c3dc42f587222302013c2f5004d148632588a70c9912c63d584a4844311ec2f08615072e088411c81ab0f2a159221ac083077707740f7429b81de0a1a098c013076e04c42dd86970d720eec230857d0b1215fc2cd853b09d21bdc14d808d086a157c244838308572104215448981d61f7a21ac6b90d2e16ec12e825f07e70234230858909d21c9c29d80a90dd21eb400b85f4853704c4327829b026210d436c815108c21b642be859b00261224258842907e61cb435244898db20e943ad86a8887303ac418443584aa096c33384eb03c21f4436c43bb826217721d5c6d50f3e1aa2098c465026210e429941318262119419183ab011a1ba43908461089a0dec2be85890afe166c39384e90dee1c1441e87ad10560a64195840b003a0eea1d5c25f0b2215bc1b6879d081611942448013076e11842be859b107a172c290855b086a0eaa2fac1db0be904c609884d588c215fc38284650afa166c26a455f81e6070414241318536095412d887d08c215fc38287f10abe18e42f3861f040e091c09881ff0f76217a2afc29b08c215fc38287f104aa157c32685a78c961e7c320455f83c2081c40687d10c6511be079878688db06fc38387f0885b1964332429b853618621c1c46d08de0e0a215c4ad095e10b42af438388920e0a14dc29b085514ce3ce860f0a66166c21a84ac8537168c303860d05361702215c61908ca17042d186070c0221f423085e10afa16242bf859b0a761bdc38287f1091217fc1238615027e169c3a3860300f6096c257883f050612b407380f30855190e20f84170c890c2607383088beb18fc45c85d7123d10e62c784390b3117c60df876a8bd311dc23c85f08a730e5c29c435781d60d5a06ec0dd01f1175e07388688ba700542d3c5ff030a1f8a277c16f10ee036226ac4ad086a1e72255c01d0c7d0f562fc813f048e07fc3aa80e286e3002c1ca80d8861b0db4246430b8c0608c42f040d1827203420bec2331125005600a80498262049c09b854c802b17fc09e830a8027005400984a904f60c8c024864902fa1b3c2eb824b06e20c3426a853682fb005413d84a90bae0c8c024864900260dc40be862f0d1616d435883d504621984375846106f60db42c4857f0a761c141408845094f06e4255437184b6198411982310d9e17d440e846506af0df404388b082fb08bc0be825b0cc1004e00a8613095209ec19180490c92175c00984610b1214ec18680bd09dd0c3640e82828027005430984a904f60c8c024864904b61984103830d0d9e004c08e83a6861b21f4277430981e613da0bec249048e0f5436740c98e0a245a033c12f0f150056254827b0646012403384d10192193c2e280f508c2162428984a704b6005431c823704721e1c30e85e502fa021c3b14015819212a413d832300921344327825b0c72171423d830d0c860052064c0c9094e03242688067023a12a413d83230092177418485e9019213442ee85c106e216fc103835686e31bf423040c989a2019c12d83710192081c3014565816e20ea275c2070c310326254806709a209541b884eb0aca047413d81e1046607f4471847b01921be22b2c1e1023a212403d80870e2e17ea275c2070b810dc612d8255023a13ac2e386030cce03d423081df0cea16240fd81f70c3e14ec289807b04960a1c1b8817d0ec513ae1d385dd0aca18621d3c1e110f5) (ReplayFast.packedGroup 6 0x162416a401181a6019c2a082550f0a019c069817d04fa03d407980e70022023401c881d0d1616d43588461009616242bf85850a9e11340ec87270dee13d41b287c309b6198413187ad054e12ac11c811d0a960164204878d0d9505f6008808d02eb00e43db4163811a00e4069816282cf0234053416583b2012a0b1c46100961e1c2c481d9034613a402388a90fb9019e00c86970b760044046803908c2012c2c4857f089a076c0ee87270dee1f0c26d80670f59046630b81190c2a03443fe41118d0a0eb2082c4b909460d4447f84a107f617d2067c405036210c205cc24b10c5025607981c10f0d004605c80950082095406985410f0a083c0ef801101ea2074125808b0c25004612a81df01a615043c28019064609ec088861302c6041406785e100221cd40438375074a0f0425d843f0c2e185424c87bf09c5058e069854102c60e7c1c685f50c161db4348861682c7092c0698541094a046630b8615035610541e987490be9033e2b385690dee1cbc067411183be034c2a08785040e1eec045884b049604dc0fd807b014e13fc28186f70b0e033e2f681df02ca046205cc0190c9e006412a81df02210256020842d02c6078400c8095019e08cc04580b901ea184a05cc019012a033c12a823303c2022c47180af0c26059c04380b882cf08cc0f085e1104e185c3058615058206ac348883a819f006412a86cf01ea033c0be8231128a20cc2fd40cf83c2087c13d84cf019e12e205cc0b90a1e154439781658ffe204a0b1c1e10032025412a87830982044630c87d30db1033e20281b108621f4c30c40b986ea030204ac4750902199a03fc08d0095006600c808d00720c8c02587fb08c2076c0ee837b0b1215fc39384e90dee1eb441582990656019e00e87ed0a7e0aa2028c1c10ee5011e06d80a680330064020c64d0b4e180200cc25501a601040288455003219a412b8259008d0066028825508fe11f403f825704b2019c30b860d0c0e168c41d86150c1600643bb841f0bfd019e1ab809480a3010412a80d300a219a412b825903be011e16a80d30d361af42de804680a3121c12a827b03be01fc235825704b2014426784bb074a046407a842a80a3019c07583b303be17b404a860d0c0e168c30b860b00320b0429585ff0ba6014406382a2812b077c3e980b90d261ad42dc801880cf11ac0ef8095050e1e1c29a84450e0a141424585ed0812104405c85ff0ba618543e6806700c5025623580950afe1c1421e848a812b077c23084450a0a06fc05c86170c1618542ff85d3012902e60ef87d3040e1ba41ea86d2812b08041b5407f808209540ef86030fa6199203bc8c5094e206c3a140478b1215fc29d8705061a102c378874310ea206a00cc46b037e104424585990b2a14ec397828708c203ac222846b091616542a8859909f203cc18484f100ee060c023801880ef11ac0b3816500fe1be2020c04104aa01dc35880f50aae159c2b487050e5e09dc230407781a61af424082cf059a0b2c02f805d00b60c0417e83b3097e01dc12780950d3217bc05780eb010e0df4060850f09ce15442cb8422812b07841188827043e06c42028065055e05d4027886f06e214f203bc1bf082211042b8857300df1c1439788f108c1014604a88d68083078412a80d306da038407580f5022208bc05c821f03020954069836d01c203ac07a8111017203cc073820f02c6098c0cf80e101d603d4069832304f617b40f080b9045e087c2438827008205d4170804f00a218a400780d9027a205c067806f09f9014605c81e1045e087c0b9805080c702544254051845e07841d9818d08621f4c1c381850dc901060f0862f076612fc03281a7080a13ec101862b0012081c1ca831300a2018c1e58077068a01020b1c1e1045e087c2d285a10b6a05d40b982e1104e14c4027809506e104460f0825501a60444231848105aa0326064857e82230db40758111046217b2088c36d04fa03cc07581e104aa034c10f816302221a6c15e82d588c2201c3e9861a82230db407a80eb01c217b40f082550222046215ec5890afe13e4382830d118a0b9c16a41198d9a1f4c309411183c2209c10f817906460ecc25f81b1080a13ec004811102320034032839506260f2c1a282bc85ab0b54279841100310af615e86a485cf0dec22140b98902120c24286d10c6e17f405c816f072a156c04a857483031b4431b85fd02ea05cc41380b90aea0e5402b851c808f0dec17383268033060c0c08019008d069e202811680b301640d3830f0881110e209848e86db0db422482870f0e14d422180c8889306fc1b6c35706d9108e3ec871e86af0d5c22484228df3073426d874286db0db405384ff0a02140c38285370b0e0a1c230843d11e10db61b6807b045e078430a87cd0bfd0db6406836c8de30dec48d46e98fa618ca186c46906190db62f1836d0c6112ae25587ac8dcb17842ff88271042036402b883a8d8f035c02b804f0dc91b060f288268d7f0d942b246b98cb6024c351c12103e5196e48484d88cb3034c2ea432b86561134025464981d6139604384e50505179e158813907ca221422885e68c1f0bd425145e787ae1162038c937066200f6155894c803f0ac416382c500e200f4010801f1109174e2f082470bfd08be118822f0bc5157e12587d48a530d24493440d86d20c5a1b6c1e50272)))) (q (q (ReplayFast.packedGroup 6 0x77c03d84590bb6052c13f413d855e1b12095c13d0256162a16fc05308510b5601c82d50cca120411886db08a20f7c204868285ab0b540ec803908a211842c487270e3607b216ac03908c610242bc42bd8cf60abe00885da8557237443342a9891a1034245429b80221b1436d803908ea0e7423085890a76253c31989450d9a029435340ad80721ad434985b9010a03ac14284610b121224025878709d2011c0ec81a3115202b2142c0eb010a00e41d7848900961e1c2c4825f04ba076c39384e903e60c64056427d80721ad434985b904fa17e4075848904be0ebc37587870afe0dfc1b7870510e909f601c84d504b6199412a80110d8a0e4c05e83b70d6a1a4c1d786eb0afe1c143ce82e90fe2102c3198547104214a2135c82305060a1414042618562223a124c31d06821d02109c07d0775035e46282e7061a151203cc0b701ae1b1c029866c800f067c00d879b042612b41fc810b00f2001a067c3b3043e033c25f40cb8816233448c874310ea0a6a01ec2b3007902960e880a5068e092406583910dae1b8422b878f082a106c13040a58722150404c826b09821e94052427788ae0f74038426b868e0e4404d857504920c740f1854106620aac3a2826084930e441a3831f0dc2092426086d684930e441a3831f0dc224dc16f82d90a821bcc251842504921cfc04e4261801a002c14f82a30661093e00d88b88463120c277422f8dee1c14259420f84b607e2100c16f0b8507e6232845f0afa16242bf859b0a761c142568281086e1e720eec31d08ba078c19441d588be11842bf87050fe1074e116826a836308fc3e741ad918a123c1bb8544833305cc0e28198834f239c1f341a590ca216a0cbc1970c7600e403d811d0efe07ca0cfc261042206942564197906a18120b1c2d905be1092092c47b094504561a088a2822300e43d7846081bf052c09240cd8b0e15ac07a83bd01be155c2c484e900620442035c0f506f202ec375881f034603342c4857f0b0e13a4382856b00621f9438a83c10aae037c0358262819b02ec40f837901ea11842a485970ad610fc1e040bb8a6a14dc382872f0a921182013c09902c61f9c0ef8197013207ec43c809903be065c0fd802712020aac0ef8197013207ec18e8114804f02640ef819703f600b40fc823102c6009c15f82d90176033430a419782c6077c04c8197033e0f5c18e83370d0206b422e419f832e058c04c831d10e60cda0cbc2070c29058e18e8162831b077c425416387360e2c0ef818d0d02002c00682a10b1617dc0b1418d83be0e2c1cd8197022606342c587450be9065e04c818b0c160d0c482418b83be081c0c5418d88fa0fa2089c11307d10456223811482fb1e8c09781430541058e1c58382822711f444f40cd8132077c103870903f6033409b81270605043e08781130405036e0ef8205040502ae06d80aa805700ac09088ba827f0e2c2aa402f846a014c01781d502e6065208cc417032d040e09a8819054a256a052c34107660f241e68075020501be1a385e680cf151423488bc805718fc0154059863a0d041d988e9115e0b0c392402b83de01f432d40198682221a008c0d3005600443288039011a1a6c35e85bd02c50046069802b0c36034c01580190dba004402c86490bf9006601580d30c3600ac069869b0d7a16f400c86510072019c23040198056034c1ab85fd00220064123806f0c6d018e39c828280831574052402b805603ac00884e480570044015804100c613041d4808d0072004434586b10b6a04fa031c041023205f440e806282fb046402080d3005615040be823904e60794082417d82fa06160bb86e70afe060601c846082fb198407a8062823317b4020803901a600ac19e8539049a04643bf817682330234008861f037e1faa031c08d002223241414041808217b4069802b0a82092c0ef811903be081c384875700c5058e008813f8fd623240dd828301ce0fca015c02b00220c8c0208039011a01fc3f5846103b607742c4857f0e4e13a437b87ad10560cac14c81bf003a0fda033c01100cd022e1398202805700ac04580b98c320eac36c408b8bda091c04581df04f6174c103863111d618cc09c81d281170044037402b83be00ac275861911e607da033c5890afe14ec38280668057077c008806f0056081c00a81f68057004403781df064617fc30a8617027e0f4c015820103ed019e141828101ce019a037c1bf08220a0429a806f0a6d019e378830d10e90166125801983be081c39940118022034c00c86510172102401c84610b0a13d42bf86f70b121c9c04680d300221a6c35e85bd0096153c19584ab02fa058c172854b0bae09f402c40198022034c00c86dd00ce02e424d854103be022c30d40b98022034c0c08651011a00e4069801900221b742a086bd0b7a1184025854f03b20d940b18669094a03ac05c418180ce09ec008818103070edc266418183be004406980190dba150412a82d50b1213a421c85fd1296092c252417d81a6004435e85bd02f902e611c85fc80cf004406980670ca21af42de80b902fb03d40b140b98022034c03386510d7a16f405c80eb02c502e606980110da2023400c86dd0bfa14e40b2866880cf034c00880670da2095400c86dd0a82077c30d808b0fa6092c40383670bf9019e00880d300321b7405c85fd03be004406982550cee) (q (ReplayFast.packedGroup 6 0xb0400340ad885e001a052c3db000d024e0a8800681170fbc003408387e2001a040c3d9000d01661e98006803b0434045401988c2012c2c4857f0126020c393870502b900260408799104a1c02003c01d0d9a002432680390d2616e405286c5018219ec00c86d9015a130406486db0afa1624296859b0a761c9c00386d300b217e405286c500321b64060867b0192162429d801d0d9a0e4411c81e508f608840d587950c66250436f8255104d016600480c10cf6074c2ed4019814a1b1400e86cd001219342ed8125003a1b3400480590182083405286c50192193433d85890e4e1b4c3858665090e0062060c1ff00b102be2358916814b176c02c801103fe19ea02cc6170da6045c33280c10cf6029436c80090c9a02bc00e86cd0033176c13e86db00b204d41d980190586089408c860880b319ec004864d003a1b3436c85db04fa1b6c16a81e504e6016412980ce822f002432681d9015e007436685db024a04f2052c0c10cf602bc004864d003a1b3401c86930b7202b426080c90db615f42c4852d0b3614ec39380a5000f19940ec870b0df6096c23886df000d0296057801d0d9a0e4408b80a50c65045e23d80af018219ec06485890a76176c0bc81bf0dbe0a1c12a80eb03ca17e411c87290fea087c08b8202819300240c0864c815b007436680090c9a176c01c86d3015a17e4230829b0a7215f42c486650a5a166c29d87270192096c36f40c98c66002432685db00721a4c2dc81d90e161ef437d85f90e7e096c04f40c18182007436680c9039205243328229052a0a3c08082668293002432685db003a1b3406080c9039205242fc808502c9052607f8882819302bc004864d0bb6007436686330192049603d8085049217e2064c0090c9a012c06080090c9a112c0ec866504ca0494148822d01921b62092c0090c9a0764332801d0d9a09c438840c98012193401c80c8818302bc004864d0bb600743668039098e131436c86db08ca1b4c16a80c10bf2021409e81250c6603260648460824b002432681d90cca007436681c9024a1c441458510827b0024025864c824b002432681d90cca0994114828c818302bc369801d0d9a23a435340af801219342ed801d0d9a00e436280110cf602bc26384c508c21b6436d857f01221c142fc80ff123a1fc431940af8d8a02bc36c85db002219ec004864d011a00e4230804b0a9e07641b281250cc902be2ed80090c9a023401c86b50d2616e40cd401d803a176a04fc471000d007604f813d0d8a074400e83b70cf607ec267409f803a02bc0fa809f0db102be09e86c503a200741b280090c9a00e4230804b013e16240ec86d90a26199424e8493073a05242fc80af01da0302107c26503ca087a0ffc2090c2d07d6004864d010a02340fa41fb873a07fc2fc41d183f617e40e8867b03ff00240e9c0ad0c99074600e81d10db204f4362839907122504004864d03f617e4042804b03ae0764332822d03a609943fa413d83f604f42fc41fb83a21b6400e83650012193401c839d0cbe1b120fac6c5073a17e20e8c0090c9a00741b28039013e19ec07a846107da02543c386eb0afe06ec38288bf0199027e004864d116e1b1400e83650072233c23085f90afe1c143b2848f0cca1024208809f0c6507361268728803b0074369419984b2095c13c8764803b007436282250d4d062e1218842803b176c008867b001219340468039027a17e4230857f0e0a1bdc2c48727116e00740bb87ad06561b640c58665023a0a9c3ca878d0b06106c4a0401d81260cac00e81f28317002432686b50d2616e41228241086a1b64319815d8cb6035a09ec375001215943264125845a0492095c4690399038e0f3845c81bf00e407a8216814b0884369409f82de09041cd838b0b1625040298198811700e418d407781121a8a037c09b03fd004e4018294801301bc362801300122144470823f0bf21b641be807704da1bac36d4077802600240ef820503f6043c2c581370c2d0026009820500121994132852f0052043c2c5400980f6176c03786c50026002407180770f9e08fc36c837d0a0a08bc222855280ef0024014858a801301bc00982050012027c11e808a80df01bc1a186a680df01dc037809b0b16004c102808b8eae185a03bc06f0136162c18e81df03ea01dc45186d307ae219c22e82f706aa0ffc4a040778da60ac4353406f802608140ef81fb11a21b4a009c67b027a01bc0ef80270026185c10388eb04fe07dc0fd809b0b16052c032808b02ba00ec06f8250802701bc25480130d9a0294161801880df19ec09e80130d9a077c03b809b0b16185c10381270296057403786d280ef176c00986cd00ee074436c40778cf61b6c40386b50d2616e41d785890afe083c29d87050cca0b942fc80eb0dd61e1c14188cd0f3a0ba40d1825f00ee18cc09587e2802719ec1db818b08be004c36285db057a1b6423080bb041e17e433282e585fe185a15ec6170cf6062c1db845f00261b140ef82070abe17e4172809b0b16049c1d382bc85cb077c1db845f00261b14103855f0bf21cc415ec665055f096c0d2418b83161b6a031c3a504aa018a0c5c617057a1b1401385f90cf6062c36c85db017701ac05d885a84ff049c09b858a8317081c33d82bd0d8a009c2fc80f103be19d423a88df04fe23b40fd818b08ba049c152427f840e) (ReplayFast.packedGroup 6 0x178c1c6839f0c5611842bf86f70b860234291832d023a0a9c4838630865f1afc3164311873a0ca216bc51f0c610b260d98202857f08243bc88030fe5082e1058362833f076412d847108be15f42c4852d0b3614ec03984af033e01a205fc5890e4e14ec2be852d109e0afc05f870a857f11c412d885c8423011c0fa4201803611820e3c24d052e11e43d38311057e0b9416f413b838e07ca094c1290ec1035e2c4857f0e4e1c1410880d68263171c2df82010261046e09d87b2819f026c16b401384120a34009832e814b033c052808280df1b8c10385df05920044364806f04f609c404d800702361b5a164c2c90cfd0bae3bc880b00c90b2610381570dad01be3ab86e300de15d2108c4350d71068614b849e82030b2417582c6803707642be85890a5a14ec393821105020a0c37d870b0426068408583170036136207ec0fd00c9004e3bc810100250cbe401828e86570b0419f40cb84be032a193c2c109750c86036806486370c7c17a86e084fb077c22e401f863a007a02dc05b04f9006602d80188553016c154428580b60a12135c05b04d5002602d800882f7016c0bd411580b604520ccc05b033106b602d81ac81af016c06b40cb80b6032a18cc05b11650c2602d8308862f016c2eb406980b601a2074c05b01d101ce02d8072862b016c3cc40f980b603e2189c05b11790bf602d88b885f7016c3a142d580b6151a167c05b09c10b3602d82fa8597016c27b406180b60182162c05b0a890a8602d84dc84c7016c34641f580b6098a0cdc2a10335074e04981d28337066c0fa847908ee11440068902854307d4150813b02520b5a150c2a10c0215040fa811d0272184423d860303b21704046875f075d0a860fa812f03361144481419b88ea11e423b841b092e1254006800b0542066a0fac47908ee11440fa800d0016256a0fac41b0f8904e609c847708f22544228874b07bd072e3398197801a002c007413988ee11e44a8845308a20f7c1f287a1083612540e58139066e1eac007819703ea027605e809c83eb11dc23c895103d60b1423b847912a2114c491833708a20b2c2f4841b03ea0f9c014857a859711dc23c895108a209141ef84910eb10b1623c847708a20f7c1f2841b083a0a260068958849f0d641ad420b86be0d8422e41898b860044310417d85aa0404127415b81820b74162405b80b61a7a0abc1df0272082c0ff80930512056a02dc60d00b61ab42e8801102be19c2033c05902720f8202fc31d111901760a6817d0562045c16382c50272050c0c4405b859e0b34165805f00ba016c34f860d02ae016403342f980b21e3a00fc0c1003d083617e807505f1077610681dc86230a5c2514253840a094a0cfc471033d0c3e13d891c802708240094071829a01c2186c3b70991041e1db8106860b0edc1d14301876e133a127c3d1049d0bfe1e7824e85fb0f3412742f98792093a080c101049d0bd61c2824e85e30f0c12742e78682093a172c3c7049d0b761a2824e85b70f1412742d5862a093a161c3b1049d0b061d9824e857b0e3c12742b98622093a152c393049d03f607e824e85370e5c12742978722093a14ac4c1049d0a46262824e81ff03fc127428d898e093a0a6c347049d02ae20d814c80cf045c3d0806680e3114c23b847900e1020e060808280cf04a429e4035807211842c4853b12420da41bb80f50b0e15ac2ab84e9006215fc382878707da1f040338875011213b401a80aa83a310640e840b7816e1cf2145c16f11f60ca213fc09708a61d4c1cd892a84fb118437585890afe0da41bb853b0e0a1d3c2534279826a0522139c20904ca07940fd427183be2242133c0c90de9094e04981ff11aa1de2127c5930c2509260758766803300e400c422585622214197833680e30bd403841f5883604a443340e3814a038a0e3c07b0f4d06f611c87288373106411b860e831b10540e341879012080a08ac039022a06f4237417b8afe1c14235848b0eca05ec1a78316822b076401c84610b121c9c0f6811f0a76012c422824f04ae06e4140411385720be200fc343067d003e2d88007800e17340078112800f003c2ba80070a85003e00783ae800f004434481150b1a0a8c16b82db0542077c00381f50686007a08ac11500721184007857f0e0a1d941124115807211842c4872700221a241b2800f060601ec3858224822715d413d811308ea0632007c27b001e044c0c380110d1216242748114830f004434485890a760a8c15282d705b60b74491818705e2197208ac30300f61a7441b857a801f17342c484e900221a2414f86eb06ca045418187d7001d090e4078302844b15d416e82d705b6197415182a512a9044e2c684870b5e00443448113044a059432b42258b1a16bc15182a50a7a14c414b8225050a25542ba4225890e16bc0088689053e0b743b48225022a003a112c0390b5e004434484610b1213a424387c102270b7403d80850ed20c0a003c113000d05f60be8006841b12d400341ff8fa6001a0fdc7d1000d07d62fb800683a71cb400340238046001a0e8c321000d07264578006818f031c003419b9266001a0c0c935000d057e0af800682bb1e240034155860a001a0a8c771000d05363bb800682931ff4003413d8d22001a092c59d000d04661f18006822f1e8c003410d8f62001a067c14d000d03260aa80068183))) (q (q (ReplayFast.packedGroup 6 0x6a60d781a902250a6e14d867882db0bcc17b8330802705b400941798c86004a0b1c17902c500ee0bc803a835b06b400940c38186004a16dc4070025071e0e3801285170a2c00941d183a2004a0dcc1b9002502de05b8012839b073400942ab900a004a144c1790511046608c801285530b7c009407980f2004a090c121002500be01780128387070c00941038206004a143c6c7002509e644a801284c724b4009417f82fe004a128c73f002505be0b78012809b0134009424d8a66004a111c223002507160e280128143028400942479042004a120c2e10025013e027801282d705ac009417382e6004a11dc179084d08de20c8012846b105c009418f831e004a110c1790849014e029801283f70934009414582f2051202bc057002507e620f801283d31084009419d833a004a0e7c17904a106f620e80128327064c00941b5846e004a099c133002505060a08012833f0904009417b846a004a0b8c2470025059e11d801282cb0a4416082dd018222040b340258826196c012412187ba05c208fc03903b2047a02ac09700aa07a208fc461022205940bd811f0242137a0cac30f0025062e0fd801282db066c2f5413182da004a089c195002503de00982a5051503be155801281d30d2c1df40e580121722065c18b0025008e15f802280d3173c0af85c0801300242ee82790bb100261d7857f0e0a162429d857d0b361194004845f0b3e172c0a3856d0e9e1e74131837708be0a0414380f707720c641fa88f480b70ebc072857f0e0a162429d846508be016c15480e9050d002600485dd075e15fc38285890a7615f42cd819f0026119432c845f0b3e15b43ce83650812039406585bf00d2095412d85c7026208d40da816f00ae16c406c882d05b6044a034c45f00d212ba072c25d03f1032e2e5859f001217741d7857f0e0a162429d80e501960a0a072c0090bba119422f856d06de0ebc2bf87050f3a0ba42be859b0b3e172c07280ef059e10ec17d419f801207542ee40bf829a1b82004c00903361762033c0bf033d002632c82970bb2019c2e283af039e00240098221035a0baa004c3af0b121c9c29d865908be167c2e586df042e097412d85c7037a16fc0048315023e1c02162c05904f9019e2ec8067039f073c32c82970bb209ec20a841b03960b142e742ed863e09f2175c5bf017e171a0e7c6590646073a16bc843002509e62e086590336072618e81c883e309e4009406780ce170209ec67f0ca2037c2ef4101852e129201ec1f1075e1944320801f0f020d0c1da813d018e191401e858d05da24ec08042c9812e15da118c14d04620fa2163c4110e1d0b1618f86e0825b04b4009429b802217620ccc03908d60a740cc41fb83361d4209ac1350025008e01181fa830f074c0498023030d0a3e22f825b0dd60fb41b2812484a70fac0094181812606020f8c1f10c8d08a61148012845b23dc2f2420385de004a0f8c0110b8907b63de8662839f0b9c2ea41ad83360a6c4a741a7835a122c32d844b024207b20a7c477029d06260f2872a82fb11ec0cd866282cf0b74160832702fa1dd20b0c2b301360cd20a3c46906d215b2092c31d05ce0cca087c14d0635027e23584610afe069c38287228077016421383e6804b119c23482c48027004c0c482090bfd00860cd84a28027189c0b38013013e00ec0c4810f0a9a240401085c302be009416b80c1023a18740a3808d03e20b1c31a833b020b066c0924025813e04740eb81df02221872009c16705ba0624009863705220b0419384bd02fa115416480648027027c087854d004a00a401d83230312004c1468635020a073c30e832d0122178c0b080d8839f027c082810f0a9a00a44288188820b041416b861c8027117c01d8189002618d423281cf020a1acc1be856c839f062414788030bfd004e0c481cf002617fa0e7c189047e041430e416783120afc2ff409f8312027c082861d03be094c2ff409f8312080c136863704ca187c12a809f0f9e187204fc45f013e1182082c189007200ec230857f0dee0414025844b03b2187c116822b0c6a16442f14105820a00ea0b0c03b007211842c484e901c2059c2e14105811a170a01dc5ff0312041430e81df040a0bac082861d0312189c10281cf007601240b041058072041410184610c6e062412a82650c3e027e2c487270afa166c29681d90072188c2d286fb013e1c2a15fc093057d080e0c485ff012618c4104802304050416316818904da17fc0828455068104160c485c304da041430f81d9068a18d42b785e3010a012a1a2c1d9031208243dd846b0682153401c804b0ada18c403d836511a50d060c4820903f504160c4826d0b86079438981050bc618d44678291064d0416261822d0209069e2bf87050b121c9c37d870b0eca047403d8365034d0cfe17388a2831306243184231807a0af41984189831218b418e8230865f120c20a81bc84630624316832f0bfe0cfc2288231012605741f2433f831218b40e485fe806f025c01b433d87ae251a197c32f031218b2197c5c3067a0cbc30f81d900721184025858900f6021439385e30df60e7408e8631044a189a19ec32f0c3e076401c863508d6189c088811d009615b403d8365044a18c2197c6270c420624316861d0bfe0cbc00a8270865f170c04d80a5000d0cb630e862d0a4a18d41b28039065e) (ReplayFast.packedGroup 6 0x5ec0b7824703ca01ec49282df050e015c2e680d9020e09fc03a806d005e087a00dc02300c217b401c85b70d1e006c07a83af00e61e1c2bf8663036e1c140bd806702de1b543ce8615081209e42bb401b80c217b4008802d054a185400d866302f605bc2bb80530552010c07e40a5802200b423a8002811f1fc40df873a80f300b418e80a480cf0044016847b00050186075808502e90026075808500721e1c04a8461050a122402581bb0b1207642748210800b06243314003800a00241c4880100ce06f401c84610b121c9c0018061052a17b40dc81ec80072004002808f00120e24033803908c2162429d82830b0e15ac27487270f0e06ec2be81bd012a16dc34784a90692121c3e08089010a17b40fd80790cc6211437d8003059e11cc2b1816901d1023e07a80eb00c217b2002c02300120e244008067037a09ec34785b7000a060c142801b0d6e03743314005804600241c4880100ce06f418f82d9000a023c07182c8800b06f42db868f0009019e0e6826300cd002605f80c30012065c0f4880100cf17b40808067023e008a004c0c3017e17b408d80230012047e25886550b520a1208dc237017e17b40338801020300e40428848818706d40618197046e0404101827b03a2060a061c399018502fe0e6817f017d023e047814d025101e60b7893f00f1013614a8022805f05bc08185cd04fe014c09f81730436086435d804d005d04460298113005e04c41904103812e1732060c2dd005902a60bd85ec814b0304195402d8d861a8402c8611023602943444005850a17b2000c005000216b401c8461012a162439384e9005a17b4075808509121e1c10b81f3008e068c0918519059500b601c84610afe1c1434780110d0e00b4208848b0c0e01ae23181c8805b0044343806b007211842be80a90caa0b9c01640a9807211ac0ec829c80d70044343868f00720fb403585ed08c215f42bf8705012a037c30380a90caa05bc08140a985a616b40ec819880fb0a940b7817b005a120400782a905ca0bc425d406189520a54128401788d200e403084610afe1c1424584090822005c0f8807c802f00440288469007215b4230857d002e044404485890e4e14ec1a6809505a20a0414181bb01ce0c5c17e88bb0c7e1dba00bc2d108d200e4230857f0e0a122c20885890e4e084c274804b03e620ac0ed83f7002e02a2088c0c50b6501f612a805108d200e4230857f0e0a122c20885890e4e15b41b2807d0bda09ec02d82e7018a0a2c497407d88d200e41b7856c80c301441a4827b035e1854352809301060c74040823080a300e40a3401d827a044405e846b007216dc347801d00a2000c2be846080a30764044804a803b16dc347811e8007095c12c800307ee048c03e85170a36018418b8050800714b412b825903b2000c085801d042904460ec8110803b004426b80b30a12142c28382cd0612070400e8694827b11ac01c85b70d1e080200dc5b70d1e008c00d83ae82570f5c0978760814307140504125871a17b2015c727005503e61c585ec81ef03140f740ed856a094a062c07b010a02c61638124815f0b0401140998b0617b2043c087010a191a02dc60500221842022c29b0cdd010e09981c2808302642f640278c3217040138041003e08140ef8605002202ec30887190bd9010600a80230b46181c02d80b0804f186405885c1002202ec013401f8c16010c302823f0c32059c1138603015e163c2cd80450082184418e8161003e0e942b082670192008c06d845f0fdd02c61028604808b010430883430c15010e30580450c0608cc30c80430082170405d80b10c21011602280410c22182c058c05d0c29011602180b1008a1862058c6150162008c23a80410c220c7407c80070c160c7413040b1855e010a022c0bb0b81010e2f6823d0c0a0c2c12586190082184404c804300460a3c2e040438082009e30880270bd9010607b8605047e059c11e82270c3217b430185c1027a182c0b2813d0952021c235837d01da0e84117812b0e6e166427f8513016203141d68043008a010209ec87d004503de00885c0805b0a940b7817b01ee0ca4151809700a60aa419c80fd005a06a2017c097005d02fe11b819680df067c2f640238bbe01bc328813d0cfe008c36e80bf00721a6c07a83ed08c202543c381470afe068c38280cd081600d209ec0230dba02fc30d85df00de194401c869b0b7a0c3423088cf028e16242bf85ed0e4e1c143ac8213033e10440d340238dae177c05f861b00de194401c84610b121c9c27480230bda02143de866904e61f0433f402380de186c35580bf004604f40b541c7841209f2094c1c7011d02fe355861b0dae02fc09480230cfd04a62f685df0dae01bc32880110d92045c08e85f1026902fe30d85df0dae0b5c33f80110d920a9440c80bf08ae04a415142d78dae186c011c20900450b1e15285ec835b076423582c6831707ec0cd839d05ad05ae0fd818b030606b20a9c15302d6113a07fc0ff0bd901be037861a85d7071414941e3857a0cfa07cc1e3122100961098077004900ae07c802b0541019e14a81a08037019c238825b0035001e04d800711dd09f60118180836301640cd81b1122609f2077c12d01dd00960d388c50cb6009418942e1854a049216fc24702f6209c0cb42dd8022200214dc5cf00221a820d7c29b0d85)) (q (ReplayFast.packedGroup 6 0x22044c3e70011020e156800881030ac4004406b803e019e3e7805d81a2002201ec64f00fa002431d803d0afe1c1402e8411091601ac300405d80ce017432040678c76171405d80670c8101f603d8600801f0184021800e80cf002415882f9022e05e4096831f01f2019c19b407b838e0022039c00900b2004417c401b8086006c17a831f041501c605d866e80830024293804080db002402c81e1006a1caa02ec009021e0be402e81788083010404a874680cf01041164007800e16ba008c1550022020c0d9807280930224024405f8102017c045404f86ba013a02dc0ff00de0a4a02bc03700be019a026c0ff00c201bc02882ea809302a402b80648067016c2e040098c2a00240af86a4801319e4004864b00021762008c3fd07f60552007c01b0161002600786790d4a185415f8008801f09ec0d7800f00221f84352401180921764019807b01d6029c280853705c5003e00882f5057a0fa42ec800f009a02cc031c31d01021172026c011052e203c36a4011809203c430a85d9001e02ec36a807107120e641f4854106ca0c7422e83dd0806001c384849d0021012630a827b009a09c409b81270aed00ce13d8615009200cc04a804d03fa003c2ec40338c2a0124031820704e201ec00385d9029603ac155815900661eec12a80a30dfe1f2a031c27b035d015e01a805700f9013602081ae804702bc036400f83be003a008c06700c6008a007c001001e02d42908600801f07940008639016a00f42c4853b002200b422d8455037e251414080b7052e079c12a825b001e013404780670342234c1fd8625044102de0008249007902d6000858103ca0004327803d0afe1c14008802d0c7211ac2468365016a1f9404783070566190205ac011005a116c000864f007a15fc382863908d612341b282e7126d01f6098821e80e301c4325827b00020392038c6a50daa001430a8071040e02d4119807d034a096c33140b58eae001c43f800e80e300140388297029a077202ac05500c902ce021803707d102c6028806c812f0104058404f809e025a056c20d00c9029605e81ce813f02f4182409781aa17b204ac1710bd9013e02785ec811f025c2f6408981f617b2042c22b0bd901f612585ec80f309142f64077847a17b203ac4a9099501ce2548432804712dc011406d8976008a033c4b900450186148802280bf02b4011405784ea008a02ac26f0045014e134802280a309b401140478986008a021c47f004500de23e8022806b120401140318072027a017c12d02a500ae02c87f8803b08240ab40178336032a004c1df03fd0016069802c8007033c3124001802e002401c84610b121c9c29d8001002200b400284890dbe0a0c2f6800301c20a9400e866703b203da00ec16f02f6040c1548302802f0024008802d018a0044002803908c2162412a801d01d6005c015802d02721c9c38581c90c0500ae01681390bda08e419781ab0d82065a00bc03908c21624393801700ee0024008802d003a03ac2f680010b761a5c08a86670056040c170402b8212000434b85bb007211842c48727042614ec04a8005002200b426c826b067a008a00bc009002200b400e80eb0bda0a9407082550002001400180170cce05bc0bd8103055202d41114017800a000400185bb00120044016801d01ce00e423085890e4e02543858257002d007600080050072085c00186190072085c015800500061e1c0dd84610b1213a401880090e4e02540008011005a0074017870b002f022400b402f8002001401c821700061a5c230858909d200c412a8011005a199c0178023050a17b41118241057600da017c039042e00ac3c381bb08c216242748031012a12a40fa402b800a000c12a8009007211842c484e900020044016825904be011c3338023010a01f42f6401d8072085c002813500060004008802d08a21d8435440178d2e0a8431f80f68007004401681390005002601c84610b1213a43e0803908c2162429d86af04aa03d406f85870ad600040028011005a09ec03d80850bda00bc0c583010c3204d40048365044a1aa2004c3bd074a1aa44458760800300e400084610b1215fc29d84e90e0a002407a83ed00a2207c01881a3012a102c28a8319006a0332004c009002200b401c84610b121c9c2bf87050002005c07b840b08961e5c245840f05a9002601c84610b1213a400080851056002200dc2c30045001600d80df002200b4173801b003a1a3c2db80610bda004401680050daa1a940158079004500ae23687f1011e097412f859901e600aa002c31d054a198c0be8239062212940b6816300be09dc002401d8d1e16dc08a801b80c217b40088039003602942db868f0daa0074230857d0b1215fc296853b0e4e1c1410980430cc611ac0ec88450e161bec3b286ef01120fdc174810b042a0d3c1c080b30a1a1562021c011005a0a940bd816f008615da00ec01b014a01842f68011005a00e407a846107da1e1c2c48255036e13a43e0807b003a198c0b780570aee014c099861480a7014c0bd8113033a10041f4811100a9007600d80a50daa0144030801d0bd9015e23f838b02f605bc05b813f116a15da021c2a901fa09d403e402f804617b4008802d007209ec07a83af0f0e16240db853b09d20a0c4278255005e0e740fd806703061bb2017c5ed002200b413d86670f82) (ReplayFast.packedGroup 6 0x8003000a03d400440058002001c0228001000a001e03d860b001a000c03d8059015600440038051008e015c009800f0015004e00180d5000e011c058805100ae003405580011002021c0098375008200e42f940138002016432384d30096075c12740118156000402c80ef0026005c06780ed003a222406f400d80f6182c001807900f601640558011000e011c06c8021024a002e006800b0029001e00380c90195001e001807b0022016400a80a7000d00560a2829f0165004607780cf005e0312001c003002200540008009801200ca00ac0150012014406d80c9003e158405787ce802b002430c8009000221f430840118002000c004803300ee019a004c0930196006a003c0090115000e0008003008a000c0008005818200c2001c0b9000601f400380290009001e0af8005864a009a001c0050002000c0148023000e013400c8610800f008c01c800108c215fc37b8299002a001c00888b70b3d0056011803908c215fc382802900760dcc3b28014804700a43004003800a01440af80370056003c03080570c021494001801980320764301806100a200d4011400381fe0184001802505fe0ae441d402b82be00041b98041007211842bf86f70e0a0a643b280150b46001a00ac60304f6079402480a0800b00040028015005600b433e80910c7500ae00a802b00521864014803b0122180201dc0010d4100ae00a803f02be00ac048802680570004323837d043a102401540158002001400a866f00020014018c6050126032a00ac01501fe00ec01e804f0d5200c402181d5032900c6232845f00020ebc2be859b00621842027c45f0c9e11941d7857d0b3600c4300403d800209cc308804f0c3203fc00080050079013e1398600807700540af803b004e0104021c5c1030a180a020c15f0c0100ee01b803b007f057c30c403b81fe0004002803b007b0754050403b8132021413281e500561fd432280830572056a01bc15f004d00a6049803f041200dc032401588be11842c48727002a00ec01440318412038200ac01504e600c4014c00100521a8201dc4d10c9e17740bb8666806f02ec46a403189a21862015c0590f02031c2c680a7011500a600a815f0c3200040af84d10c21004e1468012804f0004308402580de03fc030804f038a015402d401980fe172c2cf8018803b0d4c04f401588be000401684610afe1bdc060867d0cd616ac31d860508ca035c0c8840901d60a9c44b808d01c9004634385b3000e191a004c0590021001e06b801d0ba9000e030805304520baa000c0031002001c000800901aa03dc30240098006035407b8041012a182c0138003008e014402b8025000e07ac06a80f701020334144889b0f4e01e4014809c800f0024001c0070b96000c31e80010cd601ec30340038006006c3054007800e00ac01885c10bba009c06980f7006a005401d85c6806300ac03480310b8100ae0038027000200ac01b867d0c0a034c07b8035002a194c01dc11d035900de015800703d6009c028807b006e003c0308057017e078c144803a806f01ec01580070c32168c00e402b800e000401586050063009c02c809301ee03c402f804300b900ae003807b004e00ac3058081019a039c07980370062173201bc193031e02d40518037008600d432e4037841e02da015c0dd0d520164074803908c21624393802b007a117401b8043006a02fc06187910cad00f618f82a3017a032407381210019009e01e806300d6035407b83af0b121c9c013860a80d700f4004c0d501ee180406a831d0011018e06a80f701de010606e860a807b01cc2e7800700e60004337807300f6182a017c0e7120100ae44481e5011202dc08e86fa804f07ac04080cd0156034408e813b051100960238012803b00e4230857f0e0a162439381470049005602c80c501660fec047823a800f00f400e80b9005e001c02c81df004e005401b872a802b005400680bf03c5006e10380e2802b016402182ec800f00bc00185cf000e077c02c8015004e006c02080af054600240158037057a072a003c09b000d010604b81df03fa01b4052402b80120cdc01b80be804f000c013401583be016400a80410056006c02e803700c5017605f81cb01460222017c05d03aa032405480e500ea077c02c8041017a00bc090802b001a0bd412782e7015901760ea846500b20ebc2bf870500ba1c8c074405d800e090a015c0710007037406680f900560054151800900060ffc11d402783be009c071805d003e07da013c207004d007601e801d00d50026162800881db03b400440f98256002207bc1c9001103d60d88008805f00bc00440f382820022078c135001103be0de80088027004c00440eb82320022074c2db0011039e0968008802f005c00440e383020022015c02b001103860c3800880430084004403b8076002206fc1050011037617c800881b3053c00440318062002206ac19b0011034e0e9800881a3063400440ab8156002200ec01d0011016602c8008819f054400440cd822e0022065c10d001103160a48008818703bc00440bf92a2002205ec24d001102ee0ae8008816f22b400440b5846a0022059c3e5001102be0a18008815304bc00440a7856a0022051c1f90011025620d8008811f0adc004408b87be)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2368828 : (runProg 6 (evenMask 217) (s2368828,get4 s2368828 0) p2368828).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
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
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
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
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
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
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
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
  intro h28 h30 h44 h52 h56 h58 h60 h64 h75 h91 h107 h122
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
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
  have u116 := (R u52 Z2647 52)
  have u51 := (R u60 (R u56 (R u52 Z2652 52) 56) 60)
  have u50 := (R u60 (R u56 (R u52 Z2658 52) 56) 60)
  have u36 := (R u60 (R u56 (R u52 Z2664 52) 56) 60)
  have u20 := (R u60 (R u56 (R u52 Z2665 52) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u121 (R u107 (R u91 Z3041 91) 107) 121)
  have u124 := (R u60 Z3052 60)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have good : Claims4 f s2368828 := ⟨⟨⟨⟨⟨(R u1 Z7 1),(R u91 (R u75 Z1375 75) 91),(R u101 Z2736 101),(R Z3981 u20 20)⟩,⟨Z446,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3144 121),(R Z4080 u36 36)⟩,⟨Z804,(R u37 (R u7 Z1974 7) 37),Z3434,Z804⟩,⟨(R Z1098 u30 30),Z2351,Z3860,(R Z1098 u30 30)⟩⟩,⟨⟨(R u65 Z64 65),Z1496,Z2799,Z4002⟩,⟨(R (R Z490 u73 73) u76 76),(R u101 (R u65 Z1698 65) 101),(R Z3206 u122 122),(R Z4105 u36 36)⟩,⟨Z881,(R u121 (R u107 Z2102 107) 121),Z3534,Z881⟩,⟨(R u7 Z1132 7),Z2376,Z3897,(R u7 Z1132 7)⟩⟩,⟨⟨(R (R Z191 u67 67) u76 76),Z1540,(R (R u56 Z2883 56) u64 64),(R Z4022 u36 36)⟩,⟨(R Z675 u30 30),(R u107 Z1799 107),Z3293,Z4133⟩,⟨Z909,(R u107 Z2250 107),Z3661,Z909⟩,⟨(R u56 Z1202 56),(R (R Z2461 u44 44) u64 64),(R (R Z3940 u20 20) u76 76),(R u56 Z1202 56)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1568,(R (R u60 (R (R (R Z3075 u28 28) u44 44) u58 58) 60) u64 64),Z4058⟩,⟨Z758,(R u101 (R Z1904 u69 69) 101),Z3328,Z758⟩,⟨(R Z1022 u116 116),(R u101 Z2322 101),Z3756,(R Z1022 u116 116)⟩,⟨(R u121 Z1268 121),(R (R Z2589 u116 116) u122 122),(R Z3960 u20 20),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u91 Z1425 91),Z2753,(R Z3986 u20 20)⟩,⟨Z454,Z1634,(R (R Z3179 u58 58) u64 64),Z4086⟩,⟨Z811,Z2011,Z3445,Z811⟩,⟨Z1103,Z2361,Z3864,Z1103⟩⟩,⟨⟨(R u65 Z69 65),Z1528,Z2806,Z4006⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R (R Z1735 u36 36) u50 50),Z3211,(R Z4112 u36 36)⟩,⟨Z894,(R (R Z2140 u44 44) u58 58),Z3569,Z894⟩,⟨(R u71 Z1163 71),Z2392,Z3907,(R u71 Z1163 71)⟩⟩,⟨⟨(R Z270 u5 5),Z1544,(R u57 Z2924 57),Z4027⟩,⟨Z685,(R Z1869 u116 116),(R (R Z3311 u120 120) u124 124),Z4139⟩,⟨Z916,Z2276,Z3670,Z916⟩,⟨Z1219,Z2482,(R Z3945 u76 76),Z1219⟩⟩,⟨⟨(R u7 Z342 7),Z1583,(R u57 Z3111 57),Z4064⟩,⟨Z768,(R u37 Z1913 37),Z3339,Z768⟩,⟨(R Z1046 u5 5),Z2332,Z3760,(R Z1046 u5 5)⟩,⟨(R u121 Z1279 121),(R (R Z2593 u116 116) u122 122),Z3965,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨Z35,(R Z1469 u30 30),(R u56 Z2768 56),(R Z3990 u20 20)⟩,⟨Z459,Z1655,Z3186,(R Z4092 u50 50)⟩,⟨(R u65 Z843 65),Z2048,Z3456,(R u65 Z843 65)⟩,⟨Z1112,Z2367,Z3874,Z1112⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1532,(R Z2855 u120 120),(R Z4011 u50 50)⟩,⟨Z602,Z1752,(R Z3235 u64 64),Z4118⟩,⟨Z901,(R Z2164 u122 122),Z3613,Z901⟩,⟨(R u71 Z1171 71),Z2411,Z3918,(R u71 Z1171 71)⟩⟩,⟨⟨Z288,Z1550,(R u121 Z2939 121),Z4033⟩,⟨Z700,(R u37 Z1882 37),Z3317,Z4152⟩,⟨(R u91 Z952 91),(R u101 Z2304 101),Z3710,(R u91 Z952 91)⟩,⟨(R Z1230 u120 120),Z2486,(R Z3949 u76 76),(R Z1230 u120 120)⟩⟩,⟨⟨(R u71 Z367 71),(R u91 Z1590 91),(R u57 Z3118 57),Z4068⟩,⟨Z774,(R u101 Z1936 101),Z3373,Z774⟩,⟨Z1056,Z2340,Z3827,Z1056⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z2644 u116 116) u123 123),Z3970,(R (R Z1312 u28 28) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1487,Z2788,(R Z3997 u20 20)⟩,⟨Z485,(R u37 (R u1 Z1666 1) 37),Z3198,Z4100⟩,⟨(R u65 Z856 65),(R u57 Z2074 57),Z3489,(R u65 Z856 65)⟩,⟨Z1126,Z2372,Z3879,Z1126⟩⟩,⟨⟨Z183,Z1536,(R u56 (R u52 Z2866 52) 56),Z4018⟩,⟨(R (R (R Z647 u69 69) u73 73) u79 79),Z1756,(R Z3259 u123 123),Z4128⟩,⟨Z905,(R Z2169 u122 122),Z3618,Z905⟩,⟨Z1184,Z2439,(R Z3929 u51 51),Z1184⟩⟩,⟨⟨(R u7 Z305 7),Z1556,(R u121 Z2943 121),(R Z4053 u36 36)⟩,⟨Z704,(R u101 Z1891 101),Z3322,(R Z4160 u51 51)⟩,⟨Z1017,(R u101 Z2313 101),Z3749,Z1017⟩,⟨(R u57 Z1242 57),(R u121 Z2525 121),(R (R Z3954 u50 50) u76 76),(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z1603 u79 79),(R u121 Z3137 121),(R Z4073 u50 50)⟩,⟨Z780,Z1957,Z3385,Z780⟩,⟨Z1076,Z2345,Z3833,Z1076⟩,⟨(R Z1337 u122 122),(R u37 Z2716 37),(R Z3975 u51 51),(R Z1337 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R u91 Z1389 91) u123 123),(R u101 Z2738 101),(R Z3983 u20 20)⟩,⟨Z450,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 Z3149 121),Z4082⟩,⟨(R (R Z805 u76 76) u79 79),(R u101 (R u71 Z1997 71) 101),Z3437,(R (R Z805 u76 76) u79 79)⟩,⟨(R Z1100 u30 30),Z2353,Z3861,(R Z1100 u30 30)⟩⟩,⟨⟨(R u65 Z65 65),Z1497,(R Z2800 u120 120),Z4003⟩,⟨(R (R Z567 u11 11) u28 28),(R u101 (R u65 Z1703 65) 101),(R Z3207 u122 122),(R Z4107 u36 36)⟩,⟨(R (R Z887 u20 20) u50 50),Z2117,Z3564,(R (R Z887 u20 20) u50 50)⟩,⟨(R u7 Z1137 7),Z2377,(R Z3899 u20 20),(R u7 Z1137 7)⟩⟩,⟨⟨Z261,Z1541,(R u57 Z2919 57),Z4023⟩,⟨(R Z676 u30 30),(R Z1814 u67 67),Z3294,(R Z4134 u50 50)⟩,⟨Z910,(R u107 Z2251 107),Z3663,Z910⟩,⟨Z1209,Z2468,(R Z3941 u76 76),Z1209⟩⟩,⟨⟨(R u71 Z321 71),(R Z1579 u27 27),Z3105,(R Z4059 u50 50)⟩,⟨Z759,(R u37 Z1909 37),Z3331,Z759⟩,⟨Z1023,Z2325,Z3757,Z1023⟩,⟨(R u121 Z1270 121),(R Z2590 u116 116),Z3961,(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1431,(R u56 Z2755 56),(R (R Z3987 u20 20) u36 36)⟩,⟨Z455,Z1648,(R (R (R Z3180 u30 30) u58 58) u64 64),Z4089⟩,⟨(R u1 Z817 1),(R u56 Z2025 56),Z3446,(R u1 Z817 1)⟩,⟨Z1107,Z2362,Z3866,Z1107⟩⟩,⟨⟨(R u65 Z70 65),Z1529,(R u56 Z2808 56),Z4007⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),Z1749,(R Z3232 u64 64),(R Z4113 u36 36)⟩,⟨Z895,(R (R Z2141 u44 44) u58 58),Z3570,Z895⟩,⟨(R u71 Z1165 71),(R Z2404 u43 43),Z3909,(R u71 Z1165 71)⟩⟩,⟨⟨Z284,Z1545,(R u57 Z2925 57),(R Z4028 u50 50)⟩,⟨Z690,(R u37 Z1873 37),(R (R Z3312 u120 120) u124 124),(R Z4147 u50 50)⟩,⟨(R u91 Z945 91),(R u37 Z2278 37),Z3691,(R u91 Z945 91)⟩,⟨Z1220,Z2483,(R Z3946 u76 76),Z1220⟩⟩,⟨⟨(R u7 Z344 7),(R u91 Z1584 91),(R u57 Z3112 57),Z4065⟩,⟨Z770,(R u101 Z1932 101),Z3351,Z770⟩,⟨Z1050,Z2333,Z3762,Z1050⟩,⟨Z1288,Z2632,Z3967,Z1288⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z1470 u30 30),Z2773,(R Z3992 u20 20)⟩,⟨Z460,Z1656,Z3187,(R Z4093 u51 51)⟩,⟨(R u65 Z845 65),Z2052,Z3458,(R u65 Z845 65)⟩,⟨Z1120,Z2368,Z3875,Z1120⟩⟩,⟨⟨Z141,Z1533,(R Z2856 u120 120),(R Z4012 u51 51)⟩,⟨(R Z621 u5 5),Z1753,(R Z3236 u64 64),(R Z4120 u50 50)⟩,⟨Z902,(R Z2166 u122 122),Z3614,Z902⟩,⟨(R u71 Z1174 71),(R u107 Z2414 107),Z3921,(R u71 Z1174 71)⟩⟩,⟨⟨Z290,Z1552,(R u121 Z2940 121),Z4050⟩,⟨Z701,(R u37 Z1883 37),Z3318,(R (R Z4153 u50 50) u51 51)⟩,⟨(R u91 Z954 91),(R u101 Z2307 101),Z3713,(R u91 Z954 91)⟩,⟨(R Z1232 u120 120),(R u121 Z2516 121),(R Z3950 u76 76),(R Z1232 u120 120)⟩⟩,⟨⟨(R u71 Z368 71),(R u91 Z1592 91),(R u57 Z3123 57),Z4069⟩,⟨Z775,(R u101 Z1937 101),Z3380,Z775⟩,⟨Z1058,Z2341,Z3828,Z1058⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z2645 u116 116) u123 123),Z3971,(R (R (R Z1314 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1490,Z2796,(R Z3998 u20 20)⟩,⟨Z486,(R u37 (R u1 Z1677 1) 37),Z3199,Z4101⟩,⟨Z859,(R Z2086 u43 43),Z3491,Z859⟩,⟨Z1127,Z2373,Z3880,Z1127⟩⟩,⟨⟨Z186,Z1537,(R u56 Z2869 56),Z4019⟩,⟨(R (R (R Z651 u69 69) u73 73) u79 79),Z1758,(R Z3260 u123 123),Z4129⟩,⟨Z906,(R u107 (R u75 Z2200 75) 107),Z3619,Z906⟩,⟨(R u56 Z1191 56),(R (R Z2456 u44 44) u64 64),Z3935,(R u56 Z1191 56)⟩⟩,⟨⟨(R u7 Z306 7),Z1557,(R u121 Z2944 121),Z4054⟩,⟨(R u7 Z713 7),(R u101 Z1898 101),Z3324,(R Z4161 u51 51)⟩,⟨(R Z1018 u116 116),(R u101 Z2316 101),Z3752,(R Z1018 u116 116)⟩,⟨(R u57 Z1244 57),(R u121 Z2529 121),(R (R Z3955 u51 51) u76 76),(R u57 Z1244 57)⟩⟩,⟨⟨Z440,Z1606,(R u121 Z3138 121),(R Z4074 u51 51)⟩,⟨Z798,Z1958,Z3386,Z798⟩,⟨Z1083,Z2346,Z3854,Z1083⟩,⟨(R Z1338 u122 122),(R u101 Z2729 101),Z3978,(R Z1338 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u91 Z1421 91),(R u101 Z2742 101),(R Z3984 u20 20)⟩,⟨Z452,(R (R Z1631 u28 28) u64 64),(R u121 Z3150 121),Z4083⟩,⟨(R (R Z807 u76 76) u79 79),(R u101 (R u71 Z1999 71) 101),Z3439,(R (R Z807 u76 76) u79 79)⟩,⟨(R Z1101 u30 30),Z2356,Z3862,(R Z1101 u30 30)⟩⟩,⟨⟨(R u65 Z67 65),Z1498,(R Z2802 u120 120),Z4004⟩,⟨(R (R Z568 u11 11) u44 44),(R u101 (R u65 Z1704 65) 101),(R Z3209 u122 122),(R (R Z4108 u36 36) u50 50)⟩,⟨Z891,Z2124,Z3566,Z891⟩,⟨(R u7 Z1145 7),Z2382,Z3901,(R u7 Z1145 7)⟩⟩,⟨⟨Z264,Z1542,(R u57 Z2921 57),Z4024⟩,⟨(R Z678 u30 30),(R Z1865 u116 116),Z3300,(R Z4135 u51 51)⟩,⟨Z911,(R u107 Z2254 107),Z3665,Z911⟩,⟨Z1210,Z2479,(R Z3942 u76 76),Z1210⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R u91 Z1580 91),(R u57 Z3106 57),(R Z4060 u51 51)⟩,⟨Z761,(R u37 Z1910 37),Z3333,Z761⟩,⟨Z1028,Z2329,Z3758,Z1028⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z2591 u116 116) u122 122),Z3962,(R u121 (R u91 Z1274 91) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z1446 u76 76) u124 124),Z2762,(R Z3988 u20 20)⟩,⟨Z456,Z1653,(R (R (R Z3181 u30 30) u58 58) u64 64),Z4090⟩,⟨(R u1 Z821 1),(R u56 Z2031 56),Z3449,(R u1 Z821 1)⟩,⟨Z1108,Z2365,Z3868,Z1108⟩⟩,⟨⟨(R u65 Z71 65),Z1530,(R u56 Z2815 56),Z4008⟩,⟨(R (R Z572 u28 28) u44 44),Z1750,(R Z3233 u64 64),Z4114⟩,⟨Z897,(R (R Z2143 u44 44) u58 58),Z3589,Z897⟩,⟨(R u71 Z1167 71),(R Z2408 u43 43),Z3911,(R u71 Z1167 71)⟩⟩,⟨⟨Z285,Z1546,(R u57 Z2928 57),(R Z4029 u51 51)⟩,⟨Z694,(R u37 Z1879 37),(R (R Z3315 u120 120) u124 124),(R Z4148 u51 51)⟩,⟨Z947,(R u37 Z2281 37),Z3701,Z947⟩,⟨Z1222,Z2484,(R Z3947 u76 76),Z1222⟩⟩,⟨⟨(R u71 Z365 71),(R u91 Z1586 91),(R u57 Z3116 57),Z4066⟩,⟨Z771,(R u101 Z1933 101),Z3353,Z771⟩,⟨Z1051,Z2335,Z3763,Z1051⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z2641 u116 116) u123 123),(R Z3968 u36 36),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1472 u30 30),Z2784,(R (R Z3993 u20 20) u50 50)⟩,⟨Z483,Z1658,Z3192,(R Z4094 u51 51)⟩,⟨(R u65 Z847 65),Z2055,Z3469,(R u65 Z847 65)⟩,⟨Z1123,Z2370,Z3876,Z1123⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z1534,(R u56 (R u52 Z2860 52) 56),Z4015⟩,⟨(R Z625 u5 5),Z1754,Z3251,(R Z4122 u51 51)⟩,⟨Z903,(R Z2167 u122 122),Z3615,Z903⟩,⟨(R u71 Z1175 71),(R u107 Z2420 107),Z3925,(R u71 Z1175 71)⟩⟩,⟨⟨Z291,Z1553,(R u121 Z2941 121),Z4051⟩,⟨Z702,(R u37 (R Z1888 u5 5) 37),Z3319,(R Z4156 u50 50)⟩,⟨(R u91 Z958 91),(R u101 Z2310 101),Z3715,(R u91 Z958 91)⟩,⟨(R Z1234 u120 120),(R u121 Z2519 121),(R Z3951 u76 76),(R Z1234 u120 120)⟩⟩,⟨⟨(R u71 Z369 71),Z1594,(R u121 Z3132 121),Z4070⟩,⟨Z777,(R u101 Z1938 101),Z3382,Z777⟩,⟨(R Z1072 u69 69),Z2342,Z3829,(R Z1072 u69 69)⟩,⟨Z1331,(R u37 Z2703 37),Z3973,Z1331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1494,Z2797,Z3999⟩,⟨(R (R Z487 u73 73) u76 76),(R u37 (R u1 Z1678 1) 37),Z3200,Z4102⟩,⟨Z864,(R u121 (R u107 Z2093 107) 121),Z3524,Z864⟩,⟨Z1128,Z2374,Z3881,Z1128⟩⟩,⟨⟨(R (R Z188 u67 67) u76 76),Z1538,(R u56 (R u52 Z2872 52) 56),Z4020⟩,⟨Z652,Z1760,(R Z3262 u123 123),Z4130⟩,⟨Z907,(R u107 (R u75 Z2205 75) 107),Z3620,Z907⟩,⟨Z1196,(R (R Z2458 u44 44) u64 64),Z3937,Z1196⟩⟩,⟨⟨(R u7 Z315 7),Z1562,(R (R (R u121 Z2945 121) u122 122) u123 123),Z4055⟩,⟨(R u7 Z714 7),(R u101 Z1899 101),Z3325,Z4167⟩,⟨(R Z1020 u116 116),(R u101 Z2317 101),Z3753,(R Z1020 u116 116)⟩,⟨(R u57 Z1245 57),(R u121 Z2532 121),(R Z3958 u76 76),(R u57 Z1245 57)⟩⟩,⟨⟨Z443,Z1614,(R u121 Z3142 121),Z4077⟩,⟨Z799,(R u37 (R u7 Z1962 7) 37),Z3390,Z799⟩,⟨Z1088,Z2348,Z3858,Z1088⟩,⟨(R Z1339 u122 122),(R u101 Z2732 101),Z3979,(R Z1339 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u91 Z1422 91),Z2748,(R Z3985 u20 20)⟩,⟨Z453,(R (R (R Z1632 u28 28) u30 30) u64 64),Z3158,Z4085⟩,⟨(R (R Z809 u76 76) u79 79),(R u101 (R u71 Z2000 71) 101),Z3443,(R (R Z809 u76 76) u79 79)⟩,⟨(R Z1102 u30 30),Z2359,Z3863,(R Z1102 u30 30)⟩⟩,⟨⟨(R u65 Z68 65),Z1527,(R Z2803 u120 120),(R Z4005 u36 36)⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z1712,(R Z3210 u122 122),(R (R Z4109 u36 36) u51 51)⟩,⟨Z892,(R (R Z2138 u44 44) u58 58),Z3568,Z892⟩,⟨(R u7 Z1149 7),Z2385,Z3903,(R u7 Z1149 7)⟩⟩,⟨⟨(R Z269 u5 5),Z1543,(R u57 Z2922 57),Z4025⟩,⟨Z682,(R Z1868 u116 116),Z3306,Z4138⟩,⟨Z912,Z2260,Z3666,Z912⟩,⟨Z1213,Z2480,(R Z3944 u76 76),Z1213⟩⟩,⟨⟨(R u7 Z340 7),Z1581,(R u57 Z3110 57),Z4063⟩,⟨Z764,(R u37 Z1912 37),Z3337,Z764⟩,⟨Z1032,Z2330,Z3759,Z1032⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z2592 u122 122),Z3964,(R u121 (R u91 Z1276 91) 121)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73),Z1447,(R u56 Z2767 56),(R Z3989 u20 20)⟩,⟨Z457,Z1654,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z4091 u50 50)⟩,⟨(R u65 Z840 65),(R Z2033 u36 36),Z3454,(R u65 Z840 65)⟩,⟨Z1109,Z2366,Z3873,Z1109⟩⟩,⟨⟨Z87,Z1531,Z2843,Z4010⟩,⟨Z599,Z1751,(R Z3234 u64 64),Z4115⟩,⟨Z899,Z2145,Z3610,Z899⟩,⟨(R u71 Z1169 71),(R u107 Z2409 107),Z3912,(R u71 Z1169 71)⟩⟩,⟨⟨Z287,Z1547,(R (R u57 Z2929 57) u58 58),Z4032⟩,⟨Z699,(R u37 Z1880 37),(R (R Z3316 u120 120) u124 124),Z4151⟩,⟨(R u91 Z948 91),(R u37 Z2285 37),Z3708,(R u91 Z948 91)⟩,⟨Z1225,Z2485,(R (R Z3948 u36 36) u76 76),Z1225⟩⟩,⟨⟨(R u71 Z366 71),Z1588,(R u57 Z3117 57),(R Z4067 u36 36)⟩,⟨Z772,(R u101 Z1934 101),Z3372,Z772⟩,⟨Z1054,Z2339,Z3823,Z1054⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z2642 u116 116) u123 123),Z3969,(R (R (R Z1311 u28 28) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1475,Z2786,(R (R Z3994 u20 20) u51 51)⟩,⟨Z484,Z1659,Z3193,Z4099⟩,⟨(R u65 Z849 65),(R u57 Z2070 57),Z3488,(R u65 Z849 65)⟩,⟨Z1124,Z2371,Z3878,Z1124⟩⟩,⟨⟨Z179,Z1535,(R u56 Z2863 56),Z4016⟩,⟨Z635,Z1755,(R Z3258 u123 123),(R Z4123 u51 51)⟩,⟨Z904,(R Z2168 u122 122),Z3616,Z904⟩,⟨Z1182,Z2435,(R Z3927 u50 50),Z1182⟩⟩,⟨⟨Z293,Z1555,(R u121 Z2942 121),Z4052⟩,⟨Z703,(R u101 Z1890 101),Z3321,(R Z4157 u50 50)⟩,⟨(R u91 Z961 91),(R u101 Z2311 101),Z3746,(R u91 Z961 91)⟩,⟨Z1235,(R u121 Z2523 121),(R Z3953 u76 76),Z1235⟩⟩,⟨⟨Z386,(R u91 Z1597 91),(R u121 Z3136 121),Z4072⟩,⟨Z778,(R u101 Z1939 101),Z3384,Z778⟩,⟨(R Z1075 u69 69),Z2343,Z3830,(R Z1075 u69 69)⟩,⟨(R Z1336 u122 122),(R u37 Z2706 37),(R Z3974 u50 50),(R Z1336 u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1495,Z2798,Z4001⟩,⟨(R (R Z488 u73 73) u76 76),(R u101 (R u65 Z1692 65) 101),(R Z3205 u122 122),(R Z4103 u36 36)⟩,⟨Z869,(R u121 Z2096 121),Z3531,Z869⟩,⟨Z1129,Z2375,(R Z3895 u76 76),Z1129⟩⟩,⟨⟨(R (R Z189 u67 67) u76 76),Z1539,(R u56 (R u52 Z2878 52) 56),Z4021⟩,⟨Z653,Z1761,(R Z3263 u123 123),Z4131⟩,⟨Z908,(R (R u107 Z2217 107) u123 123),Z3632,Z908⟩,⟨(R u56 Z1197 56),(R (R Z2460 u44 44) u64 64),(R Z3939 u76 76),(R u56 Z1197 56)⟩⟩,⟨⟨(R u7 Z316 7),Z1563,(R u60 (R u57 Z3000 57) 60),Z4056⟩,⟨(R u7 Z725 7),(R u101 Z1901 101),Z3327,(R u7 Z725 7)⟩,⟨(R Z1021 u116 116),(R u101 Z2320 101),Z3754,(R Z1021 u116 116)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z2588 u116 116) u122 122),(R Z3959 u76 76),(R u121 (R u91 Z1265 91) 121)⟩⟩,⟨⟨Z444,(R (R Z1627 u28 28) u30 30),(R u121 Z3143 121),Z4078⟩,⟨Z800,(R u37 (R u7 Z1973 7) 37),Z3433,Z800⟩,⟨Z1089,Z2349,Z3859,Z1089⟩,⟨(R Z1340 u122 122),(R u101 Z2734 101),(R Z3980 u20 20),(R Z1340 u122 122)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2368828 ok2368828)
