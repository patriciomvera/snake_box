import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138554572243056) (lf 286739) (lf 286739)) (lf 92919941079177) (lf 1117015867454570708) (lf 3408153)) (node (lf 10805715085) (lf 97318524526761) (lf 53332690051153) (lf 3408225)) (node (lf 720660063086346376) (lf 106115691405471) (lf 130857723322538) (lf 14362001415)) (node (lf 123705863938201) (lf 15906480269) (lf 811059) (lf 1573046))) (node (node (lf 11074084997) (lf 129205167055019) (lf 68725718605853) (lf 3522861)) (node (lf 1220629) (lf 3959857203) (lf 7181475939) (lf 3441003)) (node (lf 837756402579759250) (lf 12953567392) (lf 110016382146554406048989228) (lf 117657945423896)) (node (lf 24741763391523) (lf 132506252353681) (lf 8255266875) (lf 1597632))) (node (node (lf 22541666230281) (lf 130303739076749) (lf 121510733455517) (lf 3375433)) (node (lf 117108525670547) (lf 105015642742935) (lf 127558718357668) (lf 3187075)) (node (lf 990878240020267148) (lf 125908377247941) (lf 139104127393965) (lf 16644276252)) (node (lf 125905692565667) (lf 121510599237829) (lf 14093889002893577404478) (lf 2031683))) (node (node (lf 918828891648401540) (lf 12819226795) (lf 9298154428528259072156) (lf 3391829)) (node (lf 47830836387863) (lf 33539064504365) (lf 7047258153) (lf 10201653272)) (node (lf 8191210140627843104918) (lf 1925339) (lf 70926084202577) (lf 139649252048936)) (node (lf 2751782947) (lf 48934106603545) (lf 3449251) (lf 123159664394326)))) (node (node (node (lf 1597573) (lf 1044931881915957384) (lf 6376104027) (lf 3490077)) (node (lf 11879456905) (lf 132503030849705) (lf 106390194929469984315408416) (lf 3375461)) (node (lf 972865490711134344) (lf 140200686117047) (lf 62129722712109) (lf 16107233392)) (node (lf 123708011454617) (lf 909391) (lf 2040023) (lf 1695926))) (node (node (lf 11074183301) (lf 1053944578930204834) (lf 68725987057741) (lf 3391797)) (node (lf 46732801122323) (lf 3959840787) (lf 1876069) (lf 3408241)) (node (lf 15944730714125) (lf 1597507) (lf 139104127639781) (lf 92369446043676)) (node (lf 55528894275619) (lf 6107603027) (lf 14020102025499227553884) (lf 15302393956))) (node (node (lf 84122371432581) (lf 1062944631225090188) (lf 123709890928797) (lf 3490121)) (node (lf 117108525703317) (lf 31339638497305) (lf 1612349146718289958) (lf 3416479)) (node (lf 6375596059) (lf 1026932878448541828) (lf 7584211051) (lf 12215189544)) (node (lf 125905692598437) (lf 120960776315076) (lf 70927023841393) (lf 17047249022))) (node (node (lf 1302663) (lf 16040583343) (lf 69825498701915) (lf 3539285)) (node (lf 118209782161559) (lf 68723570860077) (lf 136904835899561) (lf 11275395112)) (node (lf 53328528793625) (lf 6241755205) (lf 132507192107217) (lf 13087637548)) (node (lf 100617059377319) (lf 6510288981) (lf 3383707) (lf 138552827412566)))) (node (node (node (lf 1597587) (lf 32438613270563) (lf 14832853147) (lf 3211559)) (node (lf 14027202705) (lf 106114751766673) (lf 123709622460577) (lf 3506533)) (node (lf 32437539397651) (lf 105015911309471) (lf 68727060930661) (lf 16912539772)) (node (lf 2885984291) (lf 1712209) (lf 16712016089) (lf 15302312036))) (node (node (lf 73735) (lf 59927477723173) (lf 51132995575837) (lf 3522869)) (node (lf 46732801155093) (lf 11363446580124630417428) (lf 13134568226422340206628) (lf 3506545)) (node (lf 121506840682651) (lf 811075) (lf 132507057823949) (lf 12886179868)) (node (lf 55528894308389) (lf 102157552558725185994768402) (lf 14020102025498287898684) (lf 17047224446))) (node (node (lf 756683911430455428) (lf 4228243495) (lf 139103053717709) (lf 3244363)) (node (lf 99516339626117) (lf 94905178115550791936065562) (lf 7584161893) (lf 3539325)) (node (lf 12819112095) (lf 12101532535097922191368) (lf 69826572574767) (lf 13892911144)) (node (lf 99517413499013) (lf 990910679573102740) (lf 3187075) (lf 2031695))) (node (node (lf 1187857) (lf 62125695688749) (lf 69825364418591) (lf 3473751)) (node (lf 13745439023113) (lf 68723570810909) (lf 136355549880488) (lf 1490951)) (node (lf 53328528744465) (lf 14832771277) (lf 8892402629997261095088) (lf 12215287860)) (node (lf 1384489) (lf 136903762043093) (lf 3244303) (lf 16644833376)))) (node (node (node (lf 2483200005) (lf 102816082665643) (lf 53332555817045) (lf 3457321)) (node (lf 82814444134824463330082835) (lf 132504104607913) (lf 1013431976714698912) (lf 3424615)) (node (lf 102814874558611) (lf 9371810785588483047582) (lf 68727060930605) (lf 12215058456)) (node (lf 11476967587) (lf 6510223377) (lf 8389615707) (lf 17047142526))) (node (node (lf 1122439) (lf 97318390292645) (lf 123709890978005) (lf 3277119)) (node (lf 86321931657363) (lf 1482900) (lf 130307766132901) (lf 3506547)) (node (lf 121506840682645) (lf 6778691653) (lf 132507057627309) (lf 116558702215196)) (node (lf 95119098552483) (lf 12544200349672429731860) (lf 16980476124) (lf 14362894422))) (node (node (lf 95118293082253) (lf 11879702695) (lf 9298167940976811344076) (lf 3178833)) (node (lf 7822122132367603810436) (lf 12752216218) (lf 7584161833) (lf 3441023)) (node (lf 14966579355) (lf 1794253) (lf 1144046262788145326) (lf 125355600674856)) (node (lf 8412490009117514285188) (lf 12617996333166656798742) (lf 3285391) (lf 131955623329876))) (node (node (lf 3288604689) (lf 62125695672337) (lf 9371954918371161194702) (lf 3277149)) (node (lf 84122774184073) (lf 69823216705567) (lf 109412288176133265261609002) (lf 1105987)) (node (lf 106113677910169) (lf 15906480325) (lf 1007715) (lf 16644472884)) (node (lf 89464347826474012186542088) (lf 136904298930389) (lf 3391763) (lf 16644866148))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16913465468) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 792726454291169416) (lf 1008925627905638552) (lf 3424537)) (node (lf 11879456909) (lf 106114751783085) (lf 106390194929471084095537232) (lf 3440993)) (node (lf 7969714099905612644488) (lf 140200686117051) (lf 1941613) (lf 14362402902)) (node (lf 106113677893777) (lf 8707854109071898083468) (lf 679987) (lf 1491011))) (node (node (lf 13221568645) (lf 129205167022243) (lf 53332555767885) (lf 3178801)) (node (lf 15944596496403) (lf 3557187619) (lf 6778806307) (lf 3309933)) (node (lf 981871590655615122) (lf 106115624206496) (lf 132507057873125) (lf 131951596797976)) (node (lf 29139809902627) (lf 1008921229322190992) (lf 8255135803) (lf 1695936))) (node (node (lf 2751602697) (lf 792728653582860428) (lf 139103053766813) (lf 3408201)) (node (lf 117110136283283) (lf 12819292327) (lf 129757741613220) (lf 3219847)) (node (lf 990879889489035404) (lf 125907840311429) (lf 9298240007368016167116) (lf 138548935098396)) (node (lf 125906229436579) (lf 121510599237781) (lf 14093889002893577273406) (lf 2031811))) (node (node (lf 9961593105864873607174) (lf 16040452267) (lf 9298167940976408625308) (lf 3424597)) (node (lf 10256524826167014998022) (lf 33539064504349) (lf 7584161833) (lf 10469212167)) (node (lf 1318945) (lf 1053962173398220994) (lf 111225898279995991999184976) (lf 98967589650476)) (node (lf 3154452519) (lf 6510288983) (lf 3482023) (lf 125358687682646)))) (node (node (node (lf 1204359) (lf 1044931881915941000) (lf 6376087579) (lf 3522845)) (node (lf 14026940553) (lf 132504104607919) (lf 123710025212113) (lf 3391845)) (node (lf 972865490711117960) (lf 140200686117039) (lf 68726792478821) (lf 2031623)) (node (lf 123708011454609) (lf 1712335) (lf 2039991) (lf 14228570196))) (node (node (lf 13221666949) (lf 1053944579064422562) (lf 53332555702301) (lf 3424565)) (node (lf 29139004497941) (lf 1482805) (lf 59930162520101) (lf 3441009)) (node (lf 85837127663781805736280084) (lf 565315) (lf 130307900350637) (lf 98966515908636)) (node (lf 29140078370853) (lf 5704933395) (lf 14020102025499227553852) (lf 16107700336))) (node (node (lf 92919001325701) (lf 1062946280693858444) (lf 139103322218701) (lf 3539273)) (node (lf 99516071190661) (lf 1531963) (lf 1612345847780524070) (lf 3441021)) (node (lf 6375858207) (lf 712775) (lf 69826572574827) (lf 12886278184)) (node (lf 99517145063557) (lf 120960776315028) (lf 70927023841377) (lf 14228774996))) (node (node (lf 1433759) (lf 8781505959783715651750) (lf 69825498701911) (lf 3359063)) (node (lf 7895918115861830975622) (lf 68723570860061) (lf 136905372803241) (lf 11543830572)) (node (lf 18143888220177) (lf 7315497029) (lf 132506789224625) (lf 131952938975276)) (node (lf 100617059360931) (lf 53332287332377) (lf 3293449) (lf 139652339056726)))) (node (node (node (lf 1597603) (lf 58827831877675) (lf 14967070875) (lf 3227943)) (node (lf 7674638256168252833928) (lf 132504104607917) (lf 1013431976714764496) (lf 3539301)) (node (lf 50031738724379) (lf 140200551866551) (lf 62129722662989) (lf 17046757502)) (node (lf 3422871587) (lf 6510223437) (lf 16712007896) (lf 16107618416))) (node (node (lf 188423) (lf 59926403915789) (lf 68725718556701) (lf 3359035)) (node (lf 29139004465157) (lf 11363464594523139899412) (lf 13134550210374361710628) (lf 3359091)) (node (lf 86322065875085) (lf 1614019) (lf 132507057823917) (lf 10469531676)) (node (lf 55528088969221) (lf 1744981) (lf 16980476124) (lf 14227767363))) (node (node (lf 1155085) (lf 7449468967) (lf 121510330736797) (lf 3260747)) (node (lf 117108525670533) (lf 105015911211163) (lf 860261) (lf 3359103)) (node (lf 14966595743) (lf 12101532535098593296392) (lf 8523735147) (lf 116559507521576)) (node (lf 125906229502117) (lf 1761367) (lf 3195139) (lf 2031823))) (node (node (lf 3288473613) (lf 62125695688745) (lf 105785658228184424664121374) (lf 3490135)) (node (lf 84628054252196339615170568) (lf 68723570745373) (lf 1925227) (lf 1491079)) (node (lf 10625473221738958618640) (lf 15906513101) (lf 1085498367919390896) (lf 12886376500)) (node (lf 26940786663461) (lf 119311441764505) (lf 3260687) (lf 138553498501216)))) (node (node (node (lf 4630683653) (lf 102815948431523) (lf 68725987057755) (lf 3522857)) (node (lf 10134659219) (lf 132503030800529) (lf 1013431976446263456) (lf 3457383)) (node (lf 120407060603027) (lf 9371806279240076607646) (lf 68726792429645) (lf 10201096216)) (node (lf 11476983971) (lf 7583965201) (lf 8389615675) (lf 117660227125306))) (node (node (lf 1237127) (lf 97318390292621) (lf 139103322218715) (lf 3350935)) (node (lf 99516071190675) (lf 12148048020) (lf 128108474179749) (lf 3539315)) (node (lf 720662262378037388) (lf 5704818693) (lf 139104127590605) (lf 117658213859356)) (node (lf 99517145063587) (lf 12544182333624451366932) (lf 16980476124) (lf 15302418532))) (node (node (lf 95118293049477) (lf 12819243183) (lf 8265136760400524181660) (lf 3342673)) (node (lf 7822230218758660702340) (lf 104466155389082) (lf 860201) (lf 3473791)) (node (lf 12819095703) (lf 1925325) (lf 1144045712696787118) (lf 131952670539816)) (node (lf 8412526037914533249156) (lf 1777753) (lf 3293443) (lf 16644735060))) (node (node (lf 5436088337) (lf 62125695639569) (lf 9371954918370892693662) (lf 3211615)) (node (lf 88520954929289) (lf 1432179320012783646) (lf 16040960235) (lf 1597575)) (node (lf 123708011454623) (lf 13758931085) (lf 1007699) (lf 138550545711156)) (node (lf 89464347826477860678582280) (lf 123709622493337) (lf 3522835) (lf 138553766936676))))) (node (node (node (node (node (lf 1204357) (lf 17047683198) (lf 1204357) (lf 1204357)) (lf 1044931881915957412) (lf 1117015867454570648) (lf 3473689)) (node (lf 14026940557) (lf 132503030849709) (lf 106390194929471084095537184) (lf 3490145)) (node (lf 972865490711134356) (lf 106115691372719) (lf 62129722712165) (lf 15301927012)) (node (lf 123708011454621) (lf 663631) (lf 1666398938913718322) (lf 1597622))) (node (node (lf 10000375941) (lf 1053937981860438178) (lf 68725987057749) (lf 3309873)) (node (lf 29138736029715) (lf 3557187603) (lf 876643) (lf 3285391)) (node (lf 981886983952621714) (lf 106115624206496) (lf 139104396091627) (lf 16644243480)) (node (lf 55528088969251) (lf 1080978823360118928) (lf 2072701) (lf 14362869846))) (node (node (lf 2751668233) (lf 1062946280693907620) (lf 123709890928845) (lf 3424585)) (node (lf 86321931657349) (lf 12819292311) (lf 1062977070777794724) (lf 3375485)) (node (lf 2214846487) (lf 125908377182341) (lf 8855504637150434525356) (lf 139648446742556)) (node (lf 99517413531813) (lf 119311307415701) (lf 14093884496544365527102) (lf 16912449603))) (node (node (lf 1302673) (lf 12819226791) (lf 1826911) (lf 3473749)) (node (lf 100615582834835) (lf 68723570860085) (lf 136905372803301) (lf 10470088732)) (node (lf 18144022470681) (lf 5436448837) (lf 111225898279995991999184944) (lf 12215222316)) (node (lf 10846892702916925472774) (lf 53332287348761) (lf 3514795) (lf 131955757547606)))) (node (node (node (lf 1335431) (lf 1400875) (lf 104576584825608357357961242) (lf 3178785)) (node (lf 11879587985) (lf 106114751766697) (lf 123710025212065) (lf 3424613)) (node (lf 1269787) (lf 140200686117023) (lf 59930565189677) (lf 2031751)) (node (lf 8264866511433774596240) (lf 1827023) (lf 2089143) (lf 14362787926))) (node (node (lf 13221798021) (lf 1417261) (lf 68725987057693) (lf 3473717)) (node (lf 46731190542357) (lf 11363464596172608782372) (lf 59930162274341) (lf 3457393)) (node (lf 85837127663781805736230924) (lf 581699) (lf 139104127639725) (lf 12215091228)) (node (lf 55528357437477) (lf 6107619411) (lf 14020102025499227422780) (lf 2031808))) (node (node (lf 92919001391241) (lf 3288719399) (lf 123709890863261) (lf 3162443)) (node (lf 117108257235077) (lf 94905178124558541550665770) (lf 1612349146718060582) (lf 3473789)) (node (lf 10805829787) (lf 5436399685) (lf 8523751535) (lf 11274838056)) (node (lf 125906229469349) (lf 118761551593620) (lf 70927023743073) (lf 15302516836))) (node (node (lf 1695903) (lf 1450033) (lf 69825498701855) (lf 3408215)) (node (lf 7896026205551422750854) (lf 33538661785629) (lf 136355549880548) (lf 12080021511)) (node (lf 53328528777241) (lf 7315628109) (lf 1085498367919587536) (lf 16644407340)) (node (lf 783718705347707014) (lf 5973385241) (lf 3162383) (lf 125359358771296)))) (node (node (node (lf 873787397950718084) (lf 10994736874783114616866) (lf 122060556427418) (lf 3309863)) (node (lf 1812111379) (lf 132503030833297) (lf 8302034753247350751392) (lf 3359079)) (node (lf 102815008792731) (lf 140200551866543) (lf 62129722662957) (lf 85772107743256)) (node (lf 87650737709102135901454371) (lf 7583965261) (lf 8523849851) (lf 2031798))) (node (node (lf 319495) (lf 90673421238057828838834188) (lf 68725718491165) (lf 3522875)) (node (lf 46732801187861) (lf 11363464596172608667668) (lf 13134568224772871192612) (lf 3391859)) (node (lf 121506572230805) (lf 1613893) (lf 139104396091597) (lf 13087506460)) (node (lf 55528894341157) (lf 46734814781461) (lf 2072812) (lf 14228676692))) (node (node (lf 24740957921293) (lf 7449600047) (lf 139103053717661) (lf 3293515)) (node (lf 117110136348821) (lf 104466155389082) (lf 7047258153) (lf 3383707)) (node (lf 10671579287) (lf 12175328519692063703106) (lf 8523735087) (lf 117659019165736)) (node (lf 125905692565637) (lf 12617996333166656897094) (lf 3227907) (lf 117661971955796))) (node (node (lf 2214731785) (lf 26941055115281) (lf 140202833862875) (lf 3539287)) (node (lf 84628054252200188107194376) (lf 1564735) (lf 7449976939) (lf 1572999)) (node (lf 10625756950164884652048) (lf 14027432077) (lf 1085498367650955440) (lf 13087703092)) (node (lf 22542605918217) (lf 136904298930391) (lf 3293455) (lf 139653010145376)))) (node (node (node (lf 4630814725) (lf 129204227498147) (lf 68725718605909) (lf 3309867)) (node (lf 10403094675) (lf 132504104607889) (lf 1013430876934635680) (lf 3506535)) (node (lf 120409073885339) (lf 106115624206496) (lf 68726792429613) (lf 13087473688)) (node (lf 93469629776035) (lf 101553901350691461298487312) (lf 8523833435) (lf 131953878499386))) (node (node (lf 1368199) (lf 130303739125925) (lf 123709890977949) (lf 3547567)) (node (lf 117108257235091) (lf 12148048020) (lf 129757943210180) (lf 3252619)) (node (lf 990879889489084564) (lf 6778560517) (lf 139104127590573) (lf 125354795368476)) (node (lf 125905424130211) (lf 12544200348022960848916) (lf 2089087) (lf 16107044931))) (node (node (lf 112711552966797) (lf 16040468655) (lf 9298167940976811344028) (lf 3277139)) (node (lf 1237015) (lf 12550750362) (lf 7584161893) (lf 3506559)) (node (lf 14966579351) (lf 1794243) (lf 1974385) (lf 16644374568)) (node (lf 8412526040113556504708) (lf 53332287348821) (lf 3326211) (lf 138552693194836))) (node (node (lf 5436219409) (lf 11215841098488869093392) (lf 9371950412022486253726) (lf 3318163)) (node (lf 119307817394327) (lf 106115691405495) (lf 15906726059) (lf 1695879)) (node (lf 88521223381137) (lf 15906611405) (lf 1007667) (lf 139650057355316)) (node (lf 89464347826477860678565896) (lf 136903762026649) (lf 3211543) (lf 139653278580836))))) (node (node (node (node (lf 1335429) (lf 1044928033423917192) (lf 1794139) (lf 3490073)) (node (lf 10805715081) (lf 106114751783081) (lf 106390194929471083827036192) (lf 3514795)) (node (lf 972861642219094152) (lf 106115691372703) (lf 68727060930667) (lf 16107044871)) (node (lf 106113677861009) (lf 778319) (lf 2089209) (lf 1491023))) (node (node (lf 13221601413) (lf 1053944579064430763) (lf 53332555767837) (lf 3375413)) (node (lf 29139004465171) (lf 3959840803) (lf 811043) (lf 3375473)) (node (lf 1286173) (lf 12953452704) (lf 132507057873069) (lf 138548666662936)) (node (lf 55528357404707) (lf 5839167571) (lf 68726792364093) (lf 15033958496))) (node (node (lf 79790579942186610048679940) (lf 1062946280693907596) (lf 139103322218709) (lf 3457353)) (node (lf 99516339658901) (lf 104465886920854) (lf 1612349146718289990) (lf 3391869)) (node (lf 4228128799) (lf 954875284410613892) (lf 1957999) (lf 94569274638376)) (node (lf 95119098552453) (lf 121510330671253) (lf 140203706269886) (lf 16913031292))) (node (node (lf 1433745) (lf 16040452263) (lf 53332690034775) (lf 3490133)) (node (lf 100615985504407) (lf 33539064438813) (lf 132506789388457) (lf 11274616839)) (node (lf 53328528793629) (lf 7315529805) (lf 111225898279995991730552880) (lf 12886310956)) (node (lf 100616656707747) (lf 5973401625) (lf 3547567) (lf 16644751446)))) (node (node (node (lf 1335443) (lf 32438747504683) (lf 14967087323) (lf 3359011)) (node (lf 14027071633) (lf 97318390276241) (lf 123710025179345) (lf 3457381)) (node (lf 32437673631771) (lf 105015911309487) (lf 68726792478765) (lf 16912449543)) (node (lf 1335331) (lf 1958095) (lf 1761463) (lf 15033876576))) (node (node (lf 1105927) (lf 33538393350181) (lf 68725718556749) (lf 3506485)) (node (lf 29138736029701) (lf 11363464596172608782356) (lf 13134568226422340206660) (lf 3482023)) (node (lf 88521223397517) (lf 680003) (lf 139104396091621) (lf 102265050841116)) (node (lf 29139809902597) (lf 5839151123) (lf 14020088513050138345532) (lf 16913006716))) (node (node (lf 684626317392527492) (lf 7449468971) (lf 139103322218653) (lf 3195211)) (node (lf 117110136316053) (lf 94905178124558541550665754) (lf 1908841) (lf 3506557)) (node (lf 10805829783) (lf 12101532535098593296452) (lf 7584210991) (lf 13087604776)) (node (lf 125905424130181) (lf 120960574849172) (lf 70926889525345) (lf 16107823216))) (node (node (lf 927837191354318982) (lf 26941189365801) (lf 69825364451415) (lf 3424599)) (node (lf 1253401) (lf 68723570810925) (lf 131957033566376) (lf 12080701492)) (node (lf 53328528777233) (lf 14027432133) (lf 1085498367919587504) (lf 138550008840236)) (node (lf 819750800901554310) (lf 6510288921) (lf 3211535) (lf 131956428636256)))) (node (node (node (lf 1089541) (lf 96218878664867) (lf 1810525) (lf 3408169)) (node (lf 5570256915) (lf 106114751733905) (lf 1013431976714764448) (lf 3408231)) (node (lf 120407194837147) (lf 140200551866527) (lf 68727060930637) (lf 92369177608216)) (node (lf 11208532131) (lf 7584096337) (lf 8389615723) (lf 16912924796))) (node (node (lf 581639) (lf 90673421238059478307602444) (lf 105180088500219139439820828) (lf 3211583)) (node (lf 46732801122309) (lf 1482916) (lf 13134568226422339960868) (lf 3424627)) (node (lf 121506572230797) (lf 6778626117) (lf 139104396091565) (lf 13892812828)) (node (lf 55528894275589) (lf 12544200349672429731908) (lf 2072796) (lf 14362001475))) (node (node (lf 95117487743109) (lf 11879702699) (lf 139103053652125) (lf 3342667)) (node (lf 117110136283269) (lf 12752216234) (lf 925801) (lf 3408255)) (node (lf 12819095707) (lf 1679555) (lf 1144046262788374734) (lf 123156577386536)) (node (lf 125906229436549) (lf 12617969311018801217558) (lf 3252619) (lf 125358553464916))) (node (node (lf 5435957257) (lf 62125695672361) (lf 140202833862815) (lf 3359067)) (node (lf 88520954929301) (lf 69823216705583) (lf 7449960491) (lf 1597447)) (node (lf 106113677910173) (lf 14832738501) (lf 1085497268139327664) (lf 117659824472116)) (node (lf 31338833174537) (lf 136903762043033) (lf 3326223) (lf 131956697071716)))) (node (node (node (lf 10000343173) (lf 129205167038635) (lf 51133398294557) (lf 3457325)) (node (lf 10403111059) (lf 8855234388183685070992) (lf 827491) (lf 3539303)) (node (lf 120409073868947) (lf 12953567408) (lf 68726792233005) (lf 116558433779736)) (node (lf 1351717) (lf 132506252353741) (lf 8523833403) (lf 16644522042))) (node (node (lf 1122313) (lf 97318390243469) (lf 139103053766869) (lf 3178821)) (node (lf 99516339626131) (lf 12148048020) (lf 129757943210148) (lf 3449251)) (node (lf 990879889489084556) (lf 97926681115943859833552900) (lf 130307497500845) (lf 131951865233436)) (node (lf 99517413499043) (lf 12544200349672429617172) (lf 14093889002893577404510) (lf 16107724912))) (node (node (lf 918820095555379332) (lf 11745452199) (lf 9298167940976811278492) (lf 3375445)) (node (lf 47830433718291) (lf 104466155389082) (lf 62129454227497) (lf 3539327)) (node (lf 14966841503) (lf 1925315) (lf 62129856946257) (lf 138549740404776)) (node (lf 1368103) (lf 5973401685) (lf 3350935) (lf 139652204838996))) (node (node (lf 9731940489) (lf 11216124826914795126800) (lf 1843297) (lf 3375457)) (node (lf 119307280507017) (lf 106115691405487) (lf 16040943787) (lf 14228185172)) (node (lf 106113677893785) (lf 14832738445) (lf 811091) (lf 12483739706)) (node (lf 97318121824421) (lf 136904298930329) (lf 3375385) (lf 16644964464))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17e635786ac8beb1abc34d45f18d5e191a206c6d50819065636a81948b0b1ae42c245ed8d7616122eec6b70b09176e35a858489f31a8427c440d8cee10321cec65d07390d5632a8354832b183c0ca40998bf602622acc5f90131018e2fa80628aaf17b403144738be2018a001c5db00050ec62ee8002874b0f8c48743a380ca22920a6c33111bd01b6036814c83cb00d40f240e38066038a1cec32f07610cfe1c38472808f0cac19f40318062011a1c2c38507390d1e199834680a300e4028404f8072013a1c5c38b074903ae1c583a2807700ec07540ed807603b20f6c03d03d907be01e81ee86930ccc1a4438f871e155a23ec38f0ab10e361c6847c88f70e3423d4479871a11e22adc38f0ab523f613188fc8c7304d431c48918a9a224248cc8dd0b59218618483248d670a9415181af0ba917ce2e0856504e616fc2b2814b04f617cc17d45d38ba6000a10ec21d048918d631e86348c671b54319408d811a218214ac6d50d650a1614a828500dd245e10d82d691b7236c157437f86fa0dfc12348d791ae16b22e3c21f05ad11de23b85c710fe244614e83a10ae5240e48889028e5f0bc4172872e922b11c4237884692270ed41db49118606193408a82d88c1b1834031490f89060d341ea417380c605cc306c5ed0d821832486c06700ca0c6a485c5950b59242627e82428be717cc031490788220b62482c5950b85240e1818322876b15fc1da84b292030e9c1dc40e981d20412315c5950c5523fe0bf818908b9122e183830500dd11de24584770c9a15ca449c29710b9118e1d383d688bb118c1ac845c8c5718ac44985ac91fb13fc11248fb8372086c12148f9823204f247bc2a105ca0aca233c3ad08ce0f5247ac5950b96170a479c5350b6523c61578835906a0ee2477c4eb0b2523b621685ac8caf195c1aa48eb8362137c0fe462981ea18a415748e9887e1052473c39906a521b6172886c91cb15f42c085af11c71a3c25848e1874e0f7c19c83bb10ca12ba46fc4a5094e204246ec57b077120861728820914f0ce445348db8b060ee246cc5af11af22241dc48d586020b5608a82d491a713a426048d18306219a467c34b0995188e148828300dd09f613e862300c5233634784ae90d716a4347c86b0d1d22fe1f788be91570fbc45548cb8a2216aa301c6bf0c0517be2f78062919318a407a48c78696127c26348c5902e0aca30cc0d5057105660ac81248bc7178c30c425784ae089a461c269063d23060e682b6917f0e5c24448bd882e0efa328c65106a9083610682cc8c0b03d430c86af0c0922ee19c84dd096d22e605a88b7884e22ba45ac49f0a2a12c2459c4b30afe0eea457c3e9115d22c619c8854915f0ce41df48ab82da22aa456c3ed1157011407a48a981620eea07dc0fb040519e62a085ba8ca70d0426145d98cf2097e1aa85d90ca5066e12f819b0455181e34386068bc318ac31685e10bc61b2c34785af0af212c2415c2e1054220aa453c49f095d2296033829106360c92451c4b10af216aa450c0b1056919ae36a866a913f0bf416c46a585de0ab231cc09d0822048a2f9c5f30d4a18e244ec1cf068a1302144c28900dd226e06683cc8c9b0a74145806e8ba3174432683549133127c25848978b2a16aa44ac2a105ca0acc41185aa91271afc365407786a201dc1a74891893e1322447c59f0599223640b82ac8f4f1de40d887f8830305fc0c087a69117099c12e820891131b2c331c6bf0cc5221e2be85ac910b0c3c037811506220b62187c219061d193e2a685628c13193c1aa430f861e0b5a2f2c5e50c110c5e3bf82e10ec90c5618a831700dd17a62f48633059d220e10d82dc90cf0bfc433487788d6170a0a6c14d05b20b740a8887685030a0403748818da61b1243fc30b061a01ba43ec209032e082a43dc835077521e641a82b290ef09840374875837e0ada439c37906ee16ca438c5950a3a16aa437c81b099521b62cd85ac8c3f08dc30f85aa90d71abc3664869902e12ca433c30100dd219634786af0cc9217e0f4885e90c7079c163486184b60544037485f860a0b1a305c28703d208222f3c5e70c15187e36686af0c3d2176143806e90b71aa4345c6c90d1521660dd82b690af14dc2da4855874e0eea420c2f1086616ba330c48910821982429c0bb057114f629e85b48f6b1ed400a468d8d7e1a32428c1cd057d1fb63d481890fd9213e2748592909b16fc425c6d30cfd212606782b8908f018c1aa85ef0d86193a422c4550b6d1a16343868490871214363c6c710831b24340483f903a1aa241ec6d30d4d20ee06182b88d331afc34c46d38daa1b4a41cc6990d7e1b6241bc46b090916e622a85b88cdf1b6435f866e8c63179c31846298c521b2430048358cce18ba419c0bd07951ace359858490630a640bc8324905f035415e45f780b2092a2efc0630bbe17da416c05900dd20ae0d582ac9053139429984be904f06c41564825854216bc1578823901e1b2a333c5e50ccd208615082ae903f092c12381990455207636486c690371a2434ac6d50d290766002800f03b1175e00180630ba61b0c2f745d58006175c2ea48198962205e31688158d5e1a3a409c6c90cc1204600183550baa1af4328480f8bc218aa406c59b0b55202e1d0829b0ae9202636486288c4717b43608622900f071415b42d385a6091a1afc35f0029) (ReplayFast.packedGroup 6 0x20d2158c3390561261e2e4889688df0eb4237854d06961d122a8c5070b2e16aa2a5c5510a96211a359c2b50d660aba421c8430b591b1e36385ac840f008c0168206930b0e5c26b864e8457071c02d824b048613f4115464580860e6c4c186450acd20e639a88390999260e26b834b06a526062d486c7090522462688890918f1534463490f89ca13022f6c90f07b112b62f682950c62197c36282b3077a12b42d7497f8c460c7a4bec397090d25ee39a8579098d250e4a184bc92f30424085809b01d925de1d383d492eb0cf4151497387aa25c62bf84c6915703341e68023020d1f0e2bf84b484bb139425e836f0aee15b412e855a8e9f02ac455442383621f0a20cc41908461d3a4a1c02d068d07d6269849f03e91a7621f85b683eb19b4338868b0be217d4259835103ea132a34cc4c70d3a1a6430786d907aa15ec49e464f8b9a193a42ec9711286122c0bb885d063d25c60c18297064d0ee621383a7077225b41ea496f86960f524b6c8130cd925ae28185b492d321941db42b181620ac20a9c1530719259e14a862692cb070c15b496387fa164a4b0c52f0b69243e307869c91c3111c2db487b8efe166c3cb429b867213844578865096d0a2614d82888abf0ce424f83ed0696238442a865f0cca1a542f884c70abe0d3a158c2c90362243c2c0857f10f60ac2487c1b1121d257e015834892bb11141cf849c92b70eb41d7881092b3225c4abc83f0ac92556301868292a7151c263495185260c8a4a7c7bb0a3a252640a86cd0b5524f623585be876b16ac41f8562836714440d885ab10460ab20d2c3e9084a16b4365868d0cc61b1419c84e1115e252449e83b70a36142c2c183ab076a195c0d281b3076124de1728937129b208c436493f897a12fc016834706b60e7c49f494b85260c9a3ddc51d0f75252619c84e1128f12bc2bf83b6927b0ea420e893d0b5921364268482928b1cb4068868690ab0f8442a494187d610944a085a892030f84480412b821e0594095494389160c8249bc2c9126d25063658663077d24fe2bb856d0516156a49ec6cb0cc60eda2fbc2910bed24ee1908327052221fa0a2c14501e51a8e2bf84ca8c4b074c15b45d985ca1dca13fc62504fd148629083550d4510de2ec8436925310bc28b85a88f970c9c49483208ce71f2c33946ff8f9e1bfa49cc27503f91f3e297853b0f9b1f3c00980090022005237fc7f70f9a14d400980090dfd11d623a8498926f0a8437b460d817e0344350436987720da41dd440d8752044c20f860d081924d617a87348c1b0ea420483b882eb18340ba493387120e1c2df491f865e0cc414a446d8b3e11b448f41a5834a128c1da8294925f167c17b85510b811d463a8892e92631b6c2fa84c68bbb177436c492f8012004c008863c925b1e5c495c58b100524a6183864c8d6305b421383970d61249e2c58796924b1634402492388ca24862a685be8a0b141425084b0923f0be42e1491d907a159248dc58b0f1519ce0048672921f12cc34986910c62199c1588583115123ae2c5879091bf162c3c948b5864e0c84183862291671d9445a8790914b0bd43ba47038c5a178c38147a38b161d9237dc7a30df522562c587808dd3002437447eb8b0e1f262c587988c0b0b2430288ea8f8f162c3b847c3893e135425847bf8d16190a3ddc1ad09611ee604d803a8f6b1e24009800900221a1a3d2c66b0bfd1e8642d85648d631ac42b347858b3e21da3bac59f0e691da62c587188e9f02a405b88108e8b16fc337c66f07a91ac6358868509111cd62a685c08c8b1914355471d893e132a389c4e1067222ca388c5890fd11c2629b85ba8dcb0024372446988d211b44234703808a1c0a0cac211094e0652382c5890fd508de2c3874480ab09d402a82368e07138c0fe46ff8022192237ec5890f491bee0098011001219f237cc0d1017e1a6a37bc0b1055d1bd605f82b88007000c377c61d04291bae0a1813f017e0492374c01300221952339c0130ce51b9600980110d35175e10785d68dc3130425f86d586f20d1a364c065053d1b0e0d681fc8d83016412141ed85fa1b0418e82830c46039c0f646c1851a0c720f6c2c705ae086c0f646bf823a227a151c2a3054a175235ac6b505b11af608a831105b51aee18982d68d730a0c14882d590ce0b5403746b78e5206c439e46b5823e0d72339c0110ce51abe19983ce83b7091c12185270a66004c00481da80db166c44a406980d201b200ac70900291ab638886ac8d431b84350469b8e1a1a6a343c6f30d0d19f637a867c8cef1bbc33b46738dfe1ed232ec7030ce51956372865c8c931c1432a46478e26192231ec6e90c8d18ee375863c86c71bf41b1402f805e18ea194c6f906510d8e37d83628027004c1b1400980120d8a008c01106c500563df80148d5b1f1c00a46a18e3a005234dc7c300291a1e3c280148cfb1e8400a46778eea0052339c7b90029197639a80148cab1eec00a46498f920052323c74f002918f63b480148c771bdc00a435d86ba0052194c32900290d5e1ab801486670ccc00a43b18c760ec21aac67d06a9018e33e8062800719f400145eb8cfa17aa309c6bd0c25182636186088ba71b0c2e945578d82155a04cc63d0131186e31e861a8c4318f431045dd8d7e1772322c6bf0c89176e36485da8ab31b242ac460f8d0e19ca2fdc6870c91)) (q (ReplayFast.packedGroup 6 0xd6c3cb803d0ee20b5450c87650142105c488845901a603041e386870332088c487877f14461e42488c2d509fe13f4488803d0ee228643b282ef02721bcc3c4832706420a6443383470efd289e510878b0f2a289c3c7843d089a1ed2513c76505de202c50ec5890f1911de14c8326807b28643b281390142105c01e42579206089c1ad836109fa13fc23b8458844f089c12b826106450b5650c87650272028420b82d5007b034406a80c7017e1c6434389df0f2a1e5c3c586f30f120c9c190864d06021dfc43d82e90079285e14c8748807b16244b2878d0f220e9c1f3803c85ab286437987890ee2285c14c828b053a0b543bf8317068e26e64d18796868f1dc44dc87650142105c5118a1d0f22140c513879509ca12f40158377068d289e1e38a25897a13943ca4a2385de14740da8a1c9443114c22087b4943f0f1c25e4a1d8b3623dc41185ae943702fc0df868694330a4c50bc139064d280608e82d893bf16dc4d1c5b51346110c4e3c5250f69256e29285b492b3127c3a4876509aa253a499c059048d06be0d781a30ba924560df81d10d591b0e27086c28c8b0ffc477453189fa0b7a12ec27b0c89047e298825c8017002c08f480b884a172c2ca85ad0d8a0f7433583a708d61b2c33183b70d9e1a141d245f3926617ca2b0c4d70ac1191627186448d630fb4358454b8656202a1c4c3890a950e1e1c389148b4717244ac440d8b461032234c38708d122662e489de8cc30fb4330459d89b22262115c007045511be2ce846e865f0cbc4ad455f89ae157a44bc5c9112d26662e48998918f13444634195854e065210ec52b0439229e26988a680d30194034498b8b16271a3e7ca010eb91836063860c8dcb14a43e743bb8fa61b9210ec1c10439096619c85b50b6e140c20b8969114d082e4c583ba807f0f7c1a583a7093e134c19c84b30d121a4433585fb0cce0f5c1a883bb01ba00fc050810683df082c12c81ee91570ff400285890b16033402588ab135b26b40764a15843e0b722b6c0eb0ad9284e29685b494231a3c2d74a0f80ca01340768108941b0cf40db84b2941714ac25f438386de0e2a11ec49f09a612c211cc057000a00b40108239047a0b6404983830262048a4eac2ff05ba066411246b587c6280a08fc11f001e00141b086b513aa0b724b8c66b0d2a25c41eb4a0993fe27be4f78a078daa1f9a4f7c58f13dd281636a8a038b1e1f9a04fc58f013d2806164877893ff162c4f749fd8a5216d24fcc60b03d20a1c4fc8021040927ee28a89f510b6193a4fcc067009e182a4fbc4570b7527d60da8515139d27be4f7879493e71dc44f8c2c90e9127be2c488518daa1e3237ec6fd0dab135c2a685cd0d310f16274884f039a21444f784c1097e0f1436a49ef80561302330c16d084e19844e5c0ad116d220644087749393272436b471d89a61c72467c4d3093e233a4cbc0d70575202e19b833d1021099e19c84b284cb225427585870532164c2c5826504ce15bc2ba837301d615a6033899684cf15a42bb89cb00ce099c40549cb8ab60d6c0758997811627322b4c4fb0ad2156c4e580671017222c4cb8204811f15bc2ba8373011e03aa132c29904ca08141048021009e019c40583a10ab613ec2bb42658532272c24883a1064a09940f78007009e21f22c2c81b098d13e630785848427152410984f893db0c9c18f830b134127ae1d38433015a23624f4c60f0d21231628a81b5118a273a4a3c5af0d96198c346894693cf0bbc0da82b28ac30ce424f88a70d121efc34a8561098d27961e683cb06ee0d224f1c511129227424f0c205004208223fac09b079d1d8e1f582a10fe9055617282e90ec5027e04f81548feb02c421287f493331654288899893bf14444ac49dd8e5a1bd415b82b9037625124edc4170b6d225e288889713a11fd63fa82b293b30c7413589a093af0f2c1e480c3066527561308224807b147446c4039807200f410449d385fa0c7a4e8c511139f127c26884b0939b082443e81ee939715dc2ba826709f6156a4e4c81d10e113262a686c50d2a127c26884c8938f16342c7880508d61f9a0aac1550075271602881089387041400f81088feb18bc40786670d9624623f9c43312010ac61f684e105611fbe3fa87f30b921fba4e0c0b501561c7a4dfc42d108523b617887ae8e6f165447646e98e6e1ba234cc34b07c611ac34c85790afe1d124dec7d30a5214ec37245358fa614d429286e481eb01141f780f493770984132819c93731d944dbc1ab0e91237646e85a8936b0eec2bf84ae9367153426449b191c621c24c9c421132526be0738108935b042c0a781069357029c15749a9855a160425949a7835217524d2c1b1096d268e22b88f29343060c0bb806e933f05fc193479f93361e7a351c6a307a926762bd85ae9337162c3bf499989a224724cbc021009d225e34788968cf70614193433f8cf60cfa4cac2930a6612f425f857703aa0dbc1a3498d86760eea425c5c31096121248ec7350a9a24723dfc4af0f7e0d3a233c59908ce26342d649938b3216b24c8c5ad0b560db420d8650907f16a441f864e9073153441c498f8d2a13324c6c81d0cd9262e2fa8664931302bc151497f8bde11cc2e982a3014a0aba44cc5110362226246dc18302ee122c4bf4835816220d436886cb0c62198c46d48358162221c2d686f70af6) (ReplayFast.packedGroup 6 0xc4c0df837704850c4e18983c686ef09b43d487b113321eaa189c19f04860e041bb419785fa065a063c28f06b6003410d82410f021ae406382470a720e3c18981978436090400686b90486065c4ec437784da0a141bb42ff85ea245a147c00d0332086c1208013122e0b7408a828f048e140435c828504b611a423e428f8482086c16e811503b60bfc147874a85ff21d4120821b001a066412482ff0703067c12186b90f5206c43b942ff85fe066448b82f500fe086c1208249051e0e04234c6bb0f010c4e4338183064d0bfe0cc80130a4e0a3c3d5429f8c5a203c40a86cb11450a3e147800d04361ae4193428f801a268417f891680ff01fc0cc821b0482092414781350fba1fec14f88fb04861d7c0df877b0626267c15887268627066414781350f5d0a7e006819904360a3c09a86b90f5d0a3e006821b0482091c35c85b50f5d0a0605887248483090448b41db801a23ec147828080ff245c42281db1106055c006807f0f5a188c19341db801a066410d8241049211d4046829f0486076c0cf88d108d20c4c3c0446985ea1ebc1e3c7ab07031ec42e485950e6a1b5c34589d10f510dde3ac875b13321d82124c1c1062a09221a0c1c10a7e194a18cc59510ed0c5629583c68483086c006819900ba01640098867062a0b740ab8885063226ec13482410a010a7e10d800d03721b0416e89bb02ae01ba09ac5410a5a004a03fc475043600340cc858b0b0e04d416b82dd07f20ff42c882f502ae21141a0846906ee01fc14f81db026e04cc1e741db848e14e40ed429f8b12161c1c0829e80ff001c43e88fb00fe013a23ac1bf105d11a60e0821d097e0f1e29f801287030dcc1e383810fd21f9428887e28703161c3f583c70fc21fa43f2859507020e5c39a883d0c9d0f1e2c5878f0fd6162c36a8792853f1d5c14f87548683096c1a043818b961fba1a0c6b9063104d610d800d0332245c09a81c113760e041a080130a560b74124815710590e060e083c90986114c2958012826b245c10d800713ca0ddc1e4813505b90dde10d800d000e0d241bc837706f6091c046825b0d7204fc0ab858b0b0e0c621b9c4e309c21fda1a3c511096d0c0e2da82d586fa16da021c04311cd0a7e3ad86d50ec1098e404881d110e0aba12bc43f08a21ed2110c0b30545040e02881028333047444140d184f609cc234403d807a18643c5403d804a1e4c09386f5056e0ae44ee80d1128a1d2450d819912ca1d943c882770a2a00f4063879911aa00943c982d705ba0bd431c85b70f2e16542e4879909be2472063c30305ad014e17f82da807b049c37a82b9128a25943c889dd0e9200943c982b701a2286c3b2819f00a6061401e878e810715343d04053804a1e4c09386f5056e067c15c89dd0e92034450d8765128a25943c8877f09be1454193832104b60a7c03280910106243401e878f00a61e5c43d82e9018e105c2d786cb0d1a22ca063c4750dd5014e22785b6807b031c38c877f0a2a02841f5803d00a61e5a01ec2e90079014e05089db053500f626f85150b36173c212894f0afe2362012c6f30f1200940b1817f030a060c38c878f00a60bd4433887f0efe1e642cf89df0f2e172c3ca803d0f160fac212884b08d6287201ec6190f2a1dc43c4802503061bcc02988670efe21fc3cc859f134209a413082f5030a1e3c0bb864d007a088428185b70f2e172c17285ab0d8a1b4c43b8a1c8443167c3c785bb0ae615bc3cb84e509d6172c172879101d6256402e824680c315d41b9856e80a70094379878902ee193418f40259296098c3798789004a1dfc4338320804b0c9c3c486f304421e642cf82570eca00f413682990c9a1d24190815702be04fc029802500c20dec1c0837513ee12643cb878f05d2172c16a8a250f210b5628e81ad0c3d095e01e813d04ae055c19042578de61e243268326844327b411081770c99095602d824a844f170c12a85be84430c9c190829d10fd00f61108771007a0ae2110c2570441043608685e8844326e411082270de61e2419383210c9a0a4c1868a270f31089e1ad89b90b4a0d8422c8221044e1e5420b867b0b121e343f585950b0e1e2c14c82930e921d9416a83df09b613941a342d585261d9414c87490f160f7c26d82d5068f1e4418bc51d0672251a16ac523127d095e11089b9082e11242298a210f1e089c3ca82d50fd6172c2ca890b04ae1b1414c82930da616243c6893d12b2151c3c884e50a4615b216ac22104c70a74193425784420c9a113c6f30f120b94177877f0eca0a4c4a88527043e24cc433422193721bcc3c489a102ee19340c2878f044e04c40c1841704ae08843bf886d0d8a1b4c18f82f510fe1e643c2878d0b121e52110c86704420b6a12bc9b90de61e244d081770c9a06143c7822702fe1c640b1841714421e2c1f580b10f2a095c28182630c021a04244839105aa230c2ba42d5816213ac3a489f11159098e409881d11b9095e0c286f30f1226840bb864d0306095c46180eb0ae5095e3798789134205dc32689b90f2a161c3cc83710ae6098c1bf8a26844f172c111c7950b0e1e6201ec6f30f1204e450c82d50446240c11384fd007a16d43cb403d85aa04e450c82230f121bcc481822709fa00f43b883170efe1d9405084170b4a288c1a382570f22139c50f4223807a1dc450c89a30f2e1e64513879506c2))) (q (q (ReplayFast.packedGroup 6 0x1d4234fc6750d3e25ca4acc86d104620824abc1bd040916ee4ad85ba929f19442cc8990917714740da823c8af306dc4d345018b5215e428047f3815a1fca3bfc1b511751bfe150877e8dcb1b9437f85250fed25162cd894483430c0c4e385b4832b06840f081948fe322c44b688988a5714ac3b6452d8a5a1fc21e3c42f078d21be2cc886e84230a9c108888e92930cec1a84943928612fa4a2c2a112ce208225ac581096920de1f2883691cf20ec47382b680e701cc096490386f602ac481493f89fa0b7249dc0ab1193232415a465781ae030c34d450f8836147c2878656926710741d488d680ef20ec03b4659836a245a2abc5570cb20e1248fc4a5098d245648f83ca8edf24543b746ad9076035c35649298056275a48fc3c900560304199491d81ae030c00a440988120eb41ea49178a3a26c2329c0bd0ca50d161a280cd07a1244e016833292230a843cf490f8a6a16ca485c4d5093e12cc34785ac91a300dc01a84ca9107146c25748738172242a2d0c75d0e4a23443bc423986b208e203fc27700fd14262e585a08943134c44142138a12084a1eec3dd094108e603282388833138420c43898b920e22233c41b08cd01fe26a807e8b430bc4439420b87be082a057c4d7015d0ee61ee83b88333134c0cc42138b42084a3b1c4d113f51cde172876286f7172c39b43198b960c62013c37b004d02a605482a5055d242e0a1805b0d3522c61ef88b086b7184c0f2411f86b6047a0fdc04503f5240e41182b491f715d42bb85250ab50d1e26e8346840f144419c85ab0d96198c34689b483df07bc10348ed872a0e1a473c1d1037e1a6a1a3c3390a2225241a348e389b61d7246ec32d0662131a44cc3a707be25ba437c41d0b591f0e2a684d111311d1e28c863d8a9a168a03fc1ad0a2a01fa31dc86f0eb9072e39481cb0ca906ee31e81c50376072c31d463d8e8e07440df863c8df31be43a047a586721f0c2d4475b88c61e940794661872e19822d7c75b0b5e1ca246dc4dd095d205e22b8443102d0a8e15182ac91ab153434a86d312f5217615d81cd10b9214642887928f871b2c34686630f860eda12cc4d304b1234642c88c390fe0ae245ac885057d22ce0e781bd0d0d1b7628884df0b521a3c4d2460f8dba183c36d48a991260aea451c43f08a227f437d460f8bea183c351c3e309b60d2c351489b8f8a165448f412385ae0b740ab812288330fa420c42bd8232285400841d7857a070e0e181d70d35009e0138348911b22343c047cb818a1f2a1c4c59512520e222d7c5b7060616d422185250ea1121e33285790b5d01e603c84869127279401683cc851313ac14482088ca7033434d43b18afa15e432942558cd609541d8488d8b161eb22f6c8cf07c60d2c2f647d58daa1f52110c221054a26aa131c42d04c5222624f87bb89aa1eea243c07d090d082e1d383390416231a1dcc0b50771184636a87d88ba7174c30881e487631b4c1d848858376072c32e43b18cd61a541ea857b0afe170c1d884ca9107127c19c8969096507d619c81f48e271d041fe87388c9f1f9c1fe87d48947193c0ab813a844306bc11044a188d625da019c033006e118c380422184420ab220cc3390d16204c0d884b311061c4c25084a30831220e19c868b1026244c457487f8176032c34d48738b2a26fa437c1bb03961a6a42ec2bb0396279203bc8590572217415b403186a201dc018486788a2205e0048013102d21961a2889a90bb00a434d485b85e21d0241fc8e30b5520f61a281d5098520be0c3817900dd20b608583cd0046279229cc76d0a72149c1dd4819839e06f434d452b8a7e14ac1dd481780221a820bec17d020202e606280b90d351fbe1cb87be8fc30fa41f187d48fa7255c2d547cb817219f22ecc2ab0bb11e6e3f482e50f351ec640b84b48f570b8c3a147a180120044009865c8f130e442b94773882e21b22ddc5bb0b6d0a7e14f82ac8dd71bac35c4767914e2194063476181ba0ec60ef82f5058d031e1f683b0801b031c0064757818e224a09ac0c702690c5606383148e63031c42e46eb818e236a360c0c713411af6063893a8513031c14446bb818e1f2a35cc0c71169002606380088023031c0084623818e188a340c0c70d71004e063801283db031c0f6448b818e122a046c0c701190a1606382848c9b031c326467b818e219a037c0c700dd194e40c82ac8bb31e7c2ec87ae8c9f04ec0a18411024918ae02e824306fe00a40a144c58f5e0bbc3b343438a7e07541a184c48c3f23b439845e980460d22015c3c900560f2a2ddc43f08a20eea2d8c3c9079621cc4af45af902a12ba2b6c08b012208222a0c62b055906ce17281b28a5b162c3c7450189be12c2271c455087e114437443b1867222a2057c8a710b6158a052c0a5015e0ec223ec8c71036229a23ac39709ae10942ca85cf107d11a62128834879f013c10143c78a2e16c21c0c517086a16c21bbc5190b550c4e4ea82d8813f027c163422184420ad217fc3390a220edc147c8890b51095606e83d8849306ac15a4241879e12ec016834883b7071c12a40c7818e1f4a0ccc49f069621bc453419790d6229a063c58b0f11020e0d8888d084501fe04189ce801b003410d8241051e031c35e819705fe01fa0cbc2850a72091a03fc2410436031c35e81db0d760a3c1ad807f001a0664124838f032e) (ReplayFast.packedGroup 6 0x25fa197c4c5065d069626281a482eb13140ba474f898a211a21bc4c5086d0d5626283548ba313142e8425f898a097a304c4c50c11177e26285de8bdf13142f74063898a018a328c4c50ca111ce2628472829b13140a6428185021f6a38ec18b09151b2603586c88e070b24381421184221932359c17b00dd19662e587ea891b033c1fe88a8820b06240824387873e111424942e78876123446d838c812b0b9c04a420789ba081a1bbc2c9070d093e1648376803b144400e41738b3e093a0a3c14702e505262cf81488367166c0d94419898a10622e7c2f10b9d174e01a85d28bc30bbc32c454f85921d3a296c4d90a9d11fe28a877e87630b2c1d8440188fe10020c6c47f0319117e23f845e88b711fc22d445988fe1162202c47f0809100e23f840281d711fc075447b88fe11ea23cc47f08f1117623f845c8937126c2964495892a14b224cc4990a59125e24b852c8927124c296449d893a14b20c5c18b0a5905ee0bd852c887b10f4296443b887614b221cc4390a5906260c4852c891f123c2964491892214b21d0c3a10a591236246852c873f0e7c2964445888a14b2226c44d0a59112e225852c88931124296444f889e14b21fdc3fb0a59111e223852c87ff0ffc29643f587ea14b21fcc3f90a5906160c2852c8af30a640c344c5898a1f42290c8e10a5913162c58786877b15e4290438783620bc449d42a38a22137c0d8829e835f0f9c4c140b78d6606bc05b82a283d323942f040fb8d7a07a407d885e86b7127c26b891f0e3a131c328825306b509e619c83bd0afe1312138c511130d09561a584d70a3216544c3854d0c7a1b141da827104f21a5412a8395070d173e05a843311e1014e2e786230476045402941f38d8a07cc4c7491981ce1d9248ac2e5101917862f082b2896f0ce427084b70d221a3433386cb133a0ef2489c0cb0571240e28c827705e618f2147c433051e1fca18bc433062d236e0af83208423236c0bc857a812b084404a48df85a60b6246dc64d063e0c1435e488f89160c92117c231045e1592441c2e305651c0e0d582770e0608e241fc34b08c627a4453410f8b3e0bdc2aa810e86f70bc41bd46f38f56061c0bc86228247003c10d800d024509ee235827a849309243c945d78de6175a2adc6f30ab50b5e37982d681fb1bcc07e47ab8de61eaa375c6f30dd50a2e379828a853b1bcc14e40538de6014a417c6f312ed1d5e3798912830f1bcc0c347318de62452360c6f312510a2637982888d5f1bcc35746bd8de620ba35dc6f30ead1ae637987308d031bcc360467b8de61af2326c6f30d7518ae37986b88c471bcc31143338de60cca1aec6f306b90d7e379835e8b9f1bcc34043578de60d5a0f6c6f303d9122e379848a811b1bcc04642858de60a122bdc6f30c990b4e379867a80df1bcc03742498b161ffa04ac2e7012908e6176824882631bcc1b8837d00b6045409886230c56092c1698219047201ba1dbc7810e5a00943c94107884a173c26e83390a220edc2bd857f020d20b62c486d50cb91c362778592890f16241c643b786720fa42e7842505fe121c1db437586ea0e2a379c6f30b161c321c3c91f070d027604e81588f9705743b247bb82b61d922adc18706420a5c33d43138b360c4a134c2690ab514061778519130d03a61fb80e885af07b4187882e80070ab42cf800280eb01d41a9404785fa0b5a00ec6cf0d22140200dc0470036007415940fd905e03f442f45798af219423d5c32706420a4433d45998b3224ca3c7c2a105ca0ab2145c29d03061b0433d828a853b0c84193829d0cf51dee17889028c73262415a41e783ce255a1f9c3f3079512ee15082d086ef0fbc022893a81270084049431385d20dda016c2bb079a00b425d89e486030ae415b83010c7224fc189428b85160c7a337c1790641175e1938321060e1d5a2e2c6631231014e029813e8a1f16b428785aa898b144446d44138bb2131400687cb001a050c09e805b023219f20acc41302b1152e150859f052906462a58888830f0c9c18f81870cf5043e0c885c50afe19ba04ac59f059e223c08781110bad00e601c88df012a246a3b2c9c3138919160c383268343172c4e48318812b0ff42c4858b0b261fac27280950046033406787490f1a1cb43b88791093e06843cb859509ee0bc43c7818912ba0d241e484170c8a252c3b246458f76152e28e8a10834316c421f81a0804727941e68005004513de18c82f10dae20741bd4095819205fc416408f875e0eb4197854b110500e604a87d9053213ac3228039011d064649885c4811f0c7c193882f04d2023a04ac3fd0b1623bc3c94003849e006444782cf0b8213dc0c880950005160637f82ac87630ec439787aa87631dec175872a86c70d8c009800900220ccc1e4429f853e0ec42c0883e8a9f153c4bdc1e3099907ee26d81fa8b0b127c26a8585084524663418836919b1474453486990d20aca251c151094509ee0b68508820f23342d440238046041a139c27b04e6211a409c813103a24622e1c46b07b1052617c82cf0292170a433c43f10cd1e9628e87a4923f152448f4977843e1a0412340538d820864029446987d611a2166c5c1029616fa127c2f7059a093c2e048a3914616da4b9c9f51037206c463496d86b20d842a241ef804607ba083c9ad020d25a60a7803a92cf06c40fe495f887e)) (q (ReplayFast.packedGroup 6 0x41207fc5c903b901de3ae883b10b218ec07f400f82021eb403b800e829f132413840fd85ca0c7417e879e80ef0b0c18f403b83fe1acc192400f8eba04043d680fd00ee003c3ed877905020c7c392803b0612053c3ff8805141224fa0a7c2fd0f3e0a8424581e70ff21ae424f84d306721d040a782e30eda21a43158537033e020201dc77905fa1e7c150830909160bd440182e507da081c0e687f9093e134c19c8869033e08140d084170075073627381cd039e08140cf8736840f200c402859f0ffe1cfc0ee8775040e1db436b87f9103a1e740e485ab0e82140c2fb420189a617820d0c4cf0ff213b424f8339029e1db438488030076109449d414f85c206d4434403b85ca166c267870b0f821fe4276849f14460ce42ae84ad128e21a41d483ab0a16146c1de400f8eba1eb408080fd001e200c0d08201058e163c192814f12d201bc3dc800513f2013c101803b088e16cc3fa8379048100ee0a7818d007612e42dc42018342200c0ff8065058e080401dc58f080a1ee401d800513c908060ff81e70ffe163c2c688c50fcd07fe0c583248343200c49f85bb0341079e273852f0ada15da0d0c309100a28243ff400f80ee1de43ae87ad020203f4007831f05ea0c2417e88e10eda079c21681a083cf1e7c40285cb10da1b14369898b11e906863758740813f0f9413d400f8ef21c9438587c1045a0bbc00787f90b1e1f9c0ff82fd0b1a201404f87ff0b92068204fc09f05be139c4f0820903ce013c47e80670ada0894298857083ff003c3fc858f0fce1de43cf831f05ea122c1848805039e07743ff84e7039a079c202831909ee1b5c3a0881d0ee61cc20eec8810625073e40285cb0b921ffc0e6c4e7074206f62ba857709f609a20d0c3e704a9003e501877909520bbc11683d3037a003c17a830903422012007c2c7064a25a4002800f03ba080c043804e837b16343bc82ef036a201444b893b0ffd01de3ae81bd00ee1f6a0dec75d0f5a0adc31d858f0fce07343fc80fd0e4a1bd43a080ad127e262c3f841b987da0c5a080c75d0f5a0a643ff858f0fce163440286d5127d03fe32b82ba81fb1d7400a87ac81f714ec294801081f30e8424e40dd85421daa038c18907f6042a010c6d70f09005e1508882802b163c07d819f03e2040406e80e501ce1aec01083db01fa03fc00a87c10e161f9c31d834b0ef220643fc849f09a608043ed83fb002e1a6c0c781b910fa1db42768861100a11ac2e185ed0cda19c434585f10bea12c45068367098e14342aa832f0d7215e42e987130f3e0a9405381110ab1005e00a8925002a03ec0e3876d002e00840cf810101ba0f6c3f380e510321fe410087db07f607c431d877906961c2c3e080fd01ce1aec36a85c30ffe19d431a86b90af20c94389879f05ea122c150807101290056080802101fe03f407386bb01ca03ec1ff886103fe03e40e781bd002a257c32e40f98202039c01080fd01fe07fc35d886107fe0ff41ed80dd01f6067c07c80f70bae08061a5846313d204820ffc6bb05120b041924121893e134c13340f9804204041ff80e501f6067c32787e3110a0ce424f84d30eee12cc348866711721ae439d40218b16008207bc7fd0daa1fda010c02102421af4305810101ee05fc0c480e501f607c43f3863b0e821de41a5858d131620141dc86d50fb61ffc27388928043040407280fb033e008407c858b0fce1a6c0de87f913ca00fc3ed417d86be0d741ab845f06c5048608082c51025040642f86bd0402042407d885f0d7a040416381ff064904062c587e702420fec3ed83a701f6217c35e820102021634402870b0f820f6c050819f05ea122c17e80710f3e24ec3ff820b0ff207340e481bd0ef21db40be82a105c21d0415986270c5e18cc333898d012904862c580fb10be1af410081010b1a20143f384010daa0ecc1e18653019e032405e87ff0e2606e40de88630ef21db43fc82f5060e0bf417681a108f6048440188e9121d080607d8201009a122c16345d78c221f7a07dc0fb0bad257e36a864681f70a1c07d481390260c92462c6d51009204e4d786ba8f3b10cc409476b85c2231239fc8050b92200a1b5c3d10706022c085436786d60d9c1a7427584ea05d2029c73f0ed6014c3ce4287850e1af24abc95709092576292895e90cf16d42db852510cd255e03d8482929f0624192493f8bae23840bd86bb063d24ee14c88e1063d1dc63b884c5807a1cb2156c29f0a162024345881d055a26a44ba84c488c3147449d42918522015c125441188ba05ec0c5862305a601bc10c837f05b61044230493b836a0a7a499c3e1074e128246ac7eb100916ce22385b2899b153434a897111aa1d84266449388ca0e4424949318b161f6a494c44b0b65091617a824491c3122c0c585d6822704440898786848b0c7c190817b0d750206125824501020544470436186b20d842a1491992361f6a142c2850ae523960bd818b00dd19be337857a911f061423b4491874212444474069853a0c7c034857a904b166c41248e184c201ba46dc7ab063e062c16948a980ca2462423c1850c991c0e05587029023111421c87b48fa31b543d046b18b9a1ac2262c4c5129d0ef626283bc86b713141ad4095898a0252287c4c50a1d023e262808e84e713141394147898a051a3c3c4c51021155e262855684fb131413e477f898a) (ReplayFast.packedGroup 6 0x67c0c982c301020892147c5c90a220a3a18ac315097d09fe0df8756834309fc0d0425184a2068202fc05f03410aee15d81a0850b0a140d043bd8cf206821dcc8db03410a4614881a087631bac0d0408181020682116c22d0d910eb637981a08247048c0d04301845a0c021d5ca1303410b5e16b81a087531eac0d04131826206821d1c82f0341076611681d8871f215c0d04381941606821bfc8e703410de650a81a086cf21cc0d0436390520682006c00d03410d0e1a181a0826b04d40d04315862a068210ec21d03410d061a081a0801708b40054361932a06821adc95103410cfe31281a0862f188c0d0431386fe06820f6c1ed03410c3e2e381a085ff0e8c0d042e1861e068202cc0590341015e02b81a0842f085c0d0423b84760682141c2830341087e10f81a085bf08b42a2405b80b6068210dc21b03410a3614681a08597207c0d04247848e068202ec05d03410aa629f81a08497092c0d042958a4e06820dfc1bf034107460e881a083ab07540d041c5838a06820d4c0411271044645e85b68147166c21983bf0cd2198c31886cb0352005a04cc2a90222028c1d780990cea0f5a103c3ff0936125c1b8838a836f14f40d041a9835212ac42041a98cc61b2c32f81a9036e166c1508841052a142c28d8206858b0b2411c421984320682134c269030d026e084809b02150b0e4a581a084ff20f4028406380c609fa104c81d04110b0627c83d4857b019c035818c8527122c18f427d8ed21c920e9c1d3034109ae43a81a084c314cc0d042558ff613a43af425183021764209800d087a113415e867c8487205c38a423f89c21fe211bc5950b9605b423583e5137d07060e081a084571e3c411891483af2594429887f03ad08a64a6878e84271be415c41f5893e177449041c984ee1d1a0bec1c9034101862ba806101d715a4075415791de162420141398b121c8206ac0450e91017e20b80d502ae246447f813908ba10442c5858902f6062c472899b0c460c7c13082b70c4a0ae41bf819f038a0744050805f048e140c38c82ab02fa1e5c3b8879105d612da0bec75512661d6209cc875030a1bd409c82bf03a2080a0abc619107621d415c80d702fa0d7c2c5881081ab252c33d862b064e1eac19083a30c46057c0ab81f501aa084c22283f90716126a109c83b10ea0ae40bec0d7078605f206ac0d50425080e1ab835d08b107d631581f512321eac4cd867b12960aac20b85890405084e15f823f0275080e3c987970ee21e343cc887b05d602b41d383e10b92235a0fac321064e0a343d5867b0746023c0fa845d03ca1c620fac62310ea1bd430684a3047e0afa0f2c3ff0ec901ee252821280eb01ec03a41df8f8e1de20edc4a703c226ca0e5c34b03ea0f720e3c62b0341069e21285a883371b1c2414199808617ba0c9c293034105e622888f282ab165436586ab0db216a42b185bf082e124a0a0c06502f21f2a092c5cb0b2a0fa421281ad0f4903fe2e585950cbe198c36986cb0d0617042d484890a8e140c3c4408f86420c9c486815b04b601ba03ec1890641007e288859b0b4a07c424f84d100fa007c1d888cb0d8a1b3434a86d30bf21fac2a685c1125e234417c8220803f07c403e81a1051a134424f85110b36049c00f824105420b9448a80ff0d8a1b2c36681a9036e1a5414a868d0bf223444c28397076a15240478704803f07c403e823703420a3412080ff033e12a400f85110efa04943538984824b1df434a86d311221dc413e81df002a0f3a07fc5110b36278c4e882e50d1a1df4017c6ab1309007e0c98199000e00142c3802f03e2007c03e81a1051a016c0e3890903b501f6268849f0a22166c17487eb0b9215342f080ff122e1f0c0a783b50dda094417c81a700fa09540f2401f8b0e00bc2d2855d05960e3c00f81a102aa08a43f580ff0f86053c17a826d03be0c741358680803f0a3402d81c703b608ac12183610a8601ac0cd837d024a080c00f8140805f14440f8802f0cee0a8417286470b9209c436286cb0d9a18cc369868d0bf205cc0a484d113ea0b020ccc1930d7200f20c9c1f10e661cf43a082c3058a1d0c288859b0b121cec24f84d10696072c39c81990672229c1ef83a70ac21a243df82ff052a1a541ca841d03260d6a163c58b0e59072e0f8885903950b162da82c5127e1cb2162c55d0b6e07c442c81cb06fa116c403896c85871d0439e87eb0e5608dc3a182a10b3e0b0c2c4873a8587127c46386970d16176c4fa83a703420aec39c42378e5608dc26882c2846f172411b42c38a222454365868d058627d40d042c3846e08b428889150d9a17e436286d30c660b9415086e303e2052449782c18a9a08820e5c83b0396265c32a42bb8b6e284c27140318be217d401842a5869625bc1ec83ad01c21d3a103c3ab07521e1a018c207006217ac30a4297908a2462144c5890fa90a1e15587cf0e4909f60c18297114a0c7207bc0f70fc509ee007879484d30a1c2ad4267889e16da12ac61308e508862b282210ac5094e19d878684830614193422586420c7c0bd857a844301f413e420987020bc44c982210aa21942103c4c70996094c0f242059396199440a896b114d07fe21d85b683cf165c2a487d283bb0f9c1a5840907ae25bc30480e1067d073e25484ee839b111c2d841a18f461db2082c52f09ca047c4a1410187f6)))) (q (q (q (ReplayFast.packedGroup 6 0x279a01ec1b50a3a19a43328631102a12d44f3403381aa0ce42548895007a164c1fa83ed011a1fac2d28031003a064c06681110f8e0ee4058879f020a22c432f86690cd6226c318803311ee028c13286b6820b1c043db80a30e75035601e83b3112a03541b080d5003a1f1c08880cd112a064c01e859307ea0fb40ab808d0fd616543f1873d074e27ac2e78503020a06b206ac8eb01aa00f42c983f507da0ecc0ab808d0fd616542c384db023e250c281810d0f8e061c1e289eb0ea9043606a84db0b16062c3a488950b160aac0d680b10b0e047c01e83b31286148c2c98157011a1fac2ca810c81ab225401e859307ea0ecc0ab808d0fd616542c3818f055602c40c588eb0b16047c4a185030a4606b406a810d85321cb43da828b030a10f43cf86ff063e03fc41082f5091e189c086841481ab02c41f686f10f1a1cb44db80d50f6a0e9c1a5828b0b021d6c20388d90f3e18bc06f842f128a17ec4a4814c835b00c413289f2831702c444a803d0b260fd41f6808d02ae1fac2ca818b0fc61fcc4f586690a0618c43c8810505320b143ac418b811a0fb41d987eb0b2a161c2c5818a831f061c01e859307ea055c04685870b160fb41d987eb0b2a1e440c5c11f1286140c4f5878c807b139447584eb099e0fb40ab808d112a0ce401e82b101621d34373818b032604441dc872901461e7a0c5c0b1093e0ce40da851d10d2160c3b3403d867213ac26783ed011a1fac2ca88950f8e00742c4851d114e1a442fd813903161ca4423803c831701141a887710696211c39d4157811a225401f822513360b4c0c5829c82730bcc0dc4111912a064c1204105892215da066c895003a064c1dc89110f8d02364938105019a12a4046803104fa162c2c481cd12360fb409c878c820b0334046803107b60fe448d81050b161e5c13e80ad06720e3c0ab81210d22199c0884157833e06d415b87c6820b02341fc891b020a2254066858b006209f41588770820b2254046810502ae099c3944157811a22541fc891b07ea0f6c06682990272090439d4139874e0962082c743111e1d7a066c08d0b0e23ac272858b0b260fe40828796811b0234066892711d6161c08240cd924e023406685930b1613943c840cd8b6e02342ae843f07821b940664069835601a2066c58b0b2212f43c8408d811a0334493891b0272055a0bcc58b0e91055e0ab84510b6d055e2db895d0b6904e644a80310b0e13ac14c858b108a05e407580ff057a23ea066c927076600c40ab855d011a033410285ae819b023401887270e2e23bc2c480cd0766100a066c031027102363f58031011a1c9c066813990ce1c7a066c1cb0271023604680cd030f22542c58770819b162c3cb8205123616d42db852504ad023644a81b1011a064c0a380cd02da093c171831f13360bf41c78796828f2254012c3b1004903361c78742811b0ac40d88927052e0b1c034c16d05da093a018c895006213942c389630b1604143cb8587006213942c5859307fe047c4b189430a060d843f583db0b12246c07785cb0b2a10942d486c50d9e19ac369868500661e3421285950b9611ac4058877090a255c11382f3028d00fe17282e9003a1f1a01cc5b7060216d2002c00500a2026a018c5870aba00c41ff889511de164c267803f129e0bd401c8069091602343c887490f8e082c2c481ad0f1901a601883ff112a06244778593007e253c03485870742126c24e840f090d023624587910e92071450e406980ca1eea01fc1890af615ac0a0849a806303bc2c38069011a1e7c2c587990f221d242cf849f09a623bc1ed83fd07ee246c3c68339074e11ac1a5803f11321fc416080190ce20a9c018408d912a01a41088a17030d01a644a80cd1336061c034808d053903363f5858b0b12167c3c886f10f1a127c269834b07c611ac0e5878b07fa123401187c70142033405e82a1037606c443482b30d0e0b0419b833d0c62063c19785530d3d072e1f181ca84c719ac15241e58156098a0e9c49f09aa23441a588cf098e078427a832e83a313942758758838b06c401f41bb8aba06ec1db879705da0e3a0dec03f0fd106b60d6803f82421a442fd86890cd60ce41a5803f07be0e9c44c83ff069e120425041bb85e20eda07fc1bd0649032e132800e817716dc18189fd08761bea00ec2b9003a02ec13580cb037500761df82b904d603fc306801d123202840f28715056e067c45b8665102a04820dfc26d0da624d418f40ff803a24641df84a90fd607941f580ef112a0ae40508589056e100c0e2870d071e064c1618927063e058c21282f501fe22ba07ac5c51201017e45f895501e900762c3801d075609ac41d805f087e114400481bb8b161a1a02fc5b7003b079415b819f03a607440df888d00be212441d86af0d821dbc0dd86490c8e0d741ab835f0d4218641ed83f10b2a172c374865d02da10b4235883710961a1417a801d123a064c18f41e58b0e082a047c08f05fe0792105c7c9112a09ac1e785a500be0f0c48c8589077e0aac1478249058606242c587190f1a1dc4056820a879f162c3cb85b706060eac21d87b4851f22541358589077e0aac2d2859500be0f0c48c815507fe162c38c878d051e1dc20aac5110b92164c26782b70a9a067c0aa868d13a10f0e1fc86c0877f0cfc475420b923222c433288150416229c09082490a06) (ReplayFast.packedGroup 6 0x1b2c34686630312008c03580b70762023a035c0b5086609e2025c8d50046001403285c90b2a0ffc02887c70096235400282710d96144400280230d1a229a025c61f0302094420980c5082e042c02583390dba1d2a032c00511aa019401180510f8e06d417785950b920d1a032c8d507fe164c2678005004601443e381b50b1206f2028c01d0a2a01441ff858902aa11f43f440518b9a007428a8397009b15340574005800a0ffc46a83f7004a162c428403b8c4e1b1404f4005804a092446a80050b9200ec2ca80230a9a01442c487a9004a164c27780150fda1f8c1d383df06961d142328207009a026c50740518b161e042c480250312213c0278141071a0d64207849d07160244193404f831216242c58025040e126c032808b12f100ee44a8023000a2354027884f0b12054c1d987e1084a19642ca85a5007611d42a683970daa146428b8507109a1edc380801d075a034408f87c70f3616b2027c0250b1203da002c02511aa05d4002403b8daa1d52002c927000a02ec3d44005924e162c2c48005109e1e42002c1890b26009427781b7009e0144076809b000a002c0338089121a00ea028c06b02b608b401d404f83121d940848089064d008e064891907fa008c0f8804f004a235409a805102eb162c0abc58910a1051e36a8710826b1ebc45187a88193008c48c84a907fa07c4034c0250e19008e0118918805b0a341934023804a092402788d500461ebc45186fd07fa0732011c8d5009e00b4012824900461d7c034828d0b120c9c3f486d50311008e1fe80250492162c2c48521060616dc2da843f028e213c455826900461e7c05e80c9075604d44af87a0828f1d541fe80250492235436a805081930ff42c4858b004a213c01181cd0142037407b4069804a09242c489630fd225cc12a402d87fa00b2027c8d5004a013c1fe83f707fe1f6436a864e809f223446a814702a617242ca8025031200b4034858b0b120144455884f13ca02f40648a0f009e081c23289210dae20742d6841707920e0c24e406982ae051c01682ab11aa054c2e48753109e1f5c00f849f0f3e08040344157828e07c448d80518b12162c2c98189004a13bc4328157017a014408480ed00ca0504103405180a20194045849d093610e41c64157831201c41e5805108720194045838d093500b62c987c71232033c0164153804a09220a3c58b0b12235401288508273009414487d882630e4c3a7411f89b2153436685f9072e159a088c0c9016d043639880b6820b0a5c05b40ff889202da07dc81d013d03ae0f58217033903561788433016a07a2066c2f110120822063c185016d02e6175880c816f0b1c3a040a991ca0d6a051c2150975027e054886f078e154405b8650811b06240f6408782d21d3a040c1c70d7a0c14141831e80ff172403f4069851a0ee2003c4e90b16213c1fc88d30dc2001c0f7400b8b6a002c07d4061804a216a006c2ef05ca0094392879f02fe003403080b900d21a6c02d813b023a04c40048295074501a608c83790276016402e82d3120e0eea030c00d017223e41b3404f85de0eb4397403d804a16ea019c2fd06b500c62e582f108d100ae0f18174804b00c43b48025112a02343f58033093e00ac2e5803d0f8e08040c9858909a60fbc2ca8327063e058c17a804f008a0b240d883770e761b8c399872d08d60c644e9884b0dae1cbc21482ac809f162c3a48895011a1fac019849f0056172c01e87c70402064c1938031004a0c7c0a8818d010e019c27589cc804b225404687eb0066127c01585cb007a1f1c1008024807b00f448d8619011a00ac027842d058d013e0468033003a147444a803d1236127c26987eb0056172c2ca85a90d8a1b2c36786950d1a1a1444484af009e058c0b6832705321864394404f912a1624019849f09a61fac046802b0b960fbc41b84890eaa0d3427582990b16254c030403d811a00cc3f5802b0b96165444a8425007a1f1c00e851d032d00f619c84250b961654058803d115e25040c986650a062054090819f064e020418f40338b161fac046802b006200cc0e885930b12100c027801d0c321cb41798749078a08dc3f1404f806616240e887eb011a00ac3e38791009e1cb404f878c809f164c015803108061d2444a8587023e00c414c889d00c203ac07f86810306013c44540338b12136c3f5808d0056172c1f7889500621e442728593080600cc0348429085a1cb414586190f3e1f1c0d682a103561a94378878d0f06189c317846b06961a6433585fb021e154c02182a480d300cc0158031112a13942c9840309b61fac04680690f8e1864396816d05e6172c1f785950de21e343c1846b0d32066c41b85550aa60e4c1cc82630cfd01a60f885cb00d227c417781ab0e5a150414586fe8067225427284db0fd6023401585cb003a064c13083630f8e06b42b7819f0a8e1dec0a386990e7500ae019891b07f2162c2c984e50f222254019891b0b0e16241fc859309ca00ac2248417099e23bc2c581570fd6023424f80a3003a064c06687c7035a0ee43cf80c70a361d2439681b10156005c43489450c4e0cf43c6869503a5031e041882501561ca2051c59503221d22015c3c900560d241ac839f070e054c24e4033811a1fac2ca889501aa00cc01e858b09a604e43b8403d8a3a0ce405881b5007a031c2c1857f0f62)) (q (ReplayFast.packedGroup 6 0x229c3448695118e015610287e680a3062403e8327045a096c0e2402f8456008c26882390a9a172428a86890d4e1b144e8822f130d008e1248023111a018411f4023849208e4115802f0b2a008c179842d03220142011c0250046015406287da80ab014411c8125005d01460118239005e172c2ca822b0a3a009403b87db034e1b2c346802500ee1f6c466822a805f009401781430472008c1158235007a05d402884d5023d014611a888d02ea0094028800f05320c9c18f803902a207140338126805f00bc00287fe805f06e4446402382a601540ef808304f607c43ff82390b2a08ac28e82ed02b6050444688890322008c349842d08661e7c31887db02121c9411f818907f600ba02ac153030e00f411a4023845606d4211805500461a4a02ac0a701660a8411c859f05da08ac0da84230d121a4c31981950c4204a42ea8055041e025417c8472830f08d40a9822b0ffe02240ef81ef0107054c12081df046608ac0fd81f1111a1f6c0c381d102860a1c022823f05de147444480830d260a8430d879f0d860bf4136823a830f08ac0f882390b96084414384e1030d084611f87ff04222232120c153046607ec44687ff047e0904063864c848308e4092c125045500f601e87fe8467054c1198234822b0c8c16c81150af507ee44681fb018e092423b805083f7077c120823505de08e411585cb03f621c2120c175049104be09782da81a7034c34d4237820e050a04dc09b0ce508d64018025100108ce3ff81758b6a16dc04d817482430484337831e83df06d421381ef0b060902118c7ff0373084411f41b382a609ea01ec03d0fb504860dc82370365047e24f89cb067219a433285e7102a048425782330462047a094c23502520b42120c3e9094108fe3ca80250f2507ae2da830305bd027602c81eb013a032211dc0c7064508e63f5820a81ab09240d884df0a2203520e8c0ff018e0fec08881d1093a01c41b785e8840708943cb41e988761d420c2c22b09ba0922017c8a905fa00ba05bc2f108660fb441a405780b2032405b811d0232116418980570436080a04cc11503d1009e07f83fb0222009a03dc0c7075101961f3834b01320e9c313862f101e152c333807b094e019442a836904a505361f3834b01320a841d384d70dee23c4313862f083e10c40c2854b0cce053419d8854838f18042a7413b838e1c7409d42378af61912115c8eb0ff1073e0e7805d0191089e46f811500dd08960e3817703060c5c149413b863e0c8414188e481cf045416c409381ce04ea02bc05706fa0dc4049824a83ab07541548290842f0014401421590b21ab2013c1d1004e0322105c12d0f29082611c827a840f0ee43cf42058b1e1e52100c55d07da050a0d9c1b9036601ba0fdc68f117507660f8800e835b06240d6848b060e0e8424d840f0b1e06ea06cc2b70572076401480d883df06d405a88b705da21e20f5c059027d07a609f823b05b5079e08883f282c30d2c1f38350829716542a689210e6a052c139816082ab192c3218631103a03340aa82ae83bb023c1e541d1822203fc1e840d18436048c08e82dc80bf0fbc02281b109be1734055816d0a9e181402f86010c0610ac34586830a0a03444be419d83a216da0c6c1450bfe1b4c166414587da01140a288ac82c313640fd819d0ace078c1cd874e81e3145445386910bf60ce426b83ed0696157c0b080f106a106161a5866b0d2a247c0ee41618a2a061209dc311022a0582093c1270319036609380d8816f04ec05b413f827e02da09ec13d016d079622680b682ef05dc05b405980b202da02dc05b016d034e06980b68307060c05b417f82fe02da0e8c455016d030606080b6817f02fc05b405d80ba02da0e7c453016d072e22b80b6823b047405b4133826602da09bc137016d045e08b80b6822b045405b412f825e02da08dc11b016d046608c80b6838b16f418d41bd8b7a11e20ddc5bd071906e618688d483670c2c46a41ad861223520cec50703cd065e17881e481bf13640e4409981be02620c7c2a10365047e213811e8317070418a40538326014a0c3c2ef08c106161ef883e82130b2408440eb838203aa0c0c01d06fd05e6012853882eb009429a40cb803a032a042c08506e900162c3800481f7202407d415b8e16009438341558aa215f444385ab0a2e10da085c10b10d9050e39280250e4505063e080250f7904d622883bc825b163446a40038da618cc15082e50006208208fc0ad02da04b2085c91506da10da082c0ab01620412084c0ab047103de1fd80ed88720f2a06bca01016d032e13588c28193050c05b40618c9a1c74112400d81de003403040c58c3202da061c5cb03e2077c3e787a70ef602dc3ca86bf04561e7a05dc8230f1d027e1b98025047d026e22180b6812309fc1e6408f888202da045c0c301ae1972044c1ff011101ae0128287059201aa044c95b004a0eec22588f280d7032c3ca4065815a1032028c1530eb9013e0bc875c80970b4c16d402f8af6253a002c025000a0922011c631002d007e13380b6800b007c002858907fe22342db82e7009d001600288d50046007c4b588a70d1a00ba00fc01f000a012c0838022809723540a3801f800a00941ff8593039e007c3d78065031200b200fc06511aa008c00280510f8e172402583ad0f3e007c1d6879f11aa17240028511122a) (ReplayFast.packedGroup 6 0x77c03381b10002009c2ca85cb085a0bc41bd890b0d8a1b2c367866b0d2a1a3434284230a360cf42c787e708d6074c1d24079845606c4000802704720b243bd40538456008c11c80470302077c03381b10002009c164877b0e1e017c11a404d8472009c01180410d3a0eac2c487d0808f08e40138a09047d01060118134806f0ebc0714001911a0084011822b00021ecc3e0814105761f14288822b000a1c6c198832b065a009c04583ef0fdd004600883288003011c0118203010201340138023047208ac2ca85cb011e00dc0c0800103be0b240d8822900821444435859c80831e7c04a803780422462000c22b011e135411c80270b96165402680230302077c16480010a2216740c78036800308ac0478023010206040ef81b1009a0b2426a80270472172c000829f05ca1e7c0a980230302009c11c87ff018605e403e400182b6008c040818103be009c214841b082e08ac04784d50472127c2e58595009a140c28585a700021e7c02982fd00c60c72000c22b0ca2024431685e30c5e1a1431386d30c660d5430e825f03620b240108027004608e423682a102e6152c3a78001073a010423581fd07ca01e203ec2fd061e01f204ac0230302009c11c80950a06092401280c302f1025601182fd061e162c03ec0630ffe01f40c9806904360b6c0998246812306c41648639104d023e0338080811700940c240818472009c50483b680970344034804b02ee060c031806f05a605e410c811d05b5012e0c9805100fa0a5410f824700b204dc025407d80a2073c04783ba80c705dc0c1831705a601bc10c812f048d0006000809701450136045804c808f067401080230b6e0eac023404d8f2a001438c402f842e1c9a010c063004a0924031858b0766018c03e8023003a1f1c01080b5004e109c115804d005e06c44b5829a8043008c4468225004e0ecc026802f0456008c031801d0f8e0ac43c1823900460ecc446806300fa020401385cd003a1f1c026802f04561c64378817f0b120c843c682f508320082040c3ab0f3e16dc1d6824280fb01343cb4063804e013411c80231006018c2e6807c80c70134401802300c601f61c787fe80c7018c013807d0cc208aa03ec02300fa077c135821280fb009c1d9804d005e08ac158806380461c9444680810f290136011822b009a018c00e87c7056208ac026802300c600743e38025004e035411b8063112a05fc03e823900c62254115804d004600743e381b1004a009c21285cb03da1e7c172886d10161b4431888f70142024407487e4812308ac083802680fb08ac0138107047d018e446879500c61c9401382390b9601f4056842502da03d4501408b8046089203ec02300f9018e02680630f590136026802680c7008c06581df00c60bc4172817f07521e7a031c70b0f82009c11c85cb0b2a06941154027804e246444680230456018c00e808b02761f1c13e8153016216242af878c81170014031407d844a1e52039c099062d018e3ca888d004604ea028c0c9027a016c08c811d02461a6a01ac02d0e91009e44680630312009c031800503120fec01a802300fa01cc3ff819300a200d4031800500fa0fec11f80738472008c03981df05e200143d38897045501ce067885301220afa031c02300c606040ef40638046018c11280728107122c1d0809d093101ce11f8035013e08e40418595045614442e4808b05ca167401bc54d0d121a342c286d30d5600dc2f94063845600d40d8809f0472020c2ca802305e2022c0a0815b02860b240558045056a189c317862d0c6617942f1881512ce07e4126809501361e7c03184350842127c11e81e1141a142c08983550dde12ea031c12b00c605ac039409b85fa162c3ff82e10151025604182f1047e022e1158035010607c411c85c905460a1c164876881071484496407f817a0394080407781a201da01ac035009d01f6290880280ef03241e8813d00b604641994035806a019c2908796806b06cc0118239045614442e4888d051a019c03b81df0f2a0ee44cd86ff007e2454268854d029e1f0c36286cd006a093431986d30bf205241104077803a01da034c0c101a5019e2c5800e80a3253c24581ad01f1013613d8153141208e2023c1cb013500be11c802f02721f6a017c22b047209ec0a985cd072e153405785030b6a051a011c22b004608e4017807f00ce249c033804d03be011c01781f100d20fe400280d9003d01360338927008e00bc0338023003e1c0c03e4047804608e44ff8066805f08e44468023009e011c2ca85c9009a00bc36982450e69011e023804f00ce013402883f910ba073410a40518456008c033804f111a0134002827d0b122464078893f0f19013611c804700ce013c02680230b121b5442c883b011622d2026c9190472008c2e683970456008c28a804d0471011e11c822b0046077c0da80470b2a172417789e2808f077c02380510a42019c11581b50472008c28a8589139e206c3f440478046077c11580510106019c00f8589000a270411581b50472223401185150aba273c06e86890f3e1a542da81eb118e13f4023878c81071f7423f86890d2a08e4033822b0046231c388407d800a09f2033c239004608ac033807f04f5019e03388030a42008c4f7823880a3008c1cb823904561d8c0ef403980a200e403e406784561f6c01182390a2a))) (q (q (ReplayFast.packedGroup 6 0x1f9c1a583a707be1d1412e84cd08de11c43628551078e1d3c17b81e31071003611880128013007c401818907f6002408880ff01da020400c855d0b92135c0068010803306243ff8497093a06ec1d0815f02ba20c4081401383be00043928795001e004c4018089013e007c38187fe8027077c3928795001e0b243e0870b0002004c2e4802700321f6c14080b707da00a43cf82e51042256407d8599101e10bc30b86a90dae1b2c2a8814a803317242a685950e4a003c02282c909b61f043858019019a1a5c32186d70b7e163c3f3834b07ce00840d7402785de037a00cc0c70766003c0f8855d09e2172439280450592136c3e0870b0b1e1f9c1f3846f003202840348097004e026419a80af02c21e7c17281548033006407f83b30f820324028813d00b2016c3cf802b077613cc045810b033e02ea015c11b022e0d74054806e80271e540ef802b05e21c9405587ff001e0114164801302c600c40d588c907ce280a018c00102f615ec0b181df0e4a02ac00780450592163c3f383e70c520a84103401383be00ac178872501561ffc000800f008a0b2426d870b0b1e1f9c1a583e7002606ac10488c90c5e18b40b2816b0bf6178c0b0835303f20d940f1855680270f9c1a582f1015601141648013032600cc3cf82a1104218a4313862f02ca05ac34a85fb02c20d4c1c883650ae6155c2a3897a80571ffc392800f008a077c16484db0e16000401587db0502080401882ef03562324450862f0c5a181c2f1814500ae07f2018c7ff0002004c0c9803100520c14183848b07420164142824709fe0b2a015c7ff001e011416484db0f821c2c2c787e706960f9c01b82ef035600f446482b50c5e18b430385fb0bc603cc03a81f901c200aa01ec1ab07ce0d2c0638045059202cc3cf882b0c4e18bc31681950bf6178c052816106a606a432d8365070900de07f80c70ffe00c402580828063064c11d402184ba247c29688ec8033019c02981cf01820d5a006c54d0b2a14641778077130e0e4436284950da6248a004c0ff03cd00063ca812d1412000400d87fe80032824004880303be0004177801880031ffc004880303be0004006801990160152000c7ff0026002440184250b96077c1d98725050201ac01889590f3e018c3ca82fd015e0c3c000400980121e54502803c80131f6c4f780930f2a0064077858f03be008438587c1100609ec3ff87e70b2a172c17788e30d6a0d2c235869908ce15542a980370c1218dc004879f00e613dc284816705f500262ca85cb08d600dc34c85530aaa0bbc1a584670012017a01bc51f08520e4c4c0400985421a642a9855508d60d2c30485d10bfa18fc01b86270c82002402183510e9e07dc307846c806f11ac1a586330cd61b4c0a4896f006e170a02fc2a103560bbc2e5882b0452189c31784290c661b4c2fd860902920662010c58f03be1c2c3e088030ffe1f9c2ca85cb11c61ad41a5846b0d3215542a98021085a0bc4284819b08ce05bc0b381308043004c0c985950b1e1f9c0bf804b01fa0c743cf82f509160a8418c80590dbe091c31a820c8033077c00c8093050e1e5438587c110061c9413d85950b960bbc1f7804511c60084050858f080a1f9c1a5846b0d32119c2aa85530796105c0cd884307260e64043402183560bbc15a88c90c5a203c0b881690bc61b2c0fc850f03c6177a00cc7ff01261e540ef828710061c9413d85cb11c600640cb81c6803309ec392804507de200c2e585950f821c2c009819300fa1e7c172858f080a1f9c1a5846b021e0084086841710da2564114819b10861b4400c81a3073205a4318877e8043025c029805f00420eec19a81dd02c2028432586311041008e04b8022812707643ca40778a320bbc1da402985fa00a2039c12102fe163c17e80af037a0c74049857a80bb0adc15c80bf00ed015e137827480070b942cd82a1007618cc369800302920b3c2e08905101e102c36583888053031c057830f013a0eec0f2805d027e01cc014805080030eec17e82e1113e039c1138119062e015c00080da81670bf408a4029849600a408c80da815f0bf406b404783fe011c2da40ad85aa24a2000c1d50001001e00380008017002c00040a981d60002053c1a10001028e0be8000813f06dc000409d8a56000204dc1d7000102660c58000812f07040004095867e0002048c84f0001023e4fe80008037258400040098012006a045c381000102061a2800080f322cc000407783860002033c3430001017e10e800080a70d04000404d92ca0002023c9bd000101061e28000805f2304000402789820002011c4bf00010086261800080270984000401183120fec08880ff027a20cc03b815906d61252004c4a90003008c01080010f66009c020869d0756004c0048010804f00043e080050e36008c00e87c70f8a1e0c03c80668003008402389310046009c01280010082013434e83ab0f99000601380050456008c023818103be019c0d88053047200041158143005e0bc444b4027808e019c0f88023047206040ef80010042009c115870b0102200c01e808b0e4a0a1c02f408b8472008c4468021007a153401385cd0e1608ac03384d50302077c0d8800105ae1e7c2cf82e30542163c3f3846b127a07d436f86d70db618c434585f50566108c28281db0166144c19740818456008c11c80470302) (ReplayFast.packedGroup 4 0x135c0038589033e0ad431386950de223743c580790f1a002c0a6899a802b002400885210027249c00040118006003c26b80010f8e16542e482ef0a32140431e81bf0d89000e13e8001013e249c000800900221f1c001858b13e1004605180068007003c2e480010f8e004400180b71235000e13e8225013e1e5c00087c700120894063802d13e20044007854d0b2a172400980150de21e0c3c5878d00f60fb4058818d074e0974237899b128a000c49b84a505ee10bc3a740158026003c2e4859500021f1c0048225018e00b44f8801107ea1bc43c1878b00f6266c01f89370076105c3698923092d004e0048225018e00d2008c27d0002009400483f9002202442c5809f001e1f1c3cb89f109ae17241788749008a162437887830f1a03341a583e70d2e185c32186a90dae247c2378983072a052a008c0c701fe125c24e8085019204fc060815901a20432007c15300010026000858b001100361a5846b0cd61a5436986a307b21d8443b4009800200940ab40018416077c00080130f2a003c0068009008e009c4014009802a1574278854d001e136c04f808d10061e7c2e482e50022163c004807f0fce0d2c00c80a10ca6008c28180b90b4607cc036401981ee01c404e80a70092008c34d40118b9216542a6800f09b61f0438587db0b1e)) (q (ReplayFast.packedGroup 3 0x88c0018009042e002400581f10002032c003855d0136244c01c8853009a20b2005c0ef00020aac02780410b410026003854d000600043ca84c50e321e5c00e84d7008216dc04783030e92095c3da827712321ac40ff4007800608d400d87928007000c11f84d900021e5426289030039001604d80008007013c017800180021fac00180050001000e13e80010b16000c00087c70012003c0088013020a007c00a801913e21e2c2c486f10f061e34003819f00f2002c4cd8065002d006600780010f8e000c00480110026007c3818019015a16dc04781e88033005400087c700060024007854d0022004c00f82ed020a) (q (ReplayFast.packedGroup 2 0x162c0234001800224ac0014001800604b4001858b0002025400382f3001209ec26d8001012a07243ff4009800a0184001400780ba0002002c003025a000c2c580050006162c003880300361ffc0048a06800f0004001805d0e4a05b41f7827b0b2a172c21680070013163c00140078fce20dc006867e8007) (ReplayFast.packedGroup 0 0x223400280030002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478474 : (runProg 6 (evenMask 217) (s2478474,get4 s2478474 0) p2478474).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h32 h36 h51 h58 h60 h92 h94 h100 h122 h123 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4163,(R u1 Z15 1),(R u1 Z15 1)⟩,Z999,(R Z2270 u100 100),Z3433⟩,⟨(R u71 Z362 71),Z1209,Z2437,Z3759⟩,⟨(R Z593 u92 92),Z1582,(R (R Z2748 u113 113) u125 125),Z3923⟩,⟨Z797,(R u101 Z1941 101),(R u57 Z2927 57),(R (R Z4035 u27 27) u32 32)⟩⟩,⟨⟨(R u65 Z64 65),Z1064,Z2339,Z3534⟩,⟨Z440,(R u57 Z1242 57),(R u57 Z2493 57),Z3805⟩,⟨(R Z646 u69 69),(R (R (R Z1655 u92 92) u94 94) u128 128),Z2776,Z3952⟩,⟨Z865,Z2057,(R u57 Z3123 57),(R Z4066 u32 32)⟩⟩,⟨⟨Z158,Z1121,Z2362,Z3652⟩,⟨Z473,Z1384,(R (R Z2591 u113 113) u122 122),Z3866⟩,⟨(R Z703 u94 94),Z1755,Z2799,(R Z3977 u60 60)⟩,⟨Z897,Z2154,(R Z3233 u59 59),(R Z4097 u60 60)⟩⟩,⟨⟨(R Z296 u69 69),(R u71 Z1169 71),Z2380,Z3708⟩,⟨Z500,Z1505,(R u36 Z2663 36),Z3896⟩,⟨Z754,(R u101 Z1901 101),Z2867,Z3998⟩,⟨(R u51 Z921 51),Z2227,Z3333,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1021 u92 92),(R u37 Z2278 37),Z3456⟩,⟨(R u71 Z366 71),Z1215,Z2461,Z3775⟩,⟨(R Z597 u92 92),Z1586,Z2757,Z3932⟩,⟨Z803,(R u37 (R u7 Z1974 7) 37),(R u123 (R u121 Z3028 121) 123),(R Z4040 u27 27)⟩⟩,⟨⟨(R u65 Z69 65),(R Z1074 u69 69),Z2343,Z3564⟩,⟨Z450,(R u57 Z1254 57),Z2541,Z3827⟩,⟨Z657,Z1659,Z2784,Z3960⟩,⟨Z873,(R u57 Z2070 57),(R Z3179 u58 58),(R Z4073 u32 32)⟩⟩,⟨⟨Z178,(R Z1127 u94 94),Z2368,Z3658⟩,⟨Z479,Z1408,(R (R u51 Z2616 51) u59 59),Z3875⟩,⟨(R u7 Z720 7),(R Z1761 u100 100),(R u51 Z2807 51),(R Z3982 u27 27)⟩,⟨Z903,(R (R Z2164 u105 105) u122 122),Z3266,Z4102⟩⟩,⟨⟨(R u71 Z327 71),(R u71 Z1175 71),Z2385,Z3715⟩,⟨Z529,Z1509,Z2688,Z3900⟩,⟨Z765,(R u37 Z1910 37),Z2888,Z4004⟩,⟨Z948,(R u36 Z2234 36),Z3341,Z4145⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1028,(R u101 Z2311 101),Z3500⟩,⟨(R u71 Z370 71),Z1222,Z2479,Z3782⟩,⟨Z605,Z1591,Z2764,Z3936⟩,⟨(R u1 Z817 1),Z2011,(R u123 Z3086 123),(R Z4044 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1094,Z2347,Z3570⟩,⟨Z456,(R Z1312 u58 58),(R Z2563 u58 58),Z3831⟩,⟨Z682,(R u37 (R u1 Z1678 1) 37),Z2791,(R Z3965 u32 32)⟩,⟨Z879,Z2086,(R Z3184 u58 58),(R Z4078 u32 32)⟩⟩,⟨⟨(R Z190 u100 100),(R u7 Z1146 7),Z2372,Z3665⟩,⟨Z483,Z1472,(R u51 Z2648 51),Z3879⟩,⟨(R u71 Z739 71),(R u36 Z1842 36),Z2815,Z3989⟩,⟨Z907,(R Z2169 u122 122),Z3318,(R Z4126 u60 60)⟩⟩,⟨⟨Z334,Z1186,Z2401,Z3721⟩,⟨Z548,Z1519,(R (R Z2698 u100 100) u115 115),(R Z3905 u27 27)⟩,⟨Z776,(R u101 Z1933 101),Z2908,(R Z4017 u27 27)⟩,⟨Z970,Z2252,Z3385,(R Z4150 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1051,Z2330,Z3512⟩,⟨Z410,Z1226,(R Z2485 u128 128),Z3787⟩,⟨Z631,Z1604,Z2768,(R Z3943 u27 27)⟩,⟨(R u65 Z843 65),(R u36 Z2029 36),(R u57 Z3111 57),(R Z4049 u27 27)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1103,Z2356,Z3610⟩,⟨Z467,(R (R (R (R Z1337 u89 89) u92 92) u94 94) u122 122),Z2580,Z3840⟩,⟨Z691,(R u36 Z1726 36),Z2795,Z3971⟩,⟨Z891,(R Z2140 u58 58),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4088⟩⟩,⟨⟨Z287,(R u71 Z1161 71),Z2376,Z3689⟩,⟨Z488,(R (R (R Z1496 u89 89) u94 94) u125 125),(R u51 Z2654 51),Z3883⟩,⟨(R u71 Z746 71),(R u101 Z1891 101),(R Z2857 u115 115),Z3993⟩,⟨Z913,(R Z2195 u59 59),Z3324,Z4136⟩⟩,⟨⟨(R u7 Z342 7),Z1198,Z2429,Z3746⟩,⟨Z574,Z1569,Z2722,Z3913⟩,⟨Z790,(R u101 Z1937 101),(R u57 Z2923 57),(R Z4031 u60 60)⟩,⟨Z994,Z2261,Z3403,(R Z4155 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4165 u60 60),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z1017 u92 92),(R Z2271 u100 100),Z3434⟩,⟨(R u71 Z363 71),Z1210,Z2456,Z3760⟩,⟨Z594,Z1583,Z2753,Z3924⟩,⟨Z798,Z1957,(R u57 Z2928 57),(R Z4036 u27 27)⟩⟩,⟨⟨(R u65 Z65 65),Z1067,Z2340,Z3545⟩,⟨Z441,(R u57 Z1244 57),(R u57 Z2497 57),Z3816⟩,⟨(R Z647 u69 69),(R (R Z1656 u94 94) u128 128),Z2780,Z3956⟩,⟨Z866,(R Z2059 u100 100),(R u57 Z3124 57),(R Z4069 u32 32)⟩⟩,⟨⟨(R u36 Z160 36),(R Z1123 u94 94),Z2365,Z3653⟩,⟨Z476,(R u123 Z1385 123),(R (R Z2592 u113 113) u122 122),Z3868⟩,⟨(R Z704 u94 94),Z1757,Z2800,Z3978⟩,⟨Z899,Z2156,(R Z3234 u59 59),(R Z4098 u60 60)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1171 71),Z2381,Z3710⟩,⟨(R Z514 u27 27),Z1506,(R u36 Z2666 36),Z3897⟩,⟨Z758,(R u101 (R Z1904 u69 69) 101),Z2880,Z3999⟩,⟨(R u51 Z924 51),(R u36 Z2228 36),Z3335,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1022 u92 92),(R u37 Z2291 37),Z3458⟩,⟨(R u71 Z367 71),Z1217,Z2463,Z3776⟩,⟨(R Z598 u92 92),Z1588,Z2758,(R Z3933 u60 60)⟩,⟨Z804,(R u101 (R u71 Z1988 71) 101),(R u123 (R u121 Z3029 121) 123),(R Z4041 u27 27)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1075 u69 69),Z2344,Z3566⟩,⟨Z452,Z1288,Z2548,Z3828⟩,⟨Z675,(R u37 (R u1 Z1666 1) 37),Z2786,Z3962⟩,⟨Z875,(R u57 Z2074 57),(R Z3180 u58 58),(R Z4075 u32 32)⟩⟩,⟨⟨Z181,(R Z1128 u94 94),Z2369,Z3660⟩,⟨Z480,Z1447,(R (R u51 Z2618 51) u59 59),Z3876⟩,⟨(R u7 Z725 7),(R u51 (R u36 Z1773 36) 51),Z2808,(R Z3984 u32 32)⟩,⟨Z904,(R (R Z2166 u105 105) u122 122),Z3267,Z4115⟩⟩,⟨⟨(R u71 Z330 71),Z1177,Z2388,Z3716⟩,⟨Z541,Z1510,Z2691,Z3902⟩,⟨Z769,(R u37 Z1911 37),Z2904,Z4013⟩,⟨Z954,Z2236,Z3357,Z4146⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1032,(R u101 Z2317 101),Z3501⟩,⟨Z386,Z1223,(R Z2482 u128 128),Z3783⟩,⟨Z609,Z1592,Z2765,Z3938⟩,⟨(R u1 Z825 1),(R u36 Z2022 36),(R (R (R Z3104 u92 92) u122 122) u128 128),(R Z4046 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1095,Z2348,Z3589⟩,⟨Z457,(R Z1313 u58 58),(R Z2565 u58 58),Z3833⟩,⟨Z683,(R u101 (R u65 Z1692 65) 101),Z2792,Z3966⟩,⟨Z880,Z2117,(R (R (R Z3205 u122 122) u125 125) u128 128),Z4085⟩⟩,⟨⟨Z247,(R u7 Z1148 7),Z2373,Z3666⟩,⟨Z484,Z1487,(R u51 (R u36 Z2650 36) 51),Z3880⟩,⟨(R u71 Z740 71),(R u36 Z1843 36),(R u51 Z2817 51),Z3990⟩,⟨Z908,Z2170,Z3319,(R Z4127 u60 60)⟩⟩,⟨⟨(R u7 Z337 7),Z1189,Z2406,Z3722⟩,⟨Z570,Z1520,Z2700,(R Z3906 u27 27)⟩,⟨(R Z779 u32 32),(R u101 Z1934 101),(R Z2909 u128 128),(R Z4019 u32 32)⟩,⟨Z971,Z2253,Z3386,Z4151⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1054,Z2332,Z3515⟩,⟨(R u65 Z415 65),Z1227,(R Z2486 u128 128),Z3789⟩,⟨Z632,Z1605,Z2770,Z3946⟩,⟨(R u65 Z849 65),(R u36 Z2030 36),(R u57 Z3112 57),Z4057⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1105,Z2358,Z3613⟩,⟨Z469,(R (R (R Z1338 u89 89) u92 92) u122 122),Z2583,Z3841⟩,⟨(R Z699 u94 94),(R u36 Z1727 36),Z2796,Z3972⟩,⟨Z892,(R Z2141 u58 58),(R (R (R Z3210 u94 94) u122 122) u128 128),Z4092⟩⟩,⟨⟨Z290,(R u71 Z1163 71),Z2377,Z3696⟩,⟨Z490,(R (R Z1497 u94 94) u125 125),(R u51 (R u36 Z2657 36) 51),Z3884⟩,⟨(R u71 Z748 71),(R u101 Z1892 101),(R Z2858 u115 115),Z3995⟩,⟨Z914,Z2223,Z3325,(R Z4137 u60 60)⟩⟩,⟨⟨(R u7 Z343 7),Z1201,Z2433,Z3752⟩,⟨Z577,(R (R Z1574 u27 27) u32 32),(R u101 Z2729 101),Z3914⟩,⟨Z794,(R u101 Z1938 101),(R u57 Z2924 57),Z4032⟩,⟨Z995,Z2262,Z3410,Z4156⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4166 u60 60),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1018 u92 92),(R Z2274 u100 100),Z3436⟩,⟨(R u71 Z364 71),Z1212,Z2458,Z3762⟩,⟨(R Z595 u92 92),Z1584,Z2754,Z3928⟩,⟨Z800,(R u37 (R u7 Z1962 7) 37),(R (R (R u57 Z2929 57) u58 58) u59 59),(R Z4037 u27 27)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1072 u69 69),Z2341,Z3550⟩,⟨Z443,(R u57 Z1245 57),(R u57 (R u51 Z2499 51) 57),Z3823⟩,⟨(R Z651 u69 69),(R (R Z1657 u92 92) u128 128),Z2781,(R Z3957 u60 60)⟩,⟨Z868,(R Z2060 u100 100),Z3158,(R Z4071 u32 32)⟩⟩,⟨⟨(R u36 Z161 36),(R Z1124 u94 94),Z2366,Z3654⟩,⟨Z477,(R u123 Z1386 123),(R Z2593 u122 122),Z3873⟩,⟨(R u7 Z710 7),Z1758,Z2802,Z3979⟩,⟨Z901,Z2158,(R Z3237 u59 59),Z4099⟩⟩,⟨⟨(R u71 Z320 71),(R u71 Z1172 71),Z2382,Z3712⟩,⟨Z522,Z1507,Z2684,Z3898⟩,⟨Z759,(R u37 Z1906 37),Z2881,(R Z4000 u27 27)⟩,⟨(R Z938 u27 27),Z2230,Z3337,Z4143⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1023,Z2299,Z3469⟩,⟨(R u71 Z368 71),Z1219,Z2465,Z3778⟩,⟨Z599,Z1589,Z2760,(R Z3934 u60 60)⟩,⟨Z806,(R u101 (R u71 Z1999 71) 101),(R u123 (R u121 Z3038 121) 123),(R Z4042 u27 27)⟩⟩,⟨⟨(R u65 Z71 65),Z1076,Z2345,Z3568⟩,⟨Z453,(R Z1310 u58 58),Z2560,Z3829⟩,⟨Z678,(R u37 (R u1 Z1672 1) 37),Z2788,(R Z3963 u27 27)⟩,⟨Z877,(R u57 Z2076 57),(R Z3181 u58 58),(R (R Z4076 u32 32) u60 60)⟩⟩,⟨⟨Z184,(R u7 Z1135 7),Z2370,Z3661⟩,⟨Z481,Z1469,(R (R u51 Z2619 51) u59 59),Z3877⟩,⟨(R u71 Z733 71),(R u36 Z1819 36),(R u51 Z2811 51),Z3985⟩,⟨Z905,(R (R Z2167 u105 105) u122 122),Z3272,Z4121⟩⟩,⟨⟨(R u71 Z331 71),Z1182,Z2392,Z3718⟩,⟨Z545,Z1517,(R (R Z2694 u100 100) u115 115),Z3903⟩,⟨Z771,(R u37 Z1913 37),(R Z2906 u128 128),(R Z4014 u60 60)⟩,⟨(R Z966 u115 115),(R u36 Z2238 36),Z3382,Z4147⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1046 u5 5),(R (R Z2325 u105 105) u125 125),Z3505⟩,⟨(R u1 Z392 1),Z1224,Z2483,Z3784⟩,⟨Z628,Z1594,Z2766,Z3939⟩,⟨Z833,(R u36 Z2023 36),(R u57 Z3106 57),(R (R Z4047 u27 27) u60 60)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1101,Z2349,Z3596⟩,⟨Z459,(R Z1314 u58 58),(R Z2566 u58 58),Z3835⟩,⟨Z685,Z1712,Z2793,Z3967⟩,⟨Z882,Z2126,(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4086⟩⟩,⟨⟨Z261,(R u7 Z1149 7),Z2374,Z3668⟩,⟨Z485,(R (R Z1494 u89 89) u94 94),(R u51 Z2651 51),Z3881⟩,⟨(R u71 Z742 71),(R u37 (R Z1888 u5 5) 37),(R u51 Z2824 51),Z3991⟩,⟨Z909,(R Z2191 u59 59),Z3321,Z4132⟩⟩,⟨⟨(R u7 Z339 7),Z1194,Z2411,Z3724⟩,⟨Z572,Z1553,(R u37 Z2703 37),(R Z3910 u32 32)⟩,⟨(R Z782 u32 32),(R u101 Z1935 101),(R Z2910 u128 128),Z4021⟩,⟨Z973,Z2255,Z3388,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1056,Z2335,Z3524⟩,⟨(R u65 Z418 65),Z1228,(R Z2487 u128 128),Z3791⟩,⟨Z635,(R (R Z1653 u92 92) u94 94),Z2771,Z3947⟩,⟨(R (R Z859 u89 89) u113 113),Z2035,(R u57 Z3117 57),Z4061⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1109,Z2359,Z3620⟩,⟨Z470,(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R Z2588 u113 113) u122 122),Z3854⟩,⟨(R Z701 u94 94),(R u36 Z1728 36),Z2797,Z3974⟩,⟨Z894,(R Z2142 u58 58),Z3211,Z4095⟩⟩,⟨⟨Z293,(R u71 Z1165 71),Z2378,Z3703⟩,⟨Z493,(R (R (R Z1498 u89 89) u94 94) u125 125),(R u36 Z2659 36),Z3885⟩,⟨(R u71 Z749 71),(R u101 Z1898 101),Z2859,(R Z3996 u60 60)⟩,⟨Z915,Z2224,Z3327,Z4138⟩⟩,⟨⟨(R u7 Z344 7),(R Z1203 u32 32),Z2434,Z3756⟩,⟨Z579,Z1580,(R u101 Z2736 101),Z3920⟩,⟨Z795,(R u101 Z1939 101),(R u57 Z2925 57),Z4033⟩,⟨Z996,Z2265,Z3424,Z4157⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z1020 u92 92),Z2276,Z3437⟩,⟨(R u71 Z365 71),Z1213,Z2460,Z3763⟩,⟨(R Z596 u92 92),Z1585,Z2755,Z3931⟩,⟨Z801,(R u37 (R u7 Z1973 7) 37),(R u123 (R u121 Z3026 121) 123),(R Z4039 u27 27)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1073 u69 69),Z2342,Z3563⟩,⟨Z446,(R u57 Z1253 57),(R u57 (R u51 Z2503 51) 57),Z3826⟩,⟨Z652,(R (R (R Z1658 u92 92) u94 94) u128 128),Z2783,Z3958⟩,⟨Z871,(R u57 Z2067 57),Z3178,(R Z4072 u32 32)⟩⟩,⟨⟨Z162,(R Z1126 u94 94),Z2367,Z3656⟩,⟨Z478,(R (R Z1388 u89 89) u92 92),(R (R u51 Z2615 51) u59 59),Z3874⟩,⟨(R u7 Z713 7),(R Z1760 u100 100),Z2806,Z3980⟩,⟨Z902,Z2161,(R (R Z3261 u125 125) u128 128),Z4100⟩⟩,⟨⟨(R u71 Z321 71),(R u71 Z1174 71),Z2383,Z3713⟩,⟨Z525,Z1508,Z2686,Z3899⟩,⟨Z762,(R u37 Z1908 37),Z2884,(R Z4002 u32 32)⟩,⟨Z945,(R u36 Z2232 36),Z3339,(R Z4144 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1025,(R u101 Z2304 101),Z3477⟩,⟨(R u71 Z369 71),Z1220,Z2466,Z3780⟩,⟨Z602,Z1590,Z2762,Z3935⟩,⟨Z811,(R u101 (R u71 Z2000 71) 101),(R u123 (R u121 Z3041 121) 123),(R Z4043 u27 27)⟩⟩,⟨⟨Z88,Z1087,Z2346,Z3569⟩,⟨Z454,(R Z1311 u58 58),(R Z2562 u58 58),Z3830⟩,⟨Z680,(R u37 (R u1 Z1677 1) 37),Z2790,Z3964⟩,⟨Z878,(R u57 Z2080 57),(R Z3183 u58 58),(R Z4077 u32 32)⟩⟩,⟨⟨(R Z189 u100 100),(R u7 Z1145 7),Z2371,Z3663⟩,⟨Z482,Z1470,Z2647,Z3878⟩,⟨(R u71 Z736 71),(R u36 Z1839 36),(R u51 Z2813 51),Z3986⟩,⟨Z906,(R (R Z2168 u105 105) u122 122),Z3278,Z4125⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z1183,Z2394,Z3719⟩,⟨Z546,Z1518,(R (R Z2696 u100 100) u115 115),Z3904⟩,⟨Z773,(R u101 Z1932 101),(R Z2907 u128 128),Z4015⟩,⟨(R Z969 u115 115),(R u36 Z2241 36),Z3384,Z4149⟩⟩⟩,⟨⟨⟨Z35,Z1050,Z2329,Z3509⟩,⟨(R u1 Z405 1),Z1225,(R Z2484 u128 128),Z3786⟩,⟨Z629,Z1595,Z2767,Z3940⟩,⟨(R u65 Z840 65),(R u36 Z2028 36),(R u57 Z3110 57),(R Z4048 u27 27)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1102,Z2351,Z3608⟩,⟨Z460,(R (R (R (R Z1336 u89 89) u92 92) u94 94) u122 122),(R Z2567 u58 58),Z3837⟩,⟨Z687,(R u36 Z1724 36),Z2794,Z3970⟩,⟨Z884,(R Z2138 u58 58),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4087⟩⟩,⟨⟨Z285,(R u71 Z1158 71),Z2375,Z3670⟩,⟨Z486,(R (R (R Z1495 u89 89) u94 94) u125 125),(R u51 (R u36 Z2653 36) 51),Z3882⟩,⟨(R u71 Z745 71),(R u101 Z1890 101),(R Z2853 u115 115),Z3992⟩,⟨Z910,(R Z2194 u59 59),Z3322,Z4134⟩⟩,⟨⟨(R u7 Z341 7),Z1195,Z2418,Z3733⟩,⟨Z573,Z1568,(R u37 Z2716 37),Z3912⟩,⟨Z787,(R u101 Z1936 101),(R Z2911 u128 128),Z4026⟩,⟨Z978,Z2259,Z3390,Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z1058,Z2336,Z3531⟩,⟨(R u65 Z424 65),Z1231,(R u57 (R u51 Z2490 51) 57),Z3792⟩,⟨Z644,(R (R (R Z1654 u92 92) u94 94) u128 128),Z2773,Z3951⟩,⟨Z864,Z2051,(R u57 Z3118 57),(R Z4062 u60 60)⟩⟩,⟨⟨Z141,Z1114,Z2361,Z3632⟩,⟨Z472,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z2589 u113 113) u122 122),Z3861⟩,⟨(R Z702 u94 94),Z1737,Z2798,Z3976⟩,⟨Z895,(R Z2143 u58 58),(R Z3232 u59 59),Z4096⟩⟩,⟨⟨(R Z295 u69 69),(R u71 Z1167 71),Z2379,Z3707⟩,⟨Z497,(R (R Z1499 u89 89) u125 125),Z2660,Z3886⟩,⟨(R u71 Z751 71),(R u101 Z1899 101),Z2862,Z3997⟩,⟨Z917,(R u36 Z2225 36),Z3328,Z4139⟩⟩,⟨⟨(R u71 Z361 71),(R Z1206 u32 32),Z2435,Z3758⟩,⟨Z581,Z1581,(R u101 Z2742 101),Z3922⟩,⟨Z796,(R u101 Z1940 101),(R u57 Z2926 57),(R Z4034 u27 27)⟩,⟨Z997,Z2268,Z3432,(R Z4162 u60 60)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
