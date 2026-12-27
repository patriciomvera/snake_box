import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s2478474 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (lf 8264866511433774596240) (lf 103915996946589) (lf 12986944727638820388896)) (node (node (lf 918828891648401540) (lf 1105987) (lf 918828891648401540) (lf 918828891648401540)) (lf 8486322024707295297670) (lf 1044953874766020804) (lf 16846266603)) (node (node (lf 86321931657349) (lf 98967589650476) (lf 86321931657349) (lf 86321931657349)) (lf 8707655931444491223180) (lf 14698602707) (lf 16577781975)) (node (node (lf 102814874558611) (lf 15033983072) (lf 102814874558611) (lf 102814874558611)) (lf 103366241173652) (lf 6241869851) (lf 3359011))) (node (node (node (lf 2483134469) (lf 3539303) (lf 2483134469) (lf 2483134469)) (lf 29140078338083) (lf 106115691372703) (lf 15504007331)) (node (node (lf 2214731789) (lf 2031751) (lf 2214731789) (lf 2214731789)) (lf 89464347826477860678565896) (lf 1925327) (lf 909419)) (node (node (lf 30238650343447) (lf 13087703092) (lf 30238650343447) (lf 30238650343447)) (lf 16040452267) (lf 990910679573217428) (lf 208914457788476)) (node (node (lf 121506572230797) (lf 2031695) (lf 121506572230797) (lf 121506572230797)) (lf 100617327796375) (lf 53332555816989) (lf 3506485))) (node (node (node (lf 319495) (lf 3187075) (lf 319495) (lf 319495)) (lf 125906229469349) (lf 680003) (lf 108203214755541699262988326)) (node (node (lf 1812127763) (lf 126454038577176) (lf 1812127763) (lf 1812127763)) (lf 58827831877675) (lf 14832738501) (lf 1657385143260479536)) (node (node (lf 7896026202252887867526) (lf 123157516910646) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 106114751766673) (lf 8191327264458147414166) (lf 3293443)) (node (node (lf 86441664369572614550798358) (lf 16644882534) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 105015911276715) (lf 123709890928845) (lf 3309887))) (node (node (node (lf 92919001391241) (lf 10200743943) (lf 92919001391241) (lf 92919001391241)) (lf 56628540203047) (lf 125907840311429) (lf 15638257893)) (node (node (lf 46732801122323) (lf 16644276252) (lf 46732801122323) (lf 46732801122323)) (lf 1053944579064422562) (lf 6510223437) (lf 2056403)) (node (node (lf 88520954929289) (lf 1597632) (lf 88520954929289) (lf 88520954929289)) (lf 12550856883) (lf 123709622509721) (lf 3277079)) (node (lf 53328528744465) (lf 33539064438813) (lf 6376054815) (lf 3342673)))) (node (node (node (node (lf 1335429) (lf 3440993) (lf 1335429) (lf 1335429)) (lf 6644097059) (lf 34638576148527) (lf 15101304993)) (node (node (lf 9961593105864873607174) (lf 1695879) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 22542605918217) (lf 1044953874766020744) (lf 9224444023324234498218)) (node (node (lf 117108257235077) (lf 11543273516) (lf 117108257235077) (lf 117108257235077)) (lf 1433647) (lf 1744981) (lf 16712130777)) (node (node (lf 120409073868947) (lf 15436636262) (lf 120409073868947) (lf 120409073868947)) (lf 1499191) (lf 14832853203) (lf 3375401))) (node (node (node (lf 10000343173) (lf 3285391) (lf 10000343173) (lf 10000343173)) (lf 29140078338053) (lf 864796144030826654) (lf 128108474179749)) (node (node (lf 82209907429036952849055752) (lf 98966247473176) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 128104984289447) (lf 1053962173398220994) (lf 131407411994799)) (node (node (lf 47832447049751) (lf 117659824472116) (lf 47832447049751) (lf 47832447049751)) (lf 8781505959783715651750) (lf 1761367) (lf 210014640521278)) (node (node (lf 8117414157133615939732) (lf 15302557780) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1107989974220161174) (lf 6510321749) (lf 3424567))) (node (node (node (lf 1368199) (lf 3416479) (lf 1368199) (lf 1368199)) (lf 125905692565637) (lf 1728707) (lf 131407277777063)) (node (node (lf 14161191059) (lf 98966515908636) (lf 14161191059) (lf 14161191059)) (lf 96218878664867) (lf 14832738445) (lf 974947)) (node (node (lf 18143619768341) (lf 12886425658) (lf 18143619768341) (lf 18143619768341)) (lf 3691421747) (lf 9076798001593970114710) (lf 3482023)) (node (lf 10671579287) (lf 138001528610971) (lf 1008927827197329612) (lf 3227973))) (node (node (node (lf 6198790635083801870468) (lf 11274616839) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 127004935774371) (lf 12027664488512300269574) (lf 15638257833)) (node (node (lf 29138736029701) (lf 102265856147496) (lf 29138736029701) (lf 29138736029701)) (lf 90673421184014633310388236) (lf 15101206733) (lf 1728691)) (node (node (lf 972865490711134356) (lf 14362869846) (lf 972865490711134356) (lf 972865490711134356)) (lf 12550824083) (lf 15101272277) (lf 3490073)) (node (lf 106113677910173) (lf 4094074925) (lf 123710025162911) (lf 3490133)))) (node (node (node (node (lf 1335443) (lf 3228003) (lf 1335443) (lf 1335443)) (lf 12013838499) (lf 4228341791) (lf 1859683)) (node (node (lf 1695889) (lf 14362402902) (lf 1695889) (lf 1695889)) (lf 57727112241161) (lf 745551) (lf 893005)) (node (node (lf 117110136348821) (lf 117659287601196) (lf 117110136348821) (lf 117110136348821)) (lf 4228243495) (lf 12544200348022960848916) (lf 16846119099)) (node (node (lf 1286173) (lf 14228774996) (lf 1286173) (lf 1286173)) (lf 34638307581975) (lf 16846151899) (lf 3244331))) (node (node (node (lf 13221601413) (lf 3482023) (lf 13221601413) (lf 13221601413)) (lf 125905424130211) (lf 12953575585) (lf 1044961022799544484)) (node (node (lf 14026940553) (lf 10201096216) (lf 14026940553) (lf 14026940553)) (lf 1044928033423917192) (lf 6241755205) (lf 7449976937)) (node (node (lf 100615985504407) (lf 16644472884) (lf 100615985504407) (lf 100615985504407)) (lf 3288703017) (lf 103367511432038939215151174) (lf 1835200)) (node (node (lf 1302559) (lf 15302574166) (lf 1302559) (lf 1302559)) (lf 31339772813353) (lf 6510321693) (lf 3227961))) (node (node (node (lf 22541666230281) (lf 3539325) (lf 22541666230281) (lf 22541666230281)) (lf 8412526040113556504708) (lf 14295867589) (lf 8781695141208057757862)) (node (node (lf 14161240211) (lf 10469531676) (lf 14161240211) (lf 14161240211)) (lf 129204227498147) (lf 647239) (lf 811059)) (node (node (lf 31338296188949) (lf 13893058618) (lf 31338296188949) (lf 31338296188949)) (lf 3959873587) (lf 53332287348761) (lf 3211529)) (node (lf 14966841503) (lf 9224227824150620029082) (lf 1008927826794610844) (lf 3342663))) (node (node (node (lf 24740957888517) (lf 12080021511) (lf 24740957888517) (lf 24740957888517)) (lf 100617059360931) (lf 14564253893) (lf 16712016041)) (node (node (lf 46732801187861) (lf 11274936360) (lf 46732801187861) (lf 46732801187861)) (lf 130304007577771) (lf 5839167571) (lf 974935)) (node (node (lf 1269787) (lf 2031808) (lf 1269787) (lf 1269787)) (lf 33538930286613) (lf 14564368537) (lf 3244315)) (node (lf 106113677893785) (lf 106115557187757) (lf 53332690051105) (lf 3424599)))) (node (node (node (node (lf 1089541) (lf 3408231) (lf 1089541) (lf 1089541)) (lf 8338730055520019054755) (lf 106115691405495) (lf 15504023779)) (node (node (lf 1695919) (lf 1867911) (lf 1695919) (lf 1695919)) (lf 89462576903014139050622984) (lf 1679555) (lf 130307833233612)) (node (node (lf 7822230218758660702340) (lf 16644407340) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 12819243183) (lf 117112149942421) (lf 25502253116)) (node (node (lf 88521223397525) (lf 15034081376) (lf 88521223397525) (lf 88521223397525)) (lf 93696104730989123407855638) (lf 9224371956933029675162) (lf 3375413))) (node (node (node (lf 7231862348606289805445) (lf 3424627) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 99517413531813) (lf 869299194305052832) (lf 61029808365639)) (node (node (lf 7674638256168252833928) (lf 116558433779736) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32438747504683) (lf 100344827939109294114897932) (lf 7449747505)) (node (node (lf 118209782145171) (lf 12214460470) (lf 118209782145171) (lf 118209782145171)) (lf 106114751783085) (lf 103367511432038389123694614) (lf 3227907)) (node (node (lf 6375596059) (lf 126458870415456) (lf 6375596059) (lf 6375596059)) (lf 1405154423445291048) (lf 105180088500219139439820828) (lf 3440955))) (node (node (node (lf 92918464454789) (lf 3441023) (lf 92918464454789) (lf 92918464454789)) (lf 30239724216359) (lf 14295801989) (lf 1908841)) (node (node (lf 29138736029715) (lf 117658213859356) (lf 29138736029715) (lf 29138736029715)) (lf 129205167022243) (lf 1695943) (lf 2023651)) (node (node (lf 84628054252196339615170568) (lf 15302344762) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 12282405043) (lf 136903762043093) (lf 3244303)) (node (lf 53328528793625) (lf 1548349) (lf 6510338135) (lf 3260747))) (node (node (node (lf 95118293082253) (lf 12483354682) (lf 95118293082253) (lf 95118293082253)) (lf 6715398561535624495238) (lf 15637995657) (lf 7181459499)) (node (node (lf 117108257235091) (lf 123156577386536) (lf 117108257235091) (lf 117108257235091)) (lf 130304812884133) (lf 5839151123) (lf 7986667575)) (node (node (lf 10404368998033204142098) (lf 14228676692) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11363446580124630417428) (lf 136904298930329) (lf 3522845)) (node (lf 106113677861009) (lf 103916399599773) (lf 12986944728738600517712) (lf 3490139))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3342687) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 1335331) (lf 851282596235411612) (lf 15101321425)) (node (node (lf 647185) (lf 1597575) (lf 647185) (lf 647185)) (lf 1384489) (lf 972891882010476680) (lf 15906726059)) (node (node (lf 99516339658901) (lf 100067101294636) (lf 99516339658901) (lf 99516339658901)) (lf 8707709976289488486540) (lf 14430134419) (lf 16577781943)) (node (node (lf 120407060603027) (lf 1867843) (lf 120407060603027) (lf 120407060603027)) (lf 99517749035156) (lf 6376087579) (lf 3178789))) (node (node (node (lf 2483200005) (lf 3228009) (lf 2483200005) (lf 2483200005)) (lf 29140078370853) (lf 105015911309487) (lf 15772442787)) (node (node (lf 2214731785) (lf 85772107743256) (lf 2214731785) (lf 2214731785)) (lf 97318121824421) (lf 1794243) (lf 909415)) (node (node (lf 47830836387863) (lf 12080242740) (lf 47830836387863) (lf 47830836387863)) (lf 12819226791) (lf 972894631594852500) (lf 7449862207)) (node (node (lf 88521223348365) (lf 2031823) (lf 88521223348365) (lf 88521223348365)) (lf 135801968320663) (lf 6241869909) (lf 3522869))) (node (node (node (lf 581639) (lf 3219847) (lf 581639) (lf 581639)) (lf 125905424130181) (lf 811075) (lf 108203214782563847118569510)) (node (node (lf 10134659219) (lf 16644243480) (lf 10134659219) (lf 10134659219)) (lf 58827831861283) (lf 15906480325) (lf 1657385143260282928)) (node (node (lf 7896026205551489900678) (lf 15302311990) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 106114751733905) (lf 9076798002144061571222) (lf 3326211)) (node (lf 10805829787) (lf 105015911276699) (lf 123709890928797) (lf 3350935))) (node (node (node (lf 10268844169) (lf 10201653272) (lf 10268844169) (lf 10268844169)) (lf 88859811084653856798556166) (lf 125908377182341) (lf 128108608659625)) (node (node (lf 15944596496389) (lf 94569274638376) (lf 15944596496389) (lf 15944596496389)) (lf 1417261) (lf 5436448785) (lf 2056371)) (node (node (lf 119307817394327) (lf 1572943) (lf 119307817394327) (lf 119307817394327)) (lf 12282388643) (lf 16711885015) (lf 3375385)) (node (lf 10625473221738958618640) (lf 4094124077) (lf 105784551419033653416149022) (lf 3375445)))) (node (node (node (node (lf 1597573) (lf 3490145) (lf 1597573) (lf 1597573)) (lf 87650737709102135901454371) (lf 34638576148511) (lf 15101272225)) (node (node (lf 1187975) (lf 14227767303) (lf 1187975) (lf 1187975)) (lf 57727112241189) (lf 1044953874766004360) (lf 1941613)) (node (node (lf 117110136316053) (lf 13087637548) (lf 117110136316053) (lf 117110136316053)) (lf 4228259887) (lf 12544200349672429731908) (lf 16712016089)) (node (node (lf 981871590655615122) (lf 2031683) (lf 981871590655615122) (lf 981871590655615122)) (lf 34638441930775) (lf 16846135515) (lf 3408169))) (node (node (node (lf 11074084997) (lf 3375473) (lf 11074084997) (lf 11074084997)) (lf 10773096719422698307588) (lf 860289795624386718) (lf 130307497435301)) (node (node (lf 10805715085) (lf 100065759117336) (lf 10805715085) (lf 10805715085)) (lf 792726454291169416) (lf 1679437) (lf 131407344877774)) (node (node (lf 84023517438318590189256710) (lf 123157382692916) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1450033) (lf 52232775721031) (lf 210014103650366)) (node (node (lf 8117414157133615939724) (lf 126458065109076) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1107986125593821334) (lf 53332555767837) (lf 3473719))) (node (node (node (lf 1630343) (lf 3441021) (lf 1630343) (lf 1630343)) (lf 125906229436549) (lf 1859779) (lf 131407143297191)) (node (node (lf 10403111059) (lf 100066027552796) (lf 10403111059) (lf 10403111059)) (lf 102816082665643) (lf 15906480269) (lf 974931)) (node (node (lf 31337759301653) (lf 12482797626) (lf 31337759301653) (lf 31337759301653)) (lf 3959857203) (lf 1777753) (lf 3514795)) (node (lf 12819095707) (lf 138001260044443) (lf 1008927827197329564) (lf 3211591))) (node (node (node (lf 1155085) (lf 11275395112) (lf 1155085) (lf 1155085)) (lf 100617059377319) (lf 12027736546106338197510) (lf 16712016101)) (node (node (lf 46730922074117) (lf 12886278184) (lf 46730922074117) (lf 46730922074117)) (lf 90673421238059478307602444) (lf 15101206673) (lf 1126035161941164210)) (node (node (lf 972861642219094152) (lf 15033958496) (lf 972861642219094152) (lf 972861642219094152)) (lf 1482805) (lf 136904298930389) (lf 3522841)) (node (lf 106113677910169) (lf 4094074909) (lf 1008928926708908190) (lf 3539285)))) (node (node (node (node (lf 1597587) (lf 3309923) (lf 1597587) (lf 1597587)) (lf 11476983971) (lf 4228309039) (lf 7181492323)) (node (node (lf 1302663) (lf 15033171975) (lf 1302663) (lf 1302663)) (lf 31339370061861) (lf 876623) (lf 892973)) (node (node (lf 117110136283269) (lf 123156845821996) (lf 117110136283269) (lf 117110136283269)) (lf 7449600047) (lf 12544200349672429617172) (lf 138004414546106)) (node (node (lf 51129237069845) (lf 14362001487) (lf 51129237069845) (lf 51129237069845)) (lf 65425170161703) (lf 14967070875) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3539313) (lf 11074183301) (lf 11074183301)) (lf 99517413499043) (lf 12953559217) (lf 1062975421309026468)) (node (node (lf 11879587985) (lf 13087473688) (lf 11879587985) (lf 11879587985)) (lf 1044931881915957384) (lf 5167947789) (lf 7449976913)) (node (node (lf 118208171548823) (lf 102266795671606) (lf 118208171548823) (lf 118208171548823)) (lf 3288702993) (lf 103367511432038939215151126) (lf 3162371)) (node (node (lf 4228128799) (lf 126458199326806) (lf 4228128799) (lf 4228128799)) (lf 31339772813337) (lf 6241820749) (lf 3277113))) (node (node (node (lf 9739988966106397196292) (lf 3359103) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1368103) (lf 15369609413) (lf 9076843046387410583718)) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 129205167038635) (lf 778319) (lf 679987)) (node (node (lf 48932092911641) (lf 116560715481146) (lf 48932092911641) (lf 48932092911641)) (lf 3691405347) (lf 53332287332377) (lf 3244301)) (node (lf 8191210140627843104918) (lf 9224227824150619963546) (lf 1826911) (lf 3162443))) (node (node (node (lf 42334217805837) (lf 12080701492) (lf 42334217805837) (lf 42334217805837)) (lf 127005338427555) (lf 13356277897) (lf 1925227)) (node (node (lf 46732801122309) (lf 13892911144) (lf 46732801122309) (lf 46732801122309)) (lf 130303739125901) (lf 6107603027) (lf 974903)) (node (node (lf 32437673631771) (lf 1695811) (lf 32437673631771) (lf 32437673631771)) (lf 31339638464533) (lf 136903762026649) (lf 3293467)) (node (lf 123705863938201) (lf 106115557187741) (lf 53332690018385) (lf 3490135)))) (node (node (node (node (lf 2483101701) (lf 3424615) (lf 2483101701) (lf 2483101701)) (lf 1351717) (lf 106115691405487) (lf 15772459235)) (node (node (lf 927837191354318982) (lf 15435874311) (lf 927837191354318982) (lf 927837191354318982)) (lf 89464347826477860678582308) (lf 1794253) (lf 130307833036972)) (node (node (lf 7822230220957683957892) (lf 100067638165556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 16040468655) (lf 121510599237781) (lf 25502122044)) (node (node (lf 88521223397517) (lf 1867855) (lf 88521223397517) (lf 88521223397517)) (lf 93696104703966975552176150) (lf 1810525) (lf 3391797))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (lf 95119098552453) (lf 1597507) (lf 61029808136231)) (node (node (lf 1204243) (lf 117657945423896) (lf 1204243) (lf 1204243)) (lf 58827026571307) (lf 14027432133) (lf 7315726417)) (node (node (lf 118209782210711) (lf 13893025846) (lf 118209782210711) (lf 118209782210711)) (lf 106114751783081) (lf 119311441748119) (lf 3252619)) (node (node (lf 4228112407) (lf 16644833376) (lf 4228112407) (lf 4228112407)) (lf 11584834534455804051498) (lf 123709890978005) (lf 3522875))) (node (node (node (lf 92919001325701) (lf 3473791) (lf 92919001325701) (lf 92919001325701)) (lf 56628003282983) (lf 15369543813) (lf 7047274537)) (node (node (lf 46730922074131) (lf 123155772080156) (lf 46730922074131) (lf 46730922074131)) (lf 1053937981860438178) (lf 1827023) (lf 2023635)) (node (node (lf 84628054252200188107210760) (lf 126456320278586) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 12550840499) (lf 119311441764505) (lf 3260687)) (node (lf 18143888220177) (lf 33539064504365) (lf 53332690001951) (lf 3293515))) (node (node (node (lf 95118293049477) (lf 1572871) (lf 95118293049477) (lf 95118293049477)) (lf 8486285992611741450374) (lf 15638143173) (lf 13355938164705535475754)) (node (node (lf 99516339626131) (lf 15302197288) (lf 99516339626131) (lf 99516339626131)) (lf 130303739076749) (lf 14430150867) (lf 16712130791)) (node (node (lf 10404369013426501148690) (lf 14362001475) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 11363464594523139899412) (lf 16711884953) (lf 3522847)) (node (lf 123705863905425) (lf 106115557138605) (lf 12986944728738600517664) (lf 3277149))))) (node (node (node (node (node (lf 1106053) (lf 3375457) (lf 1106053) (lf 1106053)) (lf 2617548835) (lf 864795044384964764) (lf 15101305049)) (node (node (lf 647199) (lf 1695751) (lf 647199) (lf 647199)) (lf 26940786663461) (lf 1044949476048404616) (lf 16846282987)) (node (node (lf 117108525703317) (lf 102266124582956) (lf 117108525703317) (lf 117108525703317)) (lf 8707709974640019669132) (lf 14698569875) (lf 16577650871)) (node (node (lf 120409073885339) (lf 1867971) (lf 120409073885339) (lf 120409073885339)) (lf 846776247694688404) (lf 12765570287955625000986) (lf 3211559))) (node (node (node (lf 4630683653) (lf 3359083) (lf 4630683653) (lf 4630683653)) (lf 24741763391493) (lf 105015911309471) (lf 128108474425541)) (node (node (lf 3288473609) (lf 92369177608216) (lf 3288473609) (lf 3288473609)) (lf 92919941079177) (lf 1925315) (lf 7449927727)) (node (node (lf 47832447000599) (lf 13893009460) (lf 47832447000599) (lf 47832447000599)) (lf 16040452263) (lf 990909030104334484) (lf 210014640652382)) (node (node (lf 121506840682637) (lf 117661971955796) (lf 121506840682637) (lf 121506840682637)) (lf 855784546461073558) (lf 6241869853) (lf 3359031))) (node (node (node (lf 1122439) (lf 3375485) (lf 1122439) (lf 1122439)) (lf 99517413499013) (lf 1614019) (lf 108203214782563297027211302)) (node (node (lf 10403094675) (lf 92369446043676) (lf 10403094675) (lf 10403094675)) (lf 10994736874783114616866) (lf 13758931085) (lf 1657385142991847472)) (node (node (lf 7896026205551422750854) (lf 126456051843126) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 864788446912544912) (lf 9076770979996205891734) (lf 3350935)) (node (lf 10805829783) (lf 105015911211163) (lf 123709890863261) (lf 3547567))) (node (node (node (lf 11342585993) (lf 10469212167) (lf 11342585993) (lf 11342585993)) (lf 88859811120685952352403462) (lf 8412670172895966150788) (lf 16712016103)) (node (node (lf 29139004497941) (lf 98967321215016) (lf 29139004497941) (lf 29139004497941)) (lf 59927477755949) (lf 6510223377) (lf 1859795)) (node (node (lf 720660063086346376) (lf 1695936) (lf 720660063086346376) (lf 720660063086346376)) (lf 12282388627) (lf 14564384921) (lf 3408153)) (node (lf 10625756950164884652048) (lf 4094124061) (lf 123710025195735) (lf 3391829)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (lf 11208532131) (lf 4228341815) (lf 15101206689)) (node (node (lf 1302673) (lf 14228185172) (lf 1302673) (lf 1302673)) (lf 57727649128487) (lf 647245) (lf 893035)) (node (node (lf 99516339626117) (lf 13892943916) (lf 99516339626117) (lf 99516339626117)) (lf 4228243499) (lf 12544200349672429731860) (lf 136905708339416)) (node (node (lf 981886983952629915) (lf 2031811) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638307680295) (lf 14832853147) (lf 3457321))) (node (node (node (lf 13221568645) (lf 3408241) (lf 13221568645) (lf 13221568645)) (lf 95119098552483) (lf 12953575613) (lf 1062977070778040516)) (node (node (lf 10805715081) (lf 102264782405656) (lf 10805715081) (lf 10805715081)) (lf 1044931881915957412) (lf 5436448837) (lf 131407344681134)) (node (node (lf 100615582834835) (lf 15302295604) (lf 100615582834835) (lf 100615582834835)) (lf 3288719405) (lf 48934106488855) (lf 16711950529)) (node (node (lf 8117414155484147122316) (lf 16644735060) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 1107989974220062870) (lf 6510321741) (lf 3506487))) (node (node (node (lf 1122313) (lf 3473789) (lf 1122313) (lf 1122313)) (lf 6641602578041397330052) (lf 1613893) (lf 9076870068535266394310)) (node (node (lf 14161207443) (lf 102265050841116) (lf 14161207443) (lf 14161207443)) (lf 129204361732267) (lf 8707854109071898083468) (lf 974899)) (node (node (lf 31338296188951) (lf 13087752250) (lf 31338296188951) (lf 31338296188951)) (lf 3557187619) (lf 53332287348821) (lf 3547567)) (node (lf 12819095703) (lf 7010609527555859234970) (lf 1008927827197264028) (lf 3227975))) (node (node (node (lf 24740957921293) (lf 11543085063) (lf 24740957921293) (lf 24740957921293)) (lf 127005338443943) (lf 15503909063) (lf 136904835899561)) (node (node (lf 46732801155093) (lf 11274838056) (lf 46732801155093) (lf 46732801155093)) (lf 97318390292645) (lf 1008921229322190992) (lf 2023543)) (node (node (lf 972865490711134344) (lf 1867968) (lf 972865490711134344) (lf 972865490711134344)) (lf 33538661834773) (lf 123709622493337) (lf 3162395)) (node (lf 123708011454623) (lf 4094009373) (lf 1004422578034032798) (lf 3359063)))) (node (node (node (node (lf 1597603) (lf 3342691) (lf 1597603) (lf 1597603)) (lf 12013854883) (lf 4228309023) (lf 6913024035)) (node (node (lf 1433735) (lf 15033491552) (lf 1433735) (lf 1433735)) (lf 57728185999397) (lf 12175328519692063703106) (lf 130307900350637)) (node (node (lf 6641530511650192507012) (lf 15302230060) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 11879702699) (lf 119311307530437) (lf 7315628093)) (node (node (lf 85837127663781805736280084) (lf 14362992726) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 93694038668630720082395158) (lf 14698569883) (lf 3457325))) (node (node (node (lf 13221666949) (lf 3359091) (lf 13221666949) (lf 13221666949)) (lf 125905692565667) (lf 12953559201) (lf 1062977070777794724)) (node (node (lf 14027071633) (lf 10201194520) (lf 14027071633) (lf 14027071633)) (lf 1044931881915941000) (lf 7315628109) (lf 7449976881)) (node (node (lf 118209782161559) (lf 12886392886) (lf 118209782161559) (lf 118209782161559)) (lf 3288670225) (lf 103367511405016791359471638) (lf 3187075)) (node (node (lf 6375612447) (lf 16644751446) (lf 6375612447) (lf 6375612447)) (lf 31339772715033) (lf 6241820701) (lf 3359035))) (node (node (node (lf 9740061023700435124228) (lf 3383707) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 30239321546787) (lf 13758931077) (lf 9076870068535266164902)) (node (node (lf 1220629) (lf 13892812828) (lf 1220629) (lf 1220629)) (lf 102816082649251) (lf 909391) (lf 1666396739890462770)) (node (node (lf 84628054144109948558278664) (lf 117660227125306) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (lf 3691405331) (lf 123709622509781) (lf 3162383)) (node (lf 1318945) (lf 9224218816401005428890) (lf 53332690034775) (lf 3195211))) (node (node (node (lf 9887797112474236461060) (lf 12214919222) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 127005875298467) (lf 15638077639) (lf 7315742763)) (node (node (lf 86321931657363) (lf 116559507521576) (lf 86321931657363) (lf 86321931657363)) (lf 97318390243469) (lf 5704933395) (lf 7986798679)) (node (node (lf 32437539397651) (lf 1695939) (lf 32437539397651) (lf 32437539397651)) (lf 11363464596172608782372) (lf 16711950553) (lf 3326235)) (node (lf 106113677893777) (lf 103916399665325) (lf 53332689952801) (lf 3539287)))) (node (node (node (node (lf 4630585349) (lf 3457383) (lf 4630585349) (lf 4630585349)) (lf 24741763391523) (lf 106115691405471) (lf 15369789603)) (node (node (lf 1187857) (lf 15436144742) (lf 1187857) (lf 1187857)) (lf 89464347826474012186542088) (lf 1925325) (lf 1957999)) (node (node (lf 1237015) (lf 102266661453876) (lf 1237015) (lf 1237015)) (lf 11745452199) (lf 119311307415701) (lf 208914457788476)) (node (node (lf 121506840682651) (lf 1867983) (lf 121506840682651) (lf 121506840682651)) (lf 93696104730989123407757334) (lf 53332555817045) (lf 3424565))) (node (node (node (lf 73735) (lf 3252619) (lf 73735) (lf 73735)) (lf 125905692598437) (lf 565315) (lf 108203214782563847118798918)) (node (node (lf 1543675923) (lf 123155503644696) (lf 1543675923) (lf 1543675923)) (lf 32438613270563) (lf 14832771277) (lf 7315529777)) (node (node (lf 6715326495144419672198) (lf 116560447045686) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 106114751766697) (lf 119311441649815) (lf 3260675)) (node (node (lf 6375596055) (lf 15436906598) (lf 6375596055) (lf 6375596055)) (lf 11584834534455804051482) (lf 123709890977949) (lf 3244351))) (node (node (node (lf 10268778629) (lf 3506559) (lf 10268778629) (lf 10268778629)) (lf 56628540153895) (lf 125908377247941) (lf 197919140266024)) (node (node (lf 29139004465171) (lf 15302098972) (lf 29139004465171) (lf 29139004465171)) (lf 1053944579064430763) (lf 1958095) (lf 2023603)) (node (node (lf 84628054252200188107194376) (lf 16644522042) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 12148170915) (lf 15101272279) (lf 3326223)) (node (lf 53328528777241) (lf 33539064504349) (lf 6510338079) (lf 3342667))) (node (node (node (lf 112711552966797) (lf 1572999) (lf 112711552966797) (lf 112711552966797)) (lf 8486322021408760414342) (lf 14564237449) (lf 16040960235)) (node (node (lf 117108525670547) (lf 126455112319016) (lf 117108525670547) (lf 117108525670547)) (lf 6936768500368374268044) (lf 14698586323) (lf 16712130775)) (node (node (lf 87421711769747) (lf 14362894422) (lf 87421711769747) (lf 87421711769747)) (lf 11363464596172608667668) (lf 1794139) (lf 3178785)) (node (lf 123708011454617) (lf 106115557138589) (lf 12986944728738600452128) (lf 3211615))))) (node (node (node (node (node (lf 1204357) (lf 3408225) (lf 1204357) (lf 1204357)) (lf 2885984291) (lf 1564735) (lf 15101305041)) (node (node (lf 647215) (lf 1105999) (lf 647215) (lf 647215)) (lf 31338833174565) (lf 1044953874094915720) (lf 16040943787)) (node (node (lf 99516071190661) (lf 12886310956) (lf 99516071190661) (lf 99516071190661)) (lf 8707709976289488437388) (lf 8043744303020015894674) (lf 16712130793)) (node (node (lf 102815008776339) (lf 15435874371) (lf 102815008776339) (lf 102815008776339)) (lf 103366241058964) (lf 14967087323) (lf 3309863))) (node (node (node (lf 4630814725) (lf 3457387) (lf 4630814725) (lf 4630814725)) (lf 29139809902597) (lf 864796144299262110) (lf 128108474425509)) (node (node (lf 5436088337) (lf 94568200896536) (lf 5436088337) (lf 5436088337)) (lf 97318121824393) (lf 1925339) (lf 909359)) (node (node (lf 47832446984211) (lf 116560312827956) (lf 47832446984211) (lf 47832446984211)) (lf 16040583343) (lf 990910679573102740) (lf 210014640652350)) (node (node (lf 6936696433977169445004) (lf 123159530176596) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 1107989974220161190) (lf 53332555767885) (lf 3408183))) (node (node (node (lf 1237127) (lf 3391869) (lf 1237127) (lf 1237127)) (lf 125906229502117) (lf 1630403) (lf 135805726957799)) (node (node (lf 12013707411) (lf 94568469331996) (lf 12013707411) (lf 12013707411)) (lf 10994736881380318601250) (lf 15906611405) (lf 1657384043480219696)) (node (node (lf 1253401) (lf 16644489270) (lf 1253401) (lf 1253401)) (lf 1466419) (lf 9076798002144061472918) (lf 3449251)) (node (lf 12819112095) (lf 138001528610987) (lf 121510330736797) (lf 3178821))) (node (node (node (lf 11342651529) (lf 10470088732) (lf 11342651529) (lf 11342651529)) (lf 100616656707747) (lf 1630279) (lf 136904835915945)) (node (node (lf 46731190542357) (lf 100066832859176) (lf 46731190542357) (lf 46731190542357)) (lf 90673421238059478307651620) (lf 12396644407632502292496) (lf 1859763)) (node (node (lf 7969714099905612644488) (lf 14228652116) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 12550824099) (lf 136903762043033) (lf 3424537)) (node (lf 88521357631641) (lf 33538661785629) (lf 123710025195679) (lf 3424597)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (lf 11476967587) (lf 4228341807) (lf 8302034753247350751392)) (node (node (lf 1433745) (lf 14362001415) (lf 1433745) (lf 1433745)) (lf 57728185999399) (lf 876621) (lf 7315742765)) (node (node (lf 117108525670533) (lf 116559775957036) (lf 117108525670533) (lf 117108525670533)) (lf 7449468971) (lf 12544182333624451366932) (lf 16846250171)) (node (node (lf 981886983952621714) (lf 14227767375) (lf 981886983952621714) (lf 981886983952621714)) (lf 34638307680279) (lf 14967070931) (lf 3522857))) (node (node (node (lf 10000375941) (lf 3457393) (lf 10000375941) (lf 10000375941)) (lf 99517145063587) (lf 12953575601) (lf 1062977070778040484)) (node (node (lf 11879456905) (lf 12886147096) (lf 11879456905) (lf 11879456905)) (lf 8560081976655523119240) (lf 7315529805) (lf 131407076245678)) (node (node (lf 118207768879251) (lf 126455917625396) (lf 118207768879251) (lf 118207768879251)) (lf 3288719401) (lf 52232641372183) (lf 2031840)) (node (node (lf 8117414157133615890572) (lf 123159664394326) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9076653868811560468630) (lf 53332555702301) (lf 3522871))) (node (node (node (lf 22541666164741) (lf 3506557) (lf 22541666164741) (lf 22541666164741)) (lf 8412490009117514285188) (lf 1459208065340948484) (lf 9076870068535266394278)) (node (node (lf 12013756563) (lf 12886179868) (lf 12013756563) (lf 12013756563)) (lf 102815948431523) (lf 663631) (lf 811091)) (node (node (lf 18143619751945) (lf 12482895930) (lf 18143619751945) (lf 18143619751945)) (lf 3557187603) (lf 48934106603545) (lf 3178761)) (node (lf 14966579351) (lf 9224227824150620029098) (lf 995415378645057692) (lf 3260743))) (node (node (node (lf 42334217707533) (lf 11543830572) (lf 42334217707533) (lf 42334217707533)) (lf 127005875314855) (lf 8486466157489704943750) (lf 15638241449)) (node (node (lf 29139004465157) (lf 13087604776) (lf 29139004465157) (lf 29139004465157)) (lf 97318390292621) (lf 1728595) (lf 974951)) (node (node (lf 972865490711117960) (lf 15436611686) (lf 972865490711117960) (lf 972865490711117960)) (lf 33538930286629) (lf 16711885013) (lf 3195163)) (node (lf 88521223381137) (lf 106115557187765) (lf 1843297) (lf 3408215)))) (node (node (node (node (lf 873787397950718084) (lf 3359079) (lf 873787397950718084) (lf 873787397950718084)) (lf 15235080355) (lf 11732412989545260630046) (lf 13060772241828601151522)) (node (node (lf 1433759) (lf 1867783) (lf 1433759) (lf 1433759)) (lf 57727112224777) (lf 1695949) (lf 130307497500845)) (node (node (lf 7822122132367603810436) (lf 126455380754476) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 11879702695) (lf 121510330785989) (lf 25502253148)) (node (node (lf 85837127663781805736230924) (lf 15033172047) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 93696104730989123407855654) (lf 16846119067) (lf 3522861))) (node (node (node (lf 13221798021) (lf 3391859) (lf 13221798021) (lf 13221798021)) (lf 125906229436579) (lf 12953460897) (lf 1892455)) (node (node (lf 14027202705) (lf 13892780056) (lf 14027202705) (lf 14027202705)) (lf 1400875) (lf 7315496973) (lf 7449944145)) (node (node (lf 100615985488019) (lf 13087719478) (lf 100615985488019) (lf 100615985488019)) (lf 97318524526761) (lf 103367511432038939215052822) (lf 3195139)) (node (node (lf 2080595991) (lf 15302656096) (lf 2080595991) (lf 2080595991)) (lf 31339638497305) (lf 6241755165) (lf 3391803))) (node (node (node (lf 84122371432581) (lf 3408255) (lf 84122371432581) (lf 84122371432581)) (lf 56627600613411) (lf 15369674949) (lf 9076870067985174806694)) (node (node (lf 15944596496403) (lf 116558702215196) (lf 15944596496403) (lf 15944596496403)) (lf 129205167055019) (lf 1712335) (lf 2056439)) (node (node (lf 84628054252200188107210772) (lf 123157785346106) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 3959840803) (lf 14564384981) (lf 3211535)) (node (lf 18144022470681) (lf 9224227823600260169882) (lf 6510338139) (lf 3244363))) (node (node (node (lf 95117487743109) (lf 12482723847) (lf 95117487743109) (lf 95117487743109)) (lf 127005875364007) (lf 14564253833) (lf 7449960491)) (node (node (lf 99516071190675) (lf 117659019165736) (lf 99516071190675) (lf 99516071190675)) (lf 130304007577741) (lf 6107619411) (lf 7986798647)) (node (node (lf 50031738724379) (lf 14227767363) (lf 50031738724379) (lf 50031738724379)) (lf 11363464596172608782356) (lf 15101272217) (lf 3490077)) (node (lf 123708011454621) (lf 103916399665309) (lf 53332555735073) (lf 3359067)))) (node (node (node (node (lf 1409392645) (lf 3506535) (lf 1409392645) (lf 1409392645)) (lf 29139809902627) (lf 106115691372719) (lf 15772475619)) (node (node (lf 1140957193) (lf 2031623) (lf 1140957193) (lf 1140957193)) (lf 89464347826477860678582280) (lf 1794255) (lf 7449960551)) (node (node (lf 30238247673875) (lf 12886376500) (lf 30238247673875) (lf 30238247673875)) (lf 12819226795) (lf 990910679573217476) (lf 208914457788476)) (node (node (lf 86322065875085) (lf 15436734566) (lf 86322065875085) (lf 86322065875085)) (lf 93696104730988573316399126) (lf 6510321755) (lf 3473717))) (node (node (node (lf 188423) (lf 3449251) (lf 188423) (lf 188423)) (lf 99517145063557) (lf 581699) (lf 108203214782563847118798886)) (node (node (lf 1812111379) (lf 15302066200) (lf 1812111379) (lf 1812111379)) (lf 58826892337187) (lf 15906513101) (lf 1657385143260479568)) (node (node (lf 7895918115861830975622) (lf 117659958689846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 97318390276241) (lf 9076798002144061571270) (lf 3285391)) (node (node (lf 6375858207) (lf 2031844) (lf 6375858207) (lf 6375858207)) (lf 11584825526706189451290) (lf 121510733455517) (lf 3277119))) (node (node (node (lf 11342520453) (lf 3539327) (lf 11342520453) (lf 11342520453)) (lf 56628540137507) (lf 117111747289221) (lf 136904835916005)) (node (node (lf 46731190509587) (lf 126454307012636) (lf 46731190509587) (lf 46731190509587)) (lf 1053944578930204834) (lf 1712209) (lf 2056419)) (node (node (lf 84122774184073) (lf 1572931) (lf 84122774184073) (lf 84122774184073)) (lf 12148170899) (lf 136904298930391) (lf 3490065)) (node (lf 53328528777233) (lf 4094124085) (lf 6376087639) (lf 3490125))) (node (node (node (lf 918820095555379332) (lf 1597447) (lf 918820095555379332) (lf 918820095555379332)) (lf 8486322024707362447494) (lf 15637979273) (lf 15906726115)) (node (node (lf 117110136283283) (lf 16644374568) (lf 117110136283283) (lf 117110136283283)) (lf 8707709976289488486564) (lf 14295916691) (lf 16712130743)) (node (node (lf 102815008792731) (lf 15033172035) (lf 102815008792731) (lf 102815008792731)) (lf 103366241173668) (lf 6376104027) (lf 3326241)) (node (lf 123708011454609) (lf 106115557073053) (lf 12986944728738332016672) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p2478474 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13dc2ea8530970301e40f781ae96ff210439980028f9320f43e44a6b8af619c4033848a8fe317ec53587f096fb15142a385010bd52dee2d8871a8fbb1f7424a4b778aa603b45bb4b7986b60fd41c24b7782ba1e6c1bb4b7586920e6a5b9c6db0a3d29ee1d583a9064629ea5b8cb5b16df2b5438d4b6d8e1e2c0a5b5c3df0e352da61c18b678dd2148a5b2c3fd070d2d8e36e83f706fd2d862bd867116bf019c2434b5d8c2618544e74b5b8b5214325acc34916012d5e090811f13a92d561a4837893bf0f7c4ef4b5386f229de369850c8f1b29dc3c64b518e3e2d3e56a850c969b1c6451386c69697099c51c4b49824a1be41cc4b478cda18c25a2c43916870d0419c809a94ff0774300476b87f60dfa3b4ca7f0ed11d9e41f87668e9b1d343b547578eae02225a0c10b07011d263a4878c967f09bc1d34b3d81860e0259dc24106fd2ce61238384966f047420383a893f304e41d547d78fae12523f2c9f90fc92cd637086d7166704d42a24b318ce22cbe2bd870c8be317c40ab4b2d84a60a6a58cc0cb16312cae09a83a89653086c1bc4b278cc618ba592c0ed0a1d2c8e229862c82c305841554b2184ce0e9a3fdc45d0c651f6611282a08e7f1fec24a873f0fb12c7e03e8306963b0964204839696371b8422885570a3d0b8618e821305c12c660e4818e962f20343b44b1588b618c23a3c79d0e8e212c38f4b1387b60d2c4f44aeb8c32198c5754b11826a0eaa587c6190e0211b4330865295bb1bec3328adc961b1bdc12e8396958310343798ac10e312c2e37885d90b521ca455f871a960f1bac1eb84fd160d2c261e783cd0e222c1e0e4818a960b03b41be47ed90aa1fb2581c36108320f42580c3e906e92bfe2c6818a95fb0fbc52e47bf8eb620a43df4afb8cda2be612182b095ef117428f4af58c32115c330863095e7090c231863095e31794280853e95df090c3184aed8262026a4fbc9f70f692bae118862e90a7214c42a879895d31a1437547d38212148a39ac7350fa61252573c6a30bb21caa572c4e50d8d2b8e1a583df06f62b864f0871895bf20fc4254add88da2a7c372865295b713c42994ad98d9a1ca20f9c1f103e625aa56bc6d70e192b5642587e7907e1f9a569c6f3081a0e62212c777013605fc21283d08eef0b2c3bb4ad1867610e419182b2959f115c3164acd8d461afa565c46d0a912b2630e862e8fab1f5424a477788460f3a3a5c74b0eed2b1e1208382958b0b3c1ea4a8788362a1a555c5d90e51071e1e883d5038e2aaa561c3370135160e2c185810bf92b063948abf943a211255ec2b3041a0ad255dc5a90c012ae620c83a8956f19c45584ab584d6026a559c9f50a1d2ac637f870c955f08f415a4aad86d20d9c00b4aab863e026a554c23105612a9e30c862c954b08cc1c24aa394ea121c244845309d92a8654d870c8f9f20a43e74a9f88da1c042a24a9d89fe148a54dc6fb0dfa11ba547ca8f09752a6636c862e952f0ea454ac6d707a11e5617587950e312a4e19e823905692a4622b8630951f1224243845109d92a3600b8a8b888a111c2434a8985fa0bfc265807e950f107404d4a8584d629e653c841f15071b741d64a8184ce0d8c1d24a7f901a213a53ec31914f7071c04d4a79883e0e9253bc7490f3d29d626b84d909111de63a687788f2b2134418879494e70cec04d4a71845e0dfa537c35d06fd29b627e85208977122424384bb08c929ae3a3880894d30fac2d8819694ab1b9430e8a550a45299e278850e94cb0fac2da871e8edf210c3b74a5381fe294a531c54b0e1928ae51587e494c30d7c07b838094bf19ac3864a5d86b60dfa4bcc979002d296e22b862d0dca147a52cc88d1322026a52bc57b0ae226b252ac0f9002d294e27f80d2929b253443c801694a309041c34a4f937e26c4526c6fd0e19292e2bd8565136929263928a47943a2012522c35f0701290e37386309483103439447a58f4a21543b14a3f8d4a1a7c51ec089092a1d5c42187d49477129c2e64a39874e0eac0e6813e946f1b741c14a358dca14543184a338ad6170c290480b901a202a518c70b0c52148a517c5730e1928b62fd8847908e28ae4248806945313ec2a24a2793ba20b2512c6c10e4a288e50e882a94430d7c07f8380903720fc40d47af8e9a1eba50fc66d0c5d287642a8852943720fc42c4a1986b20ea240bc8170c7d285e30c86630c9d28560e480cb0279284e35186c0942317642fd4a0f8ba61c92506c8590f5320fc3d44a0b86b209bc1d386530caa187c19386ac941314cc503c859140b20fc3f84a0389fa1baa500c1cb0b3127fe12e863e8f471d343d149fd89f614fa4fdc1590f371e6c4fcc8490ec927de42a884493eb1fa43d049f381f213fc29048358b6a1c6a3a7c8350da9015604480550eaa21043a749f182220e124f7c6f70c7e1b441cd49ed80f20c1a3aec7d10e8b02243a2875c93d716c42fd49e984460dd24f3c21305012796226850e93c70d2c38f837713c3273442547e98e961fa24efc34b06ed2776424884693b7141437549d990aa205a4ebc8550f49275600180890e6e210c3ab47538ea61cee00187398e761ce24e9c34906ed274642487e4939f000c24a8739107a1f5a4e6c7470f39272e424879a939308e41bf49c787f20f1418144a5894a005a2d7c4e10b5e18024e2c5a10baa17ea4e1c4570a3d) (ReplayFast.packedGroup 6 0x1fcc29a4c1d8df61bf44d94c1b823a094c56e4c198de60e5a60bc1c90196051260ac3f900f20bf2608c6e10a412f864bf899711262752550c41907e22ab421c8339168604c45504aad867a10e2550c361074a0ea436b8703079e0b3c13d4a9b859e2fec00a4a9586d22f840094a8b89d602e2505c34911660ddc4f3c9cb0f4d263630d86ea93130da41b384a2930b06143888b9893030d341a7873a92fb25e45f98303098a14924bcc4c70986149243fc71110fe0f424bac3f106720d0449b49618dba2a5249bca87013605fc1e648838b1a1c44441892186ce0f52485c6e10a4523be0b781650ab60512469c6e90a4922ce1a4839891130d241cb48838e22128c43f836907a9194632886d90ca921fe0c484a290df004c41d48678dd20d9c03fc4450a4900c6018807e90ab2594169800b12ca0b3c1698013104921265518a8a90870fe455648418e06282a212c3f9084920fe26c8aa0907b1be46084017912a005a417c863105d20a64508828904f21d4413482590fa2092411c873104520ee4468978903b224440e4815913a2052409c8671025204644c8810901b21ac406480190de2002254c88909511f0e01d87c2888f012c223443b910210ea41cc327151d20de26c8a9a906301244f3446f89b211ba3fcc8890ff111ae268846a88d31344234446b887e11aa234c43f08d112a644184a8802b0054254400b801612a2009c0130951005e4c08016905f22cc00b4829931a005a413c937002d20964b080169047248400b481d92fa005a40ac989002d204e46980169023261400b480d91de005a400c90b002d1fe64ba80168f8721fc00b44a38946005a223c447002d10ee21d80168893112400b44998932005a222c445002d112e22580168e871f0c3a1477f8f861dfa3bac7c30ee91256400849480072004001477390021dca39ec8290e791d7e41e875e8fab20f441147b1907a1ec23e6c83d0f991f1642187d48e6f210c39b4089908202223b6c8410ed907063e281c08f1f1f143c747978f8a1e5a3edc83f0fb51e0642487808f6f21243db4755901a1d5225cc80d097102a640680a88fe720343f9477b90621dea3fbc831105d1f7e418881c8cf7215433d458590aa1612105c85504151b5641d86d48fb720e436a4781906e1b5233dc8250cf51dee413867a8c2f204c30b475f9022185a3acc8150c2d16163fb85848eab1fe42c244b98fbe12e224ac7db0929082e3c0820a83831dec0e040a98ebe02a2044c75501111d063ac808880071d04001473d8e7a000a3a1c74300052a3e33e86ac95172a2c5474aad89462ab25abc03f16ad10961b0842496bb110c5ae4aa1888e2a8252ac44b14a912ee54584ba80ab00f402a4c118a9e304254bc361152d2e6620c8b9895bb158c56e477786c21dda569c35115a50996020826484c7010413146178886185a227c43d089d178e26985e280a700f4029446b808611aa234c04308d1139e26784e6825700fc0954a198dfe286254dc447153501a6022806889db135c276413f808e04fa0a2c047028904f6023813c8287011c0a149e7863a279a13fc04904fd09ee024827a84f3012413c428180920a022f5c4db0bd5141e22485068d57137435546ad89ba1ab2357c4dd0d5d17b626d85ec88df111c237427d809209f20a0c04702812e3e1908b8e942b011c50a4c138e0211b43264c1189e20494299475b8eb602225eac5b517a9303e1a7834d044e1cea606c7270d820cbc39286c1037e0cd43dfc7bf082d302e36c8632981304944aa47378e6e000a603c0590555301615b868b05fd300e425871894fb21441de87bb8f8a1eea3dac8550f6902ce0598a7c8f07187410c473382720ea2115c00304561ccc420878298030cfc04d474f90aa1d3a5ffc0030c2e1d0c3e1881497fb0b3c1e74bfb8e1e0f3a5fcc2d104311dc6079873982f2000c39c877097ef174c29f4bf58e0a04ec1d44a7794ee0dda5f9c4c709920c0a5f8c23b05552fbe5a7871a97db04d42a04beb95be026c1b0804700920e9256fc95115bd2fa6033816e97cf0d845f2c3f917c12f8e1b08be18e1e0b4c1e74bdf87d60f7c4664bdd847a0c1a5edc5e10bbe28f23bec77d0111078e04481e30efb1d54420877c97b308f431a4bd78d46256a5eac3eb01e22e4a2a3c25d0d46190a2a0c5410db6151a5e9c70108da151a5e8c11d02d11efe3df80888eb720a43ad43d38e2e086c3458306879b0f4c37183cc979f1a2c38b4bcd898e17225e5c34916192ab62c68bc9034e01ec5564bc98b1616341e84bc792ae17644aa4bc580f2069a232c44508c9205e42a8816978706442e7478d86f21e3414d4bc1880e0f3a5dfc12f0a852ef63458634977713c42864bb989ba136432a4ab587520e9c0988ab4976f04d40b44bb5825a05925d9c26b074d2ec60f881fd0b952ebe019811a975b101c34e87269757130425e848097531ba42a14ba78d3a283a5d2c421083e026a5d1c44d09012e8611188fa973f01240258654973b0d244f44a73868629ca5cdc13502d92e661b083f307a12e5e2788534972b129c2e445d18c3219322e5c5d10936172a57cc05f15f12e4e3ce837695bf21e404d479d8f3a2b7c38d4b91823a174c2a14a1b8ba61e7450d8724971f1a1c16d4b8d845a0b3c17e4b8b859e08625c4c18103512e1e03282b2970b0d2c1ef837a9707)) (q (ReplayFast.packedGroup 6 0x187411b8a9096970d745a54d7383ba055a6b8c9571adf1cb44a44d6d898218d26b5c23f045e25326b4c235049212923b0c38316d20d7c1ae87609acf18643294d658dd21482513c5710a451d8623184448e3b1c7451386c28e7b1f6c425412b87360e5c39e81bb0ec204aa6b0c5531ac1358e338870c9ac30d2407683b316b627d41bb4b4f81ce16d45a7883498e731cc4834d5f8dfa15644fe46418d9613c427a86410e6e1f2c2344d5b863a356a559c01b003a2aca5fec36717f935761b4818107a1349e5a48d271079356e10982da9ab308e41ad83f506fd355e1ac83a695730d8455c4ab395660de26aac4690f9a1f5a6a9c63f0c7a096c6a84b91962e202c0ab8b910bf535463ae84689a9f1b3c6384c7598ea28626a6c6430f571f7c3d54d4b809e038c0ae4aed974a0e9c1d4827715d9352616c82189a8f0d8c1b2844486a70d4c1aa87369a8b115c31886e50a451fc62a987f11079350e3b5824707f60e1c373835f06ba18cc01a894c9a830ff44664a238e4a288c35f4d3f8cd6256269ec7191a77289c3604d398ece2022658c94d1962291269bc6f10bb21c9269ac71913c20dd263fc6f10fda28742988c7f0e4934ce1da8d0699f3039c2da8cf9106934161ef8d051a6327845b54d2f909e202c42587e7108a1fb4696c5531a1134ae1fe83809a531bec329864d0fcb0c9413c47758a1e05e63f2815881830ef406083bb077a19d40bc87750fb92d3634983311699349e3f987ac949329242fc4d258a9e16a438b88451096213c3f687e710163422521c24714861daa691c381070e0d7c1ae824704962002690c6fd18c9347e39689b8999733546654d1d918e30d44004cef91be04346774827919604344134d1b8272140c54f4d198a9e299a68bc40101f60e1268ac5530b5233e438b4d1386b20e0a639c40118e534461da89349a1f0d7c1ae88289a1b153c5dd4abb8aa613940f08aba9a17077455d4a3f8d8e1b0427284e1147d34262d484f10de217645ad8533029217ea683c40d06a22aac5068b4898e70d6462f8381006608cc6394d05876e32d2681c55316b534061a8840d161a33fe5068c4e99fb102c204874099f714141af86ea8b0b05dc2c24cf990961f9c2894cf7909633d63f3850a99b7265c66d4cf388da26ba678c0fb035d33be46f80fb102927b61a089ec99db13d42874ceb8ba61ca2674c10d01f620ea41ac3e510692c761a88b1c99770d440908cba99cf1f146598c9b14793286650812102ad3396347890499c71c0c31082750c9d32be1bf838706be0d74657476b848e1daa670c35f105d337e1ef891e99bb10343934cdb912625fc51e4cd983b204840ad4cd78d421c9a39fc43917ea2d0a2dcc73f0b7133561fe83fb118d334e0db83bc99a3236c07d810d002d333e2d98ccd8d221c5a665c35919520dfc1258247046e200407d88c69993133c26985f8998f0d7c413443d888210f428542a18542113a662c6190cc218ba661c99b1306225c51e4acb8e022b2a660c69f0c791f66660873b009e1f62660c21d04aa0a6a610c39718420e6265fc61d089532f630e8632807301ec01c44cd80fa133265dc40b073121be4c8886e997301440ed815c996f04741d44cb5869630e2659c41508261d5a658c0fb195f04344a64c558d8e31542728756995b03ec086882e9957244c12389b699530d641c04ca7899e13543624ca58892112c37542a1809e009c15045a789c2169c2fc44b18a1a12c42874ca38afe178a62cc441087a143a2cec7010cc231622bfc4f30afe1432054c1e101511616279859d0bae1612044c0890eae1f1c39b84f50a1a143c258844e994306cc0da87288efb1df40f24c9f89aa134c39240a980a20cd427280a8991b17746464c558d8e1b042708c54993b103c64dc6a70e4d326634e864e992f043464ac245070d31462ba8c50967b0d641d383ab147210b459e4c9380120462648c6a30dde1c92647c4f30b3a1432646c4110e51322e22986610c59289632d86a31449322637889b4990f288c360486f801621ba642c9b9190a26ca61fc965187d32162788c709853002c6144c8384462452640c7a10fd22c9263fc4670d3a1932620c925188131f61d383ab039a31ee061813e98f314cc63bc7ed0ec531d61d58323041a09ea636c359046e092c412813918d931ce07d882498e3154c07385ab0a1931be198890698db0ea41d5832304f531ae30c865f0c5d31a6238862c98cf0044004811698cb19ac631c5630e19318622d862c98bf0d641bf4c5d8c9a194c62dc3250d5931662368619161e193419286ad04f219f4106862e98af1c94503853098ab1a843e24aab8de22aaa629c56318a319943864c4f8dde1a8c3934c4d8e821f3423545f1824a13c42a987990f421fb458b87e9107a17c42864c4b8cca193a612c00b1849279e4f383789893175c2ee8a3c988f01440f0815c988b0ed40ae815700a22d5a105c2bd0c2a082a621c4f50a19310600a80130016208a61fc0150026002c4124c3d8de609643538397141a1c9a61dc10d01f620a261cc0ed06ed30de1ae823306fd30d61af8c3381f60e02618c4e1147930be33b8c2d80061e4c1624c1b96920e5c1cc8c1b12a930ae236848298530054009881290df00544374c278bae28f2610c2591841309600a80131051308e15c89d4984309545ab4c1f8f5a) (ReplayFast.packedGroup 6 0x1be443b894b129e1eb46b787f300a21d724eac25904aa27526b7c5510f5a1ea458b87f3101621640ad85331a6e078427b86a11ba230c42d685f885130a240ac413d839e04f269fc955161a256c650c6fb18a5309e586895b184e1bec6dd4c2792921cb42ea89330856049429489490692247436986cd068e0ed443b894b129e255c2a88bc70a66361c3fa874d184e013c02883531965309e0ac815b01aa07746b74b0d929210ac2ea8933076a1bdc12e8b0d0a9615d42b7856312ae254c4aa84f10b520494613891d1a7e0e6c1a38d7f0fc61fb46504d7f8a1a31c406a8d6f9a56233269fc5d5126610ac37b8b0d0a9615d42b789530ac6255409284f10f5a1fcc650cbc70a65309e09283491b9a35fc1cd4b0d8cb62c3448e8d3f129235bc3864b0d9c0a2c344a984fb184e0354291845712b1309e58689531c0a1bf42ea89330692097437b894908560ed40a389590cd61cb422b8dff0d46119c7038643104220643d1878106f2184410d8630961b381437e85d512660d2437b894908560ed443b894b129e03b439689570aa61a8c7038b5b0fc61fac3f389d7143a1d3c3a6884b161a32843928613188e333c2098c269c0f1a8c12e86f709de1b3c3d5863f023a206c2a18859141d38162ea89330692097437b894908560ed44aa812507361ea442c8dd98baa24cc37b872d1bb125361ae835f129930861da81250736097412a846b1b6a2e5c6c08d0c961b10ac2ea8933076a2c3260dc3b518412c365868c1b12b5380e2a985a90bf538061a987569bcb09746f28c4e9b0f1754499842b024a1be42948957178e2aac42f885d0f5e1fcc6c34a478e52291c2fd4dff89f6156437e8d5f145236840e785210b0e17aa6f2ca0d0739321e64387269b6b036c075873694470d4c1cd442b929234fc456857b0e1a22b439689570baa24cc379842b11d221dc4a5894f0db21bec37e895b12aa2f1c12e865b0d4634dc42f885710b61e8c3d7878f13ba1f7c31f86d10c2625646b7891d07622224209841514461a2c317821b06ea379414d4a238e2e288c2cf8c309adf1bec4ad85d512661bcc37e872d12b22f1c36e8d430ed628941988904885722b43388d6f12ae36d42158b2f0df61bf44ad89551292350c38b8dfd908a37ee3518df9943a34da6f7c95515a31bf46de442b923a36d445680670ce215ec2ea8def0e360f641f48bdf129224140f88aad02da2b440e6842a9bdf22b42bd8845143a37bc4a44db59ade255c33888ad0af616a44a98db50db61c326fbca1d189d37d655f8c4e9be3350c4a44def8baa24cc3798def1be21c926f9c66d12b137c63968bc70dfa37b44ac4def8d46256c6f189589bdb19b43864bd78e521c9c5eb870d0e5a1bf45e34bd78cce2f5a6f5c1f1020a05a26f4c6db0a45379e38d8719096a167c3eb4de5865e0cd419583d90baa24cc43b894b129e1a343488d431892247439283b117be217c0f887af0872101c4444de38df6197c3864de18e5a255a6ebc71713ba1fba6eac69d1a6d374e3ab87410e6e260406c83769b631a4c3904daf81da1c6c428884b0f461f9c53b4c638a96346428989550b52157c4ab45d58baa35c252dc71b0e32166c3458a5b12b117566d788ad1292318c6d885d498c725246318daf115a375c6d8c0d51ba6254c07680e7123a23346d4c3591a55364e32d86a50d89318e2f78c630a5236c42d6869109c21c5c427880b178e17e22eac59f18c613dc2ea85ef1b621bc46d48d931a6e215c4e88b5b1ba9364e37f86a30d66256c38b8665108a364c3864da98bde36c42fc8a49100a1a8c4ad8d931b51377e3388dc49bbb1a3438c4dc18bf615bc6e04ddb88ae18d26eccbc70d461c926e0c59b0b6223346e085270a42116427f894c9baf318c6d8894b129e1bc42ec8dd70d461a843eb87cd1ba6254c2d4846b1b05375e63185d90de236bc4568db10e4a215c42e89d10fe6202c6848dd592a6374e37f8d3f1b8937463538dcf8d4228f2607c37d181e0dda5b8c4f10b522dc26e6c4f101da2d6a516ca2d0e35372e01480330561372637383a69b8f19b411e82ac9b8b15bc3864dc38ade14826e0c0fd021e25326dfc1dd13d5350e3458693120a350c4ac46558cce1952213c327084d318e4aa86ff18c536f62b18d629b772554631cd3f18c536e655f87189b5f15ec6d74db78e2e211c2fc4db58b3616c42908105119936ce08582470ec136c62a58daf8dfe34fc3864dad92aa34844ac4dab8b361c6a6d4c6651b4f1bec3864d9392ae28743f686650df6152c2b1856f12aa2f1c4a984f115561bc42998c7f080e04746c94da587f6317a6d1c3630e0609d41d74da18a8a14fc0e78d9f818604f26cec6b90e4d366e3d48859155528262a0854516fa1ba40e88bf48e570e9c1d58407023a28243954d998ac611ba6cbc16d1b2b05bc06181449b271b9c1d44a2b9456142a3aec56312aa1bc42b789530af622b443b894f1b262b6c23581230eb9364e2b1856f12aa254c3788d9189e214c26c7c4fb0a3d363608183809b170424291802d02d51f4e22c87d2986313946184d89824a361e2a88b490da614ca6c2c4670a6d308636986cb18411e961cd87a502b1360e278850d0a6236064e887ee9aff1fa43d64d7d81da282a6bdc74f0f3135e623180330c6935de2998c7702ad1eae32d825d0d460e6c3d5863e9aeb))) (q (q (ReplayFast.packedGroup 6 0x16962d2871a8e471c0c576465d826205b22fbc16f038a05aa06ec0dd06ed17560fa81e9013502060d481a709920202215c14f12b905e63a68158829f05e42ea89330856053c1d9891d12921d7447483d90bee241419e823906fe0e1c4a68029005e2a4c15582fd0cce20c22fbc3d90baa24cc215814f076624741f68877195e23320bcc42b12921d744748179067a2414396869312ae1c6452d88451096213c3f68a1d0fce202c39141798eba23a46f9876710ae25240bc870d0df61bf46ec895a82f31754499842b029e25242fb84070ece201c396895714b60ecc48e865d08720ff446681791b7d19762ea89330856053c4a485f70ece201c3ea871910961f9c396895714b6215c3b28413082a0e2c1d9891d0eba253c0ea865d12a631e46318abb02aa007402a465d8cba25223eac5d5126610ac0a783b31be224723b3c5d5126610ac0a783b3123a25244ee87668bef1754499842b029e0ecc48e89490bee1d9e6a187188bef175449986f312921d744748845143a1ca45eb8de10bde05e62b18bc6829f1d7447486710eba23a44a4872d12ae296c2fb85d5126605e4026875d11d21d9c4a487d510ee2414549891d069208b410d872d12ae296c2158799100a0de40a780ed12a630845e38dc090ef0f643ae88e907da0fa4466891d045e08fc65847d58eba23a44a483d9056a0cf448283ed07d22334657891c8ecf05e4026875d11d21d9c4a48693120a256419e8aae8ed3156438645f795a2255c21585d5126625545e381250bed1d9e38c884f1016212c3f38845143a1fb43ae88e908562524396895714b61c8e32e89531a1237ba347c4fb0ab214822d3c68f0e3105e64a485a707b21d74474842b02f21cb44ab8a5b0e4630844a985a91a8636bc48e47238eba23a40bc8df30e5a255c52d85a707b210ac2ea893310ee252c4a78955178e04946c38415082617dc3b18805108a056c6df871b03c223342cf85ad07fe339451e45f78de6275c3f68a1d0a6614dc69b86d308ce1a741cd82530c7619444ad41799bc2169c1ec871910a21d3421585d51266296c66c8a5b0b4e0f6438c88510f4621144eb85d512661bcc21588771296253c0bc85f703c2077446683fd07fe2474482834906ee0dd40748149044222cc2098dd28bef17bc427880b0eba23a42fd8ad1178d05e652d85a707b21c6442687f710a21d343ae88e902f210ac2ea893310ee252c4a785a90b3e16b44a985f7184230240ad45a78eba23a421585d51266254443c88771296253c3b3833d06760d0c482809b0d2606c4379872d12ae296c2d38953184225545e381250e4620ac419882d0fda28743a689dd0a6634dc0ad871709ee1a840f085ad19cd1c8e2ea8933085621e43ae88e90e5a169c4a98c2112aa04944ab8a5b0ece25441a1833b013606c419e89050d2605e443b894b129e197442f885713ba1c5c2cf85ad184e17de0f085f71ba21b0a32ec75d11d230846ec895b0df6377a2d3c72d12ae296c3ae88e90ece21e44a885d512661bcc1a1833b013606c419e89050d2605e421588771296253c2d48717108a2144425884d109e28743a687e70fee202c55d865d0b4e03b43b445a782ba323c39187250b4e3742391c7230bea1b0a32ec75d11d21d9c215872d12ae21e44a8833d120a1a4c2d48717109e202c55d884d0fee211450e85d512661bcc1a1833b013606c40bc88771296253c3948727189e175c3538c550e821f5432e476998f224723b3c5d508561d74474872d0ed2254c6108955146624cc09286f912ae34fc43b894b129e17646c38407082610e40ea815b0ec61d9c3f68a1d101214cc69b85ff09ee1a8461847698e5a255c69f842b12a221e443b894b129e16a46b7843903aa1da448e80ed1b5e05745ef87650ece07a40fa89dd1012026c38b8ccf1c062aec184868d18911da62158c791a8605743b487169adf1d7447484071b0e37ba69fcde114b71d74474842b0aa615444a98c2112a905e62158a5b12921cb44ab855312b234fc0bc891d07d224142158a5b01da175449983490eba23a41958dc704a61bcc3d281251a4225520bcc75d11d237bc52d894918f210ac2ea8933024a153c0bc4d6b8b52154c6d74d3f9b5a296c21585d5126604942a7894913f6247463c817982f231e4278842b1a06378263cc75d11d210ac06a80e7119a0ff45b2838106be35aa4fdc54f024a0d2407689fb1871296e4a98d710eba23a44a48c2114b60f6421589550aa2175449981250bde0cac5e38d87080e10e40ea815b0ec61d9c50e88091a6e1ae42ff4a5b8eba23a44a48c210ade19c46ef86fb12b6376455f8a5a984f1d340ad4c218dfa377a519c42b184e17544998a330da61be421581211ae22c360ec85db18f2056a519c5d512661be42158121161a1d8c6108b490f5a1fcc69f815902b603540ec81d7036a255c4668d270a66254c2778a329a7f10ac613c5511ae130862ea841512652c362ea89330856275c20a8b488ebb2c344ad86650baa24cc2158d3f0a522c344ad86fb12921c343968bc712ae1d742b781e112a616a43f8475d8baa24cc21583b512922c344ad86fb0e5a34fc6c38415082621dc4a787410f9a32cc3ae89570e1a152c37c8c27129615bc4a985a918411d762ea893308560ed44a48b0d12b61bec3968d3f1b0e105420989570a522f1c386854b024a) (ReplayFast.packedGroup 6 0x3fc22242e5842a090419686710a12360c38686fd18d2382c17286fd13610b9612089b7047208fc1178d2f05c9382e396896c9b070854196854b0aea158c11c8241047e08bc70589b109e234bc4b583fd07de360c46d4d2f8b520f646974e0b93620b944db4ce5863e0b6a172c4f10a12382c0a7835b0702035468182e519c9382e2d484f1169e34741f18d2f9a5e1c6a704c93d0766249a703c92b07662502702c04500920aca701c7a3170937fe4d288d7121e17646f8c1dd0b620fb451642e58fce212c3f185a91a861c6c38b82e5122130ce1fe8c329bdf1a8c69b432d865a22e46ef86d90ade19c4431883f115e22fc22b8acf0902121c25f80b118a10cb610a832d114e08f445f432d842a37c445588af0e5a22f42d486711bde2b5c4588861116a086c349832d06661c5c4228851143a1e8c6ff88a906920fa41bd80f101e603844518e030e6e080c7028407081a053c1f98d5d105e090c45f4e05989e23046f188be9c071bcc65987570bba1ca26ffc241117d37ce45e872d115d37c633886ff1bbe22e43868def8a9615d42b188bd0d7a22ea6d3cabd0501350e37885d90fda287456d838b155531e65ad83710e351ae62ec86b8842b085463c8ad11176350c2b78575117222f435ec5d90b521ae635e8d370d721ad46db46bd90ae21744ee880b0e2e1af42fc4d43842a2b4463c88af0ce21cb445e8da7117619c446088bf0d461c3469b86d910ae2a4431889d1117211346a14daf8de217642d48aab148e215c0a889d11a19143e37889a711ae17642d88a46842b143c33882151b3b35fc386439f8aea1c3210ac50f1bbe31e4338832b056a017c15682531b5e1c346de8afd0e5a11f40a7821506fe0e0c1fd83fd085a045c00880c314323394206839f0de626bc4d288d90b5220d40ee8845109e28744058d9d0c010e7e3788125073e37bc3d389a719a2277441a4ce599ca1a4c4814def8de204942068d9b073d0856373821506be378631888109b8326644c88dad132930a61b28c289b5f1cb46ef867106560ad402f82ad17be37046d786e70e1a36f423e8631125a378440e83651bb137866f08365107636b400b4dc19bbe099c1348dbd1bb21bc46f08927125624bc2d48d250bb21a8c6e04de1876624f46d689409bb324fc1d989289b5f1cb46ef805f009219c46d78823088e20ec00b8445093236b4276881d0ac612026d7c72d1bbe361c6d789271256246c2d486f31b7624a42ec8d250d6a370635e8a489b7734844964daf876624f44a08dad127e34844a14dad9b9a34943f186b51bf1361e3968ddf009219c4135826f185226644cf89251322361c1d48ad1080e10644ca8b0b07be053a6c3c6a30272265469b88570e1a27442b78dcd132130a65d28c289b072d3c0a74d7f8aea1cc26b8c401070d35be62a89349a7f0d944124c299852026a684c5b103ba28b2287c6fd0dfe1b7436c8c790ce2342449a8c5512d20dfc1c183d901aa25b4318862f15221134345896709e2143a684cc790e121bf437d86ff0dba1b64338872d149e18c43178a91089a1a2c67283b31a1226bc49589a706fe0e0c27883d901aa143e38c8ad50a1d342636e8d09125226941c180d51a2934262ec8d090fc620146df8d3f1a8713c42d4850a9a7f1b7449388d707fa0dfa684c5d90fda287441e8d370d4626aa672c93f1282349449e4a4f8dfe250c37e86fb0dba0ecc5274cb190b234da527ca4f137a24b44db86a306fe34dc1fe89eb11b931e6338854b18f21c3436c8a91117e25b4527872d0aa226da657c6fb183a15444dc439f86a210341cf4c7995a231a6631872d12ce22bc2a7896898c7318c63489a70aa22692634c5530a9e26ba631c8b9117a153445d4c55923e0ecc4574c518e5a13b2614c1370751309e45589350e5a25042a98551127a308449f4c098ce2300603382b497bf19c45ebc06505692f1e0e4813e97730d8c13a83aa973f05a4014816c967b23ac1db88ae95db23ac574c3b112692abe30c86530c9e20e46344a938b6a34324f8c363088d195632989f10ca114f615680af0561109e13786670e1a152c29e8ca10caa109c1d386e7068e0d8c1b08653088e053c23384770af6377c62882b104362bec54988d91146236c46b88c90de2176407685a91b052a4e4db892d07ba2a0c1bd89cd10962dea541c0f101ca22e2213c6670e1a296c137832713e2194c02584770af60ac415984271471296e13786670c9e2e7c373857b1471195629e86670e1a09bc5dc8007001a00441b283ab074e073452d86550c9e11dc30c82b10566094418c8c0094b709bc5154a338b6228b2515c365074e0c9c1d580cd13e22ba435649f986ca27e2213c36306c210bc2238427047602341a249f18c3e1ab24aec619048608c422386529083011413786671772195432986df0dce18841d583a7194a07341938059013514f6333870d04de2ee41ac83ab12ba27c429e884093e309bc1ac83ab008e199c5978a3892bb09bc1ac83ab008e04e40968b3d12b927ae42e880b117e26dc4d881dd0bb227aa4aecc510e61235646a8c28929f28ac2fc494d8df6199c38643a595060e924a5c31f06460862482c23714dd21e61f083bc90ef004c005811485130a241cd47d5880227c22d0c5a10bae17ea3b3c6a30c7d0eb61a1833b174a026c09883ac8ebb04d4382855b1451)) (q (ReplayFast.packedGroup 6 0x1bbc349871915c6212c11487e70e6a2c923e7c36108320fcc1d483a704d6099c70f833d0686026c49b81c916da0b6a1b7c999112a0fac1b783df07d2236c701814f12260cf46e3826b1c3d1f06338839e8e571cac6f947b388da304c5d3853e8e5722fc33887b311561f040a688a90dfe377c45c8d21117613c42f78c630e1a1764395826f11821a8c69b885713a227743e747c18dce0d8c1b2882f08b62bba395c6f10e560e9c3518aaf11811ece3e08d21029a315419e88a711761764378814d11521a4c1f48719108a28743d987250df61a8c46047c19a4222ec0a688a910c61f0436c86db0dfe20dc4558c5513d622e42b78e0c93d713c42a68d4313d51f0669088bb029a22a42f78ddf1172318c27887c113d71f8c42287ce8e6b113c3e387350c261f6c1a7834d16fd1f3e2d48c788f8317bc6908ddf18c622e433887531176176437887ed143a1ecc56d88ab023a1ca420383a915020d9441747b3917617bc6ef88b918c6350a3a9c05f04860ad223bc4bf09d90e2e23b82a70ca501d603a82bd0ea505360a68df3029a2b4445d88630ce217bc1c588b90ade377c41f86d90db61cc470688be8717176437884f10a9a0b943f38a0516b62b6c06a811d0a1e0f64585840707162864455450f870e0e04117823f19c10b962a685a90bb2212c40488590e2e17e43598d36829b19c40a686ff1b3a0dac141814d07120ee43d987cf0ce22ac42ba854b0dfe377c1ac8ad105ca0f641fe83ef085a109c0a783a704a61dcc3e089a5131e222c4d588d70a1e1bc42ec86a30b62103c2088a4909ca1d6a3e0c3fb07fa0f6469785a9122226cc46c84690e361a4c37786a30d72211436789d90c891dce4d789a711b613c41b842e58ce2053437f8ab10aea152c6ef835915a2317c6548b3b047e08e41728117018628645b18407136e36bc3b942e598be08bc65486ff03220b945a58cd10b5f1bc43e0414d95a219c40a68935127e21d439686f1184e25043e0893d061715bc6ef883f0db21b6c7068942829b2b44338830b0b5e053457e814f081a1cb44f5856f1bbe1b645488a4f136e15444d849eb98d2269428783fd16ca0dfc1ae8ce88a1f235c4d381dd0a1d0536568822f047e27ac6ef8c6910761cb41af814d134d27ae120823f045e1b744f58381102203fc4d44b638a9615bc5b149eb95a20ff41f7814f081a27aa5b1cdff134d27ae37d82410e5a26dc5b18caf183a237c4f58aaa96c7313c4d888dd0aa227aa2d7c67112ce367436c85af048225b22d7ca9112d90c2e3798ad10ce2142463485af12d2367427887c10dba25ac5b1837f06160f641b888ce96c70904705430b8df625bc36e8b6306fe053c1ec8401081a313c18589068b5f2b442848c690e5a16bc4d784f11866236c526c3fd186a2934538801698670dc45a783ed029e356448945af8de61f044bd888f13262d2c46c85af029e0d6c1f78b3b136116be0ee85a90de6103441a8b4f148e211442784f30bba28744058c9d0e4e2aec2d78dce96970ff461a8a4d103a29c61ae8a70949b04340a847c18bb2052a3b9c24113611af61fb83808d73039c2da8b5086e3039c2da8bee865b204407d88dc82a308fc1c3414d845e08fc11c8c331075052e278814b02a205345268b5a829715442d4814a85cb223407d8b4b19d1052e2fd8805100e1fb44e88adb02963432152c4c308c9085617282a50ce22ac42ba854b0dfe36f410a82411bbe26dc4d486bd13610a96172832d042a0a9437f86711b390a9635c832b0dfe377c3968dad0d46387415280ed06e226a4632823d134a243c69b830b8d2636e2152c32b1c3a1a8c37f8ddf04360a945c28799139a28744258d3716d616a44d48c6513490a9610d8e030656387437f8ddf071219c4702814f06c20e9c1d482a504d6047418587731c3e29d42a585631b811dce37788d71b02236469088dc86171a8c37781dd0b620fac38d884510a228743d18779189e1c941bd8195061606fc2eb834f02f6105c3b987c09c3b1bfc6ef86711c0a086c4cc89a701da380c70e8ae3029e0d841d3826b1c3e236c2da83eb0e36212c4db87e718ca34344d74e1f87e6175421c4e1d8d26244c70dc23d136d380e2038419189e053c701885e9b5b0cac3968e151b5a21044dc4e158dfe377c42089aa9b5b1bfc10d80ed0aa616a46d68e15029e0d8420c83a704de38664d98d211379385e3698e129c2b34c45c24d3f86c634fa420c6710dfe1c3413782b308ee194451588409c271e741bd4d818aa617646e68a4d9b022b6a35cc6ff1bbe249c48f872d1256154c2d486b91b7a24a2172c21505ca384c5268243125a08547098a4d048638541964e13865a08541188e131c2b0ecc4a14e13842a08c4172892c949b0cb41728d6f0e5a381c526854b0ade158c70486bd1bb1293619682e51ade1cb470386711c2638242a985a90d7229346ec4e13865a0b946b7872d1c0e19c41958e051bbe308436d8dd90aa21ae42cd85b10a42147c22280fd11960ecc4644e1188720ca42ea4e0f93ba1c5a628c671090e31442404e0d8ce2115c56789c3090e12042638c5180ca3142172c2e5042a08e4120823f045e19c41958e05065a382c706854b0ade158c41d8967134e0d7c6194e0d8e1a1b7436d86fd136e26c42a88e0d1076259c619cc331bfd38366c1859b0aa21ae26c1c5210a3e) (ReplayFast.packedGroup 6 0xa22320c6cf0c811f661da87d898db1c14636403d807a3562515c7031455366626a8dd09863133c61849d58082275260dc4411835362637c8d888f571bcc3d54ab381e62aca512c6ef14492f6e2698bda98af1bc462b4c4989a63122424ca751091279e1d989e69697134c5a54c29801a30a25b8c54d16e124de1f9893695370d9c54d4a7b8caa29ea6c9c3e516f5361e1978d9293f70ecc4fd4d738aa63732105c3570415219e1b4886683131c440c442518cde09423a9c66f0ea52cce3828b329a930d9c6a44d1786be345a645c619191527b61ff89ec93f31c144fc483f8e0a20fa590cb2111fd33a60888ce8995b040c6564c2593463092262c04b1b3100c62628030906f012c41b446f809611ba545c0791515330627984f50e8633026b3c21304f533063e887dd08d233026acc051009e38024f3c34901da279c1cd4055814601526a8c11d01aa35426aac0c302d935460ea816895f7016c57d82b5062e0a026a1c4bb1a5f041c11f83828bef17dc0a24d098db233963358a9099c30b4c1ea4caf816201a263cc1250aa235ca634c56f0a453196046806118c705140b64c558b76170400a4c5188ae148a619c9ad09f626d243fc41b07aa083c16d418983120da40088007094e21fc67283d4984f2be41d38c0786ca20a25fac705134622843378bd71852296c41486e716292f5e1a18bd68297052c5e34bf18686301a5f5c10f10512f7e20c8361074d2f1e2f7872e974f1c140654b6380be2fc25a5c5d90bae355257cc66f15f1198e3318d6696430edc4984b0b8bde1cc24f2c6110d9e27943184a398caa28e2557c42d0751296e5d28bf5013516be06583a88297296c531814b155e152c2b78563124e16bc4944aaf94c6296c0a58aaf15df19ac4964aaf9562296a0a5c6ff076e052c47e86651b8a23d41c58ca111ed052e1db86ff0dde23ec690866b0e1a23dc2a5856f0bb2052c47a4a63828e053202cc34300b20ad252dc147149f22340a689eb92620ecc4a3495d92861a2c3498c6b047a240a446c88d12360ed4472488d87660edc473487191f624b41d88942908f00240148dcb006a0ad431883170c320a023b4c6fd0ed120fe28181390a91208e1fc818103591ec61d581cd074d0cb646e810d06591b5629a87f30da91dce27886b88e6b141c375472b91b20ffc4884655808e01241d5443d87ca233a1dcc35f01f60e0a1b7c1dd0b621804423872086170d8c590415589fe030c292414d8e5605341b781551ade0ee41d9830b15a224fa185c3b306160e2c704430b90ea19c418543b98e5605340aa8d6f06de19c44398ad11bb20e2c493856f1bbe20fc36c86db1c1a24b21c5c5510b5d094602f845b09090556395836f02aa1bfc6ef825112cd0a9e70b8bee84a3154c37f85af1b7a25a20aac36f0e5605340aa87730aa60a9c1dc85af04a20e2c11e87730aa61bfc6de8734871710f43388e050dfe0ab45ef82671b0e20742238499088a0e2a128c6450ce21bfc1dc8e050aa616a42d7871b087a212c3f3825101da0e7c289821b089a0ab45ef82671b0e207422384990717158c6284251887a1bfc338892512520e2c690826704a2208c5ef8d86877319c402f8753056a086c11d8645125a0e7e1a5839e854f0cf419d842f054e0ee4322c3df07c62402153c33b0686154c33886ff0bde16bc21e83a70752012413382a70c8a04e44ca8c288c8b111c24c844509da121221ec36306ca2b4440e43b98dfe19c42a985a90e36213c4058cc9108a28744ec85af00be0e241418abb087a1bbc3518c8d193a0ee41a580ed073e2fbc10d86cf0562094c32280431aa10ee643883b90f621d0221ec05f003210f4497892904de11b432a443d8b521c6c427880b1576154c664884b0fce10f44228a1d069603b41cf8bef04361b2c27a82b1191a3274137889b122e1d04110873a8ee719c437f8ddf124e0f7c3b9836306ca2b44386883b134a223419e890f0d261c644228a1d1a6e1a743518a5b1355223637f8ddf0ce21d4c4d447738dfe377c4c8888d0ee6101c2178ba51c2a2f7c62789a910ae08f44ee890f0f831a4c38c47738dfe377c4c8888d0bde0e9c137826b13561a8c4d48d2118c626943e08d370baa215c4ee87190d26243c10ac33d07fe10e20aac6710dfe298c0a783610dfe10641d386711bbe0dbc395814d02aa158c6908bf50ee608544d4477384d60d0c1538a7517d508561b086ff08320e9c1358049125a26743e7809b11ba2f7c1f5837104361b4c1cf41558dfe0d8420c83a9023a0e9c13780490ce2377c1b7872b029a0854237877307b20fcc1f887c10b5216bc38d89291366244446c885101da1a8c34981dd0e9a345438e8155089a210626f804d09091f064d288d70bb234223b9c6ff06c210641d480cb074e099c13580491bbe1cac1e68b6d05b60cf421c81c50f8226a43b98a588f8316bc4ca809b13621dce11e8bde8197032c5e34735925a0f7c0768b7113610e7e07685a91c250e2e70283a7056601945d2436f8e6a1bfc6ef867106de0e7c33889b915621bfc1378671136e1864420864f071628ac4ae82b08e6b1cac0a68e070e5a35ba1b7c72b029a19c43e0892b134e22544bf8999132e224c076896b136e348463189af09e20dbc3b987cf029e1cd4489833d1b8e08f43a9826b04ce2f7c61480168e6b03b45f785a30b66)))) (q (q (q (ReplayFast.packedGroup 6 0x174632f85d09bcb1204016806899e704b41d54ce784460df2595c70516552de61238b7898330d4460c4c4b822236a2615c233048a1fe229dc49f0942125c1ec83e907da249446a8ca918be241429d4921893e128424b83d907da24841c0837f11aa14ee0198c350ff1147637f85d1093e0264558835914320e9c13d80110c3a083431886eb0706147429d85069797136404c84dd0df61934673862104f12e7626c809109ae15bc2408a7508b201a25c5c3b117952d1605e839a8ba3136426e86fb0ba12b161d580c30ff12a6e2a0899495170ec45ce4a1f87de2412490c3d907d22414492411f86aa047c1cd488d8f6e1e9a0bcc12502f10e7630e8231143d0cfe3328c12833f2a2c0cf41bb8376055a152c9a901da22fa0cfc19f093a02cc1fc800f00120b3c19f8011054a25d418182fd17e612fc11986ab073a2a1c0fa80b9035e018c08c439d859e0fe419f800f12ea0bf41068e10854b0fe40078009158a0b3c19f888c833f0fe419f82cf001e00245628015124205fc0cf8e1511f60d9c152823307f20dfa152c3f9001e002456282cf067e38544b6800f00122b1400a83f9067e0b3c490817f033e2a6c2038e15054a1064438892d128626f467f8bca872b0e7436683948e6b11b439a4a8b87f20b3c0078009158a0cfc70a82a512d925f61d88946854b0b3c19f83f9001e00245628e15054a1cb44df42a5854a003c16783f9067e25d41818e070c421cbc21c883908ef1bec625431997e61722152c3f9001e002456282cf12ea0c6419f82fd046638540598303054a1a2c703862103ee07c42ea81f508ee01a420d8bfd0dae2d142948a8b12fa26ea545c2fd04360c0c3458a8b11ea2394452814b16a52a2e17e821b06061a2c45f8b8b151624c25c5c3b716a62a2c4d64b5381da16a42a9871710a2212c3d187e716a52d164db89a9117e34944d8479b8f36055a574cae9123d2b0e37f8bde9517158c615497d99e61994329494b8dfe2c4223ac0ed11850cfe0078009158a0fe403e8e0b15350c661348b8a833f003c5c6833f158502ce16783f906322ff40078009158a2a6c37080b308ea067c4be447581660fe400782cf079a05fc0cc8b4512e10c6670583f9001e002456282cf1c2a02cc4df419f92ea25c2059cde5001e0d9c16783f90ade067c37083cf0dca382c4a5820d1c260f540e580b3060611d418c843100122b14446ce1512d911d633288390c9d0c660078009158a0d9c2b7819f0dc20b3c1fc83cf1c1638546f28ddf11f615bc0078009158a0d9c3ea8e13033e1b8416783f9079e0f540e58e0b1c2a37946ef831908ea17b45458e1d0e621064543888d00c622a41d888aa9c3b15bc0078009158a0d9c709819f0dc20b3c1fc83cf07aa072c7058e151bca377c4a5831908ea17b4545804d080e25b420c8e17043638844d98e1d189d388670e8aab189e26e270ec85f0f1e26f414e825d12852a2e2e1860e88eb02c423a431987f215bc0cf8367059e1b841e78e0b1c3a003c70983d5039602cc181868b129608346f286e500122b1470a8e2109be12fc00a867d0632121c32b865908ea2a2c20389b1136e2aac42d87f7159a26f223aca8712d90c6623a864f08dd02ce2b780b30632026c05780b71c3a388624584830cca11ba4a5c3f91bca15bc0cf86e506ce0b3c37083cf1c160f540e58e13001e0bf44a580b3013602bc05b8dc50cca11bc2418e1d8a32145c0d74e15846a068418247fb846a1a5c3fd4e1389f615640cf41a18d2a0682706c3491691382e167800f00122b141fc836700fa01e400a8a870c46248438781cb084a10a44a5832705f61a226f2c6db0e12067a3eac2330fa9068634b8014833f0b3c0078009158a0fe41b38e09002a2a6c31189210e1e101c0e586eb0dfe382c706819f1c2608cc5c6819f0dfa1bec37f86ed1c2a166c290810511f621c44a189b1137a22fc0928de4833f06840cf85209c1b0c647064e1586061a2c70a4e1791f6196c4de4e1591f61c5c42289d710e224b44a18bcb1379384e16783f906ce003c4a582fd1c1b25d42144e0b88ae187411a851f0c66171c34a80149c1311442e3851e9c0f08341098273182a24da702c459021e148a60cc40d18312e5624e8b949c07277438d4e0186b60e0251dc49d147503be0778980958b0fe40c2871113122b126ffc56f1385310e076850c8f0b036c62146b3866a0cbc62446018d661a9c30085f903c23122132c78504c937ce20d83cc904f064461a8df30702209c48289429be7064461a8df3198e092c4a14df3870e0dfc1ae88269bb316a46824dd188c6234a6e7c5a90a25373611b8384998f0d746634dcb8e520c4c3924dc183c201440ad4dbd8e1e0b5e20d82d7079d36e64e88b5292431c3c49047478e8e2e126d7c2cb05f936b6388818507a12fee3418bfa977f140c5df4d9d844e087c39d4b8b86ce18841168b8a9933094c64c4d8d8e1e1a0c1eb4d7d8dca18b2653c6dd1b1919063798ca6888311043204c6d848231b25a5c3b31af910fe21f8b4a831300340c444278e06109a6a4c6231a913566024804b0ca1339e26c84dd0ca100fe2d4871b108a287469b854d0fda13c437885d90a62213c4058aab06262b6c0dd84d5007e17ec2fc80a70e821f34351846a981b327c606408998b20222653cc9f19cd1ece38087b2947f329c51f4289876a) (ReplayFast.packedGroup 6 0x23a628f80350a41199e3798667124a1bc449f8559127a03b42af89410796239c37789450d962572333c9250a960f2c37886ef0cce23f44d985590abe26ac4dc80ed01221bbc36586ed0b522fbc1f583df12de237c21583610caa1f3a333c9250aea199c474826f124a158c07689250a961bc436589af0b522fbc4b483df158610aa333c8e9124a199c37886ed1b8a26162b189a491d30244492854b07961bc436586ed11ee23e42ac88f501da16a45f783d907d60f7c1f488eb118a23a447183611586106432a82770baa1cfa4aec5a91a061f9c425895d0e2d24963778925079623f4378897395a226ca4b2c0b1016e0aca492c6650dda1c32212c6670cbe23ea1e5c425079626fa366c79d06e90f2e21286ef137a328437883cb0dde1bb44d986651b8910964b2859b124a10ac1ef86ef084a27041e583b70d9a2dac42887a306ea086c57a4965884a0f2c3788509186624ec4da495188620ea249dc5571385249637784251382186437883cb0a1230cc3798947136a0edc36686ed06c21bac3878711184a2c6c2cd85c711c20fac0728b92884b0f2c37886ef0dda1094490cd211365109632f8dc487971bc437783cb1c320f2c21286f119422692212c3cb076e1b2c36686ed01da249430c865f084a154c4908c5d0c9a19f4635862d0436113464083789243197c30c80ed0d961b346818de30fd611c43d18b290c61109637883cb084a1cb4490492587961bc465089b0884b0f2c1e9c6f10dde1bb44b78c5312d10f2e4d680ed0de6251c37789c112e20edc365892507b20f7c1f583e90856238448c8419130a2f9c612842507960f4c4dd8d030fce212c38b89bf0d16322a1e9c09100fa067c0fb85c5035e06ac062817f105200145a143cb8de6251c212841917ce2614612807d01da1b2c36683cb1376340c3f587e70f46212c1e983788797024420c8be7130a309403e819f03ee17140d781ab018a20a4002803300520f2a212c09108322f9c4c28c2500fa067c2cd85a9137607dc0d781ab018a05fc4148005006600a45a183cb85fa0c1c1e584bf01721092492c9bf124a1b341db8c39139a212c38c868b0de6251c37889b50dde27044798d1b0cc209d4414869308b624641248634924b1b2c07686cd076e30e43d087e91a0626ec378855d1369115622a84e9090124864d789b70ac6378a486c9b30d1e26aa479c9c1136a2c3c4df48b78ade21fe22b85268ef7199c37d8a2e8c831a843bd45d18e861f4226cc1f11559135e06c80e90e85024604889a2893f1a34320409192ca21fc04884d909ae19c424f89910ade120422b899c893f1744351849f132a34dc42e880b0fe6215c4e8809109ae13c42a685a91a5a142c45b844d14d522162b386fd1bd921fe39689988123024447947f98ade35123d5c6910e41024604889a28ec3105432047078d2216dc39040a990fe0f42035c06b0151125e1d38ba7074903be0f88438813303bc1be40918132267c141809117950266048893b0132249424b84db99fe2e2a24bc70710561e244b2849701322494048893b0762340421583f30d46097437b865b0ec226641a48973110a104c20a84db07361eac3d4861310b232442eb8c31159a1b1434886b289b7101c4b287611332026449280911276136426d811d0ff222dc705812515351fe604c8925012224ec1d8849703e210e4195829f009a15ec0b647078d46024449d825d0dee1d844cc8099124a0d241d884d909b6275c50e839b1a6e04744ca85410ace382c45b40918122127e690899c8123265424f87f905061c1c048899c91ab287464840918bde136404884d70cd637945514707893e0a0c3858b9d0ff21c1c2d489908e0f127c14184d90122135c4ce87070cd629d2383c7070ff326643b0c72d12c91c1e2a5849f116e0264492856f132213c4621853b8fce0b9224fc57b093d1286080805d02dd127e37f870d0cd6267224bc099124a127c250849711aa0fac4b2872d133216c438d8845143a14ec1db83b1116e24ec38389951a6e1a8c2e8c99f0ba22672383c4d909b6159c5f6453b813224944b28497093e128446a83eb0e5a26642d8871b10a21e8c4228a1d13b2136426d899d0ba2267c32d86a30dde34dc4ca8d5f132203c45ea89d313be1b4449d842b0c7e094c56140998132259228ec10b0ae628bc3b08a3109bb08dc12584ff089102663fc853b09ba24ec39689990e0e0a0c24f84a1092e24341988693013210b41f783fd0e2623542d88721109a1fdc4ce85d10a3a267c32c8a1281330d6404c8c5f195200cc4ce85d1120a09ec562453b89ba24ec14183d918be32a401987f9121a14ec1f1824f0856083456147f989ba24ec1ac8e2289bb0a0c1c48e0709ba1fe448683e308560d6c490899c8ff3137471183d9093e128424b835b06ba0d7c4a88c2b07ca34041c388d5076a32b226ec3890e0e0a0c26c809909ba3894373835b06ba0d7c4a882790ff2195c4cf8e211a0224341da83fb185622dc713c107070d38961c482831c0e38844868e238ed62672710c6a30cb638761988e138d2634f2383c4d909ae1b7437e87090e0e26544b2872d133212044ce876b08ae24344c88921007d384656a87169c1724ec37985630ade26544c881251b01381e4cf8bcb8cca2f2a53ac48114ea116c0344213842609e2573ca0d15cd099639b86a704c9)) (q (ReplayFast.packedGroup 6 0xd646634ebf8e06270275ec0e109cf0d3c1bb44af8d821b1425784e6866f0cdc04d4ebb835e01ec4144b118e0a2c4256acad516493ae61208c5e9d6f0d2461c4eb5932613c426884d509a6315a6b3c361074e38e41e6870f1ace356a759c9e106f939b6736870f00253ac62ba8a5e9d5f00a4155417d826e05f40694ead8e0a0c2c6154eab805605ba232c46509053aa6099816c9a8719c46b180670dba20dc6a14ea795da2ba44724ea580c205ba751ce3307013a8611c8d709d3f168c38d4e9d8186045a74dc6a31a793a6666988fe9ca309047284b3f8e062cfa64cc9d7143a306464c8726959308dc5644e9798762382748c9191d22238274ac3f5048e0dfa503ca0715b13a4e28181390a853a460488c3a98ef2e5c63b81589d1f25ec56e8986847f29c41c38381047e08e41af88009d1b1a446cc4e8b862218fa744cd2112d13a1e0618118916704944594e858c3618ba6dcc9cb1b713a0e3a188029d0326041ba4d71820635c265fc66b0c6a18bc22d8cbe977b113410d8bbc9cb71b84388870f1cb539fe083824b070d137622b8af509ba148a6d3c10914a92596004896495f70d7c07b838292cb19b457d40b780ce19c45b0848908a213b404780b71b4e259273ecad111b138f65388a61107638f47134ced81c233b273dc3371b5d39e64f089d28ccf26341b48824816702cc1fc86e90dc213f427f8449079e199c169800a9ce30f3c73883d49cef19ac5674e75820e397a739c45b0c6922ce6cd88b29ce3072c0c54c95820e32525d1c4df1745283660c8a0d0e51276e1b489da9cdf19945974e6d86d2060467080129cd730c436246bd82060d6c35e4e69897600dc2434e67870a399611b824b1051398e11b824b102900e602e80389cc31134308862c9cbf08cc4124e5d81e2274a72dc45d0a49337e0808cde8ba317442354e59999e36623f2c6530c9a08343f24e578496005a72ac1811aba1b840694e53811a10a2728c24b046e203271ace350709359e1658d6697a303545e8403988b6092401c4e4f8a9a26b2726c0671c97115c33784869553042441440b580ce19bc5548489090e116c5468d47025a05b405a899c9c930adc10c450786b204d40568bb91c65079e2ca850681bb05fc0f3409981320d3c06e4e478b62380a056c705026a05ac0b480ad1339391637489f11665390e117823f002d390608080f5002d38fe117823f104938f6117823f107501fe224807e9c5b16d47164e3b81e22dc253bc9cb13a229da71cc361079e0e9c71bc31d1acd079e0f381a69c0f01147034bc5801a06045e2809a9c6b08dc1258824977716ac0788bba8133367404c4d918bb23642626c4d11899026604c83749c5f04147174bb98e062ee2719c0f7020e20a2718c8f7007e23d2717c0f5020220ea716c0f117aa1b4c5f744238e0609dc21183ae99a708bc11f88288183334c0604c418b7e171c6204e0b8c42382a641c6f113492d0e0088b4295f303fc0898ca48cc709bc57c866298ab1a543194a79941209dc53c447987e610aa1e5c47907961bbc4e04c5384de0eb41594c4387d6238255ac3df0855158623183d3849218ca1e5c3cb08f2230c45083d30dda1bcc3788947136a04d4621856103fa2ad40b680631345310e23c872e956b22841d483a5165209dc5cf8a0983f207ac04d447987a60f2c3768c831886314c6f28c550ace1cb409a8a09009638ac0a7870d15a211e40b6816b03f207ac21a843112a210dc06a809b074a27c418e802f00660bf455a8ae30d262452641cca1190538ae09a8ab89907320c37889b099070f2c6908de30af6320a01cc101007138a612182311051389634b86951849388e0058013002a204270fc5bf08b9385608080f51051382e13a86529553099c5544e09931a117202bc05702dd07be03181ee9c0f018c04d41ef83de05ba6f2c6ef0de6251267fc6f30de224fa1e9c3d312e1337e07a882499071bc445d4c8199ee1c6a62acd2118a71bbc37889b298871bbc4604c2b96521ccc4144c2984de309e1858c2697d703f45f5499186d626424aac3df12a9301e1ef89528f9f1f3c0248bde8deb26d437a89c08cc709bc4f8866297db13ec2ab8e0893e30d944f84be78026002c00a801688bb118c22e8bcb89522e9e009801508892e960098015001620525cec61d0dd52e4e22e86970c69199e2e3866696fb030c08a4b4384ea28e2594c363180d2c6e023804907492bc637b8940958b083413c4ab59742320c47145178dca145c3194aa386d2005a550c68b0d2631ac11e8912827b04f429f493b88ae35f46ff419f89f624ea048c091033d29ce0488a72834302440d04a9b8122315254ac0911c2902ce04880b2950f024470f43ad81220eb243bc09110ed1f3e04887ce94f702446144a5b8122296a504c0911411175604885d48e470244391473f81221cfa005c0910015004e048801294eb024454a4a6b81222d0a4bac09112e924de0488936802b024400a4a3181222a824d1c0911749267e0488ab4933b024453d499981222df20e3c091038d26560488a868137024404d499199be10aa4aec3e9120d118634b84608ccf043c22f852688c30924230863488ab0fac46743cb8de6199c4a386ef13820f2c47f86f1136a1bb422a86670e5d24960a589de88ab09bc334855d1a3611b457886530c3e188461284551051) (ReplayFast.packedGroup 6 0x397e35e896d1a42384e01f89689ae31bec4b786a30dfa25a427886dd0db215e433586bd1ae20e0c764824711d6241c32d8c6f1c2535c606a810301ee041c46788250b6a08dc38d86311096113478346bd87b21af45308e7512920f944678d71048a397a35ec90707da3c9c35e88ce9cdf1bec7374e7586b60fd41c0837f14c239d279cc69307da1c825b7c5b516de28644b88f3792d234844b64f358e1e1baa724c091114d14de2ec853690cf0d443dd87af072e0eec1298e4880ff024403e807900f6265403f88671e6736b453a41b988220ef40dc87289be70b4c4ba830298fb0fe42ea82cb1be52b1e1ac8ac697b319b45ec49c98cd62cba39ac3590dfe272463e445581ce31e216cc2d9079d101600886210e690b6e4b8896d05b63cbc019845501f2041441282350809115606a82db07b23cbc48f821b08aa2cf41be88af11d61e647988e9592da2a6e2b78a5e88ab2a6c019882501fa0b6c797845508090c3e20783bb061e1c9a576c3e91d661c62313c6ff145d0b6e31382db08ab08f44b642db8c4e00cc4b68231104a032406280c712e219b4760845505b615bc5678dff17560b7e341869a85b71b7c30d82df05b60c7c1e8445584360354797891f08aa00cc313896d0462209407c88af12e2031c0628ddf0dae1bec37f83d512de24d453189490d460df42068e950f312a6e118896c88ab189c797891f12ba3cbc48f8033045a209407e84548c5303140638ce08c4f18a44b68f2f123e00cc10d8a9b0c4e209430e8235041e0844483869312e2035479986ff0e3224d45768e789e670354501871915c621444a487a31ce20df40828b3c8c4f2a6c4758f2f123e035410d80c901f2031c4578b3d06fa1e644b88f310dd6189c6e24f318df61bfc37e896f126a25a409289ee95373cbc48f8033153518a64b68f2f123e00cc4b8862915373ccc22a46298dae1b84797891f0066035410d862910a21e8c1be8b85167a252407c85730e1e209454d8ed08c5300cc38d87190c521a4c4678f31120d18a62cd85b112d615ac38686290a3d3cce4ae8f3181fa08d44124a9b95361cc2797c03301fe209411b896c9e5b15646c749ef93b2275c351865b04ba27ba795c34917a9169e2d38de68bef17dc0b54f29849608dc2244f27920e0f8c4a44f25825a05a2791caf5046e092c2234f21838a04fa0fdc1fb14121cc278fc0c30a4535f628a8d7c9c3f148c70f85209d0b1a54742423f85c608fa399c3650e651e6e2a881568a7b1e6c4e943378a7a0cdc1564f1d96d627844ef4f1b898e1a6a781c5c70b7e2f9a4c0c98106ee03647814f119e22274a68ec10d1a393c660d086329e2f06b405581a89e2b1a2c7074a938eca274450cc0e7152512de0cb84b70e3d24ce1a4834b1265272650c827a8f030d644e4421d8952004c72a420b843a095c10546c98b5606520ddc1b303750d4e6da83530d921e02789c0ed1d6e153c788c1250f353c3e71289189e1b043412583849d1f1a1c6ad46c98d9208241cd47558b461d523d5ce8f13150d5e2d987aa857b0d5c15e83ba9de71c3c7794ce18e1e3382626c0fb18993c2e411807d1cd935ee1a58d7b13bd3c2604888149e0f1f9c2884f0584520df2781c73b130208845804261801a0014417425f872e0e64130825f16ad3c061068c7c942315445084efb88ae19bc12086311a8a1b6436f8efa9dff2b247328e7310513bf6048842a940f17645034efb8c3a2be277cc56f0cd602c25e5c8e90a3e11445e540b188ae121c24080b100d200ac0148d4494331bfc1ac8c7d012e0c8c63d8a189def2dec0728eb29deb3a544224d9b9ac609046844ad982e6177456c8878940f366c5a48a071b113bce34183d49de3044c07f88289ddf1e441624eed8e1e2632775c5a309e62fba6b3c3611ace0ea2774c7110dd53b9e388845c99331bcc64c4d678196359a459c3cb11653b7e76f85209dcb043c0d74ee381fa043c00b4ee191d2360a76fc51f11d203f4222423f880208fa76ec38706fe0d746744aa981f22aa26d3c4570cde2a446d38d449db73b644f988289db3118c08485269daf1b6c2904ed5806e1112769c4fd08ba149c08484490ff60052312c51f0c4a1baa768c6e10e1e1c4422e851e9d9f28746e540578212015a766c0fd021e20ba765c5c70b7e39b2764cded048228da763c11301fe20ba75fc6ff1d7d3b16083824b07053aee0c083c5023200cc60a4e958de6287439341e781a2079a72ac00b002a329264dce151d75314e50e8c9a836f28744eb81b9036e2b641cc4189831239923aac4f30ea930a62788c288e071c0c62941238aa2048a506c6f3141925961218964977715345dd4d918a9a36425a1c703168538ae1ad8e9499831c147154c298d963302300c6a10c012c6e1f58a32961b1c0c614412382462c3239fcb1b0e7d30f62098c3c9a8715ec6a14a0d881a2832716c3eb1c5938ee1f58e3a978b0fe45e24c2b8e0a30aa423c243108d36063788d80873f0f7c1cf4a0b8796282a6c8c6f11b2131361b48e5496870d8c5a149e78796279a3a3c3df0e8d2d2e1e58b4a82fb0d940be404380863132761c5710fa539b61fc8e6c8cc71b74331493b8cd624ea413c3fd104d1fee30e87fa91130f2c4444e938e0a3a4a211c3610845382e3818e0a9d8320dc6e247d586ba1f52653c3fd194d084e18e8212998f))) (q (q (ReplayFast.packedGroup 6 0x28240b18a8496db15c472641df83be270258dc56517351e6e0cc8c7c842f08bc49782071355077e0ef82171356161406a8b711c311616117892f07be0fa41f5895b122e237c07a81011e11085e117892f03be26ac4608e19040f0b943f38d7283bf077c10388c10aa21612103c9c1042e256c0828f07138217bc1178ebf0dfa2514206820683bf085c4ad81df045e0f7c49741df83be16164d984fb138237fc4de41df9382085c4ad80d5045e24bc0ef830b13be273442587190d1624ec4de41df842e256c117892f130e226c08288df0bb20f2c2d88d93017e2c6c73a8845109e10440ef87ed143a202c0218d370bf22e0c3508c30861723041178585125d085e10b88c1045e24bc4e0830b0b0b0edc0a688fc861727046f289451d7e08bc4978585122e0fa410b88c101aa25bc55c811d01860c2c1f988df022a07742d880351c063cb43b2879b13650c2e75f89c11572030c561841906c20c2c40a810f006a2c247968d5b01962db2185cebf1572030c20c822f00120c2c08a8e391ace2fb47534de5845e24bc2c2891707d21a4c10b88c101aa0ecc57089d2842f161448b80d5045e24bc08288df042e37944a283e71cf22e9a6f2c10901f2205408288df01aa17bc7068de511f93836117892f196f0f9c111837d160f27344258ba6842f042407c881506ce04142f7889d196e25146f2896f13823afc20c857315860ea471b8217160e1b84388870f15e6147a6f2c2670e622b0c3974cb7902a08bc497889d076223f44e08573137a18744a545859382347c1178cb71bca04542b98815113a26f411a8585138532de68f88df01aa042401a88c103ba08bc49783eb0b62270479689b30aa225bc0a5822f125e380c7888765128a055c20c83610dfe32da6f2c96f1a3e237c07c88c10186031406a83f1045e052c49783eb16f621443d189d3128a106454b4d1f821e03f47844cef81220ffc44e8ecb0b8e16fc40a8ba500f637ca642c34b07be0dd25c2c9f51709318e1f58ef698a73b2c0d44ad980f201ec03e8995102a3a9c6ae4a538baa31f4165819b060526e610d86cc93030d2c1df45a78b4e26040748f04845f08bc4b7480386be294a3ffc41318a51d6e01580b889730f8c3e041d78242075c0ab422f897232141fd891707fa237c1f7895b045e25142068cef13722e9c55f8aaa897326cc64283fb122e0fbc4ad822f128a0d441fe88df07b2261c44d8de5081a38345d388450f6a287456c83bb061e21e41608177186227046908ad11c2e2d3447e4027881a1a4c1a88719158227dc4228851109e05cc0ba81770f6a28743cb85e307760af418787fd0ffe200c16087430f8a1d6c03885b70666138c25c802705d5076e0ed8196815f02340578c62990b26f464288c114c23b3a642c9c11a3e17bc4de8e631dce26ac6908c849e4f0d6c59d4f1993723c644e04ee7913a2884793838707021ba41ae8ed51dcd3c9e51081131e793b9e291856f13813b9608983869cc726f446f8ee5186a398a767ce63120a3b9a706cd1f138133be39689c0990b26cc4dc8c8503ba16ac404c7e7101108be11789c0976b03dc5da458589fa1464706422f9e3226e41ac8585070208bc7938cee845f3cfc4d583590b0a0dfc37f8f4114c23b3c117891715260fb409a8f3a9e83064479f83590b0a0dfc1c080330dfe045c0618a931d7226f279fc3590b0a0dfc1c0803314423cf640a8f27920a26f22c2c58513723c66396896e8b0b0f642f78f19135625bc1f783fd07f6256c46f89170b0a2e9c42587e71e4e2ada79dc03f136516164c3889b11fa3cec5588659106a0cc43498b4d1a7a1a9c42286a10f6a28742c28c3108222b6279dc5ef174e212c3f38f278af6158c64288c09e331bfc783cdc51a5f19ac4de422f9a5e08bc40a4ee7870e041c40a4ee5870e0dfc1ae8cee9d9f0914119881493ef0ef44fb87189d9301ec7724eb187f231f40d54ea78e221c3c5d24d2b820634aa3fcc66b0ff139d638d8ecf108939ce0d08cbc9c1b1b9427f8f190891337e141836b1c1a337c7534e0d8d260fa438c88510f46088c5ac893519bf25b439886ff1d61139e06c84e68c8326444ae809119be0fe43204b278e2230fa320c091035e06a403d818110490c46033866905610a2630c8b26837719bc73940558582190200dc12501da0d241e587e30fd6275c3d1874d1c1a0e6c1bc815902ae06ec188828900360152617c3cb06961d3a02cc24300b1308e281812f0a892e9e2d88f3896670ef41dd817302ea308a103c9b3137224bc46f80bf95560fac7238856816f1dec2b98ab7016d008e187802307760ef43938677040e02fc6164205861e008c2068ad318320eec39380bd040a30ba0a0c0c302812bce22c8451174d252e6d3866f1c9a2bcc1188446895312a400a800b00261114224851e8d4b159c4a586e91665096e352825b0c85397e34b8695187d3446111829a98eb16d438b884f01ce1fa42894a9386b231d2404c809142111565498454954b0d745524d0396de233a3f8c0c507a10d4e2d486f30bb213c450381250fe220f420a841303c21fd43f787570f5e274468180eb06a5298e5318d1111d50fde1fb88ce9b67077458d4d718e1e3b9a35ec96d0d7a35c44b38573021621f46d98ec91bc6241c4758e2112dd35c64b68e5f1ae23ac272fce5f12d50cbe19a832f1479) (ReplayFast.packedGroup 6 0x22ce56580b28f671ecc059489d945602ca213c4270165131631b84c49137304c059489998ba02ca44acaa7016522466d180b290fb328405948759bc602ca439cc7f016521ae69480b28e471c8c05948639a3602ca418c63718d9208e64580b2903f3314059481598d602ca3e7cce3016516762ce80b28f832bac059479d95ea02ca380cadd01651bee58780b28d8f2a7c059427384e602ca13bc277016509b613680b28c97192c059426984d202ca13ac275016511b623680b28c93192405946a98d5202ca310c621016509be13780b28cbf197c05946af8e0202ca355c6fb016519a633480b28ccb199405946618cc202ca352c637106109fe31b827e84f718dc13d42818c6e0a0232bc6570165194632880b28c9f193c05946538ca602ca326c64d0165191e31b86aa8c3f191c05946198c6e1aba237c61f016509f630c80b284c318dc23740498c6e09f2023c047097e130c450804b008a120c3858484808f003c002800d0b4e005c024886b114202fc045804b008a2204443803b008e224433888490ade15ec41d8261029a0d4a32ac8a10116012c02280050ce2158c424404791421bf42d380930096011c2b189988b4f2284396887c80930124450866b1131012644c80bf012a1274356804b00921944059825d0d46195437988a1008a003c002800d08a618b424284870c2213a42a585630af618fc00b889104c2208440f881b076a1d343d787f310b2169a32ac04b0092196432d8651113918ee123861b18a9169e05f81250bb2281c29b853308261054369839b1a6e18ec34e889d008635646e0866910d502fe43a85a70d8e21f43ce887307be1a94448800f000a003432a86e9114202fc3e0883b007e1cb444a47c190fa21d40238049074a101c36383df001e0014006872d002e2aac42b89dd0e36166c6e140bf90fa21d40238049074a101c363887307be003c002800d01aa1cb400b8aab017e217c13087a3124902fe0078005001a00fc05f8e2f1025195632a88748d4b003c002800d104a21d402580490f82218c35288a08f831e740078005001a1f04450872d0296005a3e0c00f001a00143e0883b0d8e1e7443983df079621d40258049008e32d43cc8a1d07560e94374840719d615223e0c04b008e28a42ac88a08f3b21d40028cc70ca91b1e43a80950126022c024800f000a011c0068adf06c21b1c1d7841910491b1e43a85a78dfe22822c2c3e90b4d0c2e3da8a1d0f4608be36389de83bf101c6d6414987d21f02059cf190166052418589c0829302cc0ef85ef045e24bc0a48945076227044b788fd00ce15ec05b89ab176205bc06a858516e225ca0a4c1491381085e033813516362a1450441498af61bfc697870c816727040a489451d7e26f452f80b3118215ec4e0414992de08bc49783490292077c2cd879d042e05244de822f125e270447e89e906ea0ddc48b821b01aa1fe43e783f1016623040ef85ef113a172c5d88823034e03742c68a6b179a0c1a3e7c21711fa05240ef859b045e24bc1e589871136256c1a58b6b1e3a211442889d70f6a28743d189e906ea0814117892f0292256c1a581df0b362dac42887a306ea086c78e80d5137a27044a287f9016623044e08149045e24bc4ad81df0b363c7406a89ab12de2ec401f89b30ace2eda363c02306e9085e4de85ef016623040a489c1016e26ac4428f3a816f19c476080b6829302cc460822f125e25bc2c281df07d6237c1ec81f107be256c1f489171046069c2c685ef01ba02440c0881502922f3444e8a3114d6131c5d282d305fa00ac4774149913a29ac41181df0bde33bc18183070b920b2c01584bd0172026a059c96f0166154470c89c08167085c4d580b303be166c117892f07961b1c06a89c10e36211442787ed101622cc0f081d902921f3c4d985d90a6e39d402148b39356077c2cd8a1113661f3e2b184fb18a226f2363c217135602cc0ef859b045e24bc7018f1d0e361d944ad88510f46274c4a28ebf08322ae408e815703ba237c2e383f30f9e3a9c71c4217816608bc6b5892e8167077c4b783d9045e24bc44e83eb07be0fa446f895b122e024441186c7098e085c4d585bf1d962e94341897505fa3b544e08d1f045e24bc44e856f0a4613ec05989b3080e10644598944842f077c36384c70bde14245ca89c10d32085c49046c783be25bc117892f07be256c1f4891707d6237c67789c1042e38622fbc6e7131200d41e9433588320d841e741ef89ca0cd436341df83be08bc497896f03de0f641f583df07d2237c4ad8917104617dc4de48238122227456c45f78122227441181af102a10dc2ea82491b5d07be4e0822f125e07bc18588c103be35ac4d5868f08de17dc0f788c1045e24bc4e081df061635ac4d5856f1dae377a2fbcef9137907be4b789c11bca26ac0ef85730a421b6c27786e9121a2fb4117892f07962e042fb8b37108a2dec0f788de966f17643f68a1d0a662cdc55545f783be27046f289ab0ae6148436d8a2f0a4e27cc347847f0bed07be44e81f103de05bc0b489a300ba04b4098881501360d8c6184de583be25bc6f28b81845e24bc44e83d907d60f7c1f488df12b6245c0f88b81035226540bf8a6b087137964e0803f1c31356e2d4871a986309c41d34bed9382152c0ef89bd10fe26ac2a68920973707c4033856502dd2e0e11d8e7a82c7)) (q (ReplayFast.packedGroup 6 0x1e4578859b0632069c5e283c5138e163400b8c1517e61a2c41c823b001609e433f872f0e2e37d423b431995e2166c46d809108ca027420c8941080e0fcc6688e411dc624ac45e89a7172a0d241d989bb06320f041e3857f13da1a2c2638bcd0d321c5c2c4884513ae28745a48c4f183a09f4375457f87660d2406a86f312fe224c10d803306f2005c3cc87a1139a030c06489d7143a1fa442583991692313c39487270e2e06f44d78c1d0ba63a342a1854b0afd0c6660a83190066220a578c8db08ca01e404881f507e606bc5498cd11c823b8c75d4637910e24dc177817f152509fe57888f901aa009c495827f134e041408480f911b6005c1f5863712821cc637f8a5e8c6f21d432d802712560ec431b825d012610ac3cc879f139a275c3a4884b17162bcc203891317fa36ac768427f8cd621d457888f9004e24ac3868ad70db21bfc54c86310e6225042618349076218dc5ea842b11b63904048827f0d352bc646f89b71bda19b437f88370e62256c4244acb87be1c62424c06717ae212231bc02712560ec44db8d0110e9009e01388bd0c6e2b2c1bf8387020e2cca565c027117a18dc5308acb002e24144db4acb849626da526ca61021615cc1c083870dd20d7453585228c6f009c45e80b3004e22f431b8011149a23e47218c0908661cc2526c96b0cb60f641fd89130d260cc474d4637804e22f431b8afb002e041c2bd805d02de10d44b54637936e009c45e8241049632ac47c8017149a18dc4a08af10e620fbc0a7840d158f196c34983310d46321a31bc6ff025a18da526c027016622f2013c89312fe265c59b89a712d626dc56386ab10ea152c52683d907de0ff41fd842d029e236c4898cf9169e113436584f1011626bc013824b046e25043998016949b26dc563827d0cbe21d45268283120a2b2c0458c5f08e221aa565cb37134e2b2c4db8cab0d262e045cfcd21135d2b2e4db896b120a236c5658c351cad2b1e526896b0d46196c56383d907f638744894ac7949a196c35189b7120a2b1c4a083b51a0210ac1ad8a5d070232ac668869306620fb469e4ac7936e241452682830dfe32a462f86370066030c00b4a4d936e2cdc4d388f9158e25ac46f854b149a236c12089210116113463a4ac7966e25ac47c8a4d028e26dc3368241173e2e9437f8359158e10cc21682b5075200a474e4ba5966e269c4b58b9f07f6244c52688db04822bf40a783e50dde224c4bf89971282009c3498b80973f19b459d8a511d72211c5994b818b6a384450c4b37966e26da5b2c56f16871aac332870c966f15bc59b4b3f89fe2a1c51a4b37828e21d469082611b363be2599c35d06be005a4c3c98701fe1372587c46d18452c361ac8ec4960b155c3634af988ce18f2030c06102d9252e2b8894a95eb11941e84af386623442575c42f137a2b7e09883a495470d9c55143dd87ba0dea56ec8bd160a0edc0a688f895b309d43e78bad074d2b2e46d8b6506fe0d7466842d787d62dea13fc36705ae09fc6a44aa780220b3c0488e7095430fac0728e7916f52a7e2ec8db2875f3afc1d7421789f61abc3754005800a085a2fbc0050bed058e00281628f3700143cd4a53800a294a28ec0050a392a4e0028eb083f700140fd4a8d800a37ca543c0051e5129e60028c7c80ff001403f4a73800a2bca535c0051da9252e002894a866f001419b4a5b800a3bea52cc0051ca929560028ede946300146d34a2b800a3b4a514c0051dc1137600284dc942f001465f40b5800a02d2504c0051411245e00289168e07001438149c1800a2be24dec00514e526ce0028a86875b00141d649ab800a360a4d1c00514b5175600285d4933f00146a34995800a35a2391c0050e4526260028ca492eb00144c44937800a29aa222c0050889112e002844a8947001425148a1800a2a32252c005094911260028448910700144414887800a25d224cc005093122060028936908700145184655800a268a2d3c005133d14fe0028842838f00140e34465800a265209ec00514a9026e002809a817f0f8459940959c8a04d45cf40938762274a045c27d0cbe18c2025c3e719cd011e3858898808b155c29f403b81ca003e1f589d2801b04f42a2400588ca22843388005008e169c04584ed1142012c022857b091100160078005001a169c00b8465008a2284023808b09da02fc04a809300962204443803b105e195437e881d029a12242b789aa8cab003c006800508ca228441785a7002e02fc04a809301162204443803b029a19546ef881d13570d4c52c4465801e003400285a708ca22842b7808b00960114424866b10211196002800f001a20340458095012629640078005001a169c00b88a1017e2204443803b08ca158c2bd881d105e0ed41a94465808e169c04584ed1142012c0228005109219ac232499987de10aa31bc637152502ce73780b285130a2405947358c6e1cd2188c3110165101620280b2930f3c8c05949738c6e359a4b7cc990165259659f80b289bb1374059495b8c6e25923f2c7e50165108e21180b2929b2ee405945078a0e02ca4a2cb4301651bd631b86f4925f285c05946638cc602ca492cb0d0165248655080b2922f29e4059490d9c1602ca381c70301650cfe19f80b28ef71dec0594425884a02ca47ec6371c6d23be5e980b288ef11dc05948df929a02ca460c6371c2d) (ReplayFast.packedGroup 6 0x23e434582e111b616d45ea83eb01e23cac53286d10da60bc6701894110a2212c40c8ac30f461f9c129837d0a22086c22689b70116196c3b342e192d608044ab800305c20bc444342e18402255c1708003154601ec4b58191053e0fc44d982cb05fa09244db42e18402255c4b5819100060a7c1f88be51b5a2f9c34b89b6853f000c21783188387000c1f88307163e01ec55181c2845b08b4028829f0f1227bc46a811d0ba6074a116c6a30cb61d145ab87e113de20ac25742019376080445e803111f205844db857b139221d437f8d011281080639789a702c20f7c65a89b713761e643d089cd0cd61fa44258acb0d162e7c0e5c0ed09e234647308c2e8387000c048807b00f2005c2328f32837b1bf4236886b002200320c5c6ff1391058601888f91376009c49583b112820edc23b88bc815728241358161150900c64dd800312d60cf401889b7047a3022018c031029a26ea018c1cb11b602ac4ab83e500060b8c4bf88930e3a24ac1a58bd5134e00c4428818b0f4610344ef894101ca22f44db89bb0cda189a018c1cb11b602ac4ab83e5000625ac19e8b6b159616943838ddd0d1626dc11e8289037a10442078cdb013a26ec5ec866d1b8e00c474282e0837b0d2c1f28c4f10be1e8c3dd89df03260ef20c5c34b07962114185885081571cbc4b5800307e2072c116818b08320d8405581bd0402026c2d386d70eed06f60e281c3152d02ae4b581cb11b60fac0fc80ab117a03944dd896b00060fc419e836103aa1bfc4a8811d037a21443a68157136e152c6f641bd80061c644db868b17b9062e11681cb11b60fac4a089bb031622f407289d3139a212c26c809d07d6274c4e6884b0f3228744bf88930b4a1c1c6ee8761037913664b5800307e2072c19e84650402070c1e68719136e371c35289208317072c46d83eb12d6000c1f8833d03d628240fc843105960f340c589cd10961c644db868b096b08f417f418b80060b2c4b583f10692072c46d83eb067a39744e98375134e035410d8e7b151200c4003818b15fe1654292422d845a26ea18ec6af08da3682116c96b00060fc40e588db067a25fc4498439080e10642328941013a3cac4d381bd01aa039445e857309c506f61f583cb13a6282c3cc89cd143a212c39487270b4a1c640de8e8c8397000c4b5833d03220ffc0e58957045a0c6421c422d800602441ff85d514f206040cd8b83002d08560c08c5283971cbc11688bd07be0d2c0e587b9139a12d20e5c00312d60cf410a831d0862072a18ec34b07be08b445e831d159621443d184b59872269c3c389b6863b000c4b583ff067a10e4001896b07fe0cf434585d5136e08f417f831d060319bc1564215845a22f4001896b07fe0cf406a89df1e3a27344258acb0d160c0410a81a31c360c1a10ac003042a25aa180c4b50d160d2c1ef800307fe06444cb897f080e0eec1de82b70cea160418185b9018201e45a58655128108b6001896b07fe064419e81f31d42136449584070632255c1ef834b0396035472089df045a1e644e687b510960eec6028aca83970d2c1ef840700060ffc171897f11260c0403c8655128208142cd81a902e2072c4fb83bd01361a2c3dc831f139a0bfc10d8c84840b0d2c1ef83cb16d63c74366884513ae1ed450e820486030d2c1ef81af034e166c0b88a7d16d5071e00183f901222a8c00b81811d963c5c0e381a885c30b8418047d986ca33ca3c3c003047a115c33786311d0a1b9430e8f031dc61492182c2d30d2a0c12001c0030e5f24ac38ec02713751c0e3ec829f00a21d02353c27b074d195e34e8656862309a4188457f8cde2c52271c1f91d4913060fc87228007000c4dd43c78cd2019c3814003878e000c4a084778dfe27244db43c780060f1c4a089bb0dfe297c4db43c793761c2c4db854b12261a4c4dd88bd07d20f2c4bf88930ade158c4d389af01da13c438c8b5110a2212c2d987a30fce2b7468c821b0452088422789e50f8e1f6c1a78b7e878b130425e848a84c7115c0338a3116da08c41218261114213ec07c85228007244c00189bb136e22f41d9869306920fa41318ae11601098e45e83b30d260d241f4821b0e3221443d18377187203543fc89a6800726ec489869307d2000c47c8ae1151501be30e844a8007244c3498003080e0d241c483e90796265c449896b136e19b4442840d0e32105420989af12ae2114428884b143a1e8c1b9895b0d46324455185df00de2c041bb821b0452088406a8263134e13c407087db16ba2f842d9833309c61c72131ca2f0ae61b6c54c852112f21a6c51d83f317f501be4b589b7110a26bc1f486930e32211450e83731922177c42887970f46212c20984150692098c1bd83c50d260fa41e58997112613c407980e10fb62d7430a8be1066601bc17543738af621d2131c7e7110a26bc10d837304c61dec43a808b134e152c2268a6684c722144d7866d06920e241e5895b04c2098c1e2c0b7134d098e3f384f10fb627942a588488007244c1f4800307660ec445e88f913761a4c38c8845143a313c05ec57b11bd000e48983c506920f2c1cc888900062734425814880070fa41e5897f11262c044f483770452088405e80030f0e1a4c38c8845143a1c9c62786a704c50f1648987a713ba05221e0c4571a8a28d4292431991b611940fa8419083a106c20383f30122))))) (q (q (q (q (ReplayFast.packedGroup 6 0xff46d4890519d1248e1f78952924311941e7491382ea05dc3ff48f9848e207a0ffc3fb192a298441d41ed83da07fc04d48f1920a20ea46dc27d04fd22f61d2836304f522d61db88f4912701941574887910e0fac7234887917207744038d21134a16c4508486f87d616c436644939d7e124a2a0c70f0e2221ba107c20f14d502162bb81350df611b42a082770109220e09a81fd02da0254440c0630caa2caa433c4fd0b76270a424c1cf0bd920e61fe8c348e3b0d6475f86ea8ddb02340e28080808b1abc27d80448be31f2426a44098e76134a051c3cb06960ddc3cc89d7197617c45a4871d13f6102405186ec8e070ed4680408381061c0a2c2c0830b090d4e04183528037020c00d432f81060cba3b0c0830ec102fe04180be8fff020c4e7425f8106097a3dfc0830f7d078e04181e28fbb020c614403d810600f23ebc0831bcd1f1604189d48f73020c60d477d8106374a060c08301811d5e0418d528e83020c67e46ed81061df2044c083011117be0418cb28bd3020c51e4495810612522cac0830f89147604187dc89b3020c3ab44d581061f5a269c0830e81133e0418c4488eb11d44d6420d841a09ea258c00700220932249c26f125d124632a83a8891b316427884b117b50c6611b80ff093104560c881148617064405b8ccb122902de07d810d120e100461b8824810f16542cb86ea8107020c4d040858aca17a404d8e0709d61222041c083131e134c26a84cf061616a426c8085063222d459786fd149215344c9408589b2020c4c786ed0e1a152c2b18eb48107268405b8923010622d44cd810b0ade115c6f4851c810726842b780b71246124c248848d010e021404181470f72330c43a85ef0fc3098477c47b9933634844d0430b861626823c4c1fd02d1163e2c3858f0a3d1e1e13482b08eef19842b4898708ae1e7426e848709020904125810b195d0e2e330827d159d0116236804484bf1bdc12f41bd8cca06f21a9c38b06a5006e1d9801a8ec306cc0f1453d876614f23a2c6f30ffd1cbe1e58d7a836f1bcc0db42638ae2098a396c6ef158d096e32d825a8a6f1bc429b471d87663c4a33ac565161d18a63798cdc8c4f1bcc520460f87663ada2f7c56f1b3507ee04781fa8b9b17bc2e645c98bde1722276c5ef09d917ae2f785ea8b9717bc2e540038c1e000a0ffc1ff000507b60f680028bcb179400145bd8b7a000a304c609000516ee2dd800283fb07f400145558aaa000a305c60b000515762ae80028aef15dc00146078c0e000a306c60d000513ae27580028bd317a400146038c06000a2f3c5e7000517062e080028b8b171400144e989d2000a2e1c5c30005181630280028adb15b400145798af2000a2afc55f000515ae2b5800283ef07dc00145698ad2000a2dcc097011a22022d3c4c71ad91606357846d0ca5134611e8288895f1a2c56540b7816e19941e58581116a0c644c780b709a10c6618c84af000515d62ba80028b0302dc1b9899a895f154c25744d18d563712257c319000616a46648805143a327a23bc72d0005103e396814b000502de4d083cb081e11dc478899b110a264c4b184d309aa134439680030e4a21743f980b71b22263a185c30b000511de20789a109a6135426883cb0e4a216c3ef865b0c86266c12e89c90dfe24e2207c8b5063211dc00189a10b0212bc207898e8b03268426cc66b133512be7608ef9133511de00189a109a6135426883cb08ee103c4c7856f0ed22adc4c989390e4a1544092885d0fe614da207c4d309aa133c1e58553081d11de336899a881f16a4524431993420c2e396896285e30fa457042e1868e0d2c375871108550a7e32688990cfa225213fc40d12dd071e2068866827b115c2b8813c806300440048114804f0d641fd83808007000c39740178b362f3a001c01707be255c1f588db12d60f644db8027000600c47818ecb05a61a540e1c995110e0bfa00bc9b7002e25ac001829f12ae0fc4013827d038626ec355865f04fe0b840e381618c520582170c8b7004d09fe01386ab1476071e76088988387009c00b829f12ae25ac00189bb0cbe00c47818ecb02c326547424031804e000c0488ee307e201fc72d81af038e09240e140179376005c4b5829f12ae09fc01888f90cb60f2c35189b702c2190c40c89dd0e361c642cd82e082c3009c01884671df1005e4db896b004e1a8c14f895704fe00c447c865b00060fc41e58161002e166c38d884510a227643d1863f0da21b341bb821b01aa1fe213fc03111f2094c12e8ac31281005e0138573000627cc7688ed9002e2a8c11a8aa704fe29b214fc027136e0a7c4e6884b0e361c642cd868b127626ea170c0270d1624ea14fc9bb02c2321410d89df01aa26dc3fc8026845b303c6ce80f31d0108061f8888705f9070e1f881e90baa24dc6d740278402255c001896b07e20b8417888db053e009c0e18a530871070e1768886804f08044ab896b05e2236c17089bb0386009c40a89b6804f0bc446d80030402255c048896b086e0fc444382ef126e05fc0d38e41117a03540d8832b053e26ec013892b02c200c447c899712fe224c32d88fd158625041a48c3d04ba1e34113821f04590bc64dd802712560f2c4d3896b0402255c0b0803111f216d45ea83eb01e23cac36886d305e21c6a170c9bb004e24ac1e589a712d608044ab81610062) (ReplayFast.packedGroup 6 0x5520b1c6e90db613fc27d8f21075105564d6893102aa10644d988e107d626fc0b183f112321a4c38c8845143a3244337875308ae20a475684ff136a09842ec85691386181c240416388722f1c0f64155935a24c4461842b07be26fc0be88e101ca072442887a302c6277c10d814b03da0554201866f0ad22e4c742886710ee35120e4c9bf135a1c6425c868b123208f43378dda82fb26fc4d68beb12620f7c1a5866f0ea6115c41484ff02fa149404d859b0b862f5c0a589b880ab24c4133826b118603b45e381ed0392055402a854f136a0884215822907fe24643498ae3137e086c5fa4229880626fc11e8bf4844310641d68eac80ab03b444f898b1dd60a8c47083ff123211e434980ed055212e42088ae3108a212c4268229044228743f38c91055616cc02a84d50ffe1f242278cec80ab184c02a42ab9a1a1e147418ca2854703b42da8371054e13c44df821b17ea26d20aac1c90872101c20c842b06960aa40aa891883930f641ef8439083210aa09dcbf5137d00c647f813712e20f1c0e48031135a24c423a813b0546197433789be854724c446183a5074e047438289b50a9e13c415182ab085636041ef82dd07fe2d3c47042a392320e9c38289b509e2230c2a783a5023a24c41f48d8105460b7621c81f7056f0dc447042a3874e24c44618705136a24641f484f10a9e0dc4470869307e610ac57189bf04360c0209dc13b11fd08ee2f2859882770f744df4031839224c447f8971026e24941e3813b123200c420c842b06960f7c0aac4190856101c21682a310be215c3dd89dd07761c6415b868b096a26fa018c13b123200c41d38b63165100c6498813b12320aac21583df074a230c36d8705136a05541ff88e1038a00c411d86050a460ace22b89be84770e942b482b2806300c4061882904763aba159c8e916fa14820e2c551153d055636d843903aa07147908c7b05ba15442ec8a2d0b3614840aa847b08fa0aca16ec6db0c16182429042ab86c20fc45ef849712c104ee17189bf027610641b08bdf074a125c36c866f159e250422b8d8d1c523c6c0aa413b885604ec20382a99bea12e209dc42b137e04ec1d289b50972211450e8c270db21b6c3518d37128215a422b8f1f1c5104ee17189310e0a27e427d8bdf1c5210ac15586931596211450e82a3074a3ab41d3813b0052118c5f886e7013618cc2928f1b0d0619f419442a3880e313a0e4c8ff0392094612089be839325c41ac88ff026e0f1c15581c9070624e41ac8c3b0052045c06183a5085a0dfa0e4c97106b223fc1e3801103921b6438282191b4a2bf412882dd012e04fc54242518d061b6409b88ff05560ab423f8633137d07266ab842d14dd04de4b88925078e23fc4de8421067a0cec461813715020e9415182a9137e2fd44da84211502246434983dd07521b6454c89410afe18c44d68829089a114c2a784f117021a6c47086830b720ee4215893115aa12e209bc6a3067a246434989bd08420cac09b813b0392098416f826705460e8441489bf04a206ec26f86c3105a277425f869b1b1a12e421542df826e26fc714866f07ba0ac43d8805f0db22a6441486310f06114c16f49399de2344a492c97111fe09bc334865d124a26fa32ec4210caa26f45c343e788de1a221eec6e70afe2ca21e3c8ff000a25c20b9c17702e617a20b2c03f11b100d62108ade800b059437f8035078e019c00286711bbe27242bd82611cd1059601a8165074738a44df4165800a26d40338011025a2a1450480610c7205920b1c34b07b902d625284a30932173425440ab857a02fa030c0670aee05b201ac0ab02c609ac01a8a0900c20f1c13083e708ee26fc03380b5074605b231cce3313aa38544988c43007d0f9e055816304d628245e38067181219744de4061826a018449c416395d6019c15540ab80ce02ac57582aa8157295c52583c70af6001437a857700ce058c2a58267015604b40988829137a0eb63a989be8157099c27883c702ca38cc70a893111c22eec3f18639185e10ac421891907ce00fa01ac067006a0aac15a80ab07420eb40b649d5955226b22bcc5b51c050eb63858bc70aed00d64de81eb00ce04c40b2865d0dba0eb415486e713da00d4318833d078e1a8c4ea8857137e159c2bc8d37136127564ee836106b227524f6c6dd075a0aa41b183650dce267c6f049e996521c8a4eac92d12b224543498aca878319bc1e0476f8ede05ea4e7c4ff0891271e27f8459089126ee1ef88a88a6715dc5f444f99b3a134a093c4f9024e14ca0f1c0a703c617ea456c8ad1146392476649239246259a4dbc9b707ef0fbc1fb49b79a8225224d7c5711385269e0d4802f03551fc606387f08aff090c2bf40a7814e17ea4d1c2530722361432849a184fa18ba1c7c6d3071e14ca31cca1d0fda176436785310c7234da4cdc927115223945b6892c85830b0415c85e8814f029c2fc499781fe044c24c4993986e288440982451dc9209e41388ca931f089c0748b5492ff0cf4336823d05fe0ab43528814830f0da457a8187013525be0ce8a7892d725d457a4963876e255e1f48d6a92a7197c13e864e92a30f2c5ba49418cde2a4249cc7050caa2ecc4d14343937a0d0c0bf8af48d0f06046ae80a907aa034c20e86871136050a0fdcb1b026a07ec4ce48f187fa20e4478492f920a298473f883a9257)) (q (ReplayFast.packedGroup 6 0x21240b447b183ee0ff467844cd86923cac47085c505e202f471284cc85e31a4c1788b008ea70a3c12e86590eee0e2c4988e25069202f41f483c68d83126c36087530c610b7e24a82de8f1313f44e1476791f202f211ac23501791d76628887f0dd213fc27e84c714b10d0e148828f02b2370407483428ea7091c34d470b81ce31da00ac0150016004c22346c39cca0e1a360ccfb1dfd1a0e6988c848ce3126c13e89ad14ae0e2c54884fd0d36314411a89d48cc7049407686218a9e31da225c6210895197637e89688c8b1764351883d140a32c2271c6710af62d840338453091213b40fc8c651aaa138a228c56f0ce22d840338451091213b40fc8c6501f2138a287c23d01790db6322854d09e200fc17283d90fce0db45ad88a901aa143a1b6c5a9079622fc32e88bb0a9a13c401f83e9017a08f417287e70a1a142c1b6844d0fb618445a3465d9a4222fa322cad11175172e27e8e5f0a2d146e35e88ae816b0fec61b84770a36288405a8245048e204205aca210a120e1c76e80b48a370fec61b85cb1072325c24c40b58226146c05a44998932128c2e4460b8cc625920d9c5db036617fa304c4d9126118162d68ccc8bcb0d4420683ba84af185412b876687a70f4c05e45158a2a1c2c355827d08c6011c326899f0d0a263214fc27d053d178644c85d78cfa19322dcc6ab0cbe0c2a2d2c97f017915ce2d487168ab71bcc20a85ef0f8a288a26cc92d0cd613642b789270ac624a427885750bb2156c454854b05ca16a43f38a051a4a142c696868b089a201446a88948ab715ec26c455587e202f226cc555123d12362f0854f091a36d426c43cf8dd21b842808503079e2ff44c482d308c2002a041c6a30cb6097437b869306621cb43608413082a20ac41989d70f1e047c041455596861a8c23b8555123616e429485d91a6e1694130885f10ae217448e87af13a21fcc2068aef0e1a1b6436d855b11ca15cc454814d1b1116e66dd89288b4b1a8c23b8555123614a469b826110be215c42e87af13a21fcc4058aef0e1a1b6436e86db0ab6239423b85d9125a15cc454814d0aa2362441e8dbf080e249c4648dff159e0fcc5fd8c408ae723940a38b611336113427885a90a9a142a2adc6a31a6e216c3ef8aef10ba202c3f9885713ba274429482610bb21bcc141865b13fe24b4367855b002e249c2d4854d16b62b6c6a885fa802f26bc00b8ace8ab722a477c883d124d15565778ab08a8f15544fe44cf8bae1c92189c3131d1512fe1f08879057a244a199c33315c9099e1188266896b15bc5e544979172053445a402f805e046223dc36b1642230a23cc36b08df27ac46142d98062251a0ecc70f06ce0b620dbc1d9082a06da22cc57703fa05ba208c5b114fd0e3e4eb87ed071e0e6a201cd4b099d0f7622c81130a450f1e13e879d159e086c3458d34877313ec2aa8520838315a443341b7824206dc2ee81c082ab019c0aa435586aa2d121d6c26f0cd219721d3c36317390e9638383eb0b4a02646ee84d485bf185c3a742dd88ae13ec0cf85230b36035478e42d5938e149a133c61d1281094675f820f88de3cd20e8c5211822149c27f820f079d02f616a81d1161602f466a8915118e0b5469189051a3902f612880bd03a207742d88919109e202c50882dc84a307442d882d512322c2c16f8903017a2424436871b1b260f64215835b15fa24541c0823704ce243c1a9825085ab0b7c48181d1017a24041d9890705aa2a8446343a18cb6151a1a1c0d90f890c2e13e864d11321f9433e881485ab240418582d511c50cee2d487990fc621145aa8dcf177a1c5a16ac91905be240c05e83b303a20b5448782b715a2244216ac9190ce20b7c48181d1017a377c2b787690dba1b6c36b89111c0a281c683840708560fcc6ae83cf0686200416a89b28617246405e8901028e0a0c185890f122a0cec41b8ef886770c2c4878a9b12310c2e16f8903017a074448c82b705b90c066238d3915750b7e0e880bd12321bfc16f8301121e241c18589010c8a10ac55c811d122a3604128430b85be0f64654830b06b2246405e81470602241c16f83d906fe32a401986ff118e045c1f280c3157210aa180c30112310b7e48c82df121e0c0637f89191b8a19ac48a42df9232074401f82dd9222348448a42b78aa6006c6b942ab84ba2542151c65f1129099e51081131001072634f8d3c817b24640e480bd121e229c48c891506e616a4133868b0b5227243358d210db2244431684f10a9a0b942268cf484cf1a8c38b8845143a34dc128cd21122102f645380bd123215cc48a866b145e08a622b8de8817b0414463810b12020fac06a89190ae602f4471890708ee2dec4228851143a1e8c0498903045221d448a42298d4605f469b8910817b24643388915017a24640e88229110a24442ec82610e12098c0338b61121e122422685a909e2153426f894e8453272448c40bd817a2462110c4f10a9a176443941d19232072623b890682fb04d42ad875d0e0a13ec6c5854313e22cac58881fb06460744703413b8ada1e22055c07100da0d440554055880e10344cc8438806323fc02a825112e223fc018826b00aa099c1e388c302fa04ec4da417d927226b42a784f102fa0f641fe82b682fb0d6459d89be82ab19bc15a41378916155c130405591fe0f1c492813712e200c402a826704d6) (ReplayFast.packedGroup 6 0x2f21a0c34101790ffe1ff80bc87f30fe405e4401880202f21fdc3fb0179118e6e087c5087f156c1ca43f18c462fe21d6cefd01790e962d48f1c81c303843b8412f83e203d42b3812f02d10b2e16580bc84c719bc13142fd85fa02f21ccc3ef125e2984482834308c61112095c3490256087c1ba439182da030c0b7412b86920dd44e98227025504f63728ec302790d5673980bc8687042c5b48a870a450c2e4ee83a482570d54095429186ba3732147c46d11310a2e4eb8a1d18321c9c129865684b73c0439a4259875a182a12ac68b0d2618cc123c247017908f612586611629085e2b489c2840318ec05e415b8dae1b7436c86ab042e26d2091c66f047a300206dc65b0d46139427085d90bba1d5c3098c49087e096a062cebf136a292c2368b1b026a025433a8b3500ba25344c440a1812225bc0fa85d514f21e6c16581810336080453588d30a4a1b8449040438d1a0cbc7354041851e196412e80a10d5609540ad83f10082136438680430246036c062898481b7158c4d840c584aa056c050804109b2097402186ab0cb21c3414783f102460354073817904a610341a880db01d61bcc2a5847705220e24141827d12a60c2c13f869d0ec620140628cd910be1ebc1cc811d0f562aec3e2412381aa11dc09180e71a0e05e621589b71c01048e699842b12463802021c25d01421aac32c815b0e1a152c23b83f104aa0a4414782530086158c29c89a502f2217a021c38904ba0284355865902b61c342b18cff0a9611dc12a8291051e096414581250bb213c40918d7718ee0784021428b84ba0284355804109b219640ad870d0ac611dc1298389050616a44d8895306161a7423880c505463c5442b40c58de618a4393842b080e0fbc57e8a1f1c5638041258447171e03141e6404187e2056c12a80a105220a2c147825d04a6010423b834316aa1e643d089cd143a2c5c3f4884b0a72154c0ac8cd9188e0e442a98c59191e396429a45398d5619644d4827d12a6160434e8d3713490d0e050815b08ee0fc412a825d0d5619641298389050603b426e897704fa0c2c2c084670686269229ac3cb0e4d13760a382a4899b04942a7815887e3028412e8b6486870a3c0928551140e14dc20a87f50e9a0d0a163c48d058d056e12a825d01421aac148828f0cb2094c1c4828312da254c2dc84670de61bec4b481251d82259c33184f10a9e31dc26c853501aa039c3fa88cf0e9a1ebc0ad8ad303aa25244db835b16f238d4786801103022e3c04083cd011e394a12ac3f112da028412a825d0cb20e241418ec10b710fc6050825504ba1aac145828f0cb2094c0208283145e22c423b88bf12a60e2c22b8ef90ade19f44c384d90692123417882c7115a242c3ae425584ba0284355865904a60a0c12a847707e22cbc45f43f18d56254c34e8b2f071216e423388b90b3a0fc445d42558de60974050828b051e09541c48283115e25b44af851b12ce13642ce834912d2337c58584f1017a3cac4678039099a0dd43668799139a16cc2d1874f1096377424a8616899b07cc4c88641012216f42e28e6d10490fc627885d90a9a315a1c6c4f1024a2d242a78c1e814302844df42c7990a08142cf8126851b07742ec85511465070e1a8840d07c62b4c44683bc831303540888621135902864b8828d05160a3c32c825d04aa094c020838904fa028424d84a711e614a416382e30d261a6c56789ad03120e344708ac907fa3bfc74b81c3000e0d7c282818301a61bb40a1418985c625c44c585b51e560b7c498818908550b1e13e89710cb202f41f8842b058e091c318845b1a1e1daa163c351131624c41ef8c85078e27344d6884b09e2377416343f192e22f1c1f8448d869221ba1f8c1c1135a0fc44708f2b1262091c57e43f187e21c440fb85bd030a06ac4d3807912d506261f7818913410b7e1f1840d0e42211442887b50f2e02ac1754127939a212c3cc87b513ae0d2420683df16d62b2c56985ad01810286050812705160a3c12e825311e60e2c71280bd05be0e3649882e986920bc216fc38b1c4a115c13e8659152214244b88389046e092c73289cf1de2343c26e852512f2295c78d85cd11861a041fe8d070f75049e05086f31316097412a8253008226b42d488f30bb20b942788e4f0fce2814286850b1b22049c01285d083872b24530889514d62682050c291051a0a2c147865904ba095412c825300821d4c4d688f309e21334050893106923094339897113160bc479580bd11c238941ff82c708560b4c73681c2858f0d243798205190a16cc2d182df0f31028632c825311e61334612867309e225c44c587ff112a23e422680bd01420f641f783fd085623843498ac10b6a14e42958c80814323e405e86591dfe02ec44a844d04a623cc4c58a611186153c09284f10de6010434987751b6a03ac3e5873b0e8611ac3c88759172e1b543fa87ef140a0d441c6874d0f2e274442c82c70e52056c17480a109191ffe339827d12e21bcc4c5865904a60e243458e250cfa1a0405e864f0ca21b7436d84670a7223841fe8ca7118604942a78c77172e03543fa83850f5e399456987bb8d0e10aa29cc4f10de601041f685b51e721e54422807300da1fb450e8bdb0a720e4439444cd8a5209f44b884e908a6133449888950c621a2c26584c71cca1ec44708b81118607f42bb80f70006))) (q (q (ReplayFast.packedGroup 6 0x233c34983e905e21c641d98845114628741b988850a7f324446c85d908ed14664db8a5c8a270da40c087c5034e01e403e84650a7e3092260c0911c2a2e243cd4455936226a4196803e889318ec1b084c086ab08d41aa443d86be03fc3ae443b87d635aa200c7f50fde1e8c4ee858487eb03b42da83eb0a2627d430740a381da0ecc05143a791b221944688352872f0fb414640a78b52176401f8aab0bf6029c6e583ed0ec10cb61ef83e3048b003426c423991ee0adc452423380220d9435341ff86960f2c3da874f0cf226020e3c62305a21a2208bc4f501be143205bc00d105102d61da8454801b0e9c06a80b5016e003408b81ff038e24d44b383590dfe31cc119837f18ce233c3c082450b56077441280c307520eac191820d10fa25a44048d0c838f02d400681c7127a0d6437689a8838f07fc0068239065a071c663840112850cb6123894284730fec42481ff074e02dc1ac87430f021bb412286ff06b2204419680c307522ae41d5841f085608341f2887d051a26c20ffc117001a22ac28d83590471045e0a3851b001a0e9c0838cc701ee0fec376884910210036006811708560fd43c883971092091445f8a611021045e006851b022e00341d380d5016a02dc1fd8849195a10ec0ff8a61088e112440983e5106a2dc4422881d143a1bf42b38bf70c4d10ee1fd8849105e0d7c11cc6ed117d045e00683a701aa02d405b810d020e228c45c83e5106a2dc442288bb143a1034627887c801b045c00682390802091405b8983112e25b41fd8a5d08560d4c4d88ad110fa1c0c47d4401848a10040e3823306fd100612284008473045c0068245016a26a411c84018dce0b5208bc0b506be045c4d48239816a1bb44b3411786be045c4b68233048e0dfa08bc0b70b52154c1d380c901860d7c00880d5038e1bb411c832d1306225c1da81dd0de60d4c4d886fd0ac621f45c885430d462174507400d828e0e241d380b5016e045c200884919d210ec3e1844708920d4c40e86fd0ac600321d3c3a707f61fec1c382451a460e041af88108473091c11c88fa874f02d428d896704661fec1d38245148a20921d3c51b016a259c119838685ab19ac58a423387b21004681412391a6048c29240b5816a091c122823305aa0fec5108810816b02d41cbc35b07ea0dfa11fc1dd142234e463c40b58a1202dc215823f05aa0fec05a81c71dba2884526838710ee1ba40898ec703ba28a4663854b0ab216c4379840d148e176440e42d5961602da11fc0b706ba2c2c0e3c3fb06fd048e3fd8123070906f616a8520824709144e740b788ee02dc215879112d902de0de84770a3602dc49a8c73119e048c41a884b0fce286479b41238dfe0d6423b8967024603fc089851913120e9c4b640b788ee06f41c486f3081a229c11f80b712ce15ac07f81131e5e10f4412835d12da18740e3885f189e1a6205bc835016e233a11fc4770712229c20683510de6146c42289d7143a2b4c5a48397189e04744b482530e0106f623b88a9037a08e411f8a37087a233c44689670b6a2b443ac41bd88ee22b423b88a9116a24d44758d010d561af41c183870dce1ba41ec8401111a233c4b385b50eb2157c0de48b588ee22d2454c477115222d668988ad848e25b2454c477114f298c28d488d88ee3a523acc4771a26146c4b4893506a210345a487a70f52277442c8721189e25b434588148a331ba428c8759139e09141c147598dd208cc1c1451989fa1ba423b89c10a3208cc1aa896c83430684317456b8ad6100444685c302221d6437484ff0a4e29ac1c2488d8b8604442b58520824711dc09189668d3315ac43a41238ad611dc37081230d021a1c61f81c10d311a1e26184c70a3d048e4b686df1ced02f609180bc8143028405e45cb8b9602f205ac0b501790f3e1e780bc85c70b8c3434877932602f22b0c561017907fe0ff80bc90db3c2c05e4305860a02f20b0c161017918de31b80bc804f009c05e4867992a02f242acaa70179085610a80bc89630b8c25844d189a202f2424cc37017917de2fb80bc90873b2405e483385c63c6a416ca93017920ae54680bc90032f6405e47ff9cbe02f2040c2e3010101fe03f80bc87e30fc405e47fb954a02f23c0c78101790cde19b80bc8fab3a1405e423f847e02f23e2cce101791eee1718e8e8f5728ac05e479b993602f23c8ce2b017900e601c80bc8eeb39b405e477185c62572048c09101791dae5bc80bc8ebb2ce405e446188c202f20d0c1a101791d663ea80bc81530b8c05447578ff602f23a9ca9501791d0e6d280bc8e7f371c05e4735932a02f2394ca4301791bb63b580bc8dab345c05e469b8e7e02f234bc2e318dd1a5642a80bc8ceb29d405e4663955a02f232bc937017919065f980bc8c77210c05e4621971a02f2305c2e3171d14fe29f80bc8bab2f8c05e45d1951202f203cc079017901de03b80bc859b0b3405e42f385e602f2164c2c901790bde17b80bc85eb0bd405e42ed85da02f2177c2ef01790ce619c80bc85a70b4c05e42d185a202f22adc2e30d350bee17d80bc8a731a5405e407b80f602f2167c2cf01790cf619e80bc849f0b8c127424d85c609321a2c2e306890c0e18180bc80fb01f405e45358d2e02f217fc2ff01790c1e18380bc85f30be405e43f587ea02f2119c2330179091612280bc8493092405e42398472) (ReplayFast.packedGroup 6 0x211438d42718cca11b422582730ca508566488b4282fb05b40b4806701aa2d6c27786cf0d8e151435188c115f104161e584f10a9a176401f82e507d61f9c502801716b62b6c0f88bd0815f015407786ff0dfa1aac4d88105085605f400b81f1015d05f63518bbb1bf21f8a082c6fd00aa142422a40af815e107420d8e071b2d03be4e4866b1a4221d437f883709c61a8c077893f11ee0d241d884db1a02101c2158bd5002e07c4057c6d707e6357421c80af07e61b5c36e8af5124205fc18a809a81df16a41e582e509e215342ec87e714922e8c28540dd88ee25b206dc5c50d29010e6c38691008502861ec84db07d60fa420380170cae03ba02ac57b00aa028435e8967123e036c2e1810513e614842938a6d1aca304436d896d1db211746f689cf11d6337c3ff873507e2071c40a83250c31036e4b680db11d6098c3bd40db90ea036c4a486bd123e062c03f893481b71af448f8cdf01b62ba443a86ff06c228bc06e85c10b7630fc3ff861b1dda158428b8235139d03761b086ff13e63b4476c8625104a13f43d5823504e21ffc30c81c681b71af448f801710f6257c18587a71032215c43a86bd123e32442e980db01ba062c49a40dd87960aac29783a081b71af448f83cb0cba25a427d85470a86119c09a83a11269028623b805596160154050800513520dcc3368885098a138a050cb0b00aa028421588f5168626a406d80dd05ae005c1f981f10cb619ac4e48d2115ae1b7437f89a5127a37bc26d83b104ba217c203878f08720f44579817f0cad03764228a1d1bde269469089a881b713641cc89a8814301544bb888b1616028426c800d0d26036c47a8331135221d44978a2507fa188c5d3801681b7003471e800511be0ff449e86a3002e18a42d88abf1e71028602a8b0b0142237c002893d081a0aa405e89a88143015447a89a910ea272437f893d00ff103426d40559616114403f86fd0ed219944e4817d11f6225c4c1894301421364526800d086610d402a872c8143097435186ef0ed2196427d86fd0762028439285d30a86357c08e84671a9a0aaa050c3b110be215c3d7830b0556005c08e8dea80ff2c2c228807f01ba028406d40dd8b36180406e85b1002d037608281f102de148436d847f145d036e06e871681431a4c00684d901b6037416b871b002e0f6434980db0d1604140f88deb0142171c2df821500f6002c0d3882b163108561d38091042a273c2528e1f10210e9e00684d908562dac06ec845143a37bc5b240db8b3616c400b810503e237ac1ff80a1908635945368c11035216bc42a8b1880ff23dc4d8887500fe324442b89dd01b61a2c349800d09b20b5c00b8deb01420e9c38d40db81ba1c5a03fc8750cb61a8c377888f12f601fc06e8717108a21344ec87f701b61afa06ec4570c0101fe447897b0d261a44346800d0d66136431182d7002e04146f580a10e5607c438d859b035206bc536807f1631028608283d912aa0244050863b042a051440e807b01b9188e32d86a30dde211442689d90fee036c362445195a21dec002826108a118062cd85b10a4e17ee08280168b5f273c52a456b87fe005a095c84510a2275c3d1812a8acf115c4a580f909fe289a2afc5c3002d15263698ae106ed14fe07280168a330d2c178451593ba041a138c27105921e0a207c69b0b5d0e9e2cd893a8687086c3fc430b87d6272c185433b83ee005e00b88e0865b155465e82cf06ce35c4490834105fd08b622b857102162a741a141e3939e289a0b2c4fb160902f619e80bc820f3af474f83571bba08b426a405b820e016c0b7412983fa18ea00bc8dd03c621d42ba865f04fa1aac00b84d9001a1a4c0b2832d11ae15cc422822102510cb643a865f0d563b0428a85b883c70cb446e801709b200343498165118a0cc451285d90251005e46e80170253348446c4017881e1a8c19d814702ca23141e5886513921b6436d86ff11960ec41a48c3d065a176469b8dfb0cd6217c42d8805108a1ebc3ef801705560e8446b852d025216a40f1433b919e11dc20781650676235c335856f098a02c219dc40f02ca231445183b71bb235ac46683d90a320e9c335833a874f2b0c20c8361157223f44b9813916110cee20784c50a32059446283b71ad60f646ec88cd01da154c4b188cb074e0cec4f78df711aa047420385d3079e152228cc6ff0dfa0e9c46544c5906e1314386440f8cbe21d4207808b08e2109a207c6ab1392228c467827d0cbe21d420786ab0a32235c76085158a2a0a7a28cc47702ca23141db827d0cbe21d4207821b0a961aac468886512c603b46ec85a916a6092411a8db9119a1a44409880710ae106430087331a6e2362207c6ab02ca1f942bd8ec111ae228c4658165065a0e9c23685b911b90cb623b88ce82cb2374467847702ca159c43a4165919e103c29f88d702ca0cb4466851909b20fa419e873f07b2157c6f685678cda233c207853f11ae059419688cd0a3213641f4833d056a02f423e8e7d114620043458d248abf233c336840f0dba1b5c37f86a517ae248229fc40f1a12377a213c6ab04fa21d402385d7102905965688164881f233c213814f048213641a5850f0436157c17888cb000a103c45144278462090c409824109b2143c467869307d2157c38c88cb108a1bfc21384190e66287429f455f848213641a4850f0436)) (q (ReplayFast.packedGroup 6 0x15ca0dbc65b08ee09f40ef84d9047a348400683310aa61aac021827d0cb216a43498573108a212c11087e7111e1e1414783b504fe10ac50f881d1072005c1f681b6851f1a4c2b9884f10162aec4bd888f10961f9c4288797108a28742a9827d0cb2331c49f8271128a086c40e8839002e0fb40738c7106de36fc77582e70d961adc2ee8727051e0c343df41df8cb611dc2a98659079603b41db89631bb210ec6b582b30856005c1ec844d08a6116c0488dcf1a2a11143f186b106d21dd450e81df0e4d0ace13e82a30c620aae345821b16a50a5e1a48041076e03b4092854f13ce0a5c3d241b78b521c6c427880b108a21440db87790e9a275c2a981dd01ce0dc42d08d4b19721b243dc876f0bdd08fe3738c611651038e32d80e2826f04dc24240e385d625c432c828301c615a415588c306160acc27484eb184a26fc3ce838b0162261c787821b0d16182459083e90a3208fc38c842b10a211945fd87a307e614fc1be430b838226fa159c2b30556038c2b482eb0cb20a0c4df84570f3a0e2c05889871e1e122c258802b105201a43e7808f151d0ace17582ab1186038c2b486590506251c1da89bf071602c44c38f0f0c120d2416042ab85d60aac4a380e3137e1e741c5822d0382086c3048f0f12fa0ba2155c0e305d625c40fe85690cb200b4594872309d6018c159848a85170fec42441d593e21c8a0adcc4b002d038e17580e30cb20a0c4df84570f3a0e2c14f821b0d16119c2368c89136a056c370868103aa230c155849b0e22162c2ad842b0a4a091c06a828a855715442ec868b113e262c7878c2512f2035401983190c122c841f48549080214c20eac38b0a1215c433886871849056e17589bf0cb2038c22b829f08da26d42ec838b0d161e74141815b1e1e0aac461822d0ae2180430484b107d21c644228851109e28743d1880b1a6e2a2c34e86b7128e1f3c2fe88290c72075475542ab8f3a09f444f898b050608fc37584ef09fe0b945438799108a18245908584847f09f41a3823f047a343a11fc2830c122c84160415b87161e7413e84570a12126c253867109fa156c36088c30dd609243048b21068e25d455a83c681c70bac32d8ebf128e01040ad89be81af16c42ec8551076a049411f8a071b7e038c06b8415100a203c4eb874d08c5056e75f879d0716086c345815b0eee07041558f0e82b725c41c5879d08ae3afc4a3815b0db61b74185822d048e08dc4618ef1076a34cc50385250856101c41983ef17f50c2e2ec868b0436251c30482ab12fa123478782fb141a005c21585bf030a20b2175c28300860bac41b86ab1df22302175c6591b890b962ec855110e5031e22b8ef904fa1e741c58235049214d429c89cf088e00546ff8c69018e162c50142c58a721582160c22305e10ae61f1842a8557251c30483e912fa2b845ac428f85d60b9c03982c085172b8c30442738d5e0a3a138c6310706113406a8dce849f116c222421586c23ba2084c5bf002d015e36d86e5051500b6084805702de1c8c0168b6683f7170457b41f388b60f4a0edc011027e2242056c3bb077a0b140bb80ac82fb03944614173934a049449e416981ce0394493415f8bce28020a2c3bb10f20ae40b941118222005a083c8ff017f23ac082814502be10ac02188a5020e23d4006810510d223b41f184b9108a21443da877902d20dfc62f8387068e0d7c47380d5101a103400c810d057a005c2da80bf0156076a0b4c169049623ea0b4c10711ea003402188a50d2605a20afc043114a041c47a8105001a1a4c7008a5d0066057c0b4c80d049e20e400b8b811a4223da0afc105028b241447d410791f6041451089051ca23b94406410591fe041c47a8043020a2d9429482611df223ea099c4fb0aae3142097c45703820d5202ac3590e0a0152083c8ff020e11dc475410791d60f6447f800d0d2616a4390884b0fce0ff400b8043114a2864082c8f71a4223ea077c5a90e4102b624a879280ab22040fd40438af6010c4b6866b16162724690887515ae1b6c37f883700aa23ac4ad80670912181c306860309d601841c88145182e209404b8599073a2af41a287fe80ab24d402a86bd123e337c26d8ae9081a3cac4a4801707f200e405640db9a02236a056c091015a2094387871101ea30fc2e2886c815f1e644228106815b07cc048882501ea06041b481a907aa16f406d404388ee0154284804309b2003405980ad1392348437f8837194e138c00b83ed007e38c44bd888f014102b6059800d0a12350c44b898311f6028619886930ae6188c512404380aa14241b580ef015e04144d88043002e03c416b83eb108a214450e87a3042a174c5df80a100ce017447d811b0126250c72280ac81432efc00b8055025e07ac05081fb026a2ea2050c3eb01e20dac4a183491e560dec438821b014104be00b836b0a122c6c0b7816d12862ebc0998f2b10e202864de8c08808703bc2d483cb0a1204bc0f884a11022028406a8169108a2144425884d13b228743d187e70fee08540218b1b02da250c099815f0d46313c314840708560fcc048843907d226f404988fa82bf199423684ba808717742e98983112e019c0af88fb02fa17cc47786a31182133c0218acc82d316a42b98b6b0d260eb2050c12f03e21284408836b02d205bc5cd811d026a04cc70388fb10e2250c13889ef0142) (ReplayFast.packedGroup 6 0x22fc00382070c11001e00c80430006001c45f4019800625b2003c00d0506000c46080e308ee21f44d889a90d263492001c0e30cb2196c00c8971135a000c4a380410de600e4461809109e2153c14b8609019a0a0c4b8894711860ed4048800704fa08f46878125135a153c01e8e6510520e1406a8c670322013c233846b0c9a19443e886d704261dfc04087ad162e1fcc0ac8157107a01440da85d903c9020660c80f70729013e092854f076a1bcc44f898b172e06243fa8051009e1ebc08f843e807b230c4a381250a9e0ed4379898b04fa0a0c008808104f2193c32886d708ce2e5c3fa87af18320e6c1ca842b080e10542098d5d0079020613e823d1a1e230c4a381250a9e14a41da808f012e050c0408323063e0322040c309128e04942a783b50de6262c1418081042619442338b970fea1ebc60c839b072a10ac20a8c4d007b00f438580168103023c13e823d1a1e04942a783b501920c5c04040c98de6193c32886d708ce24845cb842b0fea1ebc60c400784fa08f429488c3128e26b4064808f012e0c9c19283210636050c00380818a9e13c444f898b06a60204066c3d907fa0dc400b40818102091c36a85d0810304943498b81002e07dc04040079a1e3994003408181f63134040842b02e2070a064c69d04fa08f468788c3128e04944d6854f0a521bcc44f898b0d5a1a1433e8ac91dfe1d9c40f80cd06a61a4c36d81e7019207b45c087e5002e119c1fe81a9172e166c6eb40f7978210aa066c8c3128e1a4c5c080171d2e0ff4171842b081a3bd425c409184fa26d4479889b064a033201cc0190006251c02080e3135a25c407b860912fa024401c8016812325f47958946807307c41a4889f13160b041ff803902ce10ac04884c11c2a144c414416798320f7c4eb80ae81ef00644b8865b01ee005c00c8003128e010407189ad12e2227c4c5865b04fa08f468786ed0d2616d479c8331108a275c09f842b18320a5416f413f95fa0fbc5308e6481ef09f411e8d0f1a550336356867d05062b144d0402b8d262bb2004c4eb0915000e32d801912e2038c32c8003005606dc75f89a1112a08fc535890d0f9e002435684a70d0a1012015c0190006196432d81b701c626b44b8827d019a1f3c414845b047a18c43048249005600cc09f89b51d7e09f407b413f84fa18c410d868b050611d423d8aec819b196432d827d1d7e178434580190006038c0db89710506192c33e86ad012e107c1908d570c120334318821b001220a4124802b0066059c23a847b027e0ebc211834708560de41ed8ae082cf26d475f89ad01ef077c22c4009883e025c047800903aa076a066c45b133e18ac003c7831051000e127846706ca004400c86590cb606dc4da8c891d7e038c4d6897104fa000c2828087042a1bac215858b03be001c06688c30e4607f42bb80630721033606a84f1113e262c141854f169e005c74b81f70c122c8417083df0e5e277c16080af0f420ffc3f481ab13ca0bec0e5400786ca13c414180d3023a04b4461854f169e2e5c00b87f503ee36a40d487a30c122c8458983fe8007006400880070cb2196c0db89b51d7e038c4d6897104fa0a0c00184531046132c26386310d163c3c0ef824d0f62005c5c088c303fa15dc07b8f248007006412780110cb2196c0db89b51d7e038c4d6897104fa004c06680030e1e1a0421589a1112a077c10d844d08e211cc0f6828f072226b446181670a9e33e474b8608851f26b422c88c302ce153c67c86091b52005a0b3c9ad118611d45c28d188007196432d827d0026000c066cebf04ee1aa432740038cb609f475f80190cb206dc4da80e3135a077c1b286eb019a0324009824f12e20a0c0f68003103e1f5468986310d161824238847307d2088c0b3871908ea11ec75940038032196c13e8659036e25c475f89b501c60d94001424f86ca006432c865b036e26d475f80e312e209f4326865304ee0a7c44c8453094e19f434289a100071bac0f380030bda023453d400392e23afc07189ad03be07b41b286eb019a000c275865503a6026a001cebf06ca1bac06680c901c626b44b8828303be07b412780030a9615dc1478609155e32a2147c36b08f612c47168273802e0ffc0d4424f86ca038c4d689710506166c2e78da917321824258842b07fe34140d388c300f21c8a0dbcebf04fa11b444d890d036e20a459485030dd61a1413941b788da116c14f40198cb6196414186ab003211b42b1859d053e2434431824e8033196c00c81b38aea21d20b9c823187d006600c896901c6259c32d86ab04fa077a00cc65b0d56010c13e80e30cb211dc43e81b7134a222c4bb88b90bb2154400c8173124e052c4438017051e06cc4028807143a277469b86b1056506ce2a885d90d5609f432c81b30f32211430282b30d161aec34689a10bf2086c2cf87150a3a0dd41be834d09ad0ace56587170856166c5ef84190c6e09dc4d941b38aa2176432c8a1d10e634dc55584f70d621adc0d985ff1b6e07842d68d98851f1a4c1f482c104431c6436982e5108905ce006892b1be2005a00cc0e3008622e44d285510bb225dc4458c83050624f42dc817300820ed450380d708ce10541c780170a6e1d8c3fa87af12a2047c23184d9003223c20dbc65b10fa11dc355804304fa06dc45d81df8b5219642a685d90442201442285f90d76)))) (q (q (q (ReplayFast.packedGroup 6 0x25244b6866b009a23ac0b9865b0ffe09b40d9862d0c5e02ec339844d043602940c1c6ff12da013403a891f04e2060c642427180ea247c1a581730796257c3cc87a1139a1ed450e87e910960d5c74f8d5b0b2a010c3fe88af0d4606e439280ed01df34642f140a5923e0d2c4af887b126a2ba405240d192da19ac0b980ef05aa0da413882510ffe06cc38782d30dd61a2406883d7064e186216ac075123e03bc078896d04de19ac13688250e2225d411a86310c5e113434583eb0b6a09c437584ef0a221f9c6014271809a23ac03a891f0dfe24d45748f2a81df25b4137866b02ae03bc1368711030a25d41ea82cf104903be0ab896d0cd605cc02688eb00ea247c1b481810f8a06cc12887110a0a197437f896107aa24d4203831f17162b9c07741b38ffe2c8c61f417392da01d448f827d03660f643b8899107d605cc1b4836704e105ce13e865f0d5605cc1368711030a0f541678271904a09be12482d484db1ffc0d081f3104905ce13e825103021ffc3e28172847706043e241e583ca1baa0d9c96d00ea247c43a81b30aea35ac1b988ae83cf272445741e583ce0f420d9c96d00ea247c355804d0307272459e415f80ba04040b740ef8616057c214404d809a25b2075c4eb0171013603a891f0cda03ac0778043115e2c2c0c183eb13221dc40d98575029a2adc49a804d12d2079437285010ffe18ba0f2c7d503ca114c61f830b0e2208ea0f2c6310c6a1b7c3ff830b047501361a480ed079614a4278854f0036098459289e5089a1d3c2438763009a13320c1c1e501d61a8c5858075123e010c45780ed01de19b41e5871b0e32166c2da868b0d2618d431787d50dbe1b942ba814d142e114c55b8c3f126a060c4e98a1b0b3107965858075123e010c457866d10a21e8c30789350aea2ac20d9c181030a1ffc50b40ef81de010c45740ef81de1bfc287821b00ea247c07681e5005503be2878075123e086c59888af029a03b401540eb80ea247c3558b31115e053407680eb043600ac28740eb84fa19b44d0808b01d61bec19f826d151d03ae2268075123e1aac59888af01da09f42bf89691a32006c49a826f0926267c44e8a3880eb003428d8315062e0f644b6865f04fa06cc2a9869301de212c3f38075048209c41af835d047a209203ac1b30a360c5c19283d9001a1a4c077884f10162aec2a985a910961f9c3c288510f2e26dc4b6831512be21ec475869710fa25a42788b710a1603ac226808b04361e5417384b300e906ce4b6831503650c5e18d851b001a0c844b68237062e0c62192c51b062e0032190c32112d90c8e3a2840286430c5432f89a10116130c190847110e90c8613e865f0d560034326867d0ab50c6e1c38a4507020d74412824b12d90c6608680fb1049096e654825b18bd0c5e1f68b6e862b0c5418b83d91c260c54006895f10f61bf42b18d63014223aa18bc6bd062e32a462f831904b620c44b6425b86b21bfc12d4319862e3ae44b64317862a146c49a86451e6d0c5628d800d0aea0c544758d63156e1b7432e89350d262e041548179136e03ec71f837e8553103415443158aea146c006895f10f6020c4b687311269069e13e865f0d56194c326886b064a1ab433e8ac8832306442e6411b8322046a0c6c1910319005e0d38016835706ac00b41ad835a005a0d4c1a9002d0c362e28016861716f400b41e983d2005a03cc079002d06960d2801680f701ec00b41018202005a087c10f002d043608680168333066400b41a38346005a0fac1f5002d07c60f8801686130fcc00b42eb87fa005a07ac0f5002d03f607e801681f703ec00b41038206005a03ec07d002d0b962e38016830b061400b419d833a005a0bfc17f002d066e0cd80168307060c00b41818302005a0a2c3e102890b8e36787dc82570ec409540a78de2029a041c3b501050b861b18ad881570f8405542c58726268a070c0f101c107466b281d083931a340e440c78d56031a159c44317fd0a7e37c838c853b0f7c4f1429b8a9e1dca023c709008d006e2a7801a80770ecc01d41678b56059a14bc23506590a5632f842684af1bbc12b41a1846a0682147c6ef07410a2e1db898e810b198404242798aa6342a128c71113b5047e387811e819b0edc066424f86ce215211ec27d047905561208154849b0d84128423f8aee220a117c00d1d21084e4e789aa840f186c16241f787de3c9a0f6c6ab12a506ee12181ba83d71c14399404f801a013a0f2ca6312e1077e4cb897883b704f42b341d58a1e2d1a095c3cb0255072e4e58514836f16dc25b41b5832a065c0388912835f3a641c34189943a1ed41a583df079608ba0b3c0e703ba065a052c25d07be32143cc879f139a275c4ec8749109622244a8829b053a02943a081670d6a1c620b3c7cd079618fc32186cf0c2a11a42968ab30e7505762948067149630040acc9bd03d63aa20abc3f9002d047e16983e681ef1cf438c40e3808626fa066c0e5009503262b789be816f18244a389eb13a5025e27e856d0b761482048cdad002d020616783d4809f013c1458970809f38cc4b883fb10ce343c1c04041835e005a01ec6f906a21f6a003c9051d45000e0018007137d00e61f6886714c2212405b401983ba154c0738c751c1e11343b2880702ba21042084007803211dc00182831182001c43e89b0800f000c07189a90086) (ReplayFast.packedGroup 6 0xefc2c18738830702244b6856b01ba060c218843703ea07a404d82cb079a06740cd819905fa07442b78bc6830703745e3808912da15ac0c1822702120b94711870f05a60cd44a182d50361060e044896d0ad60d9c07987110e1e388c03e82e50356060c14741b1811225b42b582290362089c0c181a903b2061471141b192da15ac04482290212388c16981b1079a0a3e0bf8657087106c60448043117e037420381b1140e23ec107cc2113610696044856b014224b42cd810905ca06943418e2304360b3417e41b192da15ac044822901ba028449684070306119426d8a07021201e435589b11c46005c27d83c3041d047607188be811303744d485a912da15ac050892d137e038c45f82a502963c742158089086210dc0fa81e901360b2c1e6819b05fa0aac181408981c622fc4d4856b01ba028449682e301121bfc1b08ab90d3604746c089b081130b8c06e89a901c622fc2a980a1029624b415285a90ad6225c4a18349056e26c421c833d0cae23ec0d88c3d0516134c3e6846901120a3c43e428b8aa60c02044c82110321e8c4e88db90516087c044407780f2010400b818503021724320807705b50b8e050892d01c622fc4d480dd080e10644a182b713620b8c56888fa85c7028449688bf12860adc4d884db10f90b6e1678498844f089c16ac0fd021e20420c1c56b08ca0b541e4818281ef05fc07b422782ae06a40208181044d0b5603c8183008206140c0810f049e204206ec0dd137d0b1633f867d11350b0e1b380f2850b06140c181ab08ca0bcc1e640a1814226fa114c2e500fa0102113c07b1021054657a817f013503260fa809a814325b423b896d044e0bac0508a2102220e041c386e906ba29ac0648522814326a40a888fb001a1a4c4c18897014215cc422884b109e1fb43f3880b008621f445f8d2d1361089e006815111f60cc43498983112e2e9c425884d0fce1fdc02188bf044e26a450c89b1014221f2113cb650cb6284a0a8c96d001a03740a882eb008609c445f415181ba003434980e314e208a445f881102a2044c08689a907da089a138cba70b620774427880b15a228444d8426d808622fa114c96d01c622fc006869306be28841c089a901f60fb423b82278aa61ae42788ad1136108463ec8bb504ee381a03bc077098e12f43ad8306810f021c0c641ff8c9a19f402341e787960c3c0dc877c839f06040d441b393a6012c16c41ad86d20f544018bc307ed05961418030814b09f438e404582ca0294022418380f206aa0b9c5d3023a22ca07bc1ab05de0f32070c04d12e10346355865f0bae0a8a03ac10f139d01360688d7f009a259c4b6807501ee03843708c5081ef01d46bf804d12ce03dc293852309fa30fc0d682e481ef25b4026845712cd03864b6804d12ce038422b807502e625b46bf804d12ce149c291859b1b6203da070c96d00ea01344b387f910a21e8c02180e1123e060c59e88af11d62114798817312da01344b3821b06ea0d1c4c684fb0fc1060e021896d00ea05cc070891f1afe01344b3866d156224d46b78349030621443d1834306e9060e026896712da186c33681b300ea05cc0c1872083671a2c349850f0c5d062e1e5837d06ee303c36884d51bba072434f8845050a205a03ac18b12da35fc026896700ea04243c4418b809a259c16d896d0316186c672418b809a259c4b68c3f08ba062c0d6c07512d9062e026896705b625b46bf85fb01fa043c17288251b1e18741308b471df105ce4b680e1123e01344b383eb13221dc40c580fd021e20943ab81728317038448f877113220fac1ec896d1afe01344b38229031606b461f845d05ca149a0d6c2070e1e093c4e786668317042453641838b3622da0b9c36701e61c3c59340f789fe1cd42e54065890e120403284ec81e7055c167824f030a0f52070cd7f01c223ac6b180e111d601344b38d7f0dba296c4b640e18a3600344af887b01c21aac37f8083126903864b6804d1536259a068c04d16ca259a05dca1d079617642a880bb0d3a1c9205dc7ed13ae04942ec8a07058a2542052c1cf0bd501d602689670ade115c3358075014a39dc54882db0a4e148c2c484c70321029602689670cd61b646e240758cd601344b384570ade070403a848104c2067c09985c105b630fc30d863080eb01344b381c10cd6115c2b784e9187e186c54882db0c0e149a026c075009a1b644b6866b0aea1c3203ac96d1d1214ec4b6804d0db201d448f8d7303cd013602688eb02e601d448f80a50ee23882052c0d1129225b4137866b02e601344758075123e26440d9857d01e634fc5748d3f126a097448f834b0cb60f2c4af887b015e2f544eb87b513b22e2c58e840b01c2209405d80a5044e087c6ce873901ed03864eb8b8b08160f2c58e89d90f6a09741a58203042218bc345871910a21e8c64280931d7a089c0708d9d01ef11041df81ff1ddd03ce03a804d11d603cc574893501a22524680817281e703444a48075123e26441a5896d0cd60134079821b0c5e1a2c38c88510f46062c4578b3d187103ce4b686ff0366021c0688075123e26444a4826f0cd6013447581730cb6257c43d80f303061134318862d046a0be434582fb104a2b8c28280d501e21bac2c581ac81e70d2c1e5848f0d1a184c6ee869f15c603dc42280f313b219ec16182e28367034403a891f1322)) (q (ReplayFast.packedGroup 6 0x121bfc56100090de63c8800486ef1d4c00241a18342001211ac23500090a8e151800484030804002425584aa001210bc21700090dce376800486e33144002423d847a00121b7c3cf0009099e133800482ab0554002436b8716001216ec2dd00090d8e4978004838307040024085810a00121aec94100090d561e0800486a71d9c00241ed83da00121a7cb3f00090c16182800482c3058400243458afe0012131c26300090d0e5868004867f169c00242898512001213ec27d00090cb63e08004865317dc0024327903e0012192c66100090c8e3ce8004864321fc002431f8df6001218ec8150009022e04580048637208c00241bb8376001202cc05900090c667048004862f35f40024315997a0012181c7d5000902c6058800486033be400242fb9dfe001217ccedb00090bce75c800485c7399400242db9ca2001216acac900090b3650b80048593392c002419f833e0012162c76b00090afe230800485772a6400242b7920a0012155c84700090a96690800485231ca4002428f9af20012139ca51000909c6605800484db2cec002425f8a72001212cc631000908c611880048487090c002424b8496001211bc2370009093e22d8004848314d4002422d8c5a0012115c62f000908a63198004844f18d4002421f8c360012109c241000907c6229800483bf115c00241db8cde001209cc66b0009021e002815b06b23bc46548d1307de092c7328c2b0272200c2108086838713f410a417184b20012092c22d000901160028609008a08b4461411f800a2984361411183b60012072c00504fa158414b811f1ae2273c30f86ea808b25c41098609008a039407ac777000903964a3889f028e142406b80e5000a227c4a380d7026626d2022c00505d603d40888947076a01142af833b077206a44da8171024a070c215835b0302399a022c94703be10ac69980451369077e00280f502220a441ad83851cca13fc0c0838b03be3bcc2ad40f5800a0444148843d0eba20a41038dd101ea07c2109c0050c1223fc120879c808b00140228109033d083e02b89b483e3042461240e38ad607a40fa865708ca026c16580e30605079e03c846483c307e44ce41d1876a1f8c3f5874d064503de2b580f70cad06f602081a900fa01ec0c08185184a04ec41441b582fe06aa089c213022606f20d8c9cf0969009e1fd800d004e2124778413b8e1e093a07cc0f9025a04ea06fc0fd01bd06be16186210e221c3c03e8c24834b0b2c19441a383d620fc2038cea833b026c0ccc2cb0799064e36d864e830734dc49f417385760afc204416391720e5c4d2405b8cd207f42bb806700b60e444148cd30f0d049e47f82eb14e2049a0abc89b058a316c2c0410181660174080414984ea355a08ec3e106a210342f2811d0c51015e2368a1d13ae10343138ad300ae05ca093ce97148a06ba091c03f0189047633b84be8203018c4f440f582220b9422f812281cb26b44da8c330aae0c72071c19b0799037e0878828814315ac1a08657067205fc0c380a1002d03260f480c881bb0d443a0825e81b303ec08684a48023004464940cd8e76037c0da40bb86d208ea05cc10101ea20a2050c07b105102262b2850680d7026c70380b880a70f7c4e587b713ba277c1de871f01aa05c40c9859b04e5008e67b871e8043019c2bb8d9500c1007e03e81aa800b028406e8089000a028449680dd05ae21443bc87a3003e0a0c1f58983112e038c45f8c6303ba039427389bf14d20ddc010834d04e208aa00fc9bf014224b447d801f076e09b200fc005014224b406e82d710a21de43d1896d11f616c41f58043117e0a340ee80e5007603344d881951e3a250c37e856302e2256420c855517be2d0c47e83cc800b028405d801f004603744b6800500d5008e00f80a1125a23ec1db811c803f037400f80bb014224b401183e9137e1bfc07188bf1ad6377c4d4401f937e25b401180a1125a2e8447d80bb07d2260c44b869302920b047108331005614643ca8851069a0d3c4ac801f0f1e2b0c39b82530ea20a645b284dd013e014a05dc0a1125a250c06c80dd1286008c093815701c622fc4df8149108a287405d86a31a6e083a05dc283014224b446f84250ab202ec4d8415780460374050892d07d226a46b5811c824f0284093892c829302840a4892c824f0d2416088fa81b30ecc08e409d82ae005c1e884c900f625d42e4402381ba02840118089937e010c035c14b117d008e044896d01ba060c4ac802303e201ac06c89bf12da10c404e40d992da008c0fa81e9013610dc0c18959011215ac050892d01aa03f408781a313be20444e682c9109612bc181409d917e1a3c4d88d071286058c6e1406b92da008c0fa81e9013610dc0c181a512b1008e4df80a1125a060c4ac83df069602244b6856b01ba0f2c4c18897008622fc01180d501fa043c4ef8f1d10221e643d089cd0b3616b42cf87b5143a212c09381b9193a37744a185e90dfe0d8c04e86550cc6103c47d806b0355008e044896d008622fc0c189590ad603741148023008206a4347807900f626c40658d0712861bfc32a83a9133e234a011c08912da010c45f80a1125a060c4ac83df069615ac06e83cb1306225c2cd810916d63c743418e23108a214442780d901d219cc3da8a1d0f46202c0dc8023193a101c33188fb043e079c61684e503c2) (ReplayFast.packedGroup 6 0x1a4c19884b9136a0bac4fb8845109613c42da81750f6a287401e82df057a335c11282b280b7251c02d842b081a0d4402b88ff11860ed401689ad014600dc4da85df1a4d028e4a3805b085610341a8805711fe230c1da86f3005a26b44c58037136a2d2414f87a70f5211ac4ee88590f96333c66b859480b7230c02b801b005a26b401b89b501460c944b8801b07de2f1c13e833b00b607c4186825903860b8a02dc01b12e2016c5e3833b00ae00dc1f7835b184a1c3c6de8151011a050c0548ef303020b8c57e40a9984a1c3c088832506b609f417d832705aa03ec0e18181035a2b14069860b0325016e4b8801b00ae230c02d802d135a00dc4da80a397020286345869306a5016e38884a707de0d6c088818501522bf202bc01b12e22f1c02b805b1185015e44f898b128e006c4b881f708561034334827d0426096407a83fb0506049c01689ad0b6a0f94056868b0e3e21143da80ab10a21de422686f301ce0a6c67c8197136a054c02b401b805a26b44a3898b113e18241a480a311fe0ec400d842b07be103416080af17aa08144eb87b50312168c060401b825a18244a388ff07620d244b8802d135a2f1c1608bd50aaa0e2c19d801b014a0c3461282d30e1e04ec05c80a101760bfa052c555037a067405c82cf046a0bfa00dc609005a11d4461812d128e23fc1d8834905820e2c4d6827d064a02944da801b1a321134116412d8c12251c47f83b1069200b44d6898b113e15f4096842b07be103416080af17aa08144eb87b5031203062d98ad3139a0304601412d8c12251c47f83b1069225c401689ad178e1c441608bd50aaa04b419d830b021606140d4807906522bd2051c0a312e22f1c0dd81fd039e06320ddc9470c1200b44d688c303761a4c1f481c78e32278430741bb87160e12051c9470c120d243798971005a26b444f8bc7037602f4461846f17aa0c2c0f3842b07be32d4051820f0f3106ee253849b0c1200b44d68971128e2f1c34983e90ab61c640dd88510f46183c46181fd031a15dc03381c708b1079e4a38609069200b44d680bd0aaa11bc5ea80970709073e016827d068a15dc0338533038f0e4408d41c381f6073a0d3c2eb01e902ee05d838c833b0d0423280f6831b0cec334857700ce0e440af88a104620c420abc27d0aba1eca096c3090616025a088c22f058902762b58711030a02740f38016820b0cfc2e440f987f60dcc4338cc681eb09b413982b706be0aac22240e584820c6a068c1f1044d00de0228036818f041415b8a61101a0b6c71340ad84260a22052c385006d025e0c2828500df07d40f484650339011613e832502ad00de357827d064a11b43f28326805b00dc0218971012e262c022802d07d200c40018037169a137c0ef8571064a0404245402d806e025c5e3856d01f207f4016812f105100de0528111014a01bc0268037018e136433286ab08ee09f4056869307d21c6442287691d82287445d8dd50c9902b6052831d0cca1aac01b827d01ca02b201bc6ab0cca09f4760870d052a193402380f5094e19f40688317006e267c18c40c7814a031c088c6ab0cca09f476081ff0e19031e06380a50d56199413e831d015a0c74151803704361994355806f009a11dc26c827d065a3b04386814b139e193402384a70d0a0c641a382f0818f029407280c681d31aac332827d159609fc42240e58cca0e3c7608294815b3b043f2406f8d56199413e806e814b262c04b8045118602941c482d904460fa400183b7113e0f2c1b5868b0e322114428884d143a1e8c3c787f716260dd4273837d069a03a457982651819029604b8045118602941b581c1071502961c482d900060edc44f83cb1d7e09f41b5868b0716070c21583df15962114428884d143a1e8c3fb8c9d191a321427381ef09f1025e4c580e1014a01144a38bc7012e25f40564097808a0d2404b82c1015b044447f40978ada0d240c683eb012e086c11a86cd0b360be204bc3eb0692069c47f8c3d012e0354554800f04061e644e687b510961c646ee87070d160a5c215840d0159025e2b6889f04fa025c1c5812d06fe08a453981c70b3608142158555027603941b48828838f09f417c8d6518220b4410c8649038d069e13e8669067a04b4156809704d22aa20c6c56d0bf6157c190415b81420bfa096c259060629ca052c0a5008a11e4191821b05d2251a085c309030a06aa052c04508f2251c1a48323043608d412489cf014a0fac43786cd0b36085a052c2350492273c06f81df06d61494084838a808b09f402284d90cca1aac037c06f15620d641a78ec101ea1baa037c6651d820a5410981a6808b25c4022860902b60d64037810b06862d043918d1307de023411b89cf014a09dc389818d025a129213bc3430b2e128c096c12d100501be03788c281eb3afc13e86530c9a09dc043c6850d5901be07a835906e6056c1f68ebf04fa0a344da8087064a0e4a002c06f00090346068800484df09bc00240a5814a0012003c007000907ee0fd8004840f081c00241a7834e001209fc13f000907ce0f9800483ab075400243939aea0012063c0c700090a5e14b800483ef07dc0024295852a0012099c133000904be097800481b7036c0024249849200121c7c50f000902f605e8004827b04f4002438d8e6a0012123c24700090e2e7878004870f1694002438589a2))) (q (q (ReplayFast.packedGroup 6 0x1e340bf830d0616086c1e68c2505de0c12026c00111fe0b6401883b3009a1a8c215862910a6277a039c1df0ad2157c097852700ea147a037c8ff00ce076c4da8a4b07220e8c0ae406d8e0a04d458d856500c60254248406b80020444381842a80b7076c10981a704da1b9c12c40578ad6076c19e838f055a2f5c13586550192198a017c1850612042c01781a880a30c24037404d8612076c19e838f006e06bc1818c250e220614026841b0331013600081db0502224c157818700be20a201ec1f503d203242328657034900de1c781db04820342016c4190ba9004e36f86e7043e0872003c26703be0d542928243139d000600086650d56004c386854b0aea003400382a5007a086c1098107066200b42d58001016600340508ba707da1e54428884b109e00fc036807100e61e5c3f3880b12f622ec44782e718e2045c6df8c7509e6177422781730be100b60008013054a02cc33286ab0e1a15d40068007005a058a009c0010cca1aac386854b0aea1364003802d016600f4541821b002616ac1f582a68027001c000802d1172125c63140078026001c01b804d000100de0008665156209f41758c5f19520adc022824b01b20142003c001009a004c23b8171005a136405982a5128a00f410d8007096229ac151868b006e0fa401f8e3112c622ea01bc02d00021aac332827d1172125c4d283e904420bc2003c001009a004c01e821b054a02cc23b84d901ca001c01b814f07be0e7c023c03f117500de2b580010cca1aac386827d083200dc2ea8015008d001e000804d0ad609f433280ab01ca004c01e821b054a02cc23b8171005a13641e589771116125c4d288f5000e053c603834b0d0632142cf85ad0f321e7c4e68df90f6a28743a4884b0d3a1a840dc871903da0cbc3588b2c807b000433286ab0079004e0008013009a000411e86ab0cca09f417582b70e1a01142528051888e011a022c35f01f60e02009c001009a01140098476808b02cc000401380021364009804500a2015c45588a506920ec41604057949e255a028c045000205341b6800112ae1362022c00109b21aac332802d127a125c1a482f1043600f6045829508e21c32009c001009a1364332827d01ca02ac2b5803d0026053c0228051115622c443088a513760ec400086ab0cca036c057405181da293c1d2404580021aac332827d03aa0cf41c7870d08fa0ad2009c0010cca09f4009836906ce1114223805080270004355827d008a08ec1288012808b0004332827d008a1c3c38881a1002a1114028c1d510d5011600086ab0586262201ec27d0002199405580e5005a25dc445893d092e001c0a780e9058e1a2c10d831c800f0004355802d04fa1504161883b06d208ec128821c800325c40038001005600f40228085136a1bc402d40458002001c1ac837300560fb4192803d005a26b44618693053626d42ae804510c60bea01ec9710002001c1ac837300560fb411e802d135a2dec01f8845109626d44798a1d0fce02242368275118620a463886cb034500ae1758c5f195203ec1714009867615ac01b85d507163094186807d035603dc02b81bc800325c4000802b007a001c080857703fa05b40988391064a01443718723011e00241278445010e1f3a028c577000e04040fe839108b20c94016827d00a2046c127803304b10146003810108b207f42bb83251d7e00b40af80b9165227a43e7890d080a023c25386ac807b25c401689ad0c120fa401f8007136a024406240098aee381c004809a80570004015832504fa02ac4b88007165215dc01681010e4607f40b78391011e02341a084eb023601e4035402b80020c94304827d015625c401689ad000e11244f4842b03f20f7c0914001807a182401586e1015210ac304800700620a0c23d802d08ea277c4e6884b0f421fa43cc8a1d07be0d2c05188c3064a0f2c4d6898b0e321a3434881571d3e135424a89b50f9213c468c874f089e000430b403d807a1824015c02d000e00c4141847b044611d4015403d8c12001c018802d12e2230c19289ad04fa02ac594803d0b6a0144682842a80a31554053403d84fa001c75f832501562ca437584ef0c1225c4018828308f600b423a803d08561cbc304800700620a0c23d802d08ea277c4e6884b0f3e1d243cc8a1d0f6a0f7c1a588c3079626b44c5889f0e3206e474f83571bba0c3c34584d5065e17a4193875f00a2086c10482988157093c1248258807b15ac01b80f316060e2c0c0803d1051028e30480ad01461b8405540ad9186001c018802d12c626b2055c8c3000e00c401689ad0152376421540a9800e3afc13e8215049a0e2c18d8c24814709f40038609005a0c9423a8031050611ec4d685a90146230c2a989711d7e1bac2778b5b0fd61e8c4ef842b014e0f6418481b30aa9029e20c827d1d7e1bac192802d066a079444d831f0f760dba051cb2906c2093c215822d0d160a72048c135122d016e1c480f907da0d6439181f9011a0d0c0a38ebf00aa0c94031821100b616d438d8845109e287440582e111421f0c40e854b014e15da02dc3431d7e00b41b1883b085a0522005c2bf0015015e18380330302046201ec24f0492089a01bc36108320c24048401b85d6040c08f4007928e25c400d805b027e10ac2068351009e0ae402b88ff005a26b4379898b113e08f46878037000e) (ReplayFast.packedGroup 6 0x5640aa4003801a002400380170006230c4d688ff136a28643f3884b016a251c1ac8ba706e5000e00b800d0012001c4da8001118623fc00d8947004e15440ee80031316227c5d386930662213442787f7101627146df85db147d006e44f898b01ad005e000800d00121bd4003828303b6084c0fb8015118626b44da82d908562864278835107ca1f8c3a7829b0c221a2c11540158426099c00586d90dbe1b9c4e08382801b002400388c30c1207144da4009800e0024006835906e60e2416c80118002003e1f68e20801b003400788c3128e23fc4d6898b113e0042009c37908550046003800101ce154c12e83b50dee0774145865b0d46004412b863f03a2353a008c0e70aa616c4410881910361d344e889dd1c1e21640eb8c8f0c0a127a007c00d0012001c0ed81f7113e262c4618947135a10ac1f28553106a33e42bc884510a2113440388570f6a1de4148827902ce12b4038811c801b0004004800703be13ec0cf81330aae0f7407f80050016230c4a388ff1de2343c1718315098e0644253858d0b1620cc1fd8703010210aa005c21306b90026003800b001218241f5847b118635ac4d6400982ca0022005c0090712001c09980d50016182423d82d9196e001c09980d50012002c304847b07120b64001898b113e155c0cf82dd08560d8420c85551792064425580010b620fac701885707960b5c3518851099e1e8c0c5400b8002155c099819f03be076c0058115051e017c02c84c709da04da005c1eb1d2610842c785ea8013000400385b108de002430483eb1506227c4c588c3128e26b40ee8d61016e0d242a983f514ee2ddc27a84f30f42273429e87a7003a1d2c425812102ce06dc0ca844f013e1f1c3e4876d01ba05ea004c00702660354237860905ae21443d1800f128d001e0038043000e11dc003800b05d60a94004800105e6096a004c2eb056e0114152800d0012209c05f800106621a4c396840d144a05e42ec810d1039002e000800b000e13641f482a504c2004435186931c421c647188845029a287469b88bb12ae2692008c13903be15bc18082c900ca099c02f849b093a0b940d8400b800e004c2b584d9001607d4152801100ae195400086ff12e6053c1a583df1c62005c45c8497134a00546fd879909cd005e1ef8dd9008d0056000888b12ee125c4d28dfb0f3221141ba8ddd1b3a1f5a008c001000e0a9406480130ad6004400b80150856038c02882cb04be06140cd83770c8e012401e401791ea08e4473401180020a9435181e90cae15ac09c814d071e0e1c19b868b04a61a9417e819b00a2053c565884513ae287460c81828017000400380130ad604e400d828300161bfc152801f0832195420f842100f2005c0088c7b04f60eac37383650156046200bc001002e01042c680cb031e033c082820d0755007e00082a50dfe15ac21c83390466007c01080170022046413d8dc904dd008600084390672103c06588bc803f0bd417b82cc8017006c003801309b2002c20382a50002136c62788ab127a24fc42b89d11ae5002e00384d90026006c00a842b0506016c005401580a60ec4026400b8002001c009856b02720054130803700162eac2e48bc90dce02ac4ba400b800e004c2b5813900420584015800b023219d40c0801e805700bc38887f0804301dc0d480410302061403d8005034201a44504015800e004c2b581390dfa0dbc0308015005600842a185870b9217ac1e282bf011a01a2010c139006900562b583cd059e0dbc0108543002a1512030ca1502fe06142f58542802b15ac030816100c600542f5807d0369018e2b582850b26164419483d080c306a4020818100f6111a02dc001000e004c2b581390ac610e401b814f00fe014e4558dd9127900de2b58657033a05fc01583cd02820bb40e985870209006e0008007002615ac26c801b114a23d40a580ed074a10ac01b86ff08320a944b94037800e1364009801b11ea239c1528238806b030c6cf8119011a093c01482bf09da122a015c56b002e027403e85c8804306ac0d4807b1d0d006e000856b0272053402b838f070e198c5eb868b080e1194627814f1266014c42b40138272077c2b78013060200dc03240138002077c09c8261106e3cb409982e50212043c07e80130342111a003c00700362f1c0038609000200ac1f48e21000215dc19d88ff05b200c403781db00ce01842948391182e00841d182a9039a0ac421586a506120f32015c0010aee0cec05e856b11fe196c015863b02be10ac59483df006a1954217807900c603aa01ac001017a10e419583390cae3a6c01a81310d1608340b683a904e211fc15d402b800215ac19d894712fa013426d842b080e00ac186830b184a0e2c33a870f03b20b4c1c680b902b500ae2b580a5012e0e2a003c007113e262c01588c3024e209c02d80830001016e093802b00d6209a026cd0100010026175805a800f00045e388c30c1200241f48e210c120fa447f82d90d26001c0e389ac800f157c003826701bd002630488c31316227c03989ad08ea013403a80090856021600083b713be273442587a10fd20f7c1a5865b0796341405781cb0b4616cc3da8a1d0f1606e46488ddd065e13542ca87c90ffa0a8407740098832002203ac6091186251c000825d0692196c1db856b0676136c3818407085610e41958657033a)) (q (ReplayFast.packedGroup 5 0x23fc32d863d0c861b44143837a8023076c5af400f83fa14a411f897d00dd002e07885b507d606cc78e8f2b085604a44a340098002077c13181c1027a23fc710812f07162aa40f981e2800b001400388c3001a091c004800b0e8623fc1da8946801b00041f68e2111fe0b640fb82a90855002e1238743128e002447f804d00250026123874307f6076c07a8290800b00040028003000e1bbc005889f1316230c30489ad02d20fac38d884510a2276450e87a3189e3244004803b037e196c1db808517aa026436887bd0626105a005c005000e16d44d64005800200340028261000615a40058015016219640e081df000e003c2cd85c10d46005c3498018801f0004001800d0ad2002c0038113001e04ba006c00b002a23fa005c001000a0984001800b05060704003800d0b361704304847b02fa0042006c0010ad207040ef8217064213fc08a8029090613a4254800f040d002e0008003000a0984003800b0b3618241f5871b11fe21443d1856904ce0b2402f89cf06e20354004400b8ad2085c19086e509fe04541a288fe800b000400185690382077c00384fb033e04cc0fd859b001a0f7407f80050016041c351865b04aa005c00ccf39066234ea00bc2011849003609980d5033e166c00682830c1211ec008c3eb0e363c7442887a30126012c612842b128e1554016400d833e166c099860907d6035438d88510f4600264618031016d000e00180430002000c09c80070b62003426c8245054a131400486a3174e1a4c4228a1d1a6e269445d80190022053405f400d800e000c1f5800d002e0a9400d89a511760edc6b54017800e000c00683eb054a005c006801b9c76071445c4017934a22ec47b814d1ad5003609c8ec100130c042b781df027201946ef8bab16e5000e0048003000e26d400b8125001a00fc4d640178c120fac2d880011bfa1c6a004c0030036002402a89468013000c00d80070002227c4c58017135a013c0068009018e04fc21583510b6220d442288511096213442787b504161de43f387f70cb61a4c1988b4d06660724270814508161d0451f84f302ee1d542f985f50046143401280cc803700040038003002e26b42d885650c120fac078801b11fe00744a3806d19821c1409a81f9085626743738b29049e01740b58033045209643458659053a1d1c1498e9a803b00041f5898b113e16c4294814704ba04ac1f5871a8037001c0018017135a182407883eb0506076c05e815d05b2086c1a48b0706f5005e0008565028e098c09284fb11fe18243e9801700da1c1409a8b2903c1005e00083eb1316227c294894704ba04ac16b400d87b200e2004c56500ce) (q (ReplayFast.packedGroup 1 0x400180050aee001c377860907d600244d685b501e21a8c38d884510a2212c4ec8a1d0f461f9c648800b001e09844da84f10a222fbc226852b0022) (ReplayFast.packedGroup 0 0x1c2000c23b80050002001c006804e8003)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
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
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  intro h32 h50 h56 h58 h60 h62 h63 h92 h100 h122 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u63 (R u62 (R u57 Z3106 57) 62) 63)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478474 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,Z806,Z1543,(R Z2461 u64 64)⟩,⟨⟨(R Z296 u69 69),Z3913,(R Z296 u69 69),(R Z296 u69 69)⟩,Z969,(R u100 Z1865 100),(R u101 Z2734 101)⟩,⟨⟨Z477,Z3999,Z477,Z477⟩,Z1125,(R u121 Z2102 121),(R u121 Z3039 121)⟩,⟨⟨Z631,Z4090,Z631,Z631⟩,(R (R Z1337 u92 92) u122 122),(R u37 Z2285 37),Z3477⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3792,(R u1 Z41 1),(R u1 Z41 1)⟩,Z869,Z1585,(R u121 Z2529 121)⟩,⟨⟨(R u7 Z336 7),(R Z3934 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,Z996,(R u101 Z1896 101),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨Z499,Z4021,Z499,Z499⟩,(R u71 Z1171 71),(R Z2166 u122 122),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z687,(R Z4126 u60 60),Z687,Z687⟩,Z1381,Z2333,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3866,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z905,(R u37 (R u1 Z1677 1) 37),Z2618⟩,⟨⟨(R u1 Z398 1),Z3955,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1032,(R u101 Z1936 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z543,Z4043,Z543,Z543⟩,Z1222,Z2218,Z3325⟩,⟨⟨Z728,(R Z4159 u60 60),Z728,Z728⟩,Z1484,Z2366,Z3611⟩⟩,⟨⟨⟨Z184,Z3895,Z184,Z184⟩,Z935,Z1757,(R u100 Z2676 100)⟩,⟨⟨Z450,(R Z3977 u60 60),Z450,Z450⟩,(R Z1075 u69 69),(R u56 Z2025 56),(R u121 Z2940 121)⟩,⟨⟨Z577,(R Z4066 u32 32),Z577,Z577⟩,(R u121 Z1274 121),Z2256,Z3427⟩,⟨Z776,Z1508,(R u63 Z2401 63),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3760,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u1 Z827 1),Z1564,(R u128 Z2477 128)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3920,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z973,(R u100 Z1869 100),Z2748⟩,⟨⟨Z481,Z4003,Z481,Z481⟩,Z1129,Z2117,(R u128 Z3084 128)⟩,⟨⟨Z644,Z4094,Z644,Z644⟩,Z1341,(R u101 Z2307 101),Z3508⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3823,(R u65 Z63 65),(R u65 Z63 65)⟩,Z881,(R Z1604 u127 127),Z2583⟩,⟨⟨Z360,Z3942,Z360,Z360⟩,Z1003,(R u101 (R Z1904 u69 69) 101),Z2845⟩,⟨⟨Z512,Z4026,Z512,Z512⟩,Z1177,Z2170,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z701,(R Z4134 u50 50),Z701,Z701⟩,(R Z1390 u92 92),(R u62 Z2341 62),Z3575⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3875,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z909,(R u101 (R u65 Z1703 65) 101),Z2627⟩,⟨⟨(R u65 Z422 65),Z3962,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1050,(R u101 Z1940 101),(R u57 Z2920 57)⟩,⟨⟨Z547,(R Z4050 u32 32),Z547,Z547⟩,(R u57 Z1239 57),Z2222,Z3335⟩,⟨(R u71 Z742 71),Z1489,(R Z2376 u126 126),Z3635⟩⟩,⟨⟨⟨Z188,Z3899,Z188,Z188⟩,Z947,(R Z1787 u36 36),(R u100 Z2683 100)⟩,⟨⟨Z454,Z3983,Z454,Z454⟩,Z1099,(R u100 Z2048 100),(R u121 Z2944 121)⟩,⟨⟨(R Z595 u92 92),(R Z4071 u32 32),(R Z595 u92 92),(R Z595 u92 92)⟩,(R u121 Z1280 121),(R u100 Z2260 100),Z3437⟩,⟨Z787,(R u62 Z1518 62),Z2415,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3769,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u65 Z845 65),(R u63 Z1569 63),Z2488⟩,⟨⟨(R u71 Z322 71),Z3924,(R u71 Z322 71),(R u71 Z322 71)⟩,Z980,(R u37 Z1879 37),(R u62 (R u56 Z2767 56) 62)⟩,⟨⟨Z485,Z4009,Z485,Z485⟩,(R u7 Z1146 7),(R Z2142 u58 58),(R u121 Z3150 121)⟩,⟨⟨Z652,Z4115,Z652,Z652⟩,Z1358,(R u101 Z2316 101),Z3521⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3830,(R u65 Z68 65),(R u65 Z68 65)⟩,Z894,(R u128 Z1642 128),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z367 71),Z3946,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1020 u92 92),(R u37 Z1910 37),(R u56 Z2860 56)⟩,⟨⟨Z525,(R Z4031 u60 60),Z525,Z525⟩,(R u56 Z1195 56),Z2191,(R u128 (R (R (R Z3314 u120 120) u126 126) u127 127) 128)⟩,⟨⟨Z705,(R Z4141 u50 50),Z705,Z705⟩,Z1396,(R u62 Z2345 62),Z3583⟩⟩,⟨⟨⟨Z158,Z3879,Z158,Z158⟩,Z915,(R u100 Z1749 100),Z2643⟩,⟨⟨(R u65 Z431 65),Z3966,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1056,(R u37 (R u7 Z1971 7) 37),(R u57 Z2927 57)⟩,⟨⟨Z558,Z4055,Z558,Z558⟩,(R u57 Z1248 57),Z2230,Z3352⟩,⟨(R u71 Z751 71),Z1496,(R Z2381 u126 126),Z3651⟩⟩,⟨⟨⟨Z264,Z3903,Z264,Z264⟩,Z954,(R u100 Z1846 100),(R u100 Z2693 100)⟩,⟨⟨Z459,Z3988,Z459,Z459⟩,Z1106,(R u57 Z2067 57),(R u63 (R u57 Z3011 57) 63)⟩,⟨⟨Z599,(R (R Z4076 u32 32) u60 60),Z599,Z599⟩,Z1300,(R u100 Z2264 100),Z3445⟩,⟨Z796,Z1528,Z2439,Z3719⟩⟩⟩,⟨⟨⟨⟨Z35,Z3786,Z35,Z35⟩,Z859,Z1580,(R u121 Z2516 121)⟩,⟨⟨(R u71 Z332 71),(R Z3928 u50 50),(R u71 Z332 71),(R u71 Z332 71)⟩,Z991,(R u101 Z1890 101),(R (R Z2800 u120 120) u126 126)⟩,⟨⟨Z490,(R Z4014 u60 60),Z490,Z490⟩,(R u71 Z1163 71),Z2152,(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z679,Z4119,Z679,Z679⟩,Z1364,Z2325,Z3563⟩⟩,⟨⟨⟨Z87,Z3837,Z87,Z87⟩,Z901,(R Z1653 u92 92),Z2606⟩,⟨⟨Z386,Z3951,Z386,Z386⟩,Z1025,Z1931,(R u56 Z2869 56)⟩,⟨⟨Z535,Z4039,Z535,Z535⟩,Z1210,Z2196,Z3321⟩,⟨⟨(R u7 Z720 7),Z4148,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1416 u32 32) u60 60),Z2351,Z3593⟩⟩,⟨⟨⟨Z179,Z3883,Z179,Z179⟩,Z922,(R u100 Z1753 100),Z2647⟩,⟨⟨Z443,Z3972,Z443,Z443⟩,Z1067,(R u101 (R u71 Z1997 71) 101),(R u121 Z2936 121)⟩,⟨⟨Z570,(R Z4059 u50 50),Z570,Z570⟩,(R u121 Z1265 121),Z2252,Z3385⟩,⟨Z765,Z1500,(R u63 Z2388 63),Z3666⟩⟩,⟨⟨⟨Z287,Z3908,Z287,Z287⟩,Z964,(R u100 Z1854 100),(R u37 Z2719 37)⟩,⟨⟨Z470,Z3992,Z470,Z470⟩,Z1120,(R u57 Z2080 57),(R u57 Z3015 57)⟩,⟨⟨(R Z621 u5 5),Z4086,(R Z621 u5 5),(R Z621 u5 5)⟩,(R Z1312 u58 58),Z2268,Z3458⟩,⟨Z801,Z1534,(R Z2456 u64 64),Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3757,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z811,(R Z1551 u126 126),(R u128 Z2469 128)⟩,⟨⟨(R u7 Z306 7),Z3914,(R u7 Z306 7),(R u7 Z306 7)⟩,Z970,(R u100 Z1866 100),(R u101 Z2736 101)⟩,⟨⟨Z478,Z4000,Z478,Z478⟩,Z1126,(R u121 Z2106 121),(R u121 Z3040 121)⟩,⟨⟨Z632,(R Z4091 u50 50),Z632,Z632⟩,(R (R Z1338 u92 92) u122 122),(R u37 Z2291 37),Z3488⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3795,(R u1 Z43 1),(R u1 Z43 1)⟩,Z875,Z1590,(R u121 Z2532 121)⟩,⟨⟨(R u7 Z339 7),Z3939,(R u7 Z339 7),(R u7 Z339 7)⟩,Z997,(R u101 Z1898 101),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨Z500,Z4023,Z500,Z500⟩,(R u71 Z1172 71),(R Z2167 u122 122),(R u63 Z3231 63)⟩,⟨⟨Z689,(R Z4127 u60 60),Z689,Z689⟩,Z1387,(R u62 Z2335 62),Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3868,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z906,(R u37 (R u1 Z1678 1) 37),Z2619⟩,⟨⟨(R u65 Z415 65),(R Z3957 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1041,(R u101 Z1937 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨Z544,(R Z4044 u50 50),Z544,Z544⟩,Z1225,Z2219,Z3327⟩,⟨(R u71 Z733 71),Z1485,Z2368,Z3613⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3896,(R u100 Z185 100),(R u100 Z185 100)⟩,Z940,Z1758,Z2677⟩,⟨⟨Z451,Z3980,Z451,Z451⟩,Z1076,(R u56 Z2027 56),(R u121 Z2941 121)⟩,⟨⟨Z579,(R Z4068 u32 32),Z579,Z579⟩,(R u121 Z1276 121),(R u100 Z2257 100),Z3432⟩,⟨(R Z779 u32 32),(R u62 Z1509 62),Z2404,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3762,(R u65 Z23 65),(R u65 Z23 65)⟩,Z833,Z1565,(R u128 Z2480 128)⟩,⟨⟨(R u71 Z319 71),Z3921,(R u71 Z319 71),(R u71 Z319 71)⟩,Z974,(R u100 Z1870 100),Z2753⟩,⟨⟨Z482,Z4004,Z482,Z482⟩,(R u7 Z1137 7),(R Z2138 u58 58),(R u128 Z3095 128)⟩,⟨⟨(R Z647 u69 69),(R Z4097 u60 60),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1347,(R u101 Z2310 101),Z3509⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3826,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z887 u50 50),(R Z1605 u127 127),Z2586⟩,⟨⟨(R u71 Z362 71),Z3943,(R u71 Z362 71),(R u71 Z362 71)⟩,(R Z1017 u92 92),Z1905,(R (R Z2853 u120 120) u127 127)⟩,⟨⟨Z515,Z4027,Z515,Z515⟩,Z1182,Z2175,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z702,Z4135,Z702,Z702⟩,(R Z1391 u92 92),Z2342,Z3577⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3876,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z910,(R u101 (R u65 Z1704 65) 101),Z2639⟩,⟨⟨(R u65 Z424 65),Z3963,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1051,(R u101 Z1941 101),(R u57 Z2921 57)⟩,⟨⟨Z549,Z4051,Z549,Z549⟩,(R u57 Z1242 57),Z2223,Z3337⟩,⟨(R u71 Z745 71),Z1493,(R Z2378 u126 126),Z3644⟩⟩,⟨⟨⟨Z247,Z3900,Z247,Z247⟩,Z948,(R Z1788 u36 36),(R u100 Z2687 100)⟩,⟨⟨Z455,(R Z3984 u32 32),Z455,Z455⟩,Z1102,(R u100 Z2055 100),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨(R Z596 u92 92),(R Z4072 u32 32),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1288,Z2261,Z3439⟩,⟨Z790,(R u62 Z1519 62),(R Z2432 u127 127),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3773,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u65 Z849 65),(R u63 Z1571 63),(R u57 Z2499 57)⟩,⟨⟨(R u71 Z327 71),Z3925,(R u71 Z327 71),(R u71 Z327 71)⟩,Z981,(R u37 Z1880 37),(R u62 (R u56 Z2768 56) 62)⟩,⟨⟨Z486,Z4010,Z486,Z486⟩,(R u7 Z1149 7),(R Z2143 u58 58),(R (R Z3155 u126 126) u127 127)⟩,⟨⟨Z659,Z4116,Z659,Z659⟩,Z1359,(R u101 Z2317 101),Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3832,(R u65 Z69 65),(R u65 Z69 65)⟩,Z895,(R u128 Z1647 128),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z368 71),Z3947,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1021 u92 92),(R u37 Z1912 37),(R u56 Z2862 56)⟩,⟨⟨Z526,Z4034,Z526,Z526⟩,(R u56 Z1198 56),Z2193,Z3317⟩,⟨⟨(R u7 Z713 7),Z4142,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1397,(R u62 Z2346 62),Z3585⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3880,(R Z163 u36 36),(R Z163 u36 36)⟩,Z917,(R u100 Z1750 100),Z2644⟩,⟨⟨Z436,Z3967,Z436,Z436⟩,Z1058,(R u37 (R u7 Z1973 7) 37),(R u57 Z2928 57)⟩,⟨⟨Z565,Z4056,Z565,Z565⟩,(R u57 Z1250 57),Z2236,Z3375⟩,⟨Z754,Z1497,Z2382,Z3661⟩⟩,⟨⟨⟨Z267,Z3904,Z267,Z267⟩,Z956,(R u100 Z1848 100),Z2700⟩,⟨⟨Z460,Z3989,Z460,Z460⟩,Z1112,(R u57 Z2070 57),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z602,Z4082,Z602,Z602⟩,Z1302,Z2265,Z3447⟩,⟨Z797,Z1529,Z2440,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3787,(R u1 Z38 1),(R u1 Z38 1)⟩,Z864,Z1581,(R u121 Z2519 121)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3929,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z992,(R u101 Z1891 101),(R (R Z2803 u120 120) u126 126)⟩,⟨⟨Z491,Z4017,Z491,Z491⟩,(R u71 Z1165 71),Z2156,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z680,(R Z4120 u50 50),Z680,Z680⟩,Z1365,Z2329,Z3564⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,Z902,Z1659,Z2613⟩,⟨⟨Z387,Z3952,Z387,Z387⟩,Z1027,(R u101 Z1932 101),(R u56 Z2871 56)⟩,⟨⟨Z538,Z4040,Z538,Z538⟩,Z1213,Z2200,Z3322⟩,⟨⟨(R u7 Z722 7),(R Z4150 u60 60),(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1469 u61 61),Z2356,Z3596⟩⟩,⟨⟨⟨Z181,Z3884,Z181,Z181⟩,Z924,(R u100 Z1754 100),(R u56 Z2654 56)⟩,⟨⟨Z444,Z3973,Z444,Z444⟩,(R Z1072 u69 69),(R u101 (R u71 Z1999 71) 101),(R u121 Z2937 121)⟩,⟨⟨Z571,Z4060,Z571,Z571⟩,(R u121 Z1268 121),Z2253,Z3386⟩,⟨Z769,Z1505,Z2389,Z3668⟩⟩,⟨⟨⟨Z290,(R Z3909 u32 32),Z290,Z290⟩,Z966,(R u100 Z1858 100),(R Z2722 u61 61)⟩,⟨⟨Z472,(R Z3993 u50 50),Z472,Z472⟩,Z1121,(R u121 Z2093 121),(R u121 Z3027 121)⟩,⟨⟨(R Z625 u5 5),Z4087,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1313 u58 58),(R u100 Z2269 100),Z3467⟩,⟨Z802,Z1537,(R Z2458 u64 64),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3758,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u1 Z814 1),(R Z1552 u126 126),(R u128 Z2473 128)⟩,⟨⟨(R u7 Z315 7),Z3918,(R u7 Z315 7),(R u7 Z315 7)⟩,Z971,(R u100 Z1867 100),(R u101 Z2740 101)⟩,⟨⟨Z479,Z4001,Z479,Z479⟩,Z1127,(R u121 Z2109 121),(R u121 Z3041 121)⟩,⟨⟨Z635,(R Z4092 u50 50),Z635,Z635⟩,(R Z1339 u122 122),(R Z2299 u61 61),Z3500⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3801,(R u1 Z44 1),(R u1 Z44 1)⟩,Z876,Z1591,Z2570⟩,⟨⟨(R u7 Z340 7),Z3940,(R u7 Z340 7),(R u7 Z340 7)⟩,Z999,(R u101 Z1899 101),(R u56 Z2813 56)⟩,⟨⟨Z503,Z4024,Z503,Z503⟩,(R u71 Z1174 71),(R Z2168 u122 122),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z693,Z4132,Z693,Z693⟩,(R Z1388 u92 92),(R u62 Z2339 62),Z3572⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3873,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z907,(R u101 (R u65 Z1692 65) 101),Z2620⟩,⟨⟨(R u65 Z418 65),Z3960,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1046 u5 5),(R u101 Z1938 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨Z545,Z4045,Z545,Z545⟩,(R Z1232 u120 120),Z2220,Z3328⟩,⟨(R u71 Z736 71),Z1487,Z2370,Z3620⟩⟩,⟨⟨⟨(R u100 Z186 100),Z3897,(R u100 Z186 100),(R u100 Z186 100)⟩,Z943,Z1763,(R u100 Z2681 100)⟩,⟨⟨Z452,Z3981,Z452,Z452⟩,Z1091,(R u56 Z2031 56),(R u121 Z2942 121)⟩,⟨⟨(R Z593 u92 92),(R Z4069 u32 32),(R Z593 u92 92),(R Z593 u92 92)⟩,(R u121 Z1277 121),(R u100 Z2258 100),Z3433⟩,⟨(R Z782 u32 32),(R u62 Z1510 62),Z2409,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u65 Z840 65),(R u63 Z1566 63),(R u128 Z2481 128)⟩,⟨⟨(R u71 Z320 71),Z3922,(R u71 Z320 71),(R u71 Z320 71)⟩,Z977,(R u37 Z1873 37),(R u62 (R u56 Z2755 56) 62)⟩,⟨⟨Z483,Z4007,Z483,Z483⟩,(R u7 Z1143 7),(R Z2140 u58 58),(R (R Z3102 u92 92) u122 122)⟩,⟨⟨(R Z649 u69 69),(R Z4098 u60 60),(R Z649 u69 69),(R Z649 u69 69)⟩,Z1352,(R u101 Z2311 101),Z3512⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3827,(R u65 Z65 65),(R u65 Z65 65)⟩,Z891,(R u128 Z1636 128),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z365 71),Z3944,(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1018 u92 92),(R u37 Z1906 37),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z522,(R Z4028 u50 50),Z522,Z522⟩,(R u56 Z1186 56),Z2179,(R u128 Z3309 128)⟩,⟨⟨Z703,(R Z4137 u60 60),Z703,Z703⟩,(R Z1392 u92 92),(R u62 Z2343 62),Z3578⟩⟩,⟨⟨⟨Z141,Z3877,Z141,Z141⟩,Z911,Z1712,Z2641⟩,⟨⟨(R u65 Z428 65),Z3964,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1053,Z1957,(R u57 Z2922 57)⟩,⟨⟨Z552,Z4052,Z552,Z552⟩,(R u57 Z1244 57),Z2224,Z3339⟩,⟨(R u71 Z748 71),Z1494,(R Z2379 u126 126),Z3645⟩⟩,⟨⟨⟨Z261,Z3901,Z261,Z261⟩,Z950,(R u100 Z1799 100),Z2688⟩,⟨⟨Z456,Z3985,Z456,Z456⟩,Z1103,(R Z2061 u120 120),Z2999⟩,⟨⟨(R Z597 u92 92),(R (R Z4073 u32 32) u50 50),(R Z597 u92 92),(R Z597 u92 92)⟩,Z1294,Z2262,Z3441⟩,⟨Z794,(R u62 Z1520 62),(R Z2434 u127 127),Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3774,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u65 Z851 65),(R u63 Z1572 63),(R u57 Z2503 57)⟩,⟨⟨(R u71 Z328 71),Z3926,(R u71 Z328 71),(R u71 Z328 71)⟩,Z985,(R u37 (R Z1888 u5 5) 37),Z2786⟩,⟨⟨Z487,(R Z4011 u50 50),Z487,Z487⟩,(R u71 Z1158 71),Z2145,(R u62 Z3178 62)⟩,⟨⟨Z675,Z4117,Z675,Z675⟩,Z1362,(R u101 Z2320 101),Z3531⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3833,(R u65 Z70 65),(R u65 Z70 65)⟩,Z897,(R u128 Z1648 128),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z369 71),Z3949,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1022 u92 92),(R u37 Z1913 37),(R u56 Z2863 56)⟩,⟨⟨Z529,(R Z4035 u32 32),Z529,Z529⟩,(R u56 Z1201 56),Z2194,Z3318⟩,⟨⟨(R u7 Z714 7),(R Z4144 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1402,(R u62 Z2348 62),Z3589⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3881,(R Z164 u36 36),(R Z164 u36 36)⟩,Z919,(R u100 Z1751 100),Z2645⟩,⟨⟨Z440,Z3970,Z440,Z440⟩,Z1060,(R u37 (R u7 Z1974 7) 37),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨Z568,Z4057,Z568,Z568⟩,(R u57 Z1251 57),Z2250,Z3382⟩,⟨Z758,Z1498,Z2383,Z3663⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3906,(R Z269 u5 5),(R Z269 u5 5)⟩,Z958,(R u100 Z1850 100),(R u37 Z2710 37)⟩,⟨⟨Z467,Z3990,Z467,Z467⟩,Z1114,(R u57 Z2074 57),(R u57 Z3013 57)⟩,⟨⟨Z605,Z4084,Z605,Z605⟩,(R Z1310 u58 58),(R u100 Z2266 100),Z3449⟩,⟨Z798,Z1531,Z2444,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3789,(R u1 Z39 1),(R u1 Z39 1)⟩,Z865,Z1582,(R u121 Z2523 121)⟩,⟨⟨Z334,Z3930,Z334,Z334⟩,Z994,(R u101 Z1892 101),Z2806⟩,⟨⟨Z493,Z4018,Z493,Z493⟩,(R u71 Z1167 71),Z2158,(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩,⟨⟨Z682,(R Z4121 u50 50),Z682,Z682⟩,Z1366,Z2330,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3854,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z903,(R u37 (R u1 Z1666 1) 37),Z2615⟩,⟨⟨(R u1 Z389 1),Z3953,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1028,(R u101 Z1933 101),(R u56 Z2875 56)⟩,⟨⟨Z540,Z4041,Z540,Z540⟩,Z1219,Z2205,Z3323⟩,⟨⟨(R u7 Z723 7),(R Z4153 u50 50),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1470 u61 61),Z2359,Z3609⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3885,(R u100 Z182 100),(R u100 Z182 100)⟩,Z926,Z1755,(R (R (R Z2671 u36 36) u50 50) u60 60)⟩,⟨⟨Z446,(R Z3974 u50 50),Z446,Z446⟩,(R Z1073 u69 69),(R u101 (R u71 Z2000 71) 101),(R u121 Z2938 121)⟩,⟨⟨Z572,(R Z4062 u60 60),Z572,Z572⟩,(R u121 Z1270 121),(R u100 Z2254 100),Z3390⟩,⟨Z771,Z1506,(R u63 Z2392 63),Z3670⟩⟩,⟨⟨⟨Z293,(R Z3910 u32 32),Z293,Z293⟩,Z967,(R u100 Z1859 100),(R u101 Z2729 101)⟩,⟨⟨Z473,Z3994,Z473,Z473⟩,Z1123,(R u121 Z2096 121),(R u121 Z3028 121)⟩,⟨⟨Z626,Z4088,Z626,Z626⟩,(R Z1314 u58 58),Z2276,Z3469⟩,⟨Z803,Z1538,(R Z2459 u64 64),Z3752⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3759,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u1 Z817 1),Z1553,(R u128 Z2475 128)⟩,⟨⟨(R u7 Z316 7),Z3919,(R u7 Z316 7),(R u7 Z316 7)⟩,Z972,(R u100 Z1868 100),(R u101 Z2742 101)⟩,⟨⟨Z480,(R Z4002 u32 32),Z480,Z480⟩,Z1128,Z2112,(R u128 Z3083 128)⟩,⟨⟨Z637,Z4093,Z637,Z637⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2304 101),Z3505⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3806,(R u1 Z45 1),(R u1 Z45 1)⟩,Z878,(R Z1603 u127 127),Z2571⟩,⟨⟨(R u7 Z343 7),Z3941,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1002,(R u101 Z1901 101),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨Z509,Z4025,Z509,Z509⟩,(R u71 Z1175 71),(R Z2169 u122 122),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z699,Z4133,Z699,Z699⟩,(R Z1389 u92 92),Z2340,Z3574⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3874,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z908,(R u101 (R u65 Z1698 65) 101),Z2625⟩,⟨⟨(R u65 Z421 65),Z3961,(R u65 Z421 65),(R u65 Z421 65)⟩,(R Z1049 u5 5),(R u101 Z1939 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨Z546,(R Z4047 u60 60),Z546,Z546⟩,Z1235,Z2221,Z3333⟩,⟨(R u71 Z739 71),Z1488,Z2373,Z3632⟩⟩,⟨⟨⟨(R u100 Z187 100),Z3898,(R u100 Z187 100),(R u100 Z187 100)⟩,Z945,Z1765,Z2682⟩,⟨⟨Z453,Z3982,Z453,Z453⟩,Z1098,(R Z2033 u36 36),(R u121 Z2943 121)⟩,⟨⟨Z594,(R Z4070 u32 32),Z594,Z594⟩,(R u121 Z1279 121),Z2259,Z3434⟩,⟨Z785,Z1517,Z2412,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u65 Z843 65),(R u63 Z1568 63),Z2483⟩,⟨⟨(R u71 Z321 71),Z3923,(R u71 Z321 71),(R u71 Z321 71)⟩,Z979,(R u37 Z1876 37),(R u62 Z2762 62)⟩,⟨⟨Z484,Z4008,Z484,Z484⟩,(R u7 Z1145 7),(R Z2141 u58 58),(R u121 Z3149 121)⟩,⟨⟨(R Z651 u69 69),Z4114,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1353,(R u101 Z2313 101),Z3515⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,(R u65 Z66 65),(R u65 Z66 65)⟩,Z892,(R u128 Z1641 128),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z366 71),(R Z3945 u32 32),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1019,(R u37 Z1908 37),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨Z523,Z4029,Z523,Z523⟩,(R u56 Z1189 56),Z2188,(R u128 (R (R (R Z3311 u120 120) u126 126) u127 127) 128)⟩,⟨⟨Z704,Z4140,Z704,Z704⟩,Z1393,Z2344,Z3579⟩⟩,⟨⟨⟨Z155,Z3878,Z155,Z155⟩,Z913,(R (R Z1735 u36 36) u50 50),Z2642⟩,⟨⟨(R u65 Z430 65),(R Z3965 u32 32),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1054,(R u37 (R u7 Z1962 7) 37),(R u57 Z2926 57)⟩,⟨⟨Z557,Z4054,Z557,Z557⟩,(R u57 Z1245 57),Z2227,Z3351⟩,⟨(R u71 Z749 71),Z1495,(R Z2380 u126 126),Z3647⟩⟩,⟨⟨⟨Z263,Z3902,Z263,Z263⟩,Z952,Z1817,(R u100 Z2689 100)⟩,⟨⟨Z457,Z3986,Z457,Z457⟩,Z1105,Z2064,(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨(R Z598 u92 92),(R Z4074 u32 32),(R Z598 u92 92),(R Z598 u92 92)⟩,Z1299,(R u100 Z2263 100),Z3443⟩,⟨Z795,Z1527,Z2435,Z3718⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3784,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u65 Z853 65),(R Z1574 u32 32),(R Z2511 u50 50)⟩,⟨⟨(R u71 Z330 71),(R Z3927 u50 50),(R u71 Z330 71),(R u71 Z330 71)⟩,Z986,(R u101 Z1889 101),Z2798⟩,⟨⟨Z488,Z4012,Z488,Z488⟩,(R u71 Z1161 71),Z2148,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64)⟩,⟨⟨Z678,Z4118,Z678,Z678⟩,Z1363,(R u101 Z2322 101),Z3534⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3835,(R u65 Z71 65),(R u65 Z71 65)⟩,Z899,(R u128 Z1652 128),Z2594⟩,⟨⟨(R u71 Z370 71),Z3950,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1023,(R u37 Z1915 37),(R u56 Z2865 56)⟩,⟨⟨Z531,Z4037,Z531,Z531⟩,Z1209,Z2195,Z3319⟩,⟨⟨(R u7 Z716 7),(R Z4147 u50 50),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1408,(R u62 Z2349 62),Z3591⟩⟩,⟨⟨⟨Z178,Z3882,Z178,Z178⟩,Z921,(R u100 Z1752 100),Z2646⟩,⟨⟨Z441,Z3971,Z441,Z441⟩,Z1064,(R u101 (R u71 Z1988 71) 101),(R u121 Z2935 121)⟩,⟨⟨Z569,Z4058,Z569,Z569⟩,(R u57 Z1253 57),(R u100 Z2251 100),Z3384⟩,⟨Z759,Z1499,(R u63 Z2385 63),Z3665⟩⟩,⟨⟨⟨Z285,Z3907,Z285,Z285⟩,Z961,(R u100 Z1853 100),(R u37 Z2716 37)⟩,⟨⟨Z469,Z3991,Z469,Z469⟩,Z1118,(R u57 Z2076 57),(R u57 Z3014 57)⟩,⟨⟨Z609,Z4085,Z609,Z609⟩,(R Z1311 u58 58),(R u100 Z2267 100),Z3456⟩,⟨Z800,Z1532,Z2450,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3791,(R u1 Z40 1),(R u1 Z40 1)⟩,Z866,Z1584,(R u121 Z2525 121)⟩,⟨⟨(R u7 Z335 7),(R Z3933 u60 60),(R u7 Z335 7),(R u7 Z335 7)⟩,Z995,(R u101 Z1895 101),(R u56 Z2807 56)⟩,⟨⟨Z496,(R Z4019 u32 32),Z496,Z496⟩,(R u71 Z1169 71),(R Z2164 u122 122),(R u62 (R (R Z3183 u58 58) u61 61) 62)⟩,⟨⟨Z683,Z4123,Z683,Z683⟩,Z1367,(R u62 Z2332 62),Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3861,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z904,(R u37 (R u1 Z1672 1) 37),Z2616⟩,⟨⟨(R u1 Z392 1),(R Z3954 u50 50),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1030,(R u101 Z1934 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨Z541,Z4042,Z541,Z541⟩,Z1220,Z2217,Z3324⟩,⟨⟨(R u7 Z725 7),(R (R Z4155 u50 50) u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1472 u61 61),Z2362,Z3610⟩⟩,⟨⟨⟨(R u100 Z183 100),Z3886,(R u100 Z183 100),(R u100 Z183 100)⟩,Z932,Z1756,Z2675⟩,⟨⟨Z447,Z3975,Z447,Z447⟩,(R Z1074 u69 69),Z2011,(R u121 Z2939 121)⟩,⟨⟨Z574,(R Z4065 u32 32),Z574,Z574⟩,(R u121 Z1271 121),Z2255,Z3397⟩,⟨Z773,(R u62 Z1507 62),(R u63 Z2394 63),Z3677⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3912,(R Z295 u69 69),(R Z295 u69 69)⟩,Z968,(R u100 Z1860 100),(R u101 Z2732 101)⟩,⟨⟨Z476,(R Z3996 u60 60),Z476,Z476⟩,Z1124,(R u121 Z2100 121),(R u121 Z3029 121)⟩,⟨⟨Z628,Z4089,Z628,Z628⟩,(R (R Z1336 u92 92) u122 122),(R u37 Z2278 37),Z3475⟩,⟨Z804,Z1540,(R Z2460 u64 64),Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478474 ok2478474)
