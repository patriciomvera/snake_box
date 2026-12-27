import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2446916 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3228003) (lf 155653) (lf 155653)) (lf 25841275035683) (lf 14832771277) (lf 57731139051561)) (node (node (lf 647185) (lf 102265050841116) (lf 647185) (lf 647185)) (lf 1062946280693907620) (lf 8191327264458147414166) (lf 110621361574202983892762670)) (node (node (lf 118208171548823) (lf 126456320278586) (lf 118208171548823) (lf 118208171548823)) (lf 2287666513556575436826) (lf 51132995575837) (lf 17114816699)) (node (node (lf 14966579351) (lf 139653412798566) (lf 14966579351) (lf 14966579351)) (lf 97926681079912863791333380) (lf 1859683) (lf 3211543))) (node (node (node (lf 4630814725) (lf 11543085063) (lf 4630814725) (lf 4630814725)) (lf 1384489) (lf 1827023) (lf 7315742763)) (node (node (lf 1187857) (lf 11274838056) (lf 1187857) (lf 1187857)) (lf 16040468655) (lf 6510288981) (lf 974899)) (node (node (lf 14563877015) (lf 15435874371) (lf 14563877015) (lf 14563877015)) (lf 1423171021246398492) (lf 139103053717661) (lf 140754468946156)) (node (lf 10805813401) (lf 98531217821735768159698950) (lf 59930162520101) (lf 3227943))) (node (node (node (lf 1630343) (lf 14362001415) (lf 1630343) (lf 1630343)) (lf 1400875) (lf 5839167571) (lf 59930565189677)) (node (node (lf 14027202705) (lf 109962706092076) (lf 14027202705) (lf 14027202705)) (lf 11879702701) (lf 123709622493337) (lf 1859763)) (node (node (lf 981871590655615122) (lf 14228774996) (lf 981871590655615122) (lf 981871590655615122)) (lf 105015911309487) (lf 123710025195735) (lf 9445881521099734106334)) (node (lf 11476967587) (lf 128107668971721) (lf 61029808365639) (lf 3309887))) (node (node (node (lf 110512261243017) (lf 102264782405656) (lf 110512261243017) (lf 110512261243017)) (lf 129205167022243) (lf 50583441154116) (lf 139104127590573)) (node (node (lf 10537345157) (lf 14228570196) (lf 10537345157) (lf 10537345157)) (lf 12550824099) (lf 16846119067) (lf 2056315)) (node (node (lf 4228128799) (lf 126458065109076) (lf 4228128799) (lf 4228128799)) (lf 581699) (lf 436900847076180000) (lf 3285391)) (node (lf 11342749859) (lf 1794255) (lf 1908841) (lf 3293515)))) (node (node (node (node (lf 1106053) (lf 3285391) (lf 1106053) (lf 1106053)) (lf 10847144907794593103878) (lf 13758931085) (lf 7047028777)) (node (node (lf 647215) (lf 10469629980) (lf 647215) (lf 647215)) (lf 1433647) (lf 9076798001593970114710) (lf 1144045712696787118)) (node (node (lf 118209782210711) (lf 13423370312) (lf 118209782210711) (lf 118209782210711)) (lf 4501275802401721630746) (lf 123709890978005) (lf 2072701)) (node (lf 53328528793629) (lf 112713432342661) (lf 7181492323) (lf 3195163))) (node (node (node (lf 1155205) (lf 12482723847) (lf 1155205) (lf 1155205)) (lf 468400752277372964) (lf 5436448841) (lf 4501501009324950700074)) (node (node (lf 5435957257) (lf 13892911144) (lf 5435957257) (lf 5435957257)) (lf 12819226791) (lf 5973385241) (lf 811091)) (node (node (lf 1269787) (lf 17046683715) (lf 1269787) (lf 1269787)) (lf 69823216705567) (lf 9298167940976811278492) (lf 2089087)) (node (lf 10805780625) (lf 8486466157489704943750) (lf 486445941139456036) (lf 3244331))) (node (node (node (lf 22541666230281) (lf 15301640199) (lf 22541666230281) (lf 22541666230281)) (lf 58826892337187) (lf 14698586323) (lf 7315693613)) (node (node (lf 369322658980085779) (lf 117659287601196) (lf 369322658980085779) (lf 369322658980085779)) (lf 11879653521) (lf 1008925627771322520) (lf 1040503)) (node (node (lf 51131384602653) (lf 15034081376) (lf 51131384602653) (lf 51131384602653)) (lf 140200551833759) (lf 140202833862815) (lf 9445881518900173848766)) (node (lf 8338730055520019054755) (lf 8560262138234951729288) (lf 4353900032388126785574) (lf 3227973))) (node (node (node (lf 24740957921293) (lf 10201194520) (lf 24740957921293) (lf 24740957921293)) (lf 26941055131685) (lf 990910679573217476) (lf 1135037413930598572)) (node (node (lf 1745049) (lf 15436529766) (lf 1745049) (lf 1745049)) (lf 105015642742935) (lf 68725987057755) (lf 8389615675)) (node (node (lf 4228112407) (lf 125358687682646) (lf 4228112407) (lf 4228112407)) (lf 1630403) (lf 141302345490653) (lf 3178761)) (node (lf 15369281699) (lf 1925339) (lf 57731273498665) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (lf 127005875314855) (lf 8707854109071898083468) (lf 128108474212521)) (node (node (lf 1433745) (lf 123155772080156) (lf 1433745) (lf 1433745)) (lf 4228243499) (lf 48934106603545) (lf 7315529777)) (node (node (lf 1253401) (lf 14227767363) (lf 1253401) (lf 1253401)) (lf 1126004372998078634) (lf 139103053766813) (lf 68727664902204)) (node (lf 53328528777233) (lf 125908377247941) (lf 15504023779) (lf 3211553))) (node (node (node (lf 1105927) (lf 1597575) (lf 1105927) (lf 1105927)) (lf 468400752277356552) (lf 5436416017) (lf 15906726059)) (node (node (lf 10805715085) (lf 125355600674856) (lf 10805715085) (lf 10805715085)) (lf 26941189365801) (lf 5973286937) (lf 2056439)) (node (node (lf 32437673615379) (lf 116561655005256) (lf 32437673615379) (lf 32437673615379)) (lf 12819325103) (lf 69825498701911) (lf 572024230805094494)) (node (lf 8264866511433774596240) (lf 3837319128084159971396) (lf 130307766132901) (lf 3178801))) (node (node (node (lf 79791760533807327459983364) (lf 16912449543) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 10994520702001000833058) (lf 14698569875) (lf 68726792429645)) (node (node (lf 1728659) (lf 138550008840236) (lf 1728659) (lf 1728659)) (lf 3959840787) (lf 14967087323) (lf 8523800663)) (node (node (lf 10805813403) (lf 15436734566) (lf 10805813403) (lf 10805813403)) (lf 12752126112) (lf 9371954918371161129118) (lf 17249067233)) (node (lf 55528357404707) (lf 745551) (lf 128108608413863) (lf 3211591))) (node (node (node (lf 9887797121270329483268) (lf 123155503644696) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 59927477723173) (lf 4353854988144777773078) (lf 1957999)) (node (node (lf 954848893111255172) (lf 13087752250) (lf 954848893111255172) (lf 954848893111255172)) (lf 1107986125593821334) (lf 68725718605853) (lf 8255266875)) (node (node (lf 10805829787) (lf 125359358771296) (lf 10805829787) (lf 10805829787)) (lf 46734412161093) (lf 141302345441441) (lf 3244301)) (node (lf 11342749829) (lf 6241787981) (lf 7047274569) (lf 3178845)))) (node (node (node (node (lf 1597603) (lf 10469212167) (lf 1597603) (lf 1597603)) (lf 6715398561535624495238) (lf 778319) (lf 128108407095464)) (node (node (lf 1433759) (lf 139648446742556) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 5973401673) (lf 59380607877168)) (node (node (lf 396334361072549896) (lf 15033172035) (lf 396334361072549896) (lf 396334361072549896)) (lf 33539064438813) (lf 139103322218701) (lf 141304224768237)) (node (lf 10805829789) (lf 1630279) (lf 15504007331) (lf 3227941))) (node (node (node (lf 581639) (lf 1105999) (lf 581639) (lf 581639)) (lf 1044931881915957412) (lf 114912724066449) (lf 7315742821)) (node (node (lf 11879456905) (lf 12215222316) (lf 11879456905) (lf 11879456905)) (lf 3288703017) (lf 123709622509769) (lf 2056419)) (node (node (lf 102814874558611) (lf 126457259802696) (lf 102814874558611) (lf 102814874558611)) (lf 12819292319) (lf 69825364451359) (lf 572022031244836926)) (node (lf 6644080675) (lf 119310502125765) (lf 1044961022799544484) (lf 3277117))) (node (node (node (lf 110512261111941) (lf 85772107743256) (lf 110512261111941) (lf 110512261111941)) (lf 102815948431523) (lf 414379549934633028) (lf 139104127639781)) (node (node (lf 14295441555) (lf 1597622) (lf 14295441555) (lf 14295441555)) (lf 1466515) (lf 14967070931) (lf 17114783927)) (node (node (lf 990879889489084556) (lf 17047347326) (lf 990879889489084556) (lf 990879889489084556)) (lf 140750240481440) (lf 53332690051105) (lf 3187075)) (node (lf 55528357404677) (lf 1695949) (lf 8781695141208057757862) (lf 3162443))) (node (node (node (lf 112711552966797) (lf 139648178307096) (lf 112711552966797) (lf 112711552966797)) (lf 3984766962290204639244) (lf 122610110881943) (lf 8523735143)) (node (node (lf 47830836387863) (lf 116560715481146) (lf 47830836387863) (lf 47830836387863)) (lf 34638710399027) (lf 68725987057741) (lf 16980599003)) (node (node (lf 10671579287) (lf 126459138850916) (lf 10671579287) (lf 10671579287)) (lf 55530236715013) (lf 9445746397716005191840) (lf 3244303)) (node (lf 15369347237) (lf 7315497029) (lf 7047258185) (lf 3277151))))) (node (node (node (node (node (lf 286725) (lf 3195245) (lf 286725) (lf 286725)) (lf 56627600613411) (lf 15906513101) (lf 860233)) (node (node (lf 253959) (lf 10469531676) (lf 253959) (lf 253959)) (lf 1062946280693907596) (lf 9076798002144061571222) (lf 140203773485287)) (node (node (lf 118209782161559) (lf 138550948364346) (lf 118209782161559) (lf 118209782161559)) (lf 4501284810151336230954) (lf 68725718556701) (lf 16846250171)) (node (node (lf 14966841503) (lf 139654889193596) (lf 14966841503) (lf 14966841503)) (lf 97926681115943859833552900) (lf 6913040483) (lf 3227927))) (node (node (node (lf 306264566675865605) (lf 11543830572) (lf 306264566675865605) (lf 306264566675865605)) (lf 26940786663461) (lf 1958095) (lf 7449960547)) (node (node (lf 5435957261) (lf 13087604776) (lf 5435957261) (lf 5435957261)) (lf 11745452199) (lf 53332287332377) (lf 1007715)) (node (node (lf 10805780617) (lf 15436636262) (lf 10805780617) (lf 10805780617)) (lf 1423205656064000028) (lf 139103053652125) (lf 140754468946140)) (node (lf 10805813393) (lf 127008023060679) (lf 55531981545509) (lf 3309863))) (node (node (node (lf 1122313) (lf 14362402902) (lf 1122313) (lf 1122313)) (lf 32438747504683) (lf 6107603027) (lf 68726792478765)) (node (node (lf 7674638256168252833928) (lf 11543371820) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 11879702697) (lf 123709622395033) (lf 1728691)) (node (node (lf 981886983952621714) (lf 14362001487) (lf 981886983952621714) (lf 981886983952621714)) (lf 140200551866551) (lf 140202833862875) (lf 9445881521099734106302)) (node (lf 12013838499) (lf 8560262142083443769540) (lf 61029808136231) (lf 3350935))) (node (node (node (lf 6198790635083801870468) (lf 10201096216) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1053937981860438178) (lf 14295916741) (lf 130307497500845)) (node (node (lf 1286297) (lf 14362787926) (lf 1286297) (lf 1286297)) (lf 12550824083) (lf 9224371956933029675162) (lf 8523849851)) (node (node (lf 6375612447) (lf 138552693194836) (lf 6375612447) (lf 6375612447)) (lf 680003) (lf 436900846807679008) (lf 3293443)) (node (lf 125905424130211) (lf 1925327) (lf 7047274597) (lf 3342667)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (lf 100616656707747) (lf 15906611405) (lf 128108608659657)) (node (node (lf 9961593105864873607174) (lf 13892812828) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228259887) (lf 1777753) (lf 7449976913)) (node (node (lf 6715326495144419672198) (lf 1695811) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 4501284809600976371738) (lf 139103322218715) (lf 68727731888189)) (node (lf 53328528793625) (lf 125908377215173) (lf 6913024035) (lf 3277083))) (node (node (node (lf 1351813) (lf 12483354682) (lf 1351813) (lf 1351813)) (lf 3837138962656239321096) (lf 6510223437) (lf 16040960235)) (node (node (lf 3288604689) (lf 116559507521576) (lf 3288604689) (lf 3288604689)) (lf 16040452263) (lf 6510288969) (lf 811059)) (node (node (lf 32437673631771) (lf 17047249022) (lf 32437673631771) (lf 32437673631771)) (lf 1432179320012783646) (lf 1826911) (lf 69827243663423)) (node (lf 123705863905425) (lf 1646665) (lf 468429893160960036) (lf 3260715))) (node (node (node (lf 40133852274697) (lf 15301927012) (lf 40133852274697) (lf 40133852274697)) (lf 58827831877675) (lf 14295916691) (lf 8389501005)) (node (node (lf 1237139) (lf 123156845821996) (lf 1237139) (lf 1237139)) (lf 797232803100295312) (lf 1794139) (lf 974951)) (node (node (lf 414348759850500108) (lf 15301640271) (lf 414348759850500108) (lf 414348759850500108)) (lf 9371806279240076607646) (lf 140202699612375) (lf 9408965512754617893054)) (node (lf 1351717) (lf 8560262142083443769480) (lf 4353927054535982366758) (lf 3260741))) (node (node (node (lf 24740957888517) (lf 13892780056) (lf 24740957888517) (lf 24740957888517)) (lf 33538393350181) (lf 1761367) (lf 1067481769849749676)) (node (node (lf 1286277) (lf 16912924796) (lf 1286277) (lf 1286277)) (lf 855784546461073558) (lf 53332555816989) (lf 8523833451)) (node (node (lf 6375596055) (lf 126458199326806) (lf 6375596055) (lf 6375596055)) (lf 1728707) (lf 123710025212065) (lf 3211529)) (node (lf 11611218085) (lf 1053962173398220994) (lf 860263) (lf 3260753)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (lf 127005338427555) (lf 1695823) (lf 128108541542600)) (node (node (lf 1695889) (lf 125354795368476) (lf 1695889) (lf 1695889)) (lf 7449468971) (lf 53332287348809) (lf 60480388137040)) (node (node (lf 396334361072549896) (lf 14228676692) (lf 396334361072549896) (lf 396334361072549896)) (lf 1126004372998078618) (lf 123709890928845) (lf 68727664771132)) (node (lf 53328528744465) (lf 125908377182341) (lf 15772459235) (lf 3277089))) (node (node (node (lf 73735) (lf 13422362631) (lf 73735) (lf 73735)) (lf 97318121824421) (lf 6510223377) (lf 16846282987)) (node (node (lf 11879456909) (lf 126455112319016) (lf 11879456909) (lf 11879456909)) (lf 3288719405) (lf 123709622509781) (lf 2023651)) (node (node (lf 50031738740763) (lf 117661166649416) (lf 50031738740763) (lf 50031738740763)) (lf 12819325087) (lf 53332690001951) (lf 572024230805094462)) (node (lf 1335331) (lf 3837319124235667931144) (lf 128108474179749) (lf 3178813))) (node (node (node (lf 79791760605864921497911300) (lf 16912539772) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 10994736874783114616866) (lf 8043744303020015894674) (lf 68726792429613)) (node (node (lf 10403111059) (lf 139649520484396) (lf 10403111059) (lf 10403111059)) (lf 1499315) (lf 14832853203) (lf 7986798679)) (node (node (lf 10537361549) (lf 16912449615) (lf 10537361549) (lf 10537361549)) (lf 17181425840) (lf 9371950412022486253726) (lf 17249050849)) (node (lf 24741763391493) (lf 876623) (lf 131407143526567) (lf 3227975))) (node (node (node (lf 95118293082253) (lf 125354526933016) (lf 95118293082253) (lf 95118293082253)) (lf 2213825486369090469900) (lf 4353827965996922093590) (lf 7449960551)) (node (node (lf 1237015) (lf 109963645616186) (lf 1237015) (lf 1237015)) (lf 1107989974220062870) (lf 53332555767885) (lf 8255135803)) (node (node (lf 10805829783) (lf 126458870415456) (lf 10805829783) (lf 10805829783)) (lf 55530505183301) (lf 141302345375905) (lf 3326221)) (node (lf 15369314469) (lf 7315529805) (lf 7047274537) (lf 3277149)))) (node (node (node (node (lf 873787397950718084) (lf 10470088732) (lf 873787397950718084) (lf 873787397950718084)) (lf 8486285992611741450374) (lf 909391) (lf 1925227)) (node (node (lf 1695903) (lf 94569274638376) (lf 1695903) (lf 1695903)) (lf 11879702699) (lf 48934106505241) (lf 1007735)) (node (node (lf 48380659310600) (lf 15033983072) (lf 48380659310600) (lf 48380659310600)) (lf 68723570860077) (lf 123709890863261) (lf 141304224768221)) (node (lf 123705863954589) (lf 56630687899719) (lf 8634112179769926238370) (lf 3309861))) (node (node (node (lf 1122439) (lf 1695879) (lf 1122439) (lf 1122439)) (lf 1044928033423917192) (lf 123709085524113) (lf 8389501035)) (node (node (lf 14026940553) (lf 102266124582956) (lf 14026940553) (lf 14026940553)) (lf 3288702993) (lf 123709622509721) (lf 2056403)) (node (node (lf 120409073885339) (lf 138551887888456) (lf 120409073885339) (lf 120409073885339)) (lf 17114325175) (lf 69825364418591) (lf 141304358985951)) (node (lf 2886000675) (lf 119311039013063) (lf 1062975421309026468) (lf 3309885))) (node (node (node (lf 92919001391241) (lf 92369177608216) (lf 92919001391241) (lf 92919001391241)) (lf 129204227498147) (lf 50583441154130) (lf 130307900350637)) (node (node (lf 1286291) (lf 13423263816) (lf 1286291) (lf 1286291)) (lf 12550856883) (lf 16846151899) (lf 16577781975)) (node (node (lf 1302559) (lf 117661971955796) (lf 1302559) (lf 1302559)) (lf 17181311136) (lf 53332689952801) (lf 3195139)) (node (lf 10773096719422698307588) (lf 1679555) (lf 9076843046387410583718) (lf 3195211))) (node (node (node (lf 918820095555379332) (lf 92369446043676) (lf 918820095555379332) (lf 918820095555379332)) (lf 97318390292645) (lf 119311441649815) (lf 7449927727)) (node (node (lf 10256777031044682629126) (lf 117660227125306) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 34638710399019) (lf 53332555702301) (lf 16980598971)) (node (node (lf 12819095707) (lf 138553766936676) (lf 12819095707) (lf 12819095707)) (lf 55531042086981) (lf 9445746397716005126304) (lf 3260687)) (node (lf 15369281669) (lf 7315628109) (lf 7047258153) (lf 3318163))))) (node (node (node (node (node (lf 286739) (lf 3162479) (lf 286739) (lf 286739)) (lf 56628003282983) (lf 14832738501) (lf 860201)) (node (node (lf 385055) (lf 13087506460) (lf 385055) (lf 385055)) (lf 1062944631225090188) (lf 9076770979996205891734) (lf 140203773452463)) (node (node (lf 100615985488019) (lf 139650460008506) (lf 100615985488019) (lf 100615985488019)) (lf 4501284810151336230938) (lf 105180088500219139439820828) (lf 16846119099)) (node (lf 1318945) (lf 117111747322053) (lf 7181475939) (lf 3277079))) (node (node (node (lf 1122437) (lf 1490951) (lf 1122437) (lf 1122437)) (lf 26940786663433) (lf 1712209) (lf 7449960491)) (node (node (lf 2214731785) (lf 109962437656616) (lf 2214731785) (lf 2214731785)) (lf 12819226795) (lf 5973385289) (lf 1007699)) (node (node (lf 14563942553) (lf 16912449603) (lf 14563942553) (lf 14563942553)) (lf 1564735) (lf 9298167940976811344076) (lf 139105000063196)) (node (lf 123705863938193) (lf 7896134315035445444742) (lf 59930162274341) (lf 3326247))) (node (node (node (lf 22541666164741) (lf 15033171975) (lf 22541666164741) (lf 22541666164741)) (lf 58827026571307) (lf 5704933395) (lf 8389501029)) (node (node (lf 1204243) (lf 13892943916) (lf 1204243) (lf 1204243)) (lf 11879686313) (lf 1008925627905638600) (lf 1126035161941164210)) (node (node (lf 1286173) (lf 14362992726) (lf 1286173) (lf 1286173)) (lf 140200551866543) (lf 140202833862871) (lf 9445881521099733975230)) (node (lf 15235063971) (lf 7969930299079227113608) (lf 4353927054535982596166) (lf 3178821))) (node (node (node (lf 7379382255801213173892) (lf 13087473688) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1053944579064422562) (lf 14564368581) (lf 139104127393965)) (node (node (lf 1253509) (lf 15033876576) (lf 1253509) (lf 1253509)) (lf 1458340) (lf 1810525) (lf 8389615723)) (node (node (lf 2080595991) (lf 139652204838996) (lf 2080595991) (lf 2080595991)) (lf 811075) (lf 436899747296051232) (lf 3326211)) (node (lf 11611185315) (lf 1794243) (lf 7047274597) (lf 3178833)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (lf 127004935774371) (lf 14832738445) (lf 128108608659625)) (node (node (lf 1187975) (lf 116558702215196) (lf 1187975) (lf 1187975)) (lf 7449485359) (lf 53332287348821) (lf 7449976881)) (node (node (lf 7895918115861830975622) (lf 1597519) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 138001260044443) (lf 123709890977949) (lf 68726792364093)) (node (lf 18143888220177) (lf 117111478853765) (lf 7181459491) (lf 3326235))) (node (node (node (lf 1613957) (lf 1597447) (lf 1613957) (lf 1613957)) (lf 468396903785332744) (lf 6510223433) (lf 15906726115)) (node (node (lf 5436088337) (lf 117659019165736) (lf 5436088337) (lf 5436088337)) (lf 16040583343) (lf 53332287234073) (lf 679987)) (node (node (lf 32437539397651) (lf 13422420040) (lf 32437539397651) (lf 32437539397651)) (lf 1432213954964602910) (lf 53332690034775) (lf 69826975227967)) (node (lf 15100813465) (lf 44535120453701) (lf 486444291670442020) (lf 3309867))) (node (node (node (lf 40134926016521) (lf 15435874311) (lf 40134926016521) (lf 40134926016521)) (lf 32438747488291) (lf 14698602707) (lf 8389500973)) (node (node (lf 1269907) (lf 125355869110316) (lf 1269907) (lf 1269907)) (lf 1466419) (lf 6376104027) (lf 974935)) (node (node (lf 414364153214640154) (lf 15302516836) (lf 414364153214640154) (lf 414364153214640154)) (lf 17248542897) (lf 140202699579551) (lf 141304359002337)) (node (lf 24741763391523) (lf 8560262142083443753096) (lf 128108608643239) (lf 3293509))) (node (node (node (lf 42334217805837) (lf 116558433779736) (lf 42334217805837) (lf 42334217805837)) (lf 59926672416805) (lf 52232641372183) (lf 1135037413930401964)) (node (node (lf 1745053) (lf 17047142526) (lf 1745053) (lf 1745053)) (lf 1107989974220161190) (lf 68725718605909) (lf 8523833435)) (node (node (lf 6375858207) (lf 138552827412566) (lf 6375858207) (lf 6375858207)) (lf 1859779) (lf 141302345490641) (lf 3227913)) (node (lf 95119098552453) (lf 1679437) (lf 7047274569) (lf 3293521)))) (node (node (node (node (lf 1335443) (lf 10200743943) (lf 1335443) (lf 1335443)) (lf 127005875298467) (lf 663631) (lf 128108541542568)) (node (node (lf 1302663) (lf 126454307012636) (lf 1302663) (lf 1302663)) (lf 4228243495) (lf 6510288983) (lf 60480388137008)) (node (node (lf 48380659310614) (lf 14362001475) (lf 48380659310614) (lf 48380659310614)) (lf 1126004372998013082) (lf 139103322218709) (lf 563017030879117372)) (node (lf 10625473221738958618640) (lf 7822338331541218279556) (lf 15369789603) (lf 3326241))) (node (node (node (lf 188423) (lf 13422878792) (lf 188423) (lf 188423)) (lf 92919941079177) (lf 101553310987325458780586000) (lf 16040943787)) (node (node (lf 14026940557) (lf 138549740404776) (lf 14026940557) (lf 14026940557)) (lf 3288719401) (lf 119311441764553) (lf 2023635)) (node (node (lf 10404368998033204142098) (lf 123158724870216) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 17114325179) (lf 69825498701855) (lf 572024230804963390)) (node (lf 2617548835) (lf 3837319128084159971336) (lf 1062977070778040516) (lf 3195197))) (node (node (node (lf 92918464454789) (lf 17046683655) (lf 92918464454789) (lf 92918464454789)) (lf 10994736881380318601250) (lf 1744981) (lf 59930162339885)) (node (node (lf 14161240211) (lf 12483739706) (lf 14161240211) (lf 14161240211)) (lf 1532083) (lf 16846135515) (lf 17114783975)) (node (node (lf 14832345243) (lf 16913129596) (lf 14832345243) (lf 14832345243)) (lf 17181425824) (lf 1843297) (lf 141304291885280)) (node (lf 55528357437477) (lf 876611) (lf 9076870068535266394310) (lf 3260743))) (node (node (node (lf 112710479126669) (lf 126454038577176) (lf 112710479126669) (lf 112710479126669)) (lf 3984766962290204688420) (lf 4353854988144777674774) (lf 8523735147)) (node (node (lf 17044108140563) (lf 12482895930) (lf 17044108140563) (lf 17044108140563)) (lf 9076653868811560468630) (lf 68725987057749) (lf 17114833147)) (node (node (lf 12819112095) (lf 138553498501216) (lf 12819112095) (lf 12819112095)) (lf 55531042054213) (lf 9445746397716005191888) (lf 3162383)) (node (lf 125905424130181) (lf 5436448781) (lf 57731273269289) (lf 3211615)))) (node (node (node (node (lf 2483101701) (lf 11274616839) (lf 2483101701) (lf 2483101701)) (lf 8486322024707362447494) (lf 1712335) (lf 7449976939)) (node (node (lf 1695919) (lf 12215189544) (lf 1695919) (lf 1695919)) (lf 11879702695) (lf 5973401625) (lf 974947)) (node (node (lf 10805780631) (lf 15301640259) (lf 10805780631) (lf 10805780631)) (lf 68723570860061) (lf 139103322218653) (lf 139105067180253)) (node (lf 10805829785) (lf 98530627489893313900199942) (lf 1876069) (lf 3326245))) (node (node (node (lf 1237127) (lf 14227767303) (lf 1237127) (lf 1237127)) (lf 1044931881915957384) (lf 941365585509941392) (lf 7315742765)) (node (node (lf 11879587985) (lf 11543273516) (lf 11879587985) (lf 11879587985)) (lf 3288670225) (lf 119311441666201) (lf 2056371)) (node (node (lf 120409073868947) (lf 139651399532616) (lf 120409073868947) (lf 120409073868947)) (lf 17114325167) (lf 105784551419033653416149022) (lf 141304358756543)) (node (lf 3615787041520735256611) (lf 128107668906183) (lf 1062977070777794724) (lf 3326269))) (node (node (node (lf 110511187435657) (lf 94568200896536) (lf 110511187435657) (lf 110511187435657)) (lf 129205167038635) (lf 48384216547396) (lf 139104127639725)) (node (node (lf 14295474323) (lf 1491023) (lf 14295474323) (lf 14295474323)) (lf 12282388643) (lf 14967070875) (lf 16577781943)) (node (node (lf 2214846491) (lf 123159530176596) (lf 2214846491) (lf 2214846491)) (lf 1597507) (lf 53332555735073) (lf 3227907)) (node (lf 10773348923200854310916) (lf 1794253) (lf 9076870068535266164902) (lf 3244363))) (node (node (node (lf 253969) (lf 94568469331996) (lf 253969) (lf 253969)) (lf 130304007577771) (lf 122609976533143) (lf 8523735087)) (node (node (lf 100615582834835) (lf 123157785346106) (lf 100615582834835) (lf 100615582834835)) (lf 34638710399003) (lf 68725987057693) (lf 17114816747)) (node (node (lf 14966579355) (lf 139653278580836) (lf 14966579355) (lf 14966579355)) (lf 55531042021381) (lf 9445746397715736690848) (lf 3293455)) (node (lf 8412490009117514285188) (lf 3984911095072614285324) (lf 7047258185) (lf 3342687))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3211631) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10846892702916925472774) (lf 15906480325) (lf 7047028777)) (node (node (lf 647199) (lf 109961632350236) (lf 647199) (lf 647199)) (lf 1062946280693858444) (lf 9076798002144061472918) (lf 1076488969238724782)) (node (node (lf 118209782145171) (lf 13422362691) (lf 118209782145171) (lf 118209782145171)) (lf 4501284810151336165402) (lf 105181121531399715726917660) (lf 9372081034554964132026)) (node (lf 18144022470681) (lf 125907840344261) (lf 6778806307) (lf 3326231))) (node (node (node (lf 13221568645) (lf 1491079) (lf 13221568645) (lf 13221568645)) (lf 26940786647049) (lf 53331750395977) (lf 7181459499)) (node (node (lf 3288473609) (lf 11274936360) (lf 3288473609) (lf 3288473609)) (lf 16040452267) (lf 48933972287513) (lf 1007667)) (node (node (lf 972865490711134344) (lf 16913031292) (lf 972865490711134344) (lf 972865490711134344)) (lf 69823216705583) (lf 8265136760400524181660) (lf 140754468831452)) (node (lf 15100813469) (lf 8486430125394151096454) (lf 486445941139456068) (lf 3195179))) (node (node (node (lf 40133852209157) (lf 15033491552) (lf 40133852209157) (lf 40133852209157)) (lf 32438613270563) (lf 14430150867) (lf 7315693645)) (node (node (lf 1812127763) (lf 116559775957036) (lf 1812127763) (lf 1812127763)) (lf 11879686289) (lf 1008925627905638552) (lf 2023543)) (node (node (lf 18143888236557) (lf 15033172047) (lf 18143888236557) (lf 18143888236557)) (lf 140200551833775) (lf 123710025162911) (lf 9445881521099197104318)) (node (lf 11476983971) (lf 8560226109437932765320) (lf 4353927054535982596134) (lf 3195205))) (node (node (node (lf 1155085) (lf 109961363914776) (lf 1155085) (lf 1155085)) (lf 1417261) (lf 14832804037) (lf 1135037413930598604)) (node (node (lf 14295441541) (lf 15302312036) (lf 14295441541) (lf 14295441541)) (lf 100617327796375) (lf 53332555817045) (lf 8389615707)) (node (node (lf 6375596059) (lf 123159664394326) (lf 6375596059) (lf 6375596059)) (lf 1614019) (lf 123710025212113) (lf 3350935)) (node (lf 125905692565667) (lf 1925315) (lf 57731273498697) (lf 3211601)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (lf 100617059377319) (lf 15906480269) (lf 128108608430249)) (node (node (lf 1302673) (lf 117658213859356) (lf 1302673) (lf 1302673)) (lf 3154468903) (lf 5973401685) (lf 7449747505)) (node (node (lf 7896026205551422750854) (lf 1695939) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 855786745484361882) (lf 139103053766869) (lf 68727664902236)) (node (lf 53328528777241) (lf 125907571875973) (lf 106993846205060452603936802) (lf 3178785))) (node (node (node (lf 13221798021) (lf 1105987) (lf 13221798021) (lf 13221798021)) (lf 468400752277372936) (lf 53331750363153) (lf 16846266603)) (node (node (lf 5436219409) (lf 123156577386536) (lf 5436219409) (lf 5436219409)) (lf 1450033) (lf 6510288921) (lf 549504032302579762)) (node (node (lf 50031738724379) (lf 13893173320) (lf 50031738724379) (lf 50031738724379)) (lf 12819325111) (lf 69825498701915) (lf 69826438225983)) (node (lf 15100813457) (lf 44535120437257) (lf 486445941139210276) (lf 3326251))) (node (node (node (lf 40134926082057) (lf 15436144742) (lf 40134926082057) (lf 40134926082057)) (lf 58827831861283) (lf 14430134419) (lf 7315497005)) (node (node (lf 1466515) (lf 126455380754476) (lf 1466515) (lf 1466515)) (lf 3959840803) (lf 4501428942933745877018) (lf 8523800679)) (node (node (lf 414364153214640140) (lf 15435874383) (lf 414364153214640140) (lf 414364153214640140)) (lf 17248542881) (lf 8265145767599913156766) (lf 17249067261)) (node (lf 55528088969251) (lf 647245) (lf 131407277777063) (lf 3342661))) (node (node (node (lf 9887797112474236461060) (lf 117657945423896) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 59927477755949) (lf 4353854988144777773126) (lf 1135037413527748780)) (node (node (lf 1745029) (lf 12482797626) (lf 1745029) (lf 1745029)) (lf 1107989974220161174) (lf 51133398294557) (lf 8523833403)) (node (node (lf 3468267126628559306774) (lf 139652339056726) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 1613893) (lf 141302345474257) (lf 3178765)) (node (lf 125905692598437) (lf 5436448837) (lf 7047274537) (lf 3342673)))) (node (node (node (node (lf 1597587) (lf 10201653272) (lf 1597587) (lf 1597587)) (lf 127005875364007) (lf 647239) (lf 128108541313192)) (node (node (lf 1433735) (lf 138548935098396) (lf 1433735) (lf 1433735)) (lf 7449468967) (lf 53332287348761) (lf 60480119504944)) (node (node (lf 48380189523976) (lf 14362894422) (lf 48380189523976) (lf 48380189523976)) (lf 1126002723126591642) (lf 123709890928797) (lf 68726725247036)) (node (lf 10625756950164884652048) (lf 8412634141899923931268) (lf 15772475619) (lf 3178789))) (node (node (node (lf 319495) (lf 1695751) (lf 319495) (lf 319495)) (lf 792726454291169416) (lf 123709085556937) (lf 1941613)) (node (node (lf 10805715081) (lf 139649252048936) (lf 10805715081) (lf 10805715081)) (lf 26941055115281) (lf 119311441764505) (lf 2023603)) (node (node (lf 102815008792731) (lf 125357748158536) (lf 102815008792731) (lf 102815008792731)) (lf 12819292335) (lf 69825364451415) (lf 572024230268092478)) (node (lf 2885984291) (lf 3837319128084159954952) (lf 1062977070778040484) (lf 3244349))) (node (node (node (lf 110510650499205) (lf 17046757502) (lf 110510650499205) (lf 110510650499205)) (lf 102816082665643) (lf 51132995625029) (lf 110016824868412175078228012)) (node (node (lf 1253523) (lf 1491011) (lf 1253523) (lf 1253523)) (lf 1466531) (lf 14832853147) (lf 17114783959)) (node (node (lf 14832378013) (lf 17046683727) (lf 14832378013) (lf 14832378013)) (lf 140750240481440) (lf 53332690051153) (lf 3162371)) (node (lf 55528088969221) (lf 12175328519692063703106) (lf 9076870068535266394278) (lf 3342663))) (node (node (node (lf 95118293049477) (lf 138548666662936) (lf 95118293049477) (lf 95118293049477)) (lf 3984712917445207425036) (lf 122610110882003) (lf 7449960495)) (node (node (lf 47830433718291) (lf 13893058618) (lf 47830433718291) (lf 47830433718291)) (lf 1531963) (lf 53332555767837) (lf 16980599019)) (node (node (lf 14966595743) (lf 139653010145376) (lf 14966595743) (lf 14966595743)) (lf 46734143692805) (lf 8302034753247350751392) (lf 3211535)) (node (lf 11611185285) (lf 6241755205) (lf 860261) (lf 3244383)))) (node (node (node (node (lf 4630585349) (lf 11275395112) (lf 4630585349) (lf 4630585349)) (lf 8486322024707295297670) (lf 1695943) (lf 7315742819)) (node (node (lf 927837191354318982) (lf 102265856147496) (lf 927837191354318982) (lf 927837191354318982)) (lf 12819243183) (lf 53332287332425) (lf 974931)) (node (node (lf 10268893321) (lf 15302418532) (lf 10268893321) (lf 10268893321)) (lf 68723570745373) (lf 139103053717709) (lf 1153060609606910172)) (node (lf 15100813471) (lf 98531217785703672605851654) (lf 59930162520133) (lf 3211559))) (node (node (node (lf 1368199) (lf 14228185172) (lf 1368199) (lf 1368199)) (lf 1044931881915941000) (lf 1728595) (lf 68726792478821)) (node (node (lf 14027071633) (lf 13087637548) (lf 14027071633) (lf 14027071633)) (lf 11215841098488869093392) (lf 123709622493385) (lf 1859795)) (node (node (lf 837756402579759250) (lf 14227767375) (lf 837756402579759250) (lf 837756402579759250)) (lf 17114325151) (lf 105785658223678075989245982) (lf 140204578824415)) (node (lf 11208532131) (lf 119311039013061) (lf 1892455) (lf 3277119))) (node (node (node (lf 110512261177481) (lf 12215058456) (lf 110512261177481) (lf 110512261177481)) (lf 102816082649251) (lf 50583239802948) (lf 139104127590605)) (node (node (lf 1745043) (lf 1695926) (lf 1745043) (lf 1745043)) (lf 12282388627) (lf 14698569883) (lf 16577650871)) (node (node (lf 2214846487) (lf 125358553464916) (lf 2214846487) (lf 2214846487)) (lf 565315) (lf 436900847076180048) (lf 3252619)) (node (lf 95119098552483) (lf 1925325) (lf 9076870067985174806694) (lf 3260747))) (node (node (node (lf 385041) (lf 12215091228) (lf 385041) (lf 385041)) (lf 792728653582860428) (lf 9076798002144061571270) (lf 69826438324327)) (node (node (lf 100615985504407) (lf 125356808634426) (lf 100615985504407) (lf 100615985504407)) (lf 33539064487979) (lf 68725718556749) (lf 17114816731)) (node (node (lf 12819095703) (lf 138553901154406) (lf 12819095703) (lf 12819095703)) (lf 97926090784102505085681668) (lf 9445746396616225063072) (lf 3326223)) (node (lf 1368103) (lf 14027432133) (lf 7047258153) (lf 3195235))))))
set_option maxRecDepth 524288 in
private def p2446916 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32c0f588d3156e25f40e586b105e208444c086158bca2a8223dc6bd0d62005406589a105e20aa417743cd89ee116a092c6bd05ca1bd455c897d0bfe0f340e5885712561af401581250ea625dc15c84a111a6286400d80db01ae226443c818f09ee159422d869105071aa42d441258dea278c49e8ab912fa17fc1e682af04421154495895914461bec37c86f70d761ac41a9835b02ea11ec44c8283132e047409289770aa2120c25084f7158511ee4ac892b131a199415c88d2850700ac078801503fa19943938a6d081a06c40488282879b072c37a8ab912fa24ac42b83cd00561d4c4bb84a108f6038c06b8899003613dc0f2845b11a61aa454f447b8dea072c35e86fb125625645118229079a1c6c01581ff08aa215c37c86b111da0bc41768a7b019605fc19b834f150e03c21e6c6f5125625645118401039608a40ff82310086278c49e88570dee1ae4358802b0c2a2ac420383c7079a11ec55e83a9024a175c1ad82a10d1111ee35e86b108f60bc44764ab18dea24ac4ac8a230802278c49e84550dee26343938a6d09ca10144bb83cd09422b044b784bd1561100620184010e4d185637a81cb157208a40ff89e3127a24ac4ac8a230dee2afc4cb80e312ee226425084f70c2a2b0e4b78ac18882116a30ac6f50442256430a4abf8dea07fc55c822113c624f44ac861515792ac655880f08c2b1bdc37a86b90d6218541d185df0d120a841568352957b1bd443c84a90d7a00ac55c82211256256451188570d6225bc220845b09ca1c9c33281fd002a2aee4e588ec95731bd44f1893d1256256451188570d72197c1c385b50b7617840e589b903f2234c15c822915631af435881ff133e23b24f1c6f512562ac44be88570c062adc45b8aad039607e446982b90462013c4f18878956f1af455ac1f305c9278e35e89e2956317f45584ab3885a1592558c4a506ea2ab40e58a9c955f041c1784aad8d7a0b923eec7dd07ad2aae22084589553160c2d34aa782061212552c3750bf216ba551c1ff045129ee0698a7a953713dc54d4aa18b062a7e32485a8953b16ac354845c9537127c54cc37508c126364c68726952f040c1774a95864a0bb2549c18f15192a461b78460951f129c546c04f02352a2e3658980951318342db4a87813e01d40ac4a85864a28961578350932f265c0d684c31449294e37a892b12b2288c37b86bb14a52a0e10582ec9503074c11847df8fe61d861eb87610fbd29fe35d8385096a11a253ec2a3038e099253dc179028529e602784b1022d29de1c785b894eb1a8c2d4402794ae07d411d85b70b72101c013839494e7181c538c42d076929be08182f094db1c9c39086f7132d29ae2c886db0746182c2ed4a698b521a8c38847d9885610cc1eb806f0fb220443b74a6785b60cbc18944d7819a135c0a04a6585aa0b923dfc77b10121efa531c6450e2129860fa823a94bf02f404f4a5d872211a252dc5910716296630585b894af07d41c985b894ab03fc04f4a5393320e142344a51817a0a8404f47598eb21f641eb4a4f8b0616a2526c8130eb5292e219869894930ea430783a4948f1b8c3884a45888211c239cc3b301520ec239bc7390d361cda521c6ef0605290635086a70e69077e16281de946b095c51a4a3f871616d251ec6790d2528ee35c872494731b7c17749c98e9e272251bc3a309111f6e3ed83d6946b0d041884a338db20bba518c627061528be3a685450dae1d120efc1df046d28b627a84609457096418b4a0186622802514c5310e69289e17280db1321289621b857e94471bdc37c83ea94430cf419f809e943f0cbc1774a1d83f2286e33085b69433079417247d590121f5250bc3a30db6121250ac6e31427194c3884a118dd21c4a507c2ef141b1ac41894a0b871616e2504c20b05ba0bc2503c74f0dea281619d86d90e85280e16982e494030ccc04f49ff841e27de4fb833713fb1adc17949fb853e27e60ba809e93ef0cdc17549f589fa0c7c329871693e70b0c04f49f18c921a624f7c1e105c927b619a831293d70c7c18c890293d30b5c17249e78e421c9c37b899893cb110422e49e385ca035c4dc49e18746176a3c4c8130f11277e16281eb046d277621f845c93b7198439049d989ee128423047a790261e9a4ebc1eb1199244e489801a93ab1104247845c91e323c4415801a8f5720243d549d38dae1d024e8c17d0281273e33d8673139b022c1eb877710261f6a4e5c2ed05e205fc08649c98dea1c824e3c4470909271617280df1321270e37d86c49383164430685d6937f05e4069810a937b19e434a49bb8a6215824dcc1e903f6006a290c5210e4926de31b8720936b127449949b3888e11fa4d8c5030e2526be281845a8ed3022c029877510221da24d6c4e50e1d26ae03982868eff1f5c3b3c08b0ece1dfa4d4c4fd0ac1269e0e3821e934b067c0d7809e93470dbc22e4283850e0a0c0e082649343006c10d899f81960bc24cec00b002a07f24cdc1c50b3505360a7814d00d604b4095875f800e022c3ad88130eed1d76003875f0eb92666287851f07d5265e285851907d5265600383d70eba203c3ee49938dd21c423d8c77510221ec24c8c1e103e2006a4c7c1c104c60f9e1f3801a931b144429183ea931710ac27d85648a5b13ac296856093131254257886e930f0e2c234498585ca035c07281e10035) (q (ReplayFast.packedGroup 6 0xdb400d47658f861d923dec7c30f791ebe3e187ae8f4b1f0c3d2479d8f861e723cac7c30f291e363e1878c8f0f1f0c3c347738f861dca1ebc7fb07ad022e3fd808a800f1fec00347cd8ff61f323f6c7fb0fd91fae40487ea8f9720243e5458f901e163a3d0c80f0f411e6640787988f07203c3c147d3901e1f4a3bcc8130ef11f6e40987da8eb7204c3ad47e19026200a3e3c8130f8d1ed640987b48eeb20443ba477d902220122c7c8010b1d1de63ff858e87af1f841eb408b8efa022a3bac77501151d8e3bc808a800f1d8c00347658eca001a0a6c319029927ce01e89f288f7005c23d47d9882a1f62013c00f004d2a4e24f8a92966b123c560476980661da2507c2db141d293e2f28a4e94930da45244a3585b628d2104c0370411081e01b82068b1f0d942c7438186be0e02340c41b0d0114fe20c853e8a7b106429e438386be0e0a1bfc35f06fd014e019805280a300cc02843a180720e821cfc039073d0e7601c839c886b105421a40fb806a03ea55ec343166929462118a5094330b5c50c439586ce0e52031c03b00c5019601d8064887b107421e410d807a0432087c03d021d042e01e810a934f0a8c4d3421d807e087210dc03f04351a1e2118686843300fc10c421f807e087a2a8c4210aa1114e1b58452872f0d9c1cb468988461a224cdc36d1335166e1b6859a8aa710842a9454f8842153a1d4c36907510e961b483a4874f0da41d3498d854e2af226bc6f51319048e01d812282ab055426b49bf807a26fa59fc6790b06171a59eca230e252cee36d83a30ba92ce630e8730862b0c540454a4d800e29343c04b378ea2239259ac6d90e021d2a598c7330d2a0ad45984b33888a1aba598c7310d2a05b415e877b8ef60caa573c60d15cd2cbe24486b30b751d6e3ad8006965b18dc5914b2b86ea0eca594c6790e652c9e1b286ae964b1a4c34c8675057a273212dc25b05012c8e27a870e964315543aa49fb817a27ea58fc4f50e252c7608382ee963704d41844b1984b20c4258bc70306212c56295847e9627123c254886e96231b7c08482ee961f1af43a24b0d89aa13443a24b0b82061202563c8f7158d097616d870304ba0c42584c6e30e1d2c1e22186ae960b05041894b03866a1d1a580c6c10b752bfe29d853713992bf62ca85ba95f32be40454afb81e629e257cc77510221e3a57bc091011e0d2a57ac6830e85121e210841d0af9120624086b5090d2bce36d83a3090d1efe30585b48ef71efc045431590121dea187c3150d7a0c3a578c6c911d92bbe25084a910e12bb60e5828695d723f4482853111f52ba619a835695cf16442dc4ae5841e0bb2571c32515c319c43994adf89a6134423f4a8b8d922a2a4f9c35506b605fc4f94add86720cdc04f4adb8d761d0256ccad90c1217c44594ad9914a17cc49c4ad7859227ca319c6d90e8e1d1421186bd0c660bb4108868695ab0d1c1a4809e8e93040c09347478e921ac43a34acb90ea2b2c4334ad38d4a1162568c44108e52b3e216869894c301645304acd8c9a1c5a565c21114d52b263718712958f20ac04f4ac58c9a1c52561c0f30a56120a55fc6df0d892af631a82629577017c11e4ab98dc61cd23abc8110eae001a3e4c80f0f911db6407876c824702dc012812300c52ac63748aa989fa1c4a3f1c7e307ad2a7e31b8724950f1ad42344a7b885e0ed24fcc2f105de0aa44fc4a6d81e60452529c6b105d9289e27a845a94471a9422d49e786ea2aa24f1c04f085a0eda4e2c36f0c6e16ea4dcc20b139526861998137061d1ec616382c1013d0afe15f87b1011526660c78564895b12b45594997895a2a4a4c6c12512ca03a443c898d0dea04944d08964931b1bd44958857024a259435e80ef01be006c17281bf01d2256437b899914461ac44c6893d14fe2aea4c6c6f5024a25940c180e910f224ac42b86bd138a22dc076889915261c663a9897687ff060c38c86f512b224ac09289651446215c35c83910b76037c4dc41838dea26344bb83ff10f2060c4ac86f7125604944b289991446215c35d89e7080e11a424584bf127a265c54688b69343122c2588a5312791dde3bb808a931b1bd44c6897d0bee1bd44c6897d07fe21e4257818312b224ac09289651446215c4f3866511a6265c45b81d505721af4358811501e608a447681ff05e1265e35e89c4931b1bd44ac892b024a2594511865f13cd100e2c185c487ff1bd409280e912c9060e37a812512ca060c074887883071bd437b86f90df624ac4ac8a23024a25944cc898d12ee279c37a892b12b2288c09289650dee26640c283ff09661be420183550af6060c2a9498d830a2564495818f113226341aa840f02b205ec4c8c0cd02850ffe35d857f07fe11a20bec17d0285261604587e510221dd238dc21105d90a0e00a8264824b1bd44f1893d0d7a049445b8ab705ca25f40e581eb11a60a0c2f0860f15422602141c6f50df6049445b86bd05ca1c6c55b897d1256215c5138899039607ac469898510f212a4141899112b21bdc35c86b1132e0b0c34485f70c92175c5278980932f1bd437d8125116e1af4172871b156e25f44958857144e22640e581eb11a6261443c84a90506264411e835b0086061408d499184662642141c75312ee17dc32484f70506116a4c8c35b06a605d4154834a8e371af437a8125116e24ac42b82e51322) (ReplayFast.packedGroup 6 0x6c06280db01f61d6c4488441099e0b325e1c0f3036606fc3ad82f101ee1b7c4b3414789521b245f086ef17a22e545e4808b0f461dd43c787770c0a051c0cb44cf888604bc2778bdf099d0b365e0845b0d5e14042c687da828f2f043a98147059a1ab416782d108ba1d6c010804506fa0b941188971057207e446541478ea62f043778bd117c60b4c0a382e506320524465845b03f2110c5e18970960f2f7c29e4147828a2f245e086ef17a20b4c17281cb005603c406280cb028e1d6c022822d03fe08241758273864a2ca20a3c1cb160e25c40fc88cb0572091c184814704e52c1e5e08bc30b0e2c1a5e7c6c909522f245e08be10dde2f4459ccb39177d2f061b1835f08b92efe254811b008a2a3c5ca87750f8a1ddc30286ef0d922f745e08b35177e275259cc18f09521b245ca8be10dde2f445e487750f662eb430287770ab20d8c5e583230d5a1e24222813508820c543c280fb022e01145e78bd917d115665d68bd108b61174279855d0ab20d7c5928b390fb52fa60028135060a0c2419281bb06a20abc1144be7972a1dd418a87c50f0a0e040008be5808a2f4e07d8116964f198439243718c0a12a45d68b27172a1ddc3b18bd70eb61f4c0278a79085a0edc1da844501ee0dc41d08bd30d5d2f8e3a988e497c31bbc5ea8ba902292f7e22184cd08b52f765d68bc297b7110c273852f099d2f6616781cd036e0c8c1844a4d949a03ea5d4c6ef02d62ea25ebc7750eee1f143ad844508b611741fb838097ab05840b1873495f32be40cb4bd38b121f6a5e8c41b08321cc2593c363164d2f3e5d687770eb6111422d84f30ab21f6c33a87309783045408d8bad16ce01143bb83150f8e2f0c3c28bc101f52f36377853517512f2e15c8b710c7a193c3ed4b718d321a542158b7097931bbc193867d0e652f0e5e186ad059e0b4422e837d0eb52f0e5e38baf17862a725e3c1cf03ae1d6c22286af0b4611725e2cbaf0b5e2f0e1bd87da9783111422d845d177f13cc1c04a3b947616ea5dcc8a917712ef637b87249777191c3ee4bb9801e006400b8804976f0c943994bb5864a0d425d9c6790d9e1cc23f6c4350fda1e8a5d8c5630d1e1cda5d7c6390b0a16a25d6c44309ce116a5d5c6750c721a525d4c3290e691efe1c387be937b17bc4de4ba780ce0dbc2128410974b16a4114858103fe175a5d1c6f70cb21c9241cc00f10712e861ad835506721ec25cfc973172e25aa550c8b911ce2a844744b9d89de116a5cdc7270e4618dc4de81829733129c3004b9788820f325a3c00f168d2e5601a8033022d2e165c2848497270e6433885d497231d643f24b8f83aa16a25c6c2d3045e07fc17880f3022d2e2e17682f102fe2e26065810c970f237c00c800f002e208a5c2c1090aa211fa1e6c4a307992e0e3778a28970307ec53b4b7f8dde2ca25bec1f905c92dee2ea85db05561a225bcc3a30b2229ac2ea82ab0d12086431581bf0b6d2dde15c8649159d0a86150868696eb0dd42d54b738a5610942bd4b718cea1f6a514c6d114512ca63678b2896df216406d882c96db1d8c3e9839e8c0318041ba8a9c9693003c5a44b6b884a1a625b4c52f0a6a27325b3c0490326046a5b2c04f0c0e08c25b1c045045901a615b806904f12d664a08b4596b22d125aac00f16a92d86222845a8f6b063c0c5819306461ed43bb4b4b91ee2d2a5afc64915492d7616b882e96972d645a54b4f96b22d3a5adc42b13992cae3008b2a96b31c8c39386f70df219940074b5782b2036c0a14b55802e00644014b5383960b925a8c6370d312d3e39187270dee1be43328b4d8032005c4164b4b8e461c9c37b86f90cca2d2600c801711e129ce0278a72968f006400b8810968b1c8c39386f70df2199441cc01910712d0e15c86989683105c3bf83a0962f16e42db840707292ace04782ca94931b5434185d4941b25c42ff88ae936b0cbc4d3835105821ec407f892a934f0b141a8492b85b60bac17786b10dba0c4412c821a924f096458b801892472524257886a922f245c4a4491f905a127440d491b803612bc4164917892a2512489c8db0962217a487c90f136a219a487c499096221ba486c4af0956219a484c48109061b6c1d348d98b261b1245fc2e305c20f92451c7010621221638089ec90870b04163884290cb1614357484b8d6e2832423c5870d5d210e500809f026e0c3a2ecc5d90d66177209ec13d07c920e600b881e88f7095c12c87ff013d0046008847a906b12ac559401b908e006a417c853114520b640b88649047209c442481f907e244a40dc8431059204e42788129023206c408480f9096203a404c8571011201640f88049007208c4014801906a20023fdc41f14910fae41d83ea8f8720e43fd403180621f0a1b4c04106d10d76417835c906300fc4d343a9883e0ea21d2c41f07490e9e20f83a68fff20ec3ff43a1882e0e821cfc417073d0e7620b839c87430d841d0439f86c20e7a1cec36107390fae41883ea803300641f5400f801e0faa00bc01707d5006e48d801a9147249c00d486590ca006a442c8d9003520b648b801a9027248c00d4811910a006a407c91f00352026495801a900b228c00d4803917e006a400c90900351ffe487801a8ff7243400d47c3905a006a1f2c3e500350da61b4801a86bb0d7400d436b86d6006a1edc3db00350d9e1b3801a86db))) (q (q (ReplayFast.packedGroup 6 0x2f0437786990d2a080421a8675151e1f6c2678af8944b150c2bd4829824a1c8a003c00710c21d4c47e84a90e9e24143648bad16ce181447a8829144a2f3c15a8b4d0e4a2d4c3bb853503162ec25a6c8f511de20a447b8b4c96a70ae445d88f511de18dc33088d511fe0b4c5a98bc4979f12a43648bad16ce181447a88ef10522f6433a867d179e14d40c587350ac61de4547811502361a8c352868b0fc61f7407a804508ba1d943e4838117cb073c2d44bd98e661a543708a9e979f23d4477882911ee28c431b8725169b1b8437b86f90e661cd45a4867507da2da2512c75311fa12a45b38605064a2d345128bcf052a08a446a8bd38396280a5e7c8f510521dea5a6c18b0d1f05a408a4007800e1a3a3dec86b0dee1be45a6468f8f7a1d4c4388aef0d9218145d68bcd17921bbc434881510c61a3c4ec84f706de2f3c15c82bd10ba1ddc5ee887303f2198451d4bcf979a2f243778869102a218c518863707f21c9435e86b114e21cd439986750d162da45e3c1910ac929c6192885f05da0b943c7c1ff0e73072c114468f8ea621c43648aef0c0a2f345e486ef10d2205443188590f9e1cd43998b7f170619d439c8a31057a1a3c3ba8b690f1e13cc0ca85648e731eec31b87250df21bdc43a875310e221ac434881510c6166400c83ed0fba2da43e983a114322174324887303d228ec3df836f0e72219a518c69916e210cc3bb47cf864a217c16982e50f76072c0f281e9037e217443982ed0c92293c36e88748a0f2f7c22d86570a0d1ef63a78878803b08a400e822e8f77036c075882c8f1b1d6c3ae87770cee1f7238cc8cb03f225c2348c6250615187e027822c828f00d40198118800f051c003837709522d9a003c00706ef1d3c38c432d882a106c34b43038d3208061f883ef08c1001e25487f1024a2f045d680070d421a6c34f845d079a195c10080830316181408a816901ea0594182830b151e046c02287250f1a18dc3e787e3070218945d782270d290b361b5836d0d89080625480070d3e195c1e6845d08b61b2c366869b0d42181410087f306fa0ddc15a8be6840312a43028bc1024a080414982b50c3d0a4e5ca877501161ddc5a087b30f8a1f0419682930702013c5384293972a2ebc31c81cf03aa1d6c1918303060a18940638695044e045a100c4a90c0a2e545d68bc10fb61f8c3ac87770f7a1f142c783810376157408a82cd04020c2c18282430645080615a8295053208a42d2869483770ad434b8699052e1694114400789522eb45ca8201010e062c5478115023605a40b580f502ca01142b1856109ee13cc5e08605000e1a9c35186a50de211743f187590f7a1d943e28381039e16a4348864904520c8c0dd8300800f2f0414986ad06160c143c687e30496093c19180070f751e363de8765048e0c8a149cbc108ba0a3c14982cf0eba1d5c3db87c507022ebc31c81d506460c1c11386250d290a4e51886ae851f1f8c3ac87650f8a0b3c4238380849b105420c8562840312a45d68bc1024a1fc43028621056a187c0dc87db085613cc34c83f908c106e625486050b1e0ad45ca8bad17821f440dc86a70d461a9422e86570fe61f8c3ac87c507020a4c14786950eca169412682010379163e15a804f085a08bc2abc2970d2d0a3e2548bad1782195c3ac87c50fc61ef430282b508ba1fcc1e6845b07020a4c34b86950aba1694324811504520c8c063828f052a0c02149c4a9175a2f0432b87590f8a117430282b50fe60e043f187bd079a116c14c867b05260a5c1cf82290b4a075434c83230aae1574180846f059a04520dcc7f50f020ad430284a9172a2eb40dc8441088a14fc5e98779008a163a30fc677153e1a522c7c4a9175a2f043f187590f8a1ef43c684a9175a2f043b28201045e08a402781cf0702276409a8bd883730ad45ca8bad1782117432b861f0fe606e435782cf0eba1d5c3ee87c50cee1a5c34a842d0c720e020dcc2b50372163a3f9c045004208c20dcc201037208a230fc2b5000a000416886af0b1f163c311861f0d29163e15a87590fba1f142c786970d2a10b42cf83808b1f0ad433d82970b1e168c11447f18e9e255a310c4a9172a2eb45e087770c421a9437886278cae1f6a310c4a9172a0c543c287f90eee1e2404587c10f461dd43e287b30c0a2eb45e08bdd06e2189c35682cf08b611741e68657065a1d6c01081350fb6011411682310236082415c855d0ce60c8c3498621060d189e2548b95178218145ee8bad0c4e110429f87790fb62f943c484a9172a2eb45e0875b049e1fc4549838113b11fc609a87e1865a0c2a3bcc42b09e6157a313c789175a2f041e686af0cae04d43ed86230c4e187c184869505720c8a1b8c00500020b441b8465788b60fdc22e45078ec21fcc28341d397be1dd418a87f10ff214f422089d508b60fdc2834147828e02ae25486c90092046c05680ab00fe2f045ca86050d3208bc34b82310c3a19e40da81d30d5a0b4422e820900421d6c3cf41d3836a2f04377877917861f845e3875b0042074c23083fb0cad2f0e3cf82088ef306d4222845d0d5e08242d287790f3d0b365d68bc1018e03ec3c087890fb604d427989d907de15920a3c4a90d922f045f08b950dde2f445e48777179e051c08a811b008a0b3416782d10eb50b365f183150f0a1ddc25482d317821d4c172802b1786) (ReplayFast.packedGroup 6 0x12e449d40ab92a6214425486c9179202ac18a87f90eee1bbc3b886270ef30c941aa47718d922f244a980ab124a2ce2207c98311d60c0e19d835485270e742e441b98c0a06e2120c231036a08ba0e9c209045d06e6003887712c612a448181d311a20a4c428892512a612a43b882b9060606e44c187550d921bbc5e480ab0aaa1dd43b38b4d0f8a18f43f18443099e117457c87f3151e0e020dcc4a905720c0c428892512a61dc44bd87290ea225d41208bad0b1e24ec20781b90c7a19dc34a440f8d9a1b2c207896d12fe072c5518a6a8ee30ae432481d50d2a2d9411482310b5216bc14b80490d3a1a8c1bd877717ba2612350c1cb04610c0e327830283a7001c43b81d312c5188636585c483a7074c4bd81f90aaf280c47541b98fb606e2207c69f0d9611744bf836f0b222962120c4a916ce188434f86cd0d96195c22e8be7168229ca0e9c90309520a4c4a988510482186c0e982af056a0af418a87770ff2103c4c187550d921bbc5da85550c4d103e254829312a62494394875112ea2eb43ed877906f613cc555853e85270a4c4c183238d922f82149c751064625d20e9c953124a214414989830eaa15542ab844309521b245e486ef0156133c0e98b4d08ba022c39885a50b3e1e8c33c82290d5e0b3c104429389521d444ba8bad15290906254890312a6214420782af056a0af412089750ea2260c36486ef17c20c543bb87f9176a189a120c2bd056a12a44a9892510a215543aa872906461d9c3bb824107da2eb43f183090de218e42c281d717ba169c350869f0d9a1b2c1e68292848316744a9892510a20ac433384cb04810c8e0c5811501e603e44b688eb0dae28ea120c2bd056a099c3ba87630eee1ecc18481d7039e09043ae8323088a0f32184cbaf178a191c3ed4241856a0af43b182af0952072c0eb81cf044e0a043ae824105a2188408b869b018e0c22207c4a912062d2c20789750ea2260c3648be10dde12a44a9892510a2155c2678851124a254c2ab844309521b245e486ef112e03ac06d80ab08ba074c417808b169a1cc40d987a30b4a19e41048228881f0fb41ee82670952240c4a9892510a215543aa8729175a214c54a8637081e021403e815b03162d4c5b881d7039e1d743b8807116ae2dcc44b4b4b8b3a12a44a9892510a20ac433384cb10a625d43a889830d922f842abcbab0aae12a43648bc903ae073c4f180ab1699214e42989550aaa1d5454a815b03161ec45a581cb169e0a1c44b806716e713dc095814a96e312a407a811496a72ebc34a8a4f178a201c3404b4f92aa214c0ad87b103960a1c0398a2106a12a5654a8b4b845207fc4758b458db22bae169833b05d92a562548953124a21440eb81cf13c61a6421984a912a6249442886950d3210ac3c6844508b6157408a88eb01e629c636c8a3b85a60cec17749e38c8e18e42d287e30eca111422e49858d2a1a6414b87b5930a10d22abcb65045208c402487b50c8e1f6c3f38777086a155a3dac695178a0a5c3bb42b192aa00640078017105d001e00388f910da0ac4302886d13c61bbc36487270c6e24fc4a0883d0e462d1435e86b10dee1be4463813505720fb4200865f12be07543da895d0af614ac5e4823116ca16bc39a804500920dfc1948a7093c7060c39142b18c0a23e43a782b10e4a1bdc37c813507da1ac435e86b912ca1b2449f8911107a23e454a88c705721d4c4ae84af0f6a257c5e48bcd13c628ec2da81cb03f607a4114823116ca207c0228049126203143b1860b0eba080c4b049e386de0e1c4f18930952b1c9437b86f9026a0fb435886bd11f21d4c4ae87b516fa257a3dac6c917921bbc49f8911107a20e43da8baf055e0af45b48bb50e691ed65e486ef127e244441e8bab045208c40ff804916d2238454a873485631d3c4b286c9127e244441e86370562257c5d186610cbe231c09a82b909961d4c4ae8bc9179a28c2158c6370e9e2594364893f107a1ed446381d5056216bc3a9895d179a0ae434c8b650fe610ac219837f14e31f243b147b58e9e25943648637127e244441e82670cca19745e4875312ba12bc5e68135099628c415e87770ece1e9c41c8baf0b5216bc3f186ab0b0e0fdc21582530abe1a4c2b2872f0f6a290a41cc1cb077b280c4704135928220e2003c007026a181443088290e4e1b244358723169e21743de83ed0cbe21cc15c81d517560ef23dec6f90dee21ac00787bc877b21ac5a7885d05621c8c37b86b10d7a1c9c31b86ef10d2205443182b90cd61a641188a71080202a439a852b16d215ec4384135800e12a409a88f70e461ae435886f50dee1be40c18b490d921c9c5a584010c6e197c45d88ff057207543028b9b0d2a2d9411485a9120219c447981ff0d522e942ef839907460ef447d857f15d611ba15bc2b704610636024818d02350ac6377832705621ccc14b82288f131b345224135826a20a22acc69916e61cd21b8c049046104d636484a90c0a1bbc5e88bc901562e545f087770ece1ff45d884a90c0a1b245e48b9517c21bbc5e880ab0eee2f045d68135064a1c9c31b8b5316e104d625486c90c0a2f843778b9517922f44055877717822efc2ac86ad175a063c3c48bdd06e204d45e587b506092ec631383250e4e18dc5a68b53855e0d5a313cbc117a21cd43998bdf0a7a19d42208626969b2e543b387ef0eee)) (q (ReplayFast.packedGroup 6 0x25743a889650d922c245488227018e12744ad85050e6a133417d83f7107216ba282c83f12820c9447082d309f30d4458887b085f71f7c28240c78d922f2449f883d0646031c5da8af8818f24fc488883d022a046c079804500921ddc47087a70eb60b4c12982d1018e03dc185895b064a28e2113c5850cea18a417d87328377191449f8911107a1ba43848555095e1d545b3870f09f213a40dd8787031615744e682b50d3106ee2578a9116ce1ca449f8911107a2ebc2c281d70b4e1e1c0c5855d0d261a640dd86250f1a089c04582d1022e1f0406387e08f0f04540798a7111c119de19d8a32836b1ba459b81b514c61c4438986370c9a18ec28184f509da1ea45a58b5311ba12a45e087590f8a1f8c3c387a916a619dc5df879d000201143f9811713aa057c07d479d8f3a1e542548bc1172a2ec43b24bbf96a606cc5394677857a19da5d8c4a9000a11140ee845d17620e0415e8b64969712a45478115023605944a388c3169624b43a881f910a62a2a0b2c04509522f043f187590f0e1f141c0845d13aa1ab422280fb02d205941824a7390fe036c51dc0eb1045202e44880db01d6006a3d4c4a91782252c4b887db0ea225f43648bc906461dc402482bd0236090411780ad0d2e19e45e14691809e0ed2127c4a90dd21c3c2768a9517822cdc51d824e8b1f1e5c5b3880b0316163a0dac31d06361ba459b81b50b3a1a443d48b5314e52cde27f864b0e1d29ce2548bc10dd22cdc5a5831d063629cc31d870d08c2116c3568443088a2e543f187590f2a1f145d8869d80920af408b824116f21fcc34e4bb18cee065c5bc815f14f129ce2548bc1172a1ba43878a9509da2ed433b8bb10d3229cc3ed82410fce013c21a4bb5857a02b434c4bb189522a5433b8a58966f2cdc5784a5989522a545ca869514e6296431282cf173705840ae830a8cef2e5415a8af9064619dc4724b5385a60b945a7c1fb03f207a459cc80301b621f23d4c59d09521ba427a818b03261c3c325863b0b1f1e5c51b8b9508c22eb42c74797882a10642af458f939a1d6415a858f0f8a2de2348c59d09521ba4348864b0c761c3459c8b4e8d3b1d743ab875b0f521e5c0ee8b65056a0af43bb82530d392d3e51b845b169a1a7c22187c50eb22d2e4a38bd10ea2255a59cc70d0c76192c2ce824d101528de1b1835f08b1202e5e08bad169d1a4625486e90e1e13d427684ff17822a542ce824e8cef1d44476458d8d322d9421a424f8952046c0248045151e2ce412783d70fb61d6440587d10fce1f1421a83810d261a6422e89d5056a089434f86a9073a1724340424f8952046c0248115151e051c34882cf0b1a093c31486770d3a1dd43f284350d32089c11281bc8d3b05a40b2830a8d2312a408d8049008a04545478147146e0ad45eb8b7102d205943ab87c50fca0e0421a845d0d261ab434841b5863a12a43748b4b0d3a2d4c325863b0e1a2dcc424891d129612a43f187a5173625c43a8897d0d922f245ea8af900920af4056822f04621a5c0da8ba58cf208225cdc91d12961d643e2818b03261dc415a858f08c22de63f9838096a7212448e894b0dd21c3c27a84ed09fe25c43a8897d0d922f245ea8af9015a2c9234ec31d0dd2191438784f509da13fc54a80c989522a445ca8bc114e60ad415e8af902be057453c8117008a089c2d48baf0b5e1aac34e86a901920a3a5a5c4a914762d2c325863b0e1a2d4c5b9c44308b52d4e48e894b169f1d643e28b4d951e046c230804507012d2e51d891d12961ba438784f509da13fc4b8875112fa2ce625486c91792051c547811b064601243da8b2495571f9421a4a3b8dd2191438784f509da13fc51d8a95882a106c3494a3b89522a440a38bc114752a462c38be494e712a434c8695015a29640af815d14f2045c21a804514e52a0631b870d152216ea539c7e90eba0b4422280c894b3065c57c87910cee1f6a51dc4a9151e045408d8045009228dc15a82270b522ebc2d7869d0d5227345b8828e946f1a6434a84350fd21f9c3f2875d0fb603d433b877490a7164430585b68f672e545e089cc8ee3252c48e8849139902ae003889f10b622ac45a80ab0ee217dc45887230e4e2e8c37c865f17711dc62f084a9116a1d3c3a988b7115e1b2430185f70bd6229445888b3116e1bbc5d18771115a28a42988a45064a03cc44e82d30dba0bba3b8c59114d60e8c36d8b790baa085c3444627889a1b12055c0ab116a189c3648bc90dde228440e88a70e461c9c37b86f90c6e2ee41f684010cca226c3bc87350e6614ac33a857b115e14bc5b48bcd057628c2313c829115502ae455885b116a1d3c3a988b7115e22d42548bad0156189c0c9804b0235189e3648bcd1792207445387770ee21b245e68bc9103a229c3bb883509ee189a055c4a9175a1b245e68bc91142207445388a5015610cc0c98563023604542958531014e03cc4568a310d2e18dc33c872511661aec3588a36815712a45d686c9179a2f2440e88a70eee02ac3b8c18f0c4f21ec313889c8ed31b6c51b46279142229c16982e501b603ac0e58805061207a445840ab8d922f24254811b015604520dcc6730b8902ae3b187690f06000400f89d501f5001e0dc80070156240a207c045150102ae43b89630952103c36486ef01560ca45d48bcd17aa1cd44ba81190a5614ec027857912da) (ReplayFast.packedGroup 6 0x19e42014b3f8bc62cfa5f3c4e50e252f96351870e961f2c3c1774bdd8f620d4a5ecc42d0ac52f5e242847f0302032c0854bcf96521a8c2e24bcb8736172a3b7c1eb05c901be3ba876f00dd2ec63758bb0978b11042374bbb8c722eea5dfc44708d12ed633c8b290e6e1bac5b44bb18dda27325d2c37307612e6e35485c49727165c3624b5b8dda1cc25a5c43316b52cce1cd85c4963710b430386969633192434a4ac38df2143c3914a7183462966164835a94ab0ae45b24a3b8dee19aa519c0df01de23c250fc5910bb5279646a86e911d5273e15482ab0e8526ae34f8441088a17243ad88ef8fa20e7241cc2a31071211e1708b18907f0b8c09c83129073071c131482b83d6299240bc02b01e1201e16d8a1e8fe70e743e987dc8eff171c2e282050efd1f8608a8ac30ac11dfe3bf839c8fbf11a41cbc02d072d1f3e022811a8c832b7417682ef042e29521c0c64107011f1e16e82df06cd1d7e07c80f70ebd1ebe1bf87c70ed51ea6298855e8f4f1b4429887308f3b1b442378b930e611e6e3298b8e8f2b0aac10c47918b4e1aa422c478b8c9a1c423c3c1fb1005094e44a80eb04a51de651d887e8e73041c2278a168e1712444f2469d89222b022c7c6990d2a10cc21589ce8ab3110451343d586aa0d6c19282af0ab100063028000852f114416c86c484a7225406d8812839b140c59e4003858e26aa000c003000202ac0e686e304a624120e6c8f9039a0a5c45d43818b0a2e3a14bc64d05721c3c34c84f5084a23f42bd852b04a6241436487791571094e18188d4839b23dc4158ba111a906d61aa835b058e2882001c0ab0002000c0e6886b102e1ba4388864d036907760af816b0ac107364358817063606d642e8ba110bd000e00080ab000607344a0883f0c9a06d20e6c941107e1ba4388831b036b231c5d088e0832f03ac06d881e81930b3c42340038156000400180c882cb0b44599415d852e0a34114407d8dd20c744d840038c961934322863b0c6e12a43748b95178201f4389858f08b6118418e86ad088611141b7815d0eb2000c3e2869c82bb230c4a58505010b07e42dd4003895211843ed83d70eb21e443d687c5169a065c04281b517360e04001825280fb12a45e0864b0c9a191431d86e90e1a140c27a84ed0e160f5c3b0815d0f5a1e6c3c5807f00fa012415e82410462094c0ee81cd0fe611720aec4a917821f6c0b283d50f2211740cb86ad02c2057418243d589522f043ed879102ca0f54022819702be045a385c94b16a623721eac4a917821f6c3ac81650f221f140cb81b50701093e2c285a6836b29e40af8a8e81930f542548a950dd21c3c27f84ed09ea1c4418e8b951782093c0da87db0eb203245da87d10f221f9c40387c5032e02140b1815f0f1229e408b839d086a0114349869907021a04112845d0d96188635485c88b47224c2c6cb5310fd157616c82d710450f561ea86e90e1e13fc27684f50e220c741278bb514b20abc1ad41658952046c08a8a8f02c9141620d84170b021644310894e864f1f742c3875c8617206444189cc839b1ab42228b1a8003000443088f901560c2c0e684a9167a193432288ff0a060c9a185c1cd0952191432688ff117607e454086c105c907360e68a470e2e241427a875111f9094627a8b08839b12a419184a904a223fc47a88ef0a0613d427684ff11fa1d44482832705721a5433a86790cfa1f8c3ed87a50fce14140e6830b0481141646a82d304121ce4172432796a62352128c2510647288c3874251952223d4477850309ea1c2c27684ff11fa1d444828251057207545e282310fce0c2e024858c84a30c843dc87ab0ec2059e2c28bab0cea0ad41288628818f1b742cc82150bad000605580c7000221b2098c87316fa217200ec37d03ae2a72002c2090455000637480010e221c4c32686450a0621cc5a9885e80031ba418d831d10ba216400086370e1a191443981f9000a16ec1b78461094a2bbc433875110a621e443a87cf165100162ca87ba80030c9c18e885906361ba438784f510e21d4443c850510d2218c3748b370e1e13b43f187af0d922f2412987a50fb613d4438885d10d6205440b80010eca00740ad8329000a1ec439a848b094a14ac42f88670aee10ec191401d90d220544318b250eee02bc05484310d2a007411888670cf207fc0eb802110ea21cc4ea8a6b10dd00165e483290e6a2dfc0b3820906161ab422e8021003e08b2000c6e9166e1c3c27687e30f5e1b245e482530fb61fd43d284f500020014098848f164a1ddc29e80af01521cc45d2822e8a0b06cc3dd400597921d643e287e30f5e1f6c00282d1088a094c22e86af02622c943bb80af015210c411885a3070104c6168832902620c2a193c31d10b21ba431d870f09ea21c43a888790d9219d43e78732836b1ba438784ed09ea2cdc0da8bb5049d0c8e56e8350836b1f6c3fa87e30f2a12a419186c90f66065c1938a8f022a046c39a80450a7a11044ea80f7051d031e05581b5018e1ba4388864d118e19144af81f90c76192c31b8713127e244441e855d09e213f43f1895d0ea225943648bc90f0e12c424e893112b6214c2828b7f12c11e1e0c683230ecd157637487110c9a19142ae40c7863a0c6c063855d92be2d4c47042fb809e0eca113c4b1126106ee33a8732818f0c6c463831d127e244437486450376)))) (q (q (q (ReplayFast.packedGroup 6 0x128e3518b8e87eb23b459488e90746177c3388af10e65055e2aa845502ad09462aa84550622055e37d825081672ffc0a88331061d01be0a280db05fa1de44f488e7188622742fd8c7301d6315445c81bf038a038c42f81cb104e235403780b30332069c0ab810b11ca128c3ec83f511da23ac3778723182e181c35d86b10aa2236c512835314a22a843b485df11c60e6422085310da211ba512c325165223a43b488299452238a059c14501b631cc0e582fd18862274071885f01d6315445c877913d2239c03788d50c9207141ad8355053e0b2c04780c101662bdc39487d911ca20a447589e5063628942728714944b28945ab48298a3a20a23ecc72901c6217c03788d509460fd4475812518822cd447186d70d8a10fc22d43f58636192437487d880df0fd4251806e8fb313d438a406f8bf60514037837d15390fd646a8be311d6279418d8a6285fb051406d8c7081470b2c1a8406f857217ec32488d5104a235c037831b11d61d3c4768af10dde2ebc5e48bcd0d322bfc2978bdb05fa1cd2037c2b90bf6192446a88dd104a01bc476874f11d613d45f2879a80df1b245e48bcd04f21a6405183f500dd09de3ec827698e70b94638c2d70ef131be2fe8375094a304a636c73505321cc2635c04f11b531a6286851b170d315606d81e51045308618a878501f52fbe16683e707ca1c1a598c1e503ee20ba4c2c6bf0b691e3601b89848a0f2f04283436386c61e323f9c3610fe505de36c81768cdf1c0437e86ff1691176620f84230bb119a633483df0cdd0a3e1af828e964b2f44598425184a223aa4d5ca951649261619689848b1f0cb42c745078832141a3c6c6a91355156620d878c891b12342ac46078c0e2dda5a5c41b17dd2bfe20a8b4a8ebf00d43af46f388322bfa267c6f3099d2da620c8b6888e71b4c23947f388321fca602c35f18090c2e444830a970b1b7c5c2492785c2249a4fccc4d13f1009e53080269563183461049b9802626e21a4c31d156105de1a481768023002c008425b8cb6096a173c6b705cd279e2f389e680b3184402c43478db20d1a553c6df154d2f6e3768bda8f7f16443df4789891e1e225a0c03916812abe36f8aae98371b7c62a419781da065a3ddc0e30f7529262cb8a4896ab23145aa4b4991ee2d222e8c03f0ba12fde3818c1a8ff70b545fb404180821fea1d4c04107510e9e02083a684b7079c12d447d92b2003c23e41b9888611143b281b898cf071c10d41b98fae1f8c1ce81b88aa713442a94b758b06179c5ba40bb8176018a632c65d0e41043e087812688fb256400c8017101111e623e84790789318e19883170382098a5cdc5ed073611ce5cd847298bb084436e8a1e985f0b246174c3b865e0b6c17649e18dbe034a161c60f0dba08441d189e10bb60b241618c5c93c308443078c3b13c11fce298852f0fe529863088a6098771b0435982110c1e30ea4d6c9ad130d307e32482b30d2929c660f8a7115b9287e3068a1e98c319643904c5f8b021aa44d185b885cf1b0c173848898bb1b0462d49cb989a272a1d2c0410749316e56e8b11013d308e61180650475316616d820f06820bb262bc2ed0d8611fa02ac2c900aa08fa60fc35306aa0b0c5ff4bed8bda19e460f421f801a00945f6802d047e16e414e8591043d26e600a89b898ab113c0838488885f10bc2b14395805a0e52629c6e30e6131460798ad0988b224c0758c44989f19cc1258628989b00f401f82f09507063c27e8564868f083c1a382ec93730b744dc462185ba2a0a1c7c62108e5016602c838f078d30b610882f081a7034c6164c3b98760bb411e805f15b9312e3718b28989307840f8880893df0b5c4f74c47839607cc5278970988b203c06d8892968f1bec5a34c4390fe036c17281e10ef131062728722987f2ffc1a84c3d88d2037c1b34c3b807600fc11e4c39865e0d4a61bc645149d30d63228b08967f1b3c59f425184a2193445c4c338c8a2c8a618c42308421d02128c8e511d6094447045e38b06178c2e34c2f80be08fa616c179021930ae16e821505e130a601281268ba317441d34c278a061a72612c2dd06d1308e11c80b904752abe16f8aae984316440fa81e306d2176a5a3c2d5062527f64458b4685d727f41754c1f87361b4429885c50d461cc23efc447096614543ef4c1d84321b7410d4a5f82e2297a2eec6db0c1e0e8c2ee4b1f89ea289c19186a515022c7a60dc6fb0e0a0ac260cc905063a2262154c2a50552072260bc00d002a1be4391850f0a2203c2313c6ff0dae189a56dc41f0842108c36b8adb091127a60f489e8982b0c64182445188a203342714c1388ba304635485a6981f13ac2978560981b10b42af43278b0a0c9a4e3c6790b8d0bce16482c315ba027c07f82f2896f040c36f84b7138d302e16483509813191438b4c038dc6298a587c6d5180513c62788b0e980f13ac297855e8c831b743204c058eae1f141bf4c038d0a0cf43a147a18f421d8a600c37513a92ffe0d18199013d02a605380a90d312ff619d86d906aa0d4c0bb8a5097f722ec32988fe97f306040854bf785ae0b644784bf589a21542587c6e70e2505de0b98177161d2f760d1819915ba2f725f9cbe50b4d2fc6272845a97df19f433a89cc97db0094015823a97d710b42f68a3c9353063c4d44431809a10c45f4c5ed07360ed2201c5e30d9e) (ReplayFast.packedGroup 6 0x1fc35886bd0126121c38483e107c60f6447b87070676310c3a88949069227f450182ed01d606fc3ff407f80fe121c62a8093140631d404d407f812601fc2438a6711ee0c6c4628c751405024e243841f0842024c06b80cb01be034404e886b128218dc322864d09521a744a688c508c225140fc836f165d024e04984870e1a02761f083e307b2035c06f80db10d625040a889fc8127121c03f83e107c60f6404982e3110a256456480df01b62d5c4a04093890e028c32688c50c8a253431b8015013a0f8c132800b01260f640fc80db00f60a12051c48700fe0f841f183d90e22291c374895916920b8c442409b8f16231203fc07f01360f840a080d7014503861f183e107b22d2421084230cde0cd43a5407f91be0f8c1f083d9061a2d2419783e307c20f641868b490846108455e895905b6121c62a81530272028c38486050442242c41b8413013a024c0d0835506a21d5415782cb0aaa24ac081894501c2254433c8b2917662c9434b816d0a6e192c31d83d70eb21f043f2832b00fe0a545e5843481c31b74176821501c21ffa0a9c42108461b240a9430d81460f8404d82f701ae050a051c3e10136028c4c8415396d62562051c2f710d6121c30283d905aa2edc05186b90dc219bc186895908f604e460e80ed128203ac0a987ff039207fc620822f009e01245c886370c9a0a144624b91890e181459b890b08262c2459186950d3213b421a86751721310615782b904fe231260ec4870c0a072c63a88c505721934114869503fe19e463b895088f70f8404d847a81470f8404d80a308f703340a04151890e12a4281832281470b5418882211076027404d8093107e03ac0a8847b01452ede19788de890f121c46f4aa198c60c4a243cc8111ee255455086bd0d761ac437a8959176e30744a2848712922e0c19282ef05da03f450181bf18d1121e2438bb6983b107c2108c78976f255455086f512b221ac3028c410d921b8435e8c8111ee20dc20f841307c20f8c21083d9176e254463b81ff042a280c64381cb13fa00ac114822d0ffe0ae40278045018a306c06f88c5128a25045be844113aa25342678657175e0a3a5dbc95515421bd44ac86b10d7a320447b8221013a16fc5bf832505da086c0df8a029543320447b8221013a026c55086d90dbe1b744ac8951176e280c5c48b7f064a0bac0df8c1c976f1b644ac86dd12a21b7c4a28c8111ee255433c86ef16fe1e9c192894915831d4c0d6835495430f841f183d9154221ac56080e313f92b06550886b12aa0f841f183d9028a121c50180d718ea00ac07487ff0a4e07a43358724890f255420e84210ea6121c0d6848b098212ec2bd8941128a13945604aa192aa2a844ac86c9190223dc20f83e107c610841ec811118820b4c501802b190e27f40c68bb712921d4c39184e50a2a2504078869d18f52ede377890b106e2f340c78c0f022a262c0798b4b176e0bba643c955140600ac0e58c8111ee1b243028c411792242c41b8413083a108457880ed01b625244a087ff179a2d9c0f48777175a0c244a64c81990225524f0c2ed13c20baa642c4e50d3a250428a89490a62320e0c7856099030cbc37d82db06220c4c41d809d0136024c1f18a0303820334015847b04c51e863d082088247048c1e24c7f8842108c37a86d90e95161e37d872484332a4410441bd8b0e06f20e3c1c7043111d6079847498fb13f454bc31f1591248e36f8a96922f245c4914c7b9836251263cc103091107b60f68029050d2c5606f89ef162931de20f84230d721ac42ef4c7583ca07dc3ff4c41883e1084245849d095231025f1c8171405245e20f84210916245a56dc41f0842108c36386c90d961b344ac895111be25143a38be315b61ae417485de98e30dd42d74c438842108c62149179616245a243c1ad090d31a601587fe98ab0f841f1842107b2108c37486e316922af44ac4c4386761d1a620c945128230c636f89b2982f0e2c1e14bc385a627bc17282f100562f0a5f1c6d918612f0e06587fe96d72af446f4b578a0627f258ac0ef0ffd2c0e210842316052bde07587fe95e31d4c0d3851d0af52aae3a7874695431d3c6184a858bf6075c1be88be94f71b7410a82ec945722ac2ff895e924f100c5d98399162919a63ac8aaa8027004c12c86691086079413f4829874220a2334c013001a19a403c8a2b124d268632d89a09457004c0398a00944b199432e80189343198c00c48bf8c8a16ba451c72108161c8a414c04d14f51f66287851f170d19a609d8705117e28aa251c2bd056a2da2208c6ed0a5e1cc4345855e87eb1d6c5e1406f80de03b447042fd8cf22ca4542869482af1284059c4f5064501d618d871080df051441388df01b631cc0e582fd188603ac0718779113a315442f81c113d207140df88b911ce0ae4324806f016609440ab88e507ea1bec38187050cd231a45c38411061e056403a8a0088231c143818b8718d217ec0a984a9153a0dbc5b5841087eb094447689a1104e237c1888317064a28040aa813b01421f6447586e311da17ec42f845509460fd446d8375094e2a723eccbe30e45128e36385fb104a235c594873311d219d433e86db11c62c4c54e837b0de61cd2128c3351145055e47385fb1172192422a88ed0c0e236c128832502ae0c5c09d84a3165223a41fa86db10510fd636283f508a5)) (q (ReplayFast.packedGroup 6 0x2f3e33c8bce993b035c00d4b578b262d5a1cbc397177d326e18e8a62993317dc2d54c9793de325606b80e5103d324e20d84190e6d31ce43f8c7301b607840f8882298e721fc06d8c72992314c42498c0c82f70c440bd8316991f101c33540e78cf2039a646c3750761322e5a58bb10e65321e50c8c8705c905ee0bd8140991318f457f4c7583ae31d2643c1f7102532160f481fb10252c562878b149903182c2c88a1c98cf07a46334c7f840608a204ec09d073d31ee3718b3716950fee1fd85ae98f3176c2ea81bf0f29270e16a89c298ef197400b800f100131d61be85aa98d307ec0f4880498cf07ec41140e78b8e1a8c5d940d981b2039a23ac5f1073611d24a4c3250e6911d623a894882d305a42384c6389be114a04dc09b0a5a273262dc5830bd21e6a62ac53108e12b5e3618ad7154d310e0f081f1003531060f081f1103d252623786a50d521cd44a485c895ef268457b82ea987f07ec0f4801a985706fc1724c2585b60c441768c238546319a60ec42f1191175e291847c807700ec2eb442f8a621e220c8c191085d2db620b8b6c982f00d401c8ad110812ffe36e8c2a97f31bec3904bdd85ca07dc0f2834181ae207a17ac6dd042e0d0417a4b118b322c424fcc01513f1287e06f80ef0599039e0738368804f1b041088027143d2f2e28f8b9a978f0cec4d089a49737003c00c8b9a97871bf437f80188f4300dc3d04bb78cb616ea5d0c21105d50bce10882f295eb1bf457a483f8e0220fa0cec1a9033a027a50dc1ef14352e6e00b882c9723232c32e8ac0970b19842dd4b11842a176a3e0c09f0f822c425b5c8d90725175e02e809e804f183401342278952089a020c5df0082175a4d2c74f0dea26925abc6590b752cbe36586cd12d52c5628f8ac09607180c2fb8936943f084456b8a1e95ef083c04f4af194c625f256ec51f0a1e11f256dc44f0d892b5e16f8c24944b1bf45124ad5801e005c00c881a8657145422384b30d8a0cac5df4ac1802e003c00c801a87270e4c1c88ab187d62aae00b801906cd29c631b89c894bf005c00c800f102528963418a04944316543624a018722198c2de49fb8a2a1c8a4fcc215139527ce00c8800936b0e9c23f49a597fa28124d0c03d007e0baa4c8c97113ce25ca4acc511026925563c080fa92a305a408c494d81e625260ff832505d52516171801a87c72fe423f4059888e0f8a009c05900250b0e02c82c29283016456b492f80b2289248bc0591341242e02c8c3e91ef016452f42f380b20bca46fc05918b5231602c8a70915301645ee488b80b22ffa0dac0590369190602c864089f3016427c486b80b22e82007c059001d005e02c80168f6301643d8484380b2210a00cc059003120ee02c89b4906f016456e47ff80b227ea3e0c05915a91c3602c8a208cdf01644f945d980b227e2243c059134911ee02c8a00813f016404f4423874e2e1220fc60d083d10860168468883f16445588027184510762c88ba316f5104e26d86c487e30d3c17743e3896a261a1f0c4e50e490f662fd85a880c702dc031432b805a1f1a04dc56107e2158a02cc0590136255456d86c90e9e2562173c2d3156906861b783c680ff19d4314405980b201fc4ac833b11bd054e2198bc681c326dc34a407f80b20c9403f88df065e23dc5bf89510dba08445e140598136255402c81a105ce1d4c195894511be03844ac86dd02a62542195c32b00b10b9e43582e706571b7c46f42e78d621adc4a2849d05ce25240708959128a14c4358809b12aa1c8c2728561030a0d52173c07f156a026c4aa8421083a2bc4445849d01c2256403f83e307b20b9c335830d858a0d4a173c09b12aa321438f41a181c2256402c809b12aa237c36f86dd128a254456081538cf217ac4a489170a621e9c35186a50b8e11c40ff815181e60baa070c09b12aa10842118aaa80b3016446f409d8eca1f5a02cc09b12aa31fc4ac807f013a254433c85eb0c42107c21080a303fe178c2e5894d00b20b9c55a405980fe107c20e8945073624bc02c87ff05be2ad2051c2d305d9027603f841f0846084417686c10bbd026e04d80a301da250204dc0e11292026c4ac84210846222c1a4809c81c3026c4ac87510136256462188de8147026c4ac80e10136256436b8945091e110405188f716061d44513894881c30384051c07d02a2222a04ecb6b11ed026e195809d1282028c281809b11150546186807e81470cac371807f0e1e18dc32688c5058a2ad44f782d903da1ffa04ec32b02a2028c04e892e814701fc20f841d0c22305a04ec32b013a254405181a11289054619587290e1205443aa84b3097e251449780a302a50cae4a6807f0c8a1b8c58a870f1282140c445830d81b603ac4f787fe82a30544186832b12920f844a6809b93d2026a1f0c6e318650cae186807f083a10840d3835b0af60b1427288c50c9a2c22186c1511116140c5648b09063a0c7c32288f7118a2534132c2d516f905460a889408343111c394870900fe20ec20f83e107c610840f98a650e0e237c36f8c1b05a61b142ca80ef06d9054e04e895082a32c5403f409d80fe183404e88de814719e42f586c90dc612641cd8b9b0b962ca407981ff064a0bac46f407f80fe22a204ec07f115208442ec409b81b62bda049c39b08dd01fe46f84230842026c55e895900fe024c60e8a028137) (ReplayFast.packedGroup 6 0x12d449c80df05ca03bc40989ef037e22cc57d82f081eb03bc06f881301da225422386df05a60b9450c89e9038607144678979065e0cec36289010dc20c64509897f0df21bdc52f851f14fe03d42114a4185a61b7c08182f101ae0b940728c87085232145c944638892118c5344a3b8656233c3ef8c8512f11f7e2ff85f8894f0ca4520442981ca0784409438585ca0b5c129432b83ee079440940f5888e213c66780f512f2165464c832b11d103d62ce884f088e333c68b80f50fbe101c3a9872681eb0e143a987230e4e03d451d415f894e046c08b86950d3202b40af867d08522d2c57c84431739340648b8afc94d31afc2258d0106d517e60ea8a6888e319142fc85a6813b11c423780f7013934ae137827116c934a60c980490aca02bc1184b93837e07f2544c6d5172528262478cf084770184307823a896f164454440d98dbe040c25b8a0901b101fe377824b00fd349e06d8a1901d60f920bec4dd02f9349627e8d1895570e341c28aaa9a471d4c39143eb87d60064007801706ce0dac23447cd84120dfc3e687a29a4319ec10285ca9a3f0af41174d1d819a0c4a382c7030e09346e15e82b51399346632686e5863e1c5a31fc6e50c7e1c3a67cc7c90fd133b638083110c6a1d0a669c1971119301636d84470d8a0b5c6674bcb93d2324a497c2db19a522fe36c8cf88efb143c5e5477581da2162312c67319d909862fb88be8487098418840f58e4e1c8c37c892e80d70f741f4866a80d30c6432485fb149e2d9434c806904ea09e4121806b0d2a18942d783ef180a0dfc09687c50efa1d643ba86810a720ca40c380f502dd345e2598bbe9a2b14542344cf3857233ca62bcb3f08062ca45d981ff07320c942958c569a271cc439b828b176128e61698a389a1334245014a698ca629a2688c1fb03d20daa5fdc7130e2e1ba45fd4d0f94b607a40fd83689a1b05cc0864d0b8636194c4c94b938dfa2e4a0e1c1bf03860bb24a8c16112a1342606f8cbc994f196c6534b1d85be2c72683c64512bd341607580db1011340e0758b3898c722ec658889e8ae70b6c1898c6301a615ca680c9170b75068623081a1023533fe5f285a899fb1a8c1ec49b5899226d263bc8c10cca31da654c4f3195133ee0e7875a99f30d0c17641a1808606822e3c5eb0b8d33de27b8b34945f28bc3914cf58bd6181430185f7116622944588c8111352c363a18723161a228c390862b191518d631a82a70d0d322e1f58c8a945f28bc36b88a3161a149a645c017191533ce2fd81d50451146e44b851b12e91a3e0b0868e94e7250c5394a39820e28e2678c6cd1789274626e89d094e7245442089cc948729cc009887e8b572f443718952859f0c9c2d54247859e091c5214cdd8e0633c209ec9a101c62d1c66e80d713de039409e857301fe05024ddc2d31245125e24b89ba9563108423483851561305635f8599199d2906377812b0a6a290460a4cf18c620c5a64cc6bb0dee1be464c4cef81de037c00d47058e0a0e4a676c5890b8933ae0ff8b3e99d300e401983b496632cc44684ce781be03bc4174ccf884230f2663c0ef10210376234842101ba0d9a651c2e505ae065a017c02f06cd32661c98468992703bc06f882c901b00e401b85c88f4b1e94406436586be0d9464c891c985b1b746164c6394721b7c17289ef1342041c01582cc8ae71bec16a8311168e15cc17289ef134200ac06683e68ae732c441c82ea824715cc09140d581aa318a645c00f00320b32608c37b0c8e304250dc60d143527e61698ccf05c906e622081b88f6b10543da432b8dbe0caa10fc63d043d093636e89f883731a7c0dc409b849a026a58fcc9319150de62508b1e80470de401147b580661ed2627c221198d13e64d084f881cf1b3c0734bcf8d9e2f3a193c365064d087e3788c4e83eb07d410f400184420002179c6dd05e527e616e89f896db00e45b640278d6e009a53dc2dd14f5120e36f8482962b15546514ad984422b62588c51516290bd616d82f495eb1b5457a42a38dba2c420e3c2a3038d1576169855c9437164450d4ce58c0a216a671ccb110b933760718cdc99c318141174cdf8d2a1a5c1f9843499bb0b6c37d8b470622035c4d08a6501ca07041f28141013203fc495898e99b700f4084809e99b318dc34a4cd781ca335606b882e99a71b74176465189fe19443874a6f8dbe29ba58bc5b7162e198c32d800e8b3718b42cd49f3802e003c4f94c77918224bc63b42418cca2e1a0e9c24103a532ee44b80db197533461af83650b4d1ff63fe853c8f6b012402787b4808f00cc01b822e804701ac0ec804700453046608845e999f035c65e4ccd88521bca665c425078933261ba88be998f072c30a8cbc998b0d841b285c49387270c53280d100560daa582c83907d21c0c5824cc383aa1852660c87b03e22042634c1f318d117a62c185e9171d1c6e36e871a997f01441154cbd997a07ac0f081f1100532f644d81f703ca201265dccbb112d308601a8c208907113c0838482997703ac4174cad8a4632b265cca19101532de44180db01d60d7265ac87b1136004c06d80eb100932ce16a831099630b4c3b74caf852a171a656c65f0e4932ae37d872299530dec2304ca78b2616da652cbb1139a2d2c2c2862887f71bb4297873487ef0fdc1fd4ca3895e2bbc4364ca193de327e06b80e51011))) (q (q (ReplayFast.packedGroup 6 0x2450f42c380120b0a4a0c00912812b5e0048bee9217002448548f7801223da563c0091879237e00488de918b002446248a9801222a2550c00917f9222e004888a8f8f00243e341b5801206d2320c0090c810b3600482cc90d7002443547b180121ec21b3c00906cd0db6004836c87cb00241f243e780120f9a1b5c00906d5210e004884287b700241ed49098012242241dc009107520de00488368fff00243ff470d80121c32528c00914a111ee004847a813f002404f4a8f95ae040c6144a4d806a2932545c53517aa1582544c4b508fd24be501882292370ae434a43e387c6121238ac009105a0d9c1b5848b0952246c68a881e8b7f288c38a42a18b7e0a82033c5bf00cd18d62df8634801b24bc00644b7896e003253fcc05001929ee544800c94d716fc676423b84760032534cd0f0019297e60a800c8b3716fc2cd4a5b985a003238dc71b0019292662e800c9437286c0064a4195ce003251dc5bf15b128d62df8c24944b31e40064a179902003217ac2f50019284e5ff800c85e70bcc006424d849a00324e0c9c10019009e013800c932316fc4c849fb974200324fbcaf5001927b6512800c85470a8c0064041808200324daca7b001926962df8c2293432bcc006441d883a003220fc41f00190b0e161800c8ed31da400645dd8bba00324cdcb0f0019266659d800c93272dec006479d8f3a0032320c64100191ce639c800c8f7f1efc006485390a60032063c0c70019263e524800c802316fc008498194b600324bfca6b001925e650b800c8427084c0064217842e0032106c20d0019085610a800c87470e8c00645cf8b9e0032342c68500191a0e341800c8b33166400642118422003236ac6d500191b6e36d800c8c1b1834006460f8c1e003236ec6dd0019182e305800c906316fc418421d8b7e087210dc5bf04351a1e2df86868bbf177c00645db8bb600322eac5d50019174e2e9800c8b9b173400649738b7e266a2cbc597001916462c8800c875316fc1d446138b7e184a1d3c5bf074d185e2df8616846b0cd4380823492d70b54442485789da2dca413c6f90e45029e3a386d50c69025e3dc8320812b08a4053822c811b07e42c98bb6807f17dc34b403d8c8a1a4a004c8270012023401e803f05d60c9436c88570dde1b74594800c8013209c004855d189902364138095011a025c563832f1342209a3d2c31d132505f6066817c8d031e9434049618e021d0c3a28961131a0c4418782e313a1258600a82e113a20c4a214c6e90851253e36c86f506761d3c3a24939892a3152490c6fb146a067441d4901865e0b6c18848e988660af434c48cf864e0f62459c4f31821064627a878a831310b46038c910a6213ec2b1819103122d2c6898696909f1bd4427489583de2e1211fc061047d21d6092884f8e9e1c8a0a7c4f7029d1d2625e8748909b0d6c1aa82c708f5204e3a78a048f171914191457395fe15922b8c6e709d21c3a28fc64d1685121e15c840e88530c6c3c5442385aa09421eac2d5027627b21ddc7b502350cce16a8a650666055466e8aa086571914609410f811e02e4087427b85aa2ad2131c5031869094e18f8a46846b1b5c3a1414f83121582091c4f71331003600688e8813709ec14d8262801b0b4c0068901065e026c3588a6505de070c01580cb1025026e0068901065e0b4c4278a670622026c091820f029b299465881f1019a263a091c09b001a2404533832f05a60bac4f080fd0852280a04dc2d3001a2404197831118460bac53280cb038200ac409406785a604f437d8b47062215cc61189e0801b019c0a6897f109e26944c086ef05a60b94015800d165e25ac490884d029e21d409180ed01be2254642832b102625e446781e1037e22cc4e585ff0d6206341c0823512e614c40c78bcd18da026a11ac75313f5048e0a7887505a6019c4bf82e50056213c0068961024627bc1298813019627fc11a8b9f0ea60e161ad83550672250211ac84f090e2e7a091c961029e21d4033814d12fe0bdc006896b075222cc59a89d509ca0dbc0038185151e045449c80f3046a005400882530e462e7c2b88122846b0b4c172802b109e2f8c409888b037e27da0a7c067029a25fc42789a513021bbc16982e50056072c0068b2f12d6253c490884d01c603a406b889512c232141958429102611044bc88cf116606cc2ff801d153a2cd432b84cf0702139427b899512e605943a981ad0b3e0f520a6c00d12d6123c24e896101d221d207ac5031669019e50186e900ce0c6c18e88cf112a036c19540678e2203d445980671476035c43a40f585a62ad40f589790ca6233a033c00d12d628ec06f80db12c2309c44a400d8dbe0034480832f14ca2c7401581c310250036501800d04a60bdc52080f512c21b7c169884f0056204c58e8aaf064a0ce419d8837066e260410d86ef128208d46588ab5119e0c640a6835b00ce25cc3a9897f0a062fea033ca8b1302113c43a89610dbe155427b818f0e6a14ac4da848318360eec0618067029d05360508185035e25cc27b831913021bbc545894f1242213412387330cfa0532006ca4110ea03d44b084a90dbe0b4c490884f109a005400680f1028a0e144f789e90396070c0df88b312f20c9419d883705e217fc4c08a8b014203cc54e86ef06f6045439a873317aa2f7c5a540f5948221d436f82d301ea) (ReplayFast.packedGroup 6 0x12ce2598002897712ec00144b98972000a261c4c3000515be2b78002887710ec001456b8ad6000a2b3c5670005151e2a380028adb15b400145498a92000a2a1c543000515162a280028ad315a400145138a26000a28cc519000510de21b80028a2f145c00141a5834a000a28ec51d0005130626080028a2b1454001474d8e9a000a3a8c7510005069e0d380028ea71d4c00144bf897e000a438c41908361b8437a873112ad211669180028f7f197c3df479789421e5a421c019002e003c3e1483f978a24fa405c2c311b91f7e2fb86928eab1aec37b86f915611a4636d83a30bb519a631b866887c312ac20c84150cd218dc2d58bd10abe1b841f046698c062a522f3c4f50f2d11c6272879686631824258869085ff106420d8c5284fb105c20a85e71919080623786a90037105c20d85c48007000c077801a80a3191467e870e803708040288a190035080606f800280d3126c5f44003840223f417f89770e02014419a88470006251400d80cd1109000e0348051040223f44ae80031122140c13280e512e22bbc3c54003840223f417f89770e02014419a8847107e006c03b833108e2095c13e8003013e04dc4b5427d840223f402882ff12ee1c0419a8847107e006c03b833108e2095c13e890a88e3210c13f4331840223f417f89770e02014419a8847107e00ac00d42ff80d2257439487090eaa080447e805105fe22442818b090c8a09944b842ff909a066444587b106620d4a100c06912ba0804438807d0cd10806088895d05fe25dc034870905ee2c4445780510eaa01f4448820112e2191458488e509ca22a4000420192ba01a403e820085ff01a44ae805104ce11c403e82ff12e22d4c47242ff80d21ba44ae8b11115e2cdc3658605128e2464422859d0c8a160c5428a6313222a4438781650b4e06e427686af051e0bfc339862888e3239402880690dd20b4c07f8b7d12e2298c18e880a88bf0dd422f86a908e105c60b98171141d1e3e36d83a317ad0d0e16d83430db229aa3b6c6dd187516fe18f85030b7d03fe36a821515d5014602880ff19de257238cc3ef06fe33e421a40ff80a201a446580ff063e202a07fc0ff10e212a45d080691196193438c86a50dd21b8c4d788fd12ee22444b581390ed91c66388806880eb1ba403a405185ae005403488cb174230fc62181c112e222bc3ef831b063e23f4448825112ee0144076895c8b0f184453b40ff91ca0b4c034858701fa03fc07187190dc21ba437188fd12ee0cbc45f8b0512011db662188af187e25c450685f8835306a43204719919601a40718891063e03a44ae85031589161e46580690b0e0c7c334c0e31121161e03482d30cee25dc07188910dc603a44d8895c889f16541b643f18b221b121f6c5030e2d09e606f8a6882bf07545af406980d209e40af83ed07e22c44457806912ba25d40a288e5178e202c4bb89e900a225c20afcb11115e0fc415c806912ba057c2728605166a259c4728a030f1e2aba1f8cba107e2005458888af04f201a44ae8aef02be1394302897503961c6459a8a9d12ce0dd4227893511ca2f1c08386df163a2abc19b833904362fd43b443f1919609e40348cb9028a0fb65f188e484f309e44658a19172509e62c3897112ea01a44ae8b11115e01444bb8bc711c9057e13c83f100d225744ba8b11115e0fb44b88ba31582132c37c8725164e18dc46582b90b0e21c4577815f040327a4405415f8c0a1a5433a86991232251c0c6815f040219a20afc605108a24644a3804f02bd161e4f48b9287db09e41f8806912ba25d458888af00a2161c37c87250c6e2c44457806912ba0fc402888cb04f2161c57984cb14322e4c1f68b11115e1814034895d108a251c577801d11ca280c5f181cb018a233a2c3c97515822e445de43ed962222bc302806912ba0dec2d781cb1741014630281d50c9216bc1bd805084f30fc4034895d162222bc4ba83ed04f218dc32f866512e2014446543f180d225744ba887512ed014615c86050d32075442289190d922a941148231171e16bc54880a90d460df43c6843517aa1fa43b6875d16e2014213ccb11115e01a44ba87250b0e1c9c35e86b111fa0b940e58bb712e20fc40df8a1911962f7c07188910632192415c86050d3209e45d385ae97bf00041a780a311c90fc658888af00d20b9401583f0976f25d439286bd162222bc03485870e4e0b9401586b113d20fc65c9801b0002032c1f888e480d301a45d0ca0311c901a64ba8ba103962c4445780e910e21bec47e8455108a24644a380ed19de22440d98a1913d2232c4b882b900d12e864728ba1119633bc16b80e9140627a40e581c512e218541c2824c974328646774b9f8d82177a5cec4b512f12e4e0728c9c962323946588a0305a60b9c4658c4312e2032c3248c4714b52ac65888ab0970b1a242ef4b7b8b321b7416e86c4968f11ec1894b43853623da59dc70d0e892cbe454886a84e309c41358694928b0b844a24ae395c60bb2587c355053a05cc05e809e95f708b4135822e95eb005412c801302f50e1622386db0d890026004838492430024490484d801221320a6c0090299118e004846295e700246934ae78012344253fc00914fd2aae0048aaa805f002401740dd8012037252fc00914bd2b660048cce938700244e142f380120bca3e0c0090f810676004819c943f)) (q (ReplayFast.packedGroup 6 0x1fd43e987db073a189201ec03d08aa238c037805511d61d3c37a8a2e80ab01bc43f807d11aa1c044b584231062021418f88b913be211c0668025104500f61698677068e01541648941058a336c0bc8181119225ac4a788fb12da0c6c55a803c80ab0b4c55a8054810b128427a8b3c80ab1b64051820b06a61d3c02a84a1010a06444b4408589ea128451c8081101e0c8c31b864d03da2332040c4a10321015600d85eb0db2028c0ff820b05a60d1c36584a1124a25b44bd87c11472178c2c18c4f105e19cc2e48055175a184c1d5839d0fa222cc3ed403d89ea2fea00dc03d127e0f0c20b8419010a1b2c01e893f00360f844a1401b810a1b2c18582ff010a006c49683a70102229c198886911ba12ec585408187a6020404483cf07a2021c01e893f010a129413e82790ee1006e00d88dc816b10ec0d78002803712e42418a03010a1b2c100801b1295021605a8591020224b419688a70c1200f449f84a50616254c20b84150762147c54a836f118618dc042420183f60802196c101125a00f449f84a504f307cc19641018202229c1e983d1079e0224043808108e2202c5394101861609e41e980810112021c1e783d1020221a42388a7307461b6c01e893f0952182c1858953083610544c786050bce1a4c25c85450c6e11fc4c2844d070e210a238c03d112224fa080c03d127e106420b81011412250a1f0c48f1789040601e893f0c160e8c4bf859113320aac08083c3097a151c04f803b08760f2a1e1c30b12a613d43cb4101897a0e8c1858953007a24fc20c84151342040404f803b079610ec27a84a10abd0cb63018470816b02d44a5401b8bca006a01ec32d007a12bc457432d8616254c01e8419082a157c27e80ed111100f6185803d0ea209e641f8956816b0c2c4a9841b082a19143ef403d84f200f200dc583003500f61858953016a00f44a540b5816a09e4196892d097e0e2c1f083c3118607e468080df01de1f0a1e1c30b12a6106c20a864d0d250bfe4a9854505fe255a196c30b12a6105426088a7065a07e428f88c2865b0cb41e983d1079e0224043808108e2126453983c30a8a255a260c1f308e212c445744718836105c20a85050762271434943e189a2136423443c3861616aa198c417082a0cc2196c3d307a20f3c044808701021b24366847112ad08060f487c2816b105c20a83e1128609e41e180b50916130425f8869125a0e9410083b5009e237452488a6816b02d44388956816b0f841e189430d9a09e420c8417082a02d405d892d093211bc1d8843f06de221205dc60b017502d61e182790616254c20d84150d260cb431b864d055e230c0fc8281050e18d43a3870d035e02d400143c392960c2c4a98645152a09e613c85f7129509e62f585e10176180c49640bb897e09e41c5898107920f0c0f981fb01d202ea2c9c60b0b2228fa1f0c30b07c21b1c36b85ab12ad0f86259844707a60f441e78089010e02044d9866907c20e9c467877100b20e2c2898509108603bc06f85930f860b5c0f488d90c5e16ea467c30b12a600f620d841500790f8633484b3088e0e8c496887112ae22141b783e1115f03a4434488588d203bc06f85130a121f0c42182d714f521c6185883f92a6106420d86e311511fc61d18a888cd317ac30183a3125902fe2bc80bf0ae90f8620b841509620ec2185c30b0ea622141f044018a321c9a1f0c30b0ea610044ab818313921514472862b13a50c2e334886907c227bc1e983d1079e02240438081082a22bc3f887c301be036c49f812306151fc61e983d1079e0224043808101de03ac49f830b09ee1e5a334c3e113de035c07287c287c3229c3f8866907c2106420d841517661a4c53889568fe317cc1f046698d461a6c00d83e08803250c200849507c219a4100440187c2250c3698419082e1004434849d107e1d4c3f8440187c2100424584c3125a17c410044018ea606b420084e50a2a2cd449f47f18a2a0f8436988710e4508063698419082e0802334c5eb07c111c62a28a7287c30f843f88471125a0f844ab86f50cd21c821f0c471125a1b241f08753110b1b24442863710e21c82454c6c90e61224620c8417141111c644888cf115223d423887229153224445488e511eb060c364887091cb1c8c451850b108522a644886f70e4218dc4548a94919f22441e983d1079e022404380810832106c24588af0afa24fc254848f10d229cc0d686db06aa0c9420085190a16210c37b87210c561cdc4ab88cb8a8a1d02200c7230afe15e426d86f70802210a2bec57d117f145439148918ea62244457c4af094221a4074893e91231d4c238889091530f4c1e883cf0112021c04086050bee229c3b88ab503e627bc2c882d90b0e1f0a448c7f10d92221431b88710e49221636483d307a20f3c04480870102106420d8731152a1bbc30285f711ea229c13d877088eb1b3c23a4875897e2ac2049c6d301251d562f78d2082e305d40b8457d897e1d522aac091033913162aa84c48993155426444c78aaa131a0d8c555036114a62aa85288a4f155429345258aaa14922a8c5550aa1153e2aa854e800715f400145778aee000a2bdc57b000515e62bc80028aeb15d4001457f8afe000a0d5c1ab000506be0d780028337066c001419f833e000a2a0c5410005143628680028a17142c00145098a12000a0d6c1ad0005) (ReplayFast.packedGroup 6 0x22e4af840d118e21b458a8177111a10a44b1808b12ca060c4e488a30cd618ac10cca0511c1022e20688c7049620f45e68bc911c2086446287a311562d9c04542198bee192447088c5115617a410c8cf28607259418188e084971b1c36486cb12ca2384181833b0de6222a0bbcb1510da05140c7824b0d9225944708303067605dc1a980bd0361092e0a2895f0bee1034463883d122210a44b1824b12ca15ce0c1884f1392228c33584e187d2149a125c98b0c922f345e48c0f083a0aec270824b0831103641e89110ef623e420686370fc6258c39387210dee1be42728047030604d44af86c90a46146444686390fb621b458a818f179a2f2420885728fc7103447082d316fa341a3efc3a50ba91f760fc885289e30c7427847c3833e06bc3d8870d06a51e862a2847e854b0a1c14080b1054910363bd88f9081a1e844b142a582ea0a92206c7b30e42011c4af85f70f661c840c187270dee1be409a85190a462234206804712be13943bd88f9107a24443ed886d0d9212bc0c78bcd179215946078aff083a2ebc1578aec8f671ecc4b186650cba04d437c872309a619844af87c311c11f6e50c8c948f8717dc3e0cbd30f7b16a452785810c251eee1698bdc8f6b1b0416c82d70b0e207a3d9c77b11f21e8637487a1111a0c7438847af874618623d0cb2f11c11e5e36f8c568ccf0f741f486668eff1b6c1d18ade8ef723843bbc32f109a0d4c0b887b0814f1c043a280a706211dc60cf81af013d1d666838b088e9b1bd43a6872311461d623b3c9e9103d0a96152809e8ec71b5c2a287448ec321341a981af08f508b636e822c8ebf12744ad47598a1604d238ec103035a049c547805d80ba20dc49146f3842e028a334c4490a12261a309c2d30dba1b122f3c0ed10fd178e36d84470fe10dfe1bf85d18f920f3a029c7af00a5172652f8a7e84831974120441b8a2614245c341898eba0f0a052c0a50835006e00d81888b67006c3d045b180362eea2d5c01b1a35151e00d8d128a0b006c4ca42cf80360b3a270c01b1949137e00d8c208983006c5d8432780360c9a24fc01b0ef506e600d81b8857f006c15f448d80362ed2241c01b0ebd11c600d877e889b006c4f1441d803628c220dc01b15f1106600d89cc851f006c147430980360c2220bc01b0f650f5e00d83d6882b006c3ac441380361d82200c01b0fb50ffe00d87e287c3006c3b3431580360c521e9c01b0eed022e00d808a879f006c3ee43c380361d8a1c9c2f105de0e1e19b81bf043509f65248211155e0e92116c2111381048e30188a4809b20dc177404787262ab437c86f703e609f402384a5009a2ee463480d710b60484216812301b621ea090c753080101360238aad03f207a40fd81cb0df6013445d88f101ae2954430404d808e0e1c2f08aad03f207a40fd81cb009a200c06b885d009e08b40ff8121117101360238aad03960ae40268c6701ae295442f404d803609f402384a507fe1b241d583870bc22ab40f481fb03e61bd437b86e10d621aec35e83cf0066013c02687bb0c2e2f245e083c3042e17441e982ef019620b4408819d12460d5440d81890ea50f4e19282e90e661cd433a852b09120f4440d80d710dd0f465e084410cae1bca1e1c6b10d720f0a1e7c04707560e1c2f08aad03d207ec0f981cb0dea1bdc35886b90c2e08ac0ff83c38242028c1b483371709082e0d7883682431ac435e899e808f0e1c55681f3008e2294305820b1139011e55683ff0b6617840fc81e903f61b8435886bd008e035c401836910020ae43058c670cf22ca419282ef0d2e048408f8cca808f07e40f481fb03e6072c023882d10ce182c008885e808f178437083c311ae236c3058b29176605b445c8679057208a411880470d2a1a5c10280490c9e18f45b487b48787178435886bd0786182c40088c101960ae455182f087871b843588b2900220c9440180a305722a8a13ec387155a07a40fd81f304fa207c1e189310c16004447043c3955a07cc13e88ab03f607a440f80d710da07e446381cb14a90e1e55681f903d207cc1c981cb04fa1be437b86fb0d721c242da836f005e005c06b8405070e1c9c3a980ab030a036c1e188ab118e21b452a893087870f0c24f89d910f62a3442c43c393b2221a1c9caad07fe1bd437c86f70d6218dc32f85b10cc21c7400b8019001e2d541b4841d0cf217ac48d8c68866306142bf432d8ea61c9a185c099156509f637c86f70d720e4c13e85bb0cbe005c00c800f125d09f6015827d05ff07a4185427d8dee1be40e5827d156e2ee40fc80e916aa29543de427d956e1bdc37c83930dea1ac435d86b904fa16d42dc865f0e3a00ac0f4801717720da4400841d10ea17bc17f427d8dee1be41c986b904fa16ec015832d0662037c400433184fa1ae437b86f9072607a42dd432d8dee1be41c986b90b7600ac0f486f90d761bdc43a860b0d720e4c2dd85e105fe0c2e06f83da85ff0ffc3678ab70df21bdc37d86e1002e2d245dc803106ba19e40fc8b5505722ecc5e48bcd0d2a1a5c2978c8884fb2adc1ff86f90dee18dc32f8661002e00640078bb916aa200415c89bd0c1509e631b8bea84170044634420188760f120c8c4d9082505e626f84e10d8900f6042803d06760cd4037887f063a235201ec48d007904060f989d6811319ec1598696810f14fc02ac01b0fee))))) (q (q (q (q (ReplayFast.packedGroup 6 0x177a453cb2908a708443078452907f111c25a883e8fbf12fc25986190fbd224605782be85bb0b74510488b8ea622fa444c71b19d60bb226cc94109b10eb62c186790806169c1d68692910b12cc5df4875888e1ad416980e91372287a3c3c1e90f0d21c62ca814c90d327bc40546ab85a606ac4648a6f037e035c35541ab85a60b9406b81ab18022332426c2d314de039406b8c2b1005210e24784a510ba232438e88c0907f0e8c4bc89b303021542418c0a1106d202e06f80ef10051fd6681887c8447088c34a46ab81ca200a26cc7510ee20d62240c485090213642a8454f85b630ec23bc9e11095114e19c883712822aea183c65f0cb2005a0c8c2d30c26064423b8452835703940fc81e9100500ee04f803b03560804093839918a10c1635586a306090c0618086a7060d12661698a5a80b7126406b805a89330784501405b80b6280c24c822118d2313c40744998056280a179c6ef0f4d018603084c3024d047636585f1023908de29880e6823f13442a7411d873612640ad405b84220bcc08e823700b620dc08f89fa823b084436e811d01220b4c38d80d703c207c4537833b07ce0db43448040823b0bcc41b89fb023a0d423d0c4b3088e1b5c3d047f188960daa395c43b013d000e0d5843b0005188e28c850b18c227f22e0c5c1073e1e9c3e886eb0801170639586af0b82188a3bac77510d9188e311839f0fc71f4c1e747db90f603b445547a38a6211bc3d18c0d16d9033e0678d1c8f471e8c2b047b58b2216da2e0c5310d5211bc35185c10f4d1e8e056855e8bbb037c07783da8bb3286426240d98dde1b2406c8a29111e1cd429787330ce22f3440c8883165208445e48675163e2d0457f85dd174a221a06cc4a1095e1254446885901b2223a0a8c87b178e22642e585d90dbe1b744478b3f0a6207fc0a887888bb3176459f874983fe028a2ecc87b0baf084405145cb8ea600243d1859b833e25041a94555996221ea270c2f70001029608a80a5022d131e20987f8898b037c663406f80de21fa23ac2110ed911ce16c8ada881b27a468243e38c7e2a4438786a30b4e31d41bd850487ab0cbc1dc80cd10950ee619782e301960bba0ebc1d716c50dde06b80e514322022195c0470cc21c9456e846701190c0e0248d1e84331b0c16c83e282ef14442eb4013802634120a6c6111415049610c88ed024a260c195814d0d62299440380cb1891053647682d3065e3284533890113c2083c0a64125913223b41698ca110f20c0c1738a0313de25945f1812501a2032c52d8177172e25bc36f86c50b3625cc39283df09c105de1738cb106ee1e8c0bb432b920a306419543438dbe20dc57288de86571ba4195842911a50cae47682d316fa2bc2181c0df13de03bc40442358bee0caa10cc9ef1a0905d63a481030aaa17620b8c5350a5e2da4323841c82b719e42398bcf129a172a006c00d02b6258c25b80470e46228c3908659026a0ee423a840d02e20d4c1aa80bd03620c2c17388e082e300340ad8963008e1c8c390865908ea228c09a83b9096e13140b8823506b605d40d880910d0e086447c8325060508d60ad817111f20c94262823506072dfc4b2423582b6258c00680470e42196426282a10431056e006840d118e056c45581f314ca131a0adc303081a231c15c864d098a17ac41e8911085223e416a8d250ae21a54446858f0ce219e40ad8965066a1c041ea82350a9e029a181c40d118e19342628303034e223418f8711148e1ba44b288f906862382181c40d118e1ed4446831f081a231c3268a4706051ed60cb800c8e9b193434a44c5801a065c26241a5834a027a262c4c5001a1ed44b287db12c61d344e447db8f6a259436a888d081a231c18f864d0e221ba447c833512c11d3632c874c8f6b223420688c70f6a258c129c64d04a51ed626287b50a32003402387b50a16318409a47b5801a189e0238722898b003420688c70c4e13144b1477b8c9a18143b3c2b9159d189e313800d008e1c8c4518135008e1644269861311c1189e006862712c61c7e0238c608c4f103446384c50019131e21488f8898b349444680eb01b61d9a1dcc5110e4508ee006823b07720e8c26484b793d232521dcc591074a131c30583b90b7207a40fd83408477003438f88ab096e131c11d84c4896f003438f88ab03e612dc2c8860d0b72101c36d85d50c56264c09a86270f6a325c264471f801a103446382b911c21c7c26384c501ca182c15183408e3f0b4c38f80e514de08541a0471f8c0a1644264860b12fe26640ff867104521a540e5863710a5065e4f481968b0f11ec188423b8b2207cc2c3823b01ae083440f44758a16146409a42cb8a321c7a14ec4990a6211d2006c00d11c105c620689630df62fe4199872281170cd41d7400d811623e44af840d118e0cbc61c835502e202f44a082cb11560a74661800c825f032c620408b92be022c097877b115623843d1c837035e00222b9cca301b63102097c95f011615ca096c12d025e14123bdc3af115615ce20688c7049717dc12543af86a60d540cf8940849719240ea82b9046216bc34c80a9003e0ebc38c417794060d4c1aa81a7033e2f8c4a0899c8117022c0bb86ef12be10344638c971156330c47082d314061904015855503fa0d5410a832514de28a44ad41778116103446380e308522594206857312c5) (ReplayFast.packedGroup 6 0x2b2c4394737897e261a2fcca1901e9023604680f48b8b0c7c2fc45898a2a1c92260ca6510c10a3634c828d0d25039e2f78679085a10cc215852f08e2039c39b8731040a1a8c35286eb09821714200816911dd11c62f78679085a10cc21585310a6a11c42c48b690fe61d523eac6f70c561c823d3c50d0a351e3e3ee80f483cf079c07a47858032003c00b8368816b1d4437f8543016916662cc836c8d4f24c427a893a8b83011c4ed41ef83de03d2292cc6b11390f6e1ed83e50a49146e2e085190a351706158851d13f9162e57f8692843f162410f4027804e1c6a116c22d0dba08440138ae282d314cc0b445478a621e9c29787370d4e1a942e0846e8947191c31c86050d9210b402783b70b4a2d9434684a3057a2f6439b81610a8d13a625981210b1e14541cb441189d210442b844c790ae131c5834293888e1e3a101c0fb149a1e142c582030faa0a4a373c58b0406271a20fc86b01e909f613e8211083d13662a484d883b71c0419a8742836f06dc0ed43e38e1e1b9c1f140b5816a2cea3fac4f516c215c41f147a3906a24ca397c1ad0ea60d52396c72f0e5a19d433e867908de1e8c1cf84fb09d61f8a2aac9ef098905462c1837506f606e206cc89301b2225c374822110fe1554531831b01e90366449887f044227bc5018cc1178e172c06f8899111a05442fb8325106e028406c45d1978e04921c1c32f00ce11d208cc35f0ba20e0a056c0ad02311f3625989b289cf139c2b2452f8a5e2d6a273c4cd0ac509ae137826b149d116627384588ae731cc44e4299853232ba0d2c6d90dae238a0cdc19b03490f3e15d8a4a83c7078c438419781da065a179c67905e5065e1e780f5001a065c4af86490ae6293c0e58ca28ae71d3c4b287530bee19242b988ab057207546798a910d2a1a6411885af0cfa10ac00f87cc879f03d40768911107a15cc45586091016011c3fa874f0ea62594255842d0d920ae458d86990cea19f433c86370c9e1c942728411192230341e78b690fa620a2405c8ab0c12257c0068b770ea5200e15c89f08feb011c3138cad0e3e256216ec6df05b91e1e5d6850484871c0c17082428e7b1ae42cb8721114619aa395c4b90a8a1d8c05a870c8d571af439146778ea6145437b87228cd3067c52883528c3f1dc42bc857f0a921caa2c7c7530af914f62bf873d0aed120625f866888bf17ac2c742378d260a3415f4233829204520d5c9bf1211041645f87270d761bdc647846881eb03d445c41018d2a2244349405580aa14f207ac0f51182280c08086090bfa1202080c1ab046e03d44608a030396202c082889b0b96040466488d0820b187c46986c9020a0c9419788bb0dde202c07a88c10e66217411b83370ee2280c0e5845500022d9427282af06b61d4c468868d161106ae07a88c1101621340d588c8820b041442e89bb1192202c07a81ab1181041611b80f51182280c0e586770ea6234422f8351055e2d9444d823312820bac0828cbc88bf202c07a88c1046e210c5018185034e21f42818a8d08be120233bc35506a6067c157894116ca226a30fc2370ea2154e36c833b05a6028c4618676846f280c11b88d306761b640e182d3100619da240c10111350a76304861e846f08dc07980f511820a7444d886914f2217214ec23701e6280c4058221197a041c60e423785a608dc40388bb0dde1ca407a8a031016115417782f1064a0ce40df8a2911920a7402d821109920e9c240429d81ea2304501880b11361aac3fa8a9310b908de07a88c10dba1b7c14e88c881eb154c50182d301ea234c36c88210ced03d6169884510ba016c44d87871192154c07a886905d60bbc0ff86dd0be608da422c80b0f0e2324220855301ea280c42282eb037e0f343fa484581e61e1c46480f5108a202c22086cd0db224e446948458aa6280c410c1c3100700ac06588028f0f21142a9c0f50f0e0cec469832f11761bbc192855314051e1e19d88d3065e22ec1928b831191154e594833b11a60cbc45d86ef0d9220dc05083250396202c45e882108a60e8c44d87330e6a2f34295852f18361e1c46685ff02ba14ee18483d281eb280c0e580f50aa612e4453832506760cbc46988bb0dde23143a988d1165214ec229873909ca226c3c380511199231645388370aa612e405a852b0676234c19788bb0dde1b244a448a78aa6211650186df163a070c01588028aa7232407a885d1406072c405802b166a139429d855306aa1d4c4688c27169e2ce44668c370499154e40588c9166a1394501802b10ba11540d781a7033e21f40788b8915ee309c4ce88d1008e211229dc80b08aa0c9419d8337065e234c3b888bb00021bbc453889a81eb130c38e88c900061d4c468880b01ea038c43e403b8882130c04889a3007503063718325106e1cd439980a10a6e14ec63d4003835a130c38e835506b60cec19c88370182000c2a9857e9087202c24584a90942210a461cb0f06a522ce0b9809e915f299c5a1890090d3202c07981031839202e457880b01461b7c1758869118e037c0748d0d06a1202e4638a03037e202a434c869061622cc501899d115e231c074880b038606fc36f810d05d522ce46380df0f0e280a434c869118d01960478064915f0cec469832f11761bbc3648325118e1ccc33880e910d2280c06f880b0f0e07140df8b290dba09343d7c0c70f5e)) (q (ReplayFast.packedGroup 6 0x157e41580f48a9b2df407a44f989f203d22a5ca1d01e914ee4d380f48a431ec407a450f925603d226ecb5901e9136641d80f487f7099c4c6425d84ba03d20efc1df01e90fc64ef80f480e701cc07a42c1858203d21e5c2670cd90f2632e80f4878f196c07a439984ce19aa03bc07701e9096612c80f4858b0b1407a41fd84ce07f2142c28501e901e603c80f48713198c07a43878cca03d2140c28101e90a1e14380f4868f198407a41e583ca03d20fbc1f701e907ae0f580f4858f0b1c07a4315865e30ec461880685e3116c3548b8e8593186406342b78dae232a14ec049056d09b61978a34845f013c14e822f15f609b4388427f855a1a1a12bc7cb0ff108f63a8833b068e1364319423b8b8203d2116c25701e9087e13f80f483771bac0dd41f981d212da0cbc0f50f620d5a093c0cb024d065668080f482e718dc330817283070f843f74173923603d2094c6b10081002e36e800a809b216c4f78c928083217c005c057102a218c005804110da01341c1886117a605cc094818310f21bbc5e48bcd045a21cc2eb8325106e0fec050853a83071d3c19d818282e701342e880570bd601341c188610016205443186ef17922f3433c8bb30a5e338c10f8aff0b161a5c32782bb16d104a630185f710ce009c439404d97a6013402382d3140627a40fd882d0196034417782f1070e0fc2026cce510b621cc02686fb14ce04a443c874f140a253c33887d509ba2e6c0b880f50cca1c820b8c2b9163104a602b804119ca013437d8a67025221cc436885b10c62f6c184876b0f3e05c407a8cc310060ae45af864908661a542d78a910cfa0df41048cbe82e3013402fc32f0df6211c5018067138607dc0678598809b0104436800b00ae2c546728873175e2054431886105a6280c0158bc7175a32a443c823b17922f3450c8419105a0284065804c808301045e58872808306540b8872500be03d432486f9008105c631b859d00be01ac020c05f01ea010442d82b900ae07542ff8455032e21640b9800b175e17a45c788030d2a1a8c35484330ce205c4503887882e30eac40a88630e5219f441f817110de262439a81690e59065602f80f50082216c0ea85ff08aa065c42c81730756002c02b88630efa143c37b81f90c6e18ac3188813120221e443086150dde20fc43789890a621cc451484a7032a2e3a0fcc50f09ca07542ff83ab00ae218c4e488790c92330c41f886f131214c453a873114522e3c54581958d521cb20b9c867179621cc020885b0c12015c216805f100603d202fca1919250106173838310c2015c4398bc710f205cc433805f0dde20dc0ca800b04220b0c38d886f0d8214c402086710e61017e0b988670592017c0fc82110c1e08f20fccbc702e6219c1c1886110f21bbc02b8873032b19e40058b290e620c94298888910de1b0c25a892682e7002c5e3887900ae0e0c43088730bfa12ac5e68455102a218c5e481f901ea0e2431b86470c720654050817303fe2cfc1084195885a0c545b484190f262f64603819482e70b1441b888905d60d4435e81730a4206c21c4c42d04422fac0808699042219c415f80a1015220dc1da888907322e7a0fcc057085a205443182670c92065c5f586930d32216433a82bb0036301c5a083e1174a0ffa0c1c2d30dea2c3202bc75303f2060c43c87210e46015c3158a0510bd07e63a981f910be280c2e5802b047621ac0cf81af0f620ba641b83528477216c43986c901ea26740fe8cc30b32093410a86dd014630ec19288610dde1ccc33887ae804f114c01341f98c4e1c7c02b40ff97ce000202bc50b0a322e6a005c6cd10de1b2443c800b10ce015c2958545095610b407f887703f221b4076885909fa157a0fcc42d09ea157a0c8c6370c9a16ec098c1f901e903fe3648bc710f1015e364887906761b2443c86c700ae2af43a588610dea21dc36586cd10de1b2443c86c7085203fc07a8b1d105a07dc501405785a61b2c38d885b0016219c36488790fba19c402b842d129e21dc349851f0c8a04c202bc6c910f21d44550400b8d9a21bc36488790d961b1c1d1880b0fe6085c00586b90d7e165c2e985cd032215342a5809f001e015c1c483c683231da4174874a80171b2c366886f0016178c36386c910f2202c3f9823b032221b434d843910e630cc4a788768323085c1d184b913420ba466d874b00ae10ec2e783ca801708ec365880b0fe6085c00586c70d9221e4366886f05a61a6c2a2854d013e0e144368191079221dc6198873087307ec3058a768793202c016880b00ae1fcc36586c910f21b3443783a30792173c409423b8d96202c3f982170d9221e4366886f07461a6c35d86f50dfa1bfc43b800f07121cfc4cc860b10e620842a2854d0e76027c02b8439078a12d4619823a90431b1c36586cd10de0e8c34d85e308fe21b461984b88e7f1bf437f800f07121aec10b83a30b9e1cfc3b48cdb00ae0f1e21c83c690171b2c366886f07461b2443c86c7101621cc4bf85910c1608544cc882d18361cfc239480b8d9a21bc40584b9096a21b436586c910f21a6c41086b90fe6174c619881310ed2086366886f101612e425a886d0d8e1b2443c869b104220b44148c3310ed20a637a847290431b2c36480ff10f1202e36586c910f21b34437873901fe20b23f9c6c9168a21e23eec6cd10de1b2c2fb8ce50c06) (ReplayFast.packedGroup 6 0xcd4053822d0a921dc40cb4011802222342ec813d11261924008888d0bee09c443d8cf30496330c0b88803171e07fc43f80b30ce210b42c082d30bbe221c07483a317150a3e01581fc84e300442aa888c84632bf412c82e10e0a161c1638280845f0b5c510413d93d203d600884c51119036621684ab076d03060fd82fe81671b7443f40af8d922f2201ec4471739004601e88970022220c40c80b301ea1b24057888104620a3c449864510fe0b4c637888701b206b432084c3058e1c741a880c1111d036601e889701ea0a3c44985f70dc6191438784ed09ca02bc44080d910f608c43648bc9166e1154441881910b200042548be1030a0eec4d540af816600f407a889711060bdc13885a30dc62cdc3228c0318661c3c19084ed0f721fac209824f0cea2eac1ba8693015e10d207ac899007a225c09e88810dd208bc38784e5016608c407a875108aa0a3c06c887b0e76000207ac751035a03d2147c0b30b1908be01e8897016608ba118c03d112e1ba40598b23045f19142d1413d8166004436a803d112e0b54211822d019e13d4250854d0f16224a067c3350e021d443b88745019e2ba2059c03d112e00442148881016604f444c86d5046104f601e88970852220409e827101661934008888310321b8c3648b09166e13b443f86dd08ea30ec43d81ff0a3e2c94181822f086a19d420a87e484e317dc302889304f621ea118c3350ea21982059c03d112e04f4254864d016504f642c813d1132004436a803d112e10a4440864d066a19840ab8750827b00f444b84291102193440c86e3166e1c3c11884ed112617dc09e85af0b520df419380c500220394408879d10fd04f60e58a64819f152429040c98f36194c5f2409d835a136201ec01110fe0254008887f0dba00f422a8475065e017c09e853c80cf1bc4432403d910200f444c86ef0d921c240338753019e224c06c85f710f621fc5e98271111e11040648baf0882123c00888831032300400e8507110e0274001885884e322040338753019e036443d889310fe2f4c008845504e2221c252860084e31d4c25c80030e722f8a067c0470c46189a033c01110fe1b74033887b00b60364013827c80cf004401e887f1132019c44980958b22011c501861301a22b9a033c6c9094218145e68bc910fe220c5e98bad0612004443f86dd10320f4c0508095106e1d2201ec6f50e9e1c8c45180110e9e1c2401e850b0a3627b443f403d88aa149c268894f10fd00ee01d809e802300441c18067112e00f437182311126179459181ad05f9004643f845505a60a3c440832f05f209c44498ab5140607ec0788011019d09c60338897007a179450a867904e230da17cc28f11020cbc01e8b530a9e33ac449428f8706019c44b803d0dc61b2c40c807516a6224c2f2858302ca279c2d387110e1e19441be845709da1abc14782f90cfe1cca1c1c63700ce225c3268645112627a42a682d9102200ac0168b0105c908c64f480d701ca204201ec8990462128403388971106206443f803d10f617cc1ce8b5307050e7644c823100ce225c01e887f06761b643268b2300ea1b8451a88808707224c32287f484631d442a9887e844b1ca45904067844a011c033823b0c4e1c7c39088a313fa18dc268887f0bd60b9c4a7887b113219e448d406780ce220422a874f0ea6226417986ef111e2ca4192887f0dbe26ec58e8be280cf21fc1978066844b224c2c185e50d96220c40c82250e9e1d4c44c84a10cf214bc118888101b21bbc43d816501ce1b9c63a875d0b6228f2118c893044a1d4c250874f1132220c40c8231198600fc43f866b10b108c6118887a844b089443d80d910f62204118c38310fd089643f8893044a221c5e98b74844b224c1d5822510b2330c20f819d066e0b041a94225912617943658883103212a46618bc711322cfc20186e7040a08943518880844b19e400e85830dde2dfc398816506521d943ae87d707860e7415e80490a6e1a542268230807f17943658679167e039c2978205007e28f415e82250c72191c2468951083106a626c82db03511e7619789b4832b079c0ca479381de037c2fc88088a7f05ac29f40f781ee045229eca650cba205a0cdc517033614f23bec5f516651a9e49d86a709fa03b444347778dba0b4c43a8b7b143d1dbe25486cb16c22cd4549818f022a1f3c3b5c1dd040512f625e88008ec32cb42dd473f82620d1c2dd44bd86d20dac39f881b097a2a9c411473f81d2207c0718cf7102119b609881eb116105461be81508b9f03bc06f8ad6892303a464944098dee19b2203c4910a6e1e720bdc25902f50a162e785b684cf1aec2348ad907d61c1c203840904b20a120dac407081611a207ac1b501e9017e02f80f4820b099c082406b84ce01aa39ec2670e791cee3e180f48027004c07a4241848203d2396c76101e917662ec80f48dd71eec07a437786ee03d2366cb2f01e91b1e3d980f48d471ddc07a432b865603d2152c2a501e90c2e133830a8d372bd407a430d861a03d2231c46301e90cce13383328cdb319407a466b924203d2332ca1701e9198e44a80f48cc3099c4b0465d84ce267232dcca701e918ce58b80f48c2b286c07a45fd948603d2132c26501e9175e65880f48ba7280407a41ed83da03d22e7c91701e9096e12d80f48b9b211c07a45c18ede03d22c5c2671071))) (q (q (ReplayFast.packedGroup 6 0x18dc36342718ffe0a92133c7f1158d08f6285823c83830b4c38d40558962015204dc1c10135097e2a1801284a3136c2f1424385a6028c46182ee847b1d4c413421f87de0fcc2d7421b8a8a004a0edc0e501ae27bc40741ab85a6280c06b80e50256203c4b481bf14dd069635e8a528337280c473417b858a087a0aac59503d2282a09fc5110021033e22486f90c2502fe1388010816b07dc0128029014f0fc41628a7d043d022e360859900560b9202ac08b002612bc11380b50a2e004405f850913e61394067893b0222243c05380cf1276015411340ed8a8206ac27140b5844e0444487848b017e0e5c07681e9016903b6088890f044e111c2458ad8819f02fc088890f044e111c257848b0a2a0e5c2108469008e236c36f87c705ba2dac38a854108a102fe24582270222243c22384af016624dc28983df07ba022c00980bf12762b6407680cf142a089c088848b095e243c289844715b2079405a40cf80220b5c00a893b063e0c740f288f304ce05ea05fc48b044e04444878447095e02cc0da84e8816b280c48940b38a262972053c597159204f4053870311e5029e18e88f305aa0e12045c4b1095e122c3a8808b0a8a029c11387a1074e02cc05a85090a2627ca05ac751017e15e438687710d0a1d1a059c6fd0d060ada053c4af0116151436b87510952122c19880b50d761bf423f80a70f0a144c00640a78aea10dc1f581348117044448782ff095e1d4424e848b01160cf4053861f0a2a25b2045c49d05fe12bc3a8808b0a12144c28a8ad5016625b2045c2ff0222243c04584af0ea2122c30f8099019e1bfc2a1844909c6037c076813e819f0554088890f05fe033c5554155893a213c4b6848b095e1d44088890f0c3e0bfc23486bb00aa266a067c49d109e25b4257875105fe02ce02a89f6814f127404588fb0dd2044448782ff095e122c386833d0876066c008831d00aa298c05d8968811712bc3a8849d0916044419a87010ec60bfc48780b304a2029c121825f0c3e142404540b38ea21c0419a87630d6e1b0c17082e30e8a02d440d838d0842144c2b3802515aa0f141d489f6814f09440d2875103b60a9c1fd80ce8117144c00c4055893a12c425780b3002a0b5c02a80130ea2022c37086e904360cd44b580a701da2742059c49d096212bc24580b30706004c3a8808b0dc21ba410d833505aa25ac0538a6b0a921ad40aa8ad8843723ec19888f2816712bc08882d30166004c3a8808b0db22d1411e86e1139e086a059c7090e52122c06f80ef0bba0f9c1f283690fe2247c1f586df016615a423f438380aa0dde06f80ef1045015624e84b1095e03b40088055063e17e2059c0df01de0da42238bd705a60c542e7408b895212bc2458751001a022c36b87a1074e0cc407780b50dfa2aac442851301be2f0c1b4408b893a12bc088808b11f610a405989690c8a1e940ca40b3921e03bc06f8175123d022e088890f095e1d4424e84a909160cd416a808b115a02cc535864d04961ad44d6896880ab17ac36586e3165219e45238bb31592331432584cd02da0152198c7510e550cae47088e3184e217a17fc4a90ebd0bf610886dd13950be617682ef042e22ca14cc4a5153109f6285851915a909c60a287a680a30754028425786c233c448a421394c60c7c684889c832b03b4008417787360e3a0bac38b0902065202ec2d30dbe01720a5c5031a3104ae0718b3509ee0042093c127021d017602e8174824b084c2ed4119853205b408040dd80221fc406e40a9832602a408d40f980b609f2064c4250661027628b801080e310b428f401391da02744c18125116e01c4064801308522594482814b14c9027607c809d00e103e6038859d024a22dc43c812b0ea612bc07c8119002213dc0c7856113162eb408a8b35169a095c29f4119881a01c207cc12b024a22dc43c86050ea612bc038859d12ca0cac07682b90022103c0c7898b01f224f40278835085a2c6c06c84eb0d32187408c40f980e20e2c07c8add16ae052e0f481fb01be202207cc071065603b400888790256049445b86050ea612bc0c7898b0572103c023892910aa1c9454f805902e61a644b780ef086603dc29680df022a202407c81b30ab104ae43c8125116e1814038804712521c8c138871f09ca05dc56e847d0022259428584d309a2063c2548835022a2cd449e80f312de1dbc3b440f581da2a340a4801080e325f4038812505f222da038c071002217e4682407181ea0ddc43c8125116e17fc49482fd120a23b450185f903ee135c40480c501a2037c4b284a9031a280c0e584a9153a0dec1be84cf175e1ef418483ff0c6e26dc3c087730e4a1d4c03884e5031e052c59a8115025603ea17eca650bf207dc40483d511d9069e0d3801081eb23b4064c125116e004c3c989648027260c169801312fa153404e8879095219344f4840d0b7e03d204ec9e9193d004e4c185ff0192115432280130022140c3d28323120a1284254809d10f1004e4c186cd00262c8448281a70dd21c3c27280e30001032649481d518b6194c1c080c90b8a1b742d7807509ea13fc276801106ea24140d38401065e30ec1a887e703fe0abc34c822b845602a421a42f9857219240ea85ff149e1a540aec64903aa33cc0ae838115221a041044271808e228a0cbc6450a060f8a09ec31d142102ce3a882d50846) (ReplayFast.packedGroup 6 0x16ca08ec9ef188903460ad811d10e6063c257804512f624740d588b119ea066c3e781e503ee203c06280df0196034416e811512be24dc27b8b9708b6320c0ee89690d3e14ac1018768835701144bd81db03d6157c16285c10a4e0b6407881ed016b0f2405a416385721814022897b02c610ec19b4163923a212433c869701ce1284257820512bd056e022897b02c6056c4af84a1035621cc0c784ad166a288c49b896911ce0b4c501802b030203c41618a3904e617420d5c15b12be06ac473415b82c6037c29381e1116218140ad820581d221ca0adc0df0a4e078445882b90396247442484af031e34a44c5822903fe239c0158115101e03cc0ad416389ee257c27d891d1092037c29381cb03c222c430282b901d221cc257818f04520a740ff828f022a03cc473815b85d6284c192833b040a123208ec0e501ae1512089cd2501c50116089804510e603a44af850301ca035c4078d190bf1044e02280e310e5030e1f98459062211c431a8438815b0b5411640a5814a2f5408a404591ce0b4c056804512be12a4281854f0c9a01f447f832f184e25a436f84f9100e06145364045815a0b04022845101be149c015880f04a60792056c0ad032a257a056c2c1008a114437188e7015a0c9459480c30c0a2c0c22988b081870b0447380450a5202b41a6883708a212a43718325165204742358073065e11540d386c906622ae40dd80c3116219b410884990a7a0fc407981630086044a061c111000213942b78b09018618dc34680430d420a1a08ec1110aa502b629484a9008a069c16084510dc6239c1698111123a0d4427c82af058a25a44588605166e155433c8bb302b6047434a86970a6e11b431d84010fce10d402480ac8aab0b4c27c8553849a3112294c045034e0b0422888e70a520d4415785510dba028c10a8c448aa317ac33c874c8a530cbc294454f85820114584845086c7114c0e0404585821c2411288e706760fec05181ff05a60bbc07984af1092153c0d98621042a22c42f58a79022a063c08b8195008a257c1b18a268a9f239c16983fb06760bbc0798c45031e12bc08a440f866a0c421fcc4f5145a215c5b08323167a0fe41378643081e14122a4cb47026e027a2a2c5f9101d01961a5860f00c90d1622c840d05561a1a160c34505810cde12188e685830cdc2a282c1066a107447f82c70692068c1ad42c186a60d54160852111ee06641a488ff05aa0fcc189424386760fec1214545866e1b8c473831511fe0ba418e8aa885d3107c0cc81a30a420ba22a1c1a3013d0cde1a2852d066e107c473453d8a4e257c2548b3707b90cde3b8833711cd14b61a9835505821dc2294c42911fd149e06f82e501de0b5c4074523835e29621a2c8e70c9a0c5403a88fe862b0cbc61c831506aa1ac4457406b80d6138a0f0c1f103c2203a116c3f3068a08b228ec4950f51146e19d83fb08d1109e3608b8105b22d72036c42700d9145e10d84708a23013c06c44498b2210e43da83cb089210342ea850d074905760ae81708a130b4c32044bb823a25b20afc05b116a057c4bd80e513d23352116c22d0621009e301893b0c0a22d42fb897b0bd6009c475447785b6083c23b8c5885c727bc673407780e601dc23d85cd105e0b8c09c8b46836b12cc0da43ef87de0dfa244c4b50b921dfc01e439588ce0e520bfc4b90a11005e00b87850436101c23f8489097611640bf833b0215143610d840708f9142e10d84070f99142659a896c8a0f0b4c55f44eb801e1e1400c801706da177a113c227094a219a274c43908d1128e2548322883b0cfc19e809e87fb1e141d284d312110ece2c88612872f0fec19d8470852712d4149418185ca197401580f0807b00f40c085e280db195427d806d06e60ff218bc0730021087e0ea85ff0d9212a414e801d0c922d7c15c8cf3073a29d4548821f086a1e343f48bd516e21d7215bc6c9179a17fc32482b917922eb420e42598736126c1d941ef8c6e19340f785b68277096415b813b062d06d622381b5072d06060c084a284ff19c422c40d58d8a035418941b188fa09fc2384145828a06c2271c1450a4d05660a2852881e30514078407b828a01ea0a0c145028100460ac801089b3147400844c78a1a00420ccc199002101ce039801080ef01dc00840eb81d600420d1c1a30021036e06d801081c7038c008407980f20042262c523002104ee09d8010826f04dc0084139827200421a5c729069512c6394870689471ca42a8449d8e521a22009c74b002511f63a0801288e31d1400944698e86004a22cc7470025115e2a4801288a31d4400944498d06004a1a2c34500250cfe19f8012867b0cf400944438d0a004a19ac33500250cee19d801288771d3c00944398daa004a211c6ff0025103637e8012880f1b5c00943fb8db2004a1f9c70100250f8e376840687bb2f0426343d58962128a0dcc6a90371056e368815a814b2e5405240e78d9e039a1e1c6cf08e10416313810482ef1b4c0bb43938c0a246a087c05b072502f605e810e87771b2c2e342f98dba0be2118c6d30ef9036630180d883cf079c118437f86be0dfa1cec5fb100505c62fd8170871f1b3c373428583ce0a121c6c44308b10e0e197854e80a7007c02942198d6e0862198c6e30e650b762588a8c80ff18f403f417b83d605ea15bc2e10d350a9e2c88438854b)) (q (ReplayFast.packedGroup 6 0x2040438863102a04f443083f3066a1734093849110d9021e27e80e50c8a055c09d80e911f20fcc19a85cd06810206029800902d613f402680450102216c0f58c09063a1302040c4fd010204ec074808711f202b40ce417b81d201b20b5c00900a60114322815701c61dd20aec7cf033e191441a819682770c7460440ab831e13f441a878b0315021e45588f9066a14ea029c04d00120114029808702ba12bc47583fb06760b4c17780f30156063c08a40ab815606544b140ab91d60fec19d80a305a60bbc07984550bfe07fc25781d7022208844928851197632a453c8115036604ec10a81b9030a2fc4055415d809a014c43b80b781ca17e466a408780a6002402288b505c6258c0ae8877046e05c454d893b09ee063c2508925022a2e5c64180f302d625b429583cd19522eb421f869f010d029e0f582c5061a0d6c19a841d04e202c405b817b0c62029a11bc053009a07062fc8cba82bb0024026805305c6258c25081eb058a0114492885101c6039406b84f7105e06cc54d8171127605744ec837d06f606e422d4053809a002421d84d70e42090c20487231146070402987d9031e12bc27282a509c62e5c2658c83022a14fc0b587f70f062d8407d4203827e2e1a0e0c04d02e2002402281c109ae10ec02687230812090c3ec41c180a610ec26b87230e42228c12184e50c6e0a9427184a109961e445b0837d06f607040e582c105ca1adc02041c18b522094193415d8c1e08fa09ac42b07ee159208fc4d10361014e21d8331058e014c290406b827e04d2026c04500d617ec026815c80d70024022806b023e22d4329815713ea1f6a08fc06b038201340048d25023e23aa0e0c04d00de047e19d81c080d7013421c80090876135c390872308161cf412182df073211a423e833f023e11cc189806b070a0b5c07783e682b70cd41f9843902b60a64338874d055e0d5c0cc854282a30fcc0ad406d992e22aa029c41d033208da026c0451986011402681510012080c4fa80238c9217944288877124a12bc0c78053149e10b401181cb03a201b45328bd909ce0f3c3498699051a27ac481867304d204b420c816d0601080e0048045009a19241998d0b0406055c3ed420382ae01bc0ca820311f10cce45a89ef19750cc61a9833106b50136022843b09ae1c8431b85e909ae10ec4518721008a00240a883990d96179439184e50c6e160c199806b009a063c4068cd1095a014a199c43b04860c4e189889c8663068c20e431393de0c4606d80eb07cd080e19a83f307f6080a178c4f716c21e1a170c0e912c5054602286490bd20024022815105c222d44fa80e285c3002421d84d701c603a403542c181ae0b9407282d707c908de21d835482a30114004805b01c605444fa88ea82a3002421d84d70e421c8c4f7840b01ca01ac06f83e70731014e2c185f70c9212bc0c78a4f03a2169c4c583cf02a2014c08d415182a20f32025c4a10bee0dd4216838d01b20ec402583a116821f4c2d8828c83bb07742998a44846b0dec3c8418b8c8a15c42fb84af17e633fc31f802106fe065c2158193031608dc34c41a5870e0692043c0870ed101ae451872100d61c8a0cbc5710aca18fc1f78bf2824f140c2508b61032d0026004812708a2148c20e82348533110c27441278012135c2288045117e08d419d841d035e1c84391800d06b618dc27282c705be14340b8812716262cd41604127824e122c26182f1053108d626b845106aa08d422c856b0e450b7e39088a305bd0a6614c88a485bf18ac1cc42c185e222b20b8c5f700890026228817100120b0447542db880e145a160c2c102e21144296859b008a17dc160817108a20d64157894108ae1164338874c858310740b884510a450a8e214886084ff10a446a417d82fa0c5a11ac66906a905c6228824311d611440b88243113905c6022823503aa194c2288a4f087201d40b8867104fe11a41f9829d8486235213fc65300ea0cd419d88d4846b09fc02282a30c8a17dc228823504e60a743d2889e85470cec44e429d88a21cb213fc451048609fa11ac451046909fe022864504fe0a740f088d513ca326a14ec0450bfe114411a827284ff011419a88d513ca326c1074273834e0d5a0f6c451035a07b211ac2af0a421a5422b827e828311441f982d508e21b14189845704be112c0a0422d87e632ca0f0c451066a0b54056877106ae078406141278172049a107c1a708a207b20a1c1430cce0a1a105c5030dc908162548234834b0f245dc419f8a0612a43c541978bfe065a02bc05710ed04ee1f9813a821b016c197853b08ee1dc2004c0090676114402d83fb033e1dc410789ff05da069416f839704360432101c2db18b215240d18c0a83db0d6c1aa833f0a41078622b852083b718b4315899882770b8409d41ab89b232aa0adc33508d102be20e8470808b056c458804512f602bc2e588e682b7056c473419b89b21c8a0b1c6fb19560ccc5fc415b844201144bd80af0ea60b4c5018315048600ac47f86ef01a207f40df815b10e629bc3978003074a0c9430c8b290545056e022897b015e1d4c0688a0303960c5416982210222295449b857d0302047626c81a70155034620f820b0a5902be068811d116218144738a0301c6065462285f9039606fc4398b1503660ae45b3822902c61b743b681c311fe0cec05786c9179a) (ReplayFast.packedGroup 6 0xde02280090d9217dc32286e3000a160c33c8c4b02322eca015cc2f0685008e262806a803f08340ef4005808a00ac01b8455049600dc22a80090d920114015807f0076008c02881d502e20fdc13083810c922a446688cc30572181c208837f0802007c3cf8004806f011401581d5004600240b8864900c2021c01b886d18e2022a01bc0450c9205c4004802b19a20ae40ea824b006e08a2045c08700120114324817100460184015803b0a3e01440ea83f71522334466182b910da13b4184879f0fce0824115407f8056011403f8455049601fc02280090056330c30384af01162624433803d04a21222045c113004501fe0158023001201143248061010e023c4368b13094a022c03f408f8952092a03fc0450046021c03f831b091600ac661886710c2217c39c876d042a03ac416408b808a00ac01181710b8900ae00480230dc60114324802b0116298c18f8c6f0fb5022e00480230dc60114045802b0012008c37180450c9210a4531831f18de23e406d8c4114c900ae015800900461b8c022808b94c60c7c0ca402b810e002401186e302e21b24022864900c2022c450881d1156216c254820b1612298c0d384ed09fe0c6c44f802b00760244456808f06a20abc1858699175610043e887e7073e10d456880a101e6027c17a889c81230024022864900460184043808b1156216c102836f00561b8c531831b113e082c0d388a509721b6c1d180910eda0cbc4038109042e0d4404f80b90401024644e808b811624c4048836311c102460458009008a192401180610159022e00480450c92008c03086e30122082c53181a70636022c479847511b50246011807f063e069c045836300dd023e192847b03761cd405083d08117002401186e316520c941a882af0aa1021e011807f063e038a03fc0450012300c01140618dc61c245918053844a0032015c00900461b8c0228a6304d61542011c045004600ac0ea8b5f027500ae011802b116a051417189628057008c1d58009008a1924029823d0ea600ac39e80610c3231bc45586770a2a22fc5dc8727020a1ac40da85dd0fbe0e94092849c80c31d4c01180450c9227bc637800d0cee145439385dd0731014e01183ab02e20114324842d00561a4c33880530c32227450180c7051d014e0228649004631bc4f78171085a1a4c338802b00a6037c04580b1019e084436e87770bba1bdc2754053808a19240118c6f005602c4501812f093100ee0048171029e0112015c00902e2011432483ac804700240b880450c92008c02981d5057200ac02b824b0452334401bc037043d00ae022800900a6330c11080230d9200ac49d88eb00ba14244b68091011e0b84247803a805700243a9872f0132280c00180ab00560b240fe40538046014c45288b5113a163c3a98087062a000c08e40538046014c49d88eb06c602b40228583001219e40b88649149e074459f85a70d2a1a4c60f820706f60aec3f64053804605c400486c9008a19243a9804d0b960ebc02b882511ae31cc058832502c612a446a86ef063201fc12384cf18260df41bd812d0a0a0c140b2404d8ea6148c4f781ad01ae039433780611001008e00480450046330c083804d10a2249449d822511d625b409383a3001a1b7425a89b3007a136c244404d808a002466181d5044205c43648649009a014c50186dd001600ac25781fd14ea284c0e180f3064a0e7439a855b0229014e08380451986236c41288d711c6049c14988e0809b041c110804d05a6280c074802b03fa06fc537884112b62454093404d904a235c09380e911c1008e022804d116a24ec475836300b6008c199404d801205c436480450c920134452889d1406072c32e802b100a07140df8053149e29d436e824d03860e8c1928ae10bbd014e44e805d02f604ac456404d808a19244f7815d009a02c41698a030396014c527849901960bf2029ca0303e2072c4f78a4f09320b0c02940b193de0ddc470404d801201140268039104a20cc2018362809b0114324817113de057409480b1009a31cc1698a030396036c52782fc8253010442f81290d6a1f02058c9ef02ba01143248169009a31cc50181cb03e2036c52782c3100101362508171008a192400486c919a22eb41e7804d079a13dc35286a9088a304c54585a906fa2d2c0e88505016218a20b4c0410dbe217a0aec05b01ae055e0728822829f19f460f4145808a1924637413b8c0e092a056c009008a05c432486790b06293c34a80ad0d25041e0228009198607540b886c90c9214c424a8a75115219f4514810707b1049e15c804503aa00240b8864909422eb402682b715220e042d783d707260f3c1ce837d0f5a19f45a58b6904aa053c13b407f801201142c2807e820f0f3c354846f02d22db2058c2450492062204cc7530132058c39740ad8b4e076415d87188157002416f82ad0dee127204cc753035a1cbc1ad830b053e0d2a043c75305a6000c0c040819332076c34882ab093901ee1bf82ce80a7041c400404d89e6195411a4009808a00240298081009a12bc2ff808709fa063c0ae4029850e0a040588029028a01ec078809907be0a0a026c081009a014c0048045010e191405580df0bf232f453287a5146502ae0cf84af107a02aa043c00900a60134022864502ae065406d80eb0bf2207a040c04d008a014c004816b09fa)))) (q (q (q (ReplayFast.packedGroup 6 0x1bbc5d6800b175e0c2454e841715fe1e040c980a90ac604542cf85310067059407d401f803e318a014c01100120894174402191ae209400e800b022200243648011094211540028bad004200cc27b818f02a6288c4c58a8b16961ccc192889d058a07ac53285c106a2157405a8028806700742b9401f8abe32d200ec00b0022128400f8b950039007e0288bd306c900760288009008a004425085f7001600740028bad007e00cc36e801f00920176501805f03ca07dc06d88f0803f007c008800500120894351890280a3209446b8009008a004425085f7001600745d6806f009313dc5b0818f172e320c03581150a6a2552019c0090d92011400884a10bee002c01f8bad003a2f245e68033061201ac0e7844d088a0b4447480671952105a019c79f07a6012415e81d280170014028800b0066338c42d40338016014400289f8801701440048011094200dc27b8a37003e00cc40a8877001605a4073851d10dd00ce028803700121b24022801109420014032866b00da01cc01c8033182e2cac02e883280e700243648045002212842fb8bcd1792007427b8153146e2d845d6806b07a501b600280e50bf2035c478406b99f60c22032c01f00d5014642f800501ca17e4055403780de00140718a030bf207dc5b7402590c20bcc437402191d6007e00880090dc630cc0224011810e00940288011000a007c66981e514c9007e00f802500a200440d380090042258c00084e50eb100860d384d90001007e028801100da004402888ab003e001408688e0803f014400888ab00f200844b18005058a00940d3883d001207ac06d80eb06a200dc5848599103e083427282d7003e0aa411c807300c901e600880510042341c4b14021804a014400880050ea6136426e4011802200243718045004217fc3288025034e01443228a631612334454884e509da01e42708087804a038a03cc005012e001400480450f56059c2094011815a0042035c005016d004601281a70042014400280870022001c04584d9124900460d3832f04ba02fc03c835100d6148409b80108117011400480210bfe015c254801d004a069c3648051000e139426c80bf16c22144481861b0dde2f24048808b15221e441fa875b0eca0dec18183ff07a60ca45ea8539175204cc0b7409190a2011432380090d922f2425485ff17c211845b984170b5616941b84087804a069c04388eb00f31d4c0d5406b80f201aa043c021004a014400384d911d501ce00282c503d614ec06d8837067201cc0a18316804300940718009010e1b8c0228a63000a00942fb8645161213b427f8021064202441698c6f014a216c40a8867006e0d8a052c009008a17dc3648bc90c8a33443718025000a12a45ca8be1014a00dc08080f30dba31ec41882ee812300940374021808a334400280090f6e1ee43cc84130b0a2ebc12786750c5200840db4087800a009404384d9020d021e012800503810096004802500a200343a989630dc6341c00280450122298c18e88f90116021c0d488e0810f0094028800d0ea6258c00486e3008a298c18e88f905aa341c048808b16121394002886d019e0bfc47080870171033e11980f311c21b74403409180120094028809112c61b8c00288ab008a298c18e855f11f1024602880251156172c47040258122009205cc4f9035e0be2043c32f069e0002012c1050172015c254808714462cd4230845b06de10fc0028025018f1d4c11e80d1081209040908b86804b00140288009008a05fc4b688eb0dbe1e5c068873912f20e8c078847f004a15b423c408789ca031c31b832d010d031e28084ef001204141d580b900ae12a402280cf0bfe2f040c68b95003a031a043c4e5001202e402b84a9008a033c2ff805117820074002863911d60b4c0688109010e001c1a884f907060abc4b681ff045216944ea40878a0213bc254818d172a1dc40d7828905f210641c7808682130cbc1a78006820b02e402b8045000a04140848112820b24ec0828753047a146420489f2821302e402b84a9008a033c2ff8bc1172a007400284e509de04145cc8c6f039e1132082c93b047a31dc19640cf812202e402b8005008a042408980cf020a1d4c11e81070812146459a827d17721e1425c85c10b960862089c4a91531033e49d88a50ea608f463b80ce821300142728105020f1d4c11e832d0d5617040d24105800a22d40f58556819f07ac162830d04e20d6a063ca91010e2d2c3498695086a0ad40c140b9812202b600280b701ca06b43a985f9083e02ae06b8822812300241318044810f12a436481870d1e2dc40dd850480c306345f0841880a303a40308051097e021a045c0450bfe002433c8a4f04462cfa043c0450c8a00240028b0909ca03bc2fc826680a306540308051010e011432280090dc600145238b09063a0524045808f8bf21242045c0450bfe00243648221000a015408a82dd028e03cc4798b25065e0e0c33c82170a1d021e0228645001201445238b090292217c16e88da80c30014030807f9406037c06887531661018600288eb0ea60182028c0510012001403f88b5008a1b8c109819480ff1d4c28a8ac3034a1c9a03bc0ef04cd00ee01d8a4680a3014400282e30ea6145435585c080d72fdc03b40618a2a2b0c120872680a300243718005008a298c01dc1eb032a29944f7831d1465) (ReplayFast.packedGroup 6 0xe4c46a86e10ce2032202ec4a1016a10e405d8125019e012c31b836f023a052402e842313ba1b1208ec4a109ea2b4c59140c9866a266406a406b80c201b416c806b06cd02fe06480b5008e03dc391813f0f0a0064028405f869223e201ac03500a7035c0368156806b014c05f80ab0016011c470885f006a238c5cb806e806b227430280bb0db611cc041803511b6020402f40bf824e04a402387250176047409840ab817e01844f7802305b201ac1b380aa823b10141ca40b780da035c072880480a723ac37180531646193405d812500e5014e0058052810302ec05a808080bf1b6c05d80b50746289405b401f808e007a005c0e90015017601f805d0561014605d85db0f2a175200fc03d00a2322a005c05f012a017c005886306be0d8400f8907004e050202ac35f06c2241c02a812280bf235c02f40fb88760472058c1450261017e005805f008e222a02fc05f01be020a02fc85f00be02c400580f901f602ec44e88db006b10b428882b906de2d4401a405f804602ac05f80bb00be27bc06f836681f7049409380470b1202ec093803506de03ec090885f113a144446d4145824e011c23387248283015445081238c120bea07cc6050245009e36e80f8803f03ec05880b50282041c09287f1028a177431783ca8017002c00f801b05a6042436e80270572053449d814f01d221da0a7c055009e2e320a6c0b50282041c06f882e803f002c16981090dba053419d80a3042a053c07486dd0676028c10b82d30036065408480bb0c0a0554228801f0ee20d6415782a300aa2e34027842911e505561698d250211053e07d81070fe205142ee840d0795053600582d30212094c0ca4005889e00120a4c427000905161d980048287298400240b3816600120a0c155000904ee13d8004812b025400241378ec2001209ac175000904ce117800482631cfc002412f83f20012096c173000904ae2a58004825319940024127868e0012092c1310009048630a8004823b08ec00241198ba60012089c28500090236046800482230644002410d8e6e0012084c54d000903e607c8004820f0a9c0024105860e0012080c1e3000903ee2c9800481ef1c7c0024047808e001207ac4b700090366240800481a3053400240cf8f1e0012064c7bf000903060608004817f183400240bb8b22001205cc463000902de4298004816b182c00240b193020012056c97f000902ae52080048153198c00240a595ce001204bc2e70009024657e8004811f196c002408b8c660012043cc690009020e633800480b30164002407b84b6001203ccc5f000901ce1bc800480db27a4002406b83ea0012033ca810009001e0038b7880cb2d4c0024061956a001202fca57000901761e3800480a31964002404b8b720012024c1fb000901160f48004807f0e24002403d8cbe001201dc5b5000900de2db8004806b16ec00240338b7a0012014c5950009008e0f9800480430e2c002401d8c22001200dca03000a037c634400b801603a442f4011863e2aa2005c8eb000a002c1108591032a004405d80550c0a006c21c8451003e236c29288d50f4a04f40c884e506de11941db80c905b9006e002801101760154364825301be209446d80ef1046006c31b864b0c76079c46a8bc909e2018200dcb0901ea291a008c005031e13f441a8d250262260446d400b800a1644037800b08720044228801b0c9a0c7c00e801f0e221ba444f401f866a050200ec0050176164430681f30b720e44224401b88a2029c44e40119a4a0022005c253113a00142c8860d03de00ea004c00504ca27a41a48a32800f1674002c00b000a001c48880df01de17e41ae40078016001c00488e100160014375400981d2001e0088009008a001c00580050036007441e886d162a063c50185d70bf2072c0fb88ab1456207c3e780c5132e04d45d78c0f00f5007600280110036023c2578007031e0024022800b028e303c00e85ff0f9e280c2fc80df039607dc2ee8135175e0f9c1f28997007e0dfc4f982cf007a03dc40d401d800a342400dc00b11c2217c0048011008a0084003818f095e051c01f8011095e00243648045000e063c60781470bfe008c027801b07aa10b400f801c8047004425780090d920114003818f181e051c3e7800b11b6262c14988e30a62151c07b85630cea0c9c282868b06fe073c2d6401f8cea1a4a003c00b000e06544884007806e002c0088009008a12bc0ca883d006a00fc01b803500160654014801f0e120444002803305ee00e4501800703ca0c4401140398dba06640d188370de6027a01ac00b032a00a400285d7115500ce01486dd003e001402e40298016179c4704021801602c444e401f80de0014014401d802210b42558045076a03641d083730fc5002e002801d0042002c2eb88a08017008400e800b00121b2402280110942007c01a80390106207460b842f08060b0c0258832803f002c00486c9008a004425085f7175a007c27b818f079a27640a98a2313161ab41be8a8b00a22d2c399849f052a0a2c1488bab0d2a0bc42d281bc803f00243648045002212842fb8005003a008400f8bcd0dde2eb40058ca90092014421981930152158c08a85b10b4214c43c1803280a300243648045002212842fb8bcd17922eb400e8005057e2eac20c4049808a00243648011094217dc6548bcd1792)) (q (ReplayFast.packedGroup 6 0x4ec48186790dde2ca419288eb00f20eec0ff82eb0286032c0784021801600640098021006a22d433c85eb11d601fc15c80ef01be20bc0228cd90121006600c8059002607b4074864d002a1144105800c80b3006400a82530191006600c80590026114400680150a06004c2288d19027a078414e40598032004c02180148077002c28186e316522ecc584816d0c76192c01d404380161b8c6258bb304a605b40928a0311c2140c59b8b090c76217c01dc4a9184e0f7200cc00b0026005401080d900860ea401d80190a260164272802101de037c00281110e2d016618f831d03c202345a4401988a200d425f80d90042043454380770d7e1b0c35d844b014a03bc048805900ba10dc00c405d878a018c2bf4059801618c431581c90a3611a419e821c8077004c01080150076004c25f801500ee094c09a40438026008400a80590077139468c8125011a280c20d402f805e002a009c01300570eac015403981ca1fec084402b81ae01b407284bc80270054009803910ee25b44c4818f007622d447582d300560fec19d8a6d05dd00ae0c7802a8077005401c8877002625b401a8b9712c500e60098039002a13f419582d3010500e6009803900da124201cc01502aa00540c784fd0692238c24b8d2501be23541f9833501de173441140358202017435986b90d82287a015c00b124a214429880e70ac5004e0058015075611ac009892510ee1b2c257818f005622d42f9803512c613dc01d4035806a23aa015c02b11d5004e00a8013006a00ac00582d302120c7c36f8b1500720cec05189a5045a073402f402b85a60074011802a806b0084223805901de037c002850709aa05642ee840b01820242009c0150086217c0058b1500d626a42958035080e0cd41f9822d0c6a004a01ac06b05aa00d2035c34911a9010e00a885f01be12d422380ef004213f40c784af0aca10943f0811b080e010c63e8b09078a049431b809106d1017601180d080771f3c08a8b610ed5005607180150076002c03a805d00ca0ae42a8806788a2090a02ec00b00ea17cc0ca805d0c9a0ae421486950ce219ec33c8451001a217c00585f3090e23542548451034e0b540a883350186101c425822d06ae14ac22b81390536095c04f80a111c61e2424181b30ef1017642f8075032a00a409281a700d611440f0800d00ba12a427289e501fe019c387406b8dc617f44708b37000212a42728b090c7601aa03ac06f00e7280c06d808680bb11440d3805d017e15ec1e083bf009501ae0058bb3165205b459a83dc802b038c00a402f87f60fcc1364015802a00bc01dc06d197500be00584a109ea00bc01d8a0301b601b40e58049196e021c41680310be60214251826f18fe0fe2028c01d004601ac03086c1009500ee42f84f5005e1934251402981b600a4075836c805f036c09280eb000a01ca00ac19519a601141de400b802a0254005402786de012a005c015005e009c07282d30dba0324005803f063e140c01d833b01460bbc10a80fd059a1b84389403b80160324371831f1361002e00580f4804f00bc00a82d30dba002c013803b00a2258c43b88b5067612a417780f300ea24ec027811680eb0b4c36e833b05da08541778107019620ba028c015005e00ec169800b02120c7c0aa8451001a19341f6403b804e0b4c36e800b021201444b18877116a12a401d893b0c0a013c15c8b8c8077014443b8027116a01d416981090dba041c040824d12da20bc062803b077227aa01dc00b12c6110405a83ab10ee22d4254892510a202ec30282b9090e0f8c385865706de001c01d804b0f8a18dc0e58757082a092413a4081815a12e410a8739105d01d60058963095213dc0c78a930d3a159449d896d084a02d41d181a080a30b4c129810880730b4c01acc7d021100be071802f002a002c01c833b1406090c03683510092036c18884510136021c1ed822d000100be071802f0029009e16986dd0422009c0568b8a805f0b4c36e80bb00ca00e4172806d01b603ac0e5802f0622021c1f2882d059a12c4197880718760d4407981ff0b160abc53c830f0452200406985e1010200ea00ac035002a1d4c11e803d01ee2e1a01ec047007a0b2a020c753008e066a01fc06d19ad0056475803502160054005845103da00340a580e2802b02ac01a810b0016114400680410a0634640058451001a140c05d8125002a089c1918067167900560058107007e0054078404188a2010407c820f0852056c46a4041820e014432680750ff6010446a4051816a069c2288439017600fc16b811302f2108c12f84c7062e02ba01fc0cf007e02d405d81250096023c083843900a20d9c3c28423052d042e475806f001623842818a970016049447085030dc602ec5848637019e1c4c46d84a500cd03564008a55105902fe0d384510af201760d3845108ae05f4290841d04e5010621c800b01760fcc19a840f01aa071c0564035806a10e400580bb00ba011c07d843b01560034390872301ee228c31b84e5017e138c14b84d309a204cc23883e5067e041c072810b008213241fe8485031e2e5c3d140bf817e04fc07c8bb90ece27ca02ec035015601bc02e889c81930424072855c81073464084405d91d6002c470805d11b62a4c1a4885f11aa299406b808280bb002c47088eb087202ec05a81070aba017432684291646) (ReplayFast.packedGroup 5 0x13943a98835002e063c00340098016001447588d70006236c2f5889d0276018446a86c10aba1bbc0168b290152005c1928753075d001e014812a800b0014064825300dd001600580090bde088400386e30d9e000c1d386171226236c412885f176614ac002801911c604940478001008612cc07780b90f9a046420d86b101da2e1a000c00b024a000c1108617034e00a42fe801b0116131c0004009801202dc09d827f019100260378007113a217c09d803b11aa238421485f906ed001e0058007001217d4009802300e20d2401c4013804600240038003095613f4010801310bd008e003800904421dec0058003024a00a430b8279006d00263718009004613f468c80e9007201f407a40098dc6008c27e8d190dc61c2401181250212089436082d9001203c4006802d026d008e06d806d010e0b940ca80eb0d82334c1b38136800b002c0278679198a0e6c0348005086218943aa8ccc80430154431401b834e000c2598447013a006c0598577058e10f200dc00b074e12cc223809d0166108406e807b07d615043e68c310d6203b200cc00b0c9a1b8c2a88b2917662c2415982bb02da13341f087fc802f002c36786790a5e10b45f58ce90d2e0224327863d0576123420c8b6902c22f62003c00311b5001600580930d5208c2001c00b000e0eac0028019018e1d4c26181ad007a08f4072872f009a035c00180f706b601b41b580990542005c05e841c803300ac002400f80160fa408f4005800e011c00280410ea600f400c823d0e4203dc082800f01e100662c78006800b002c00380470d96001421d80fb0e421c8c12188a301ee18dc2728019162a003451b801b09c6132c26881b10d6e101c0308c170042216c43782b903ba117a010cb9711c5006e21d80f7008e228c12182030e450066003843b01ee011c12187d90e4500160058007008e00640028b150036025c1698a030212012407880c5019a299c00e8169004900760c78115002a002c36588ab113e13dc5cb84a71792054c26f401b90be2c5400c88e109ee014400586cb0cf217ac66280131139001600c8007006a001400e801b00da124400ac2b90029007644e82b910be005600585eb0cf21b2c0c784af198a051c00a40058162037c07780048033002c0ca85eb0cf22c54037807300ca01b406d8cb701d60ae4018801581ce1a5a009c00b031e320c2b281470785001e0038019007d001e00c8013000e114412188ea800f002c00c8877124a21440098015075600844b184a9003a22d42f988eb05a604240c6867905720e3c243869519be193c3f481b90f92001c22e401d8016006443b802112c612a400a801d0046))) (q (q (ReplayFast.packedGroup 4 0x35c0368800801f002c00082d30212000c486800f0026004400a8bed0036280c00b81cb003222b200dc015002621dc4cb88b48023025c000400f80020b4c08486e30022003a00cca5510dd0056009800105a6042400188a5002a219a00bc00b0002280c024806d05a60184023810902d21b7c1368a1f059a031400e401380020b4c084800300e6036c501806d0396012406a400f80020b4c0848003032a01cc06d8a0300da0124669882d100202146958b228013039406b806d1035001e001893b008e1c8c07b88a3001e27ca000c0530001001622a812e80030014001800111b6217c475804708761c8c07b88a30fb22e1c470823d027e003c54986b700c22272000c00b000a000c48988db10be17c40038221009e185c004845100020ae4214874d16ca338446a86710b86072c0a881230d66009a000c00b0006244c46d885f000e00241108617009e17c4002812503c2235400088e304b20dbc019804b0c6e1e9401440018016000c48988db10be001c004800503c223541d3850b0436238403e80008013002c00182210c2e1dec00440078e120014037889d027623544f2831d155211440034009824a10b42888a8306de00a402540078852029a002c053001619e400280030bd6244c46d88d710be23ac02380090442185c09687250e42) (ReplayFast.packedGroup 3 0x12408280d48033002400082d3008e1c8411e801e802f003c45a800b0006003c49d8001002e1b7c25d400f8012003c0338000802b002c10d834505b5003e005800105a604242a882b904a601ca004c00b00020b4c001800f06760fec05182ef03fe03cc00a805b137602dc51d80130012124c0bb4015801e00540008243001e00041fd8003087621dc49d8017002222d200bc00b0bd60004169810900060ae40a7401580020b4c08480151a4a000416981090ef601ca00ac709001e0004169810900061a9c566831b00c200bc479400f8016003c009801517da002200ac00b00020b4c36f8103021e280a009c0e50006)) (q (ReplayFast.packedGroup 2 0xc0028007001a003c009800105a6057c0844007801e000c00980050012000416981090ea6057c4b140038016003c004800105a6015c001833b07f6114417782ed0032001c07981ff002a25b42f6849b02ed000e007800900ae004400082d30212000c00b80470ea600f411e8a030e4201b407b8bb90396) (ReplayFast.packedGroup 1 0x82d3021200240078003000a004c003833b08a21cbc0af800c800f002c000800300b602dc00985f105a6042433c82b9000e004402380e08023))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2446916 : (runProg 6 (evenMask 217) (s2446916,get4 s2446916 0) p2446916).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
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
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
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
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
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
  intro h26 h27 h28 h32 h56 h58 h60 h64 h74 h90 h92 h94 h96 h122 h188
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u37 := Z1871
  have u101 := Z1872
  have u120 := (R u56 Z2859 56)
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
  have u130 := (R Z3330 u207 207)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u157 := (R Z3589 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2446916 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3769,(R u1 Z5 1),(R u1 Z5 1)⟩,Z918,(R u101 Z1933 101),Z2663⟩,⟨⟨(R u7 Z306 7),Z3964,(R u7 Z306 7),(R u7 Z306 7)⟩,(R Z1124 u94 94),Z2218,Z2832⟩,⟨⟨Z526,Z4060,Z526,Z526⟩,(R Z1468 u157 157),Z2347,(R u121 Z3144 121)⟩,⟨⟨(R u71 Z749 71),Z4161,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1735,Z2488,Z3424⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3901,(R u1 Z45 1),(R u1 Z45 1)⟩,Z970,(R u101 (R u71 Z1999 71) 101),(R u37 Z2710 37)⟩,⟨⟨Z334,Z3985,Z334,Z334⟩,(R u71 Z1165 71),(R u60 Z2235 60),(R u57 Z2922 57)⟩,⟨⟨(R u74 Z576 74),Z4093,(R u74 Z576 74),(R u74 Z576 74)⟩,(R (R Z1521 u26 26) u32 32),Z2374,(R (R Z3206 u94 94) u122 122)⟩,⟨(R u96 Z796 96),Z1791,Z2548,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3923,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1023,(R u57 Z2067 57),Z2760⟩,⟨⟨(R u71 Z370 71),Z4005,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u96 Z1210 96),Z2262,(R u121 Z2943 121)⟩,⟨⟨(R Z647 u69 69),Z4115,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1590,Z2409,Z3258⟩,⟨(R u65 Z843 65),Z1861,Z2606,Z3611⟩⟩,⟨⟨⟨Z187,Z3944,Z187,Z187⟩,Z1067,(R (R (R Z2143 u10 10) u58 58) u170 170),Z2797⟩,⟨⟨(R u74 Z477 74),(R Z4041 u27 27),(R u74 Z477 74),(R u74 Z477 74)⟩,(R u121 Z1279 121),(R u101 Z2322 101),Z3105⟩,⟨⟨(R u7 Z713 7),Z4135,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u37 (R u1 Z1672 1) 37),(R (R Z2458 u64 64) u176 176),Z3324⟩,⟨(R u90 Z892 90),(R u101 Z1895 101),Z2647,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3823,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z943 u27 27),(R u101 Z1938 101),(R u60 Z2667 60)⟩,⟨⟨(R u7 Z316 7),Z3969,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1129,Z2222,(R Z2856 u120 120)⟩,⟨⟨Z538,Z4080,Z538,Z538⟩,(R Z1472 u157 157),Z2356,Z3158⟩,⟨Z762,Z1751,(R u57 Z2499 57),Z3443⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3907,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R (R Z992 u28 28) u148 148),(R u56 Z2023 56),(R Z2722 u181 181)⟩,⟨⟨(R u7 Z341 7),Z3989,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u71 Z1172 71),(R u60 Z2239 60),(R u57 Z2926 57)⟩,⟨⟨Z599,Z4101,Z599,Z599⟩,Z1569,Z2379,Z3211⟩,⟨(R u96 Z801 96),Z1817,(R (R Z2563 u58 58) u178 178),Z3521⟩⟩,⟨⟨⟨Z158,Z3927,Z158,Z158⟩,Z1030,(R u121 Z2096 121),(R u56 Z2766 56)⟩,⟨⟨(R (R Z410 u10 10) u137 137),Z4009,(R (R Z410 u10 10) u137 137),(R (R Z410 u10 10) u137 137)⟩,(R u96 Z1225 96),(R Z2275 u124 124),(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z668,Z4119,Z668,Z668⟩,Z1598,Z2418,Z3262⟩,⟨Z859,Z1868,(R Z2618 u179 179),Z3635⟩⟩,⟨⟨⟨Z261,Z3949,Z261,Z261⟩,Z1077,(R Z2164 u122 122),(R Z2801 u120 120)⟩,⟨⟨(R u90 (R u74 Z482 74) 90),(R Z4045 u27 27),(R u90 (R u74 Z482 74) 90),(R u90 (R u74 Z482 74) 90)⟩,Z1384,Z2332,(R u57 Z3112 57)⟩,⟨⟨(R u7 Z722 7),Z4141,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u101 (R u65 Z1698 65) 101),Z2464,Z3351⟩,⟨(R u90 Z899 90),(R u101 Z1901 101),Z2651,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,Z952,Z1957,Z2689⟩,⟨⟨(R u71 Z321 71),Z3973,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u7 Z1143 7),Z2227,(R u56 Z2875 56)⟩,⟨⟨Z546,Z4085,Z546,Z546⟩,(R Z1495 u94 94),Z2365,(R (R (R Z3180 u58 58) u64 64) u190 190)⟩,⟨Z773,Z1755,(R u121 Z2516 121),Z3470⟩⟩,⟨⟨⟨Z88,Z3914,Z88,Z88⟩,(R (R Z996 u28 28) u148 148),(R u56 Z2030 56),(R u101 Z2736 101)⟩,⟨⟨(R u71 Z362 71),Z3993,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1183,(R u60 Z2243 60),(R u121 Z2935 121)⟩,⟨⟨Z611,Z4105,Z611,Z611⟩,(R u96 Z1581 96),Z2388,(R (R Z3232 u64 64) u191 191)⟩,⟨Z806,(R Z1839 u164 164),Z2580,Z3545⟩⟩,⟨⟨⟨Z163,Z3935,Z163,Z163⟩,(R Z1044 u5 5),(R u121 Z2109 121),Z2770⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4015,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u57 Z1254 57),(R u101 Z2304 101),(R u57 Z3011 57)⟩,⟨⟨(R u74 Z679 74),Z4123,(R u74 Z679 74),(R u74 Z679 74)⟩,(R u96 (R (R Z1653 u92 92) u94 94) 96),Z2432,(R u96 Z3300 96)⟩,⟨Z871,(R u37 Z1879 37),Z2630,Z3644⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3953,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1094,(R Z2193 u171 171),Z2806⟩,⟨⟨(R u74 Z488 74),Z4052,(R u74 Z488 74),(R u74 Z488 74)⟩,(R Z1391 u92 92),Z2339,(R u57 Z3123 57)⟩,⟨⟨(R u71 Z733 71),Z4147,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1723,Z2480,Z3375⟩,⟨(R u90 Z904 90),(R u37 Z1907 37),(R u60 Z2655 60),Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3897,(R u65 Z33 65),(R u65 Z33 65)⟩,Z964,(R u37 (R u7 Z1973 7) 37),(R (R Z2699 u120 120) u124 124)⟩,⟨⟨(R u71 Z330 71),Z3979,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u7 Z1149 7),(R u60 Z2231 60),(R (R (R u56 Z2885 56) u64 64) u184 184)⟩,⟨⟨(R (R Z571 u28 28) u140 140),Z4089,(R (R Z571 u28 28) u140 140),(R (R Z571 u28 28) u140 140)⟩,Z1508,Z2369,Z3186⟩,⟨(R u96 Z787 96),Z1765,(R u121 Z2529 121),Z3491⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3919,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1018 u92 92),Z2050,(R u56 Z2754 56)⟩,⟨⟨(R u71 Z366 71),(R Z4000 u27 27),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u56 Z1195 56),Z2254,(R u121 Z2939 121)⟩,⟨⟨Z631,Z4109,Z631,Z631⟩,(R u96 Z1585 96),Z2398,(R (R Z3236 u64 64) u191 191)⟩,⟨(R u1 Z821 1),Z1846,(R Z2591 u122 122),Z3602⟩⟩,⟨⟨⟨Z183,Z3939,Z183,Z183⟩,Z1054,(R (R Z2138 u58 58) u170 170),Z2784⟩,⟨⟨(R u74 Z470 74),(R Z4037 u27 27),(R u74 Z470 74),(R u74 Z470 74)⟩,(R u121 (R u90 Z1271 90) 121),(R u101 Z2313 101),(R u121 Z3038 121)⟩,⟨⟨(R Z702 u94 94),Z4131,(R Z702 u94 94),(R Z702 u94 94)⟩,(R u96 (R Z1657 u92 92) 96),Z2439,Z3318⟩,⟨Z883,(R u101 Z1889 101),Z2643,Z3661⟩⟩,⟨⟨⟨Z293,Z3959,Z293,Z293⟩,(R Z1102 u150 150),Z2203,(R u56 Z2811 56)⟩,⟨⟨Z500,Z4056,Z500,Z500⟩,Z1448,Z2343,(R u121 Z3137 121)⟩,⟨⟨(R u71 Z742 71),Z4153,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1728,Z2484,Z3385⟩,⟨(R u90 Z908 90),(R u37 Z1911 37),(R u56 Z2659 56),Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3811,(R u1 Z6 1),(R u1 Z6 1)⟩,Z921,(R u101 Z1934 101),(R u60 (R u56 Z2664 56) 60)⟩,⟨⟨(R u7 Z311 7),Z3966,(R u7 Z311 7),(R u7 Z311 7)⟩,(R Z1126 u94 94),Z2219,Z2843⟩,⟨⟨Z529,Z4063,Z529,Z529⟩,(R Z1469 u157 157),Z2348,(R u121 Z3149 121)⟩,⟨⟨(R u71 Z751 71),Z4167,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1737,(R u57 Z2490 57),Z3425⟩⟩,⟨⟨⟨(R (R Z61 u10 10) u130 130),Z3902,(R (R Z61 u10 10) u130 130),(R (R Z61 u10 10) u130 130)⟩,Z971,(R u101 (R u71 Z2000 71) 101),(R u37 Z2712 37)⟩,⟨⟨(R u7 Z338 7),Z3986,(R u7 Z338 7),(R u7 Z338 7)⟩,(R u71 Z1167 71),Z2236,(R u57 Z2923 57)⟩,⟨⟨(R u74 Z583 74),Z4094,(R u74 Z583 74),(R u74 Z583 74)⟩,(R (R Z1526 u26 26) u32 32),Z2375,(R (R Z3207 u94 94) u122 122)⟩,⟨(R u96 Z798 96),Z1799,Z2551,Z3505⟩⟩,⟨⟨⟨Z141,Z3924,Z141,Z141⟩,Z1025,(R u57 Z2070 57),Z2762⟩,⟨⟨Z386,Z4006,Z386,Z386⟩,(R u96 Z1213 96),Z2267,(R u121 Z2944 121)⟩,⟨⟨(R Z651 u69 69),Z4116,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1592,Z2411,Z3259⟩,⟨(R u65 Z845 65),Z1865,Z2613,Z3613⟩⟩,⟨⟨⟨Z188,Z3946,Z188,Z188⟩,(R Z1072 u69 69),(R u74 Z2152 74),Z2798⟩,⟨⟨(R u90 (R u74 Z478 74) 90),(R Z4042 u27 27),(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,(R u121 Z1280 121),Z2325,(R u57 Z3106 57)⟩,⟨⟨(R u7 Z714 7),Z4138,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u37 (R u1 Z1677 1) 37),(R (R Z2460 u64 64) u176 176),Z3325⟩,⟨Z894,(R u101 Z1896 101),(R u56 Z2648 56),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,Z945,(R u101 Z1939 101),Z2676⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3970,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R u7 Z1137 7),Z2223,(R u56 Z2862 56)⟩,⟨⟨Z540,Z4082,Z540,Z540⟩,(R Z1473 u157 157),Z2358,Z3168⟩,⟨Z765,Z1752,(R u57 Z2503 57),Z3446⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3908,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R Z993 u148 148),(R u56 Z2025 56),(R u101 Z2729 101)⟩,⟨⟨(R u7 Z342 7),Z3990,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u71 Z1174 71),(R u60 Z2240 60),(R u57 Z2927 57)⟩,⟨⟨Z602,Z4102,Z602,Z602⟩,(R (R Z1574 u27 27) u32 32),Z2382,Z3226⟩,⟨Z802,Z1818,(R (R Z2565 u58 58) u178 178),Z3522⟩⟩,⟨⟨⟨Z159,Z3928,Z159,Z159⟩,Z1032,(R u121 Z2100 121),(R u56 Z2767 56)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4010,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,(R Z1231 u120 120),Z2276,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨(R (R Z674 u10 10) u142 142),Z4120,(R (R Z674 u10 10) u142 142),(R (R Z674 u10 10) u142 142)⟩,Z1605,Z2420,Z3263⟩,⟨Z864,Z1869,(R Z2619 u179 179),Z3637⟩⟩,⟨⟨⟨Z264,Z3950,Z264,Z264⟩,Z1087,Z2170,(R Z2802 u120 120)⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z4048 u27 27),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,(R Z1388 u92 92),Z2333,(R u57 Z3116 57)⟩,⟨⟨(R u7 Z723 7),Z4142,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u101 (R u65 Z1703 65) 101),Z2465,Z3352⟩,⟨(R u90 Z901 90),(R u101 (R Z1904 u69 69) 101),(R u60 (R u56 Z2652 56) 60),Z3692⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,Z956,Z1958,(R (R Z2694 u120 120) u124 124)⟩,⟨⟨(R u71 Z322 71),Z3974,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u7 Z1145 7),Z2228,(R (R (R u56 Z2880 56) u64 64) u184 184)⟩,⟨⟨(R (R Z568 u10 10) u140 140),Z4086,(R (R Z568 u10 10) u140 140),(R (R Z568 u10 10) u140 140)⟩,(R Z1496 u94 94),Z2366,(R (R (R Z3181 u58 58) u64 64) u190 190)⟩,⟨Z776,Z1758,(R u121 Z2519 121),Z3472⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3915,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z997,(R u56 Z2031 56),(R u101 Z2740 101)⟩,⟨⟨(R u71 Z363 71),Z3994,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u56 Z1186 56),Z2250,(R u121 Z2936 121)⟩,⟨⟨Z615,Z4106,Z615,Z615⟩,(R u96 Z1582 96),Z2389,(R (R Z3233 u64 64) u191 191)⟩,⟨Z811,(R Z1842 u164 164),Z2583,Z3598⟩⟩,⟨⟨⟨Z164,Z3936,Z164,Z164⟩,(R Z1046 u5 5),Z2112,Z2771⟩,⟨⟨(R u65 Z424 65),Z4016,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u121 (R u90 Z1265 90) 121),(R u101 Z2307 101),(R u57 Z3013 57)⟩,⟨⟨(R u74 Z683 74),Z4128,(R u74 Z683 74),(R u74 Z683 74)⟩,(R u96 (R (R Z1654 u92 92) u94 94) 96),Z2434,(R u96 Z3306 96)⟩,⟨Z876,(R u37 Z1880 37),Z2633,Z3645⟩⟩,⟨⟨⟨Z287,Z3954,Z287,Z287⟩,(R Z1097 u150 150),(R Z2194 u171 171),(R u56 Z2807 56)⟩,⟨⟨Z493,Z4053,Z493,Z493⟩,(R Z1392 u92 92),Z2340,(R u57 Z3124 57)⟩,⟨⟨(R u71 Z736 71),Z4148,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1724,Z2481,Z3380⟩,⟨(R u90 Z905 90),(R u37 Z1908 37),(R u60 Z2656 60),Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3898,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z966,(R u37 (R u7 Z1974 7) 37),Z2700⟩,⟨⟨(R u71 Z331 71),Z3980,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u71 Z1158 71),Z2232,(R u57 Z2919 57)⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u140 140),Z4090,(R (R (R Z572 u10 10) u28 28) u140 140),(R (R (R Z572 u10 10) u28 28) u140 140)⟩,Z1509,Z2370,Z3187⟩,⟨Z788,Z1773,Z2537,Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3920,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1020 u92 92),Z2055,(R u56 Z2755 56)⟩,⟨⟨(R u71 Z367 71),Z4001,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u56 Z1198 56),Z2256,(R u121 Z2940 121)⟩,⟨⟨Z635,Z4112,Z635,Z635⟩,(R u96 Z1586 96),Z2401,Z3240⟩,⟨(R u1 Z823 1),Z1849,(R Z2592 u122 122),Z3603⟩⟩,⟨⟨⟨Z184,Z3940,Z184,Z184⟩,Z1056,(R (R (R Z2140 u10 10) u58 58) u170 170),Z2786⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z4038 u27 27),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u121 Z1274 121),(R u101 Z2316 101),(R u121 Z3039 121)⟩,⟨⟨Z705,Z4132,Z705,Z705⟩,(R u96 (R (R Z1658 u92 92) u94 94) 96),Z2444,Z3319⟩,⟨(R Z885 u26 26),(R u101 Z1890 101),Z2644,Z3663⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3960,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1103,Z2205,(R u56 Z2813 56)⟩,⟨⟨(R Z519 u27 27),Z4057,(R Z519 u27 27),(R Z519 u27 27)⟩,Z1449,Z2344,(R u121 Z3138 121)⟩,⟨⟨(R u71 Z745 71),Z4156,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1729,Z2485,Z3386⟩,⟨(R u90 Z910 90),(R u37 Z1913 37),(R u56 Z2660 56),Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R u1 Z15 1),(R u1 Z15 1)⟩,Z924,(R u101 Z1936 101),(R u60 (R u56 Z2665 56) 60)⟩,⟨⟨(R u7 Z314 7),Z3967,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1127 u94 94),Z2220,Z2850⟩,⟨⟨Z531,Z4064,Z531,Z531⟩,(R Z1470 u157 157),Z2351,(R u121 Z3150 121)⟩,⟨Z758,Z1749,(R u57 Z2493 57),Z3427⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z3905 u27 27),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,Z976,Z2011,(R u37 Z2716 37)⟩,⟨⟨(R u7 Z339 7),Z3987,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u71 Z1169 71),(R u60 Z2237 60),(R u57 Z2924 57)⟩,⟨⟨(R u74 Z585 74),Z4099,(R u74 Z585 74),(R u74 Z585 74)⟩,Z1553,Z2376,(R (R Z3209 u94 94) u122 122)⟩,⟨Z799,Z1813,Z2560,Z3506⟩⟩,⟨⟨⟨Z155,Z3925,Z155,Z155⟩,Z1027,(R u57 Z2074 57),(R u56 Z2764 56)⟩,⟨⟨Z387,Z4007,Z387,Z387⟩,(R u96 Z1219 96),(R Z2270 u124 124),(R (R u121 Z2945 121) u122 122)⟩,⟨⟨Z652,Z4117,Z652,Z652⟩,Z1594,Z2414,Z3260⟩,⟨(R u65 Z847 65),Z1866,(R Z2615 u179 179),Z3632⟩⟩,⟨⟨⟨Z189,Z3947,Z189,Z189⟩,(R Z1075 u69 69),(R u74 Z2158 74),Z2799⟩,⟨⟨(R u90 (R u74 Z480 74) 90),(R Z4043 u27 27),(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z2329,(R u57 Z3110 57)⟩,⟨⟨(R u7 Z716 7),Z4139,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u37 (R u1 Z1678 1) 37),(R (R Z2461 u64 64) u176 176),Z3327⟩,⟨(R u90 Z895 90),(R u101 Z1898 101),(R u60 Z2649 60),Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,Z947,(R u101 Z1940 101),Z2677⟩,⟨⟨(R u71 Z319 71),Z3971,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u7 Z1139 7),Z2224,(R u56 Z2863 56)⟩,⟨⟨Z541,Z4083,Z541,Z541⟩,Z1493,Z2359,Z3178⟩,⟨Z769,Z1753,(R u57 Z2506 57),Z3449⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3912,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R (R Z994 u28 28) u148 148),(R u56 Z2028 56),(R u101 Z2732 101)⟩,⟨⟨(R u7 Z343 7),Z3991,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u71 Z1175 71),Z2241,(R u57 Z2928 57)⟩,⟨⟨Z605,Z4103,Z605,Z605⟩,(R (R Z1578 u27 27) u32 32),Z2383,Z3229⟩,⟨(R u96 Z803 96),Z1819,(R (R Z2566 u58 58) u178 178),Z3524⟩⟩,⟨⟨⟨Z160,Z3929,Z160,Z160⟩,Z1034,(R u121 Z2102 121),(R u56 Z2768 56)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4011,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1235,(R u37 Z2278 37),(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R (R Z675 u10 10) u142 142),Z4121,(R (R Z675 u10 10) u142 142),(R (R Z675 u10 10) u142 142)⟩,(R u96 Z1641 96),Z2427,Z3293⟩,⟨Z865,Z1870,Z2624,Z3639⟩⟩,⟨⟨⟨Z267,Z3951,Z267,Z267⟩,Z1089,Z2188,(R Z2803 u120 120)⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z4049 u27 27),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R Z1389 u92 92),Z2335,(R u57 Z3117 57)⟩,⟨⟨(R u7 Z725 7),Z4145,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u101 (R u65 Z1704 65) 101),Z2469,Z3353⟩,⟨Z902,Z1905,(R u56 Z2653 56),Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3895,(R u65 Z31 65),(R u65 Z31 65)⟩,Z958,(R u37 (R u7 Z1962 7) 37),(R (R Z2695 u120 120) u124 124)⟩,⟨⟨(R u71 Z327 71),Z3975,(R u71 Z327 71),(R u71 Z327 71)⟩,(R u7 Z1146 7),(R u60 Z2229 60),(R (R (R u56 Z2881 56) u64 64) u184 184)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),Z4087,(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,(R Z1497 u94 94),Z2367,(R (R Z3183 u58 58) u190 190)⟩,⟨(R Z779 u32 32),Z1760,(R u121 Z2523 121),Z3475⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3916,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z999,Z2033,(R u101 Z2742 101)⟩,⟨⟨(R u71 Z364 71),Z3997,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u56 Z1189 56),Z2251,(R u121 Z2937 121)⟩,⟨⟨(R Z621 u5 5),Z4107,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u96 Z1583 96),Z2392,(R (R Z3234 u64 64) u191 191)⟩,⟨(R u1 Z814 1),(R Z1843 u164 164),(R Z2588 u122 122),Z3599⟩⟩,⟨⟨⟨Z179,Z3937,Z179,Z179⟩,(R Z1049 u5 5),Z2117,Z2772⟩,⟨⟨(R u65 Z431 65),(R Z4034 u27 27),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u121 (R u90 Z1268 90) 121),(R u101 Z2310 101),(R u121 Z3036 121)⟩,⟨⟨(R u74 Z685 74),Z4129,(R u74 Z685 74),(R u74 Z685 74)⟩,(R u96 (R (R Z1655 u92 92) u94 94) 96),Z2435,(R (R Z3311 u120 120) u124 124)⟩,⟨Z877,(R u37 Z1883 37),Z2641,Z3647⟩⟩,⟨⟨⟨Z288,Z3955,Z288,Z288⟩,(R Z1098 u150 150),(R Z2195 u171 171),(R u56 Z2808 56)⟩,⟨⟨Z494,Z4054,Z494,Z494⟩,Z1393,Z2341,(R u121 Z3132 121)⟩,⟨⟨(R u71 Z739 71),Z4151,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1726,Z2482,Z3382⟩,⟨Z906,(R u37 Z1909 37),Z2657,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3899,(R u1 Z38 1),(R u1 Z38 1)⟩,Z968,(R u101 (R u71 Z1988 71) 101),(R u37 Z2703 37)⟩,⟨⟨(R u71 Z332 71),(R Z3982 u27 27),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u71 Z1161 71),(R u60 Z2233 60),(R u57 Z2920 57)⟩,⟨⟨(R u74 Z573 74),Z4091,(R u74 Z573 74),(R u74 Z573 74)⟩,Z1510,Z2371,Z3192⟩,⟨(R u96 Z790 96),Z1787,Z2541,Z3496⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3921,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1021 u92 92),(R Z2060 u120 120),(R u56 Z2757 56)⟩,⟨⟨(R u71 Z368 71),Z4003,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u56 Z1201 56),Z2258,(R u121 Z2941 121)⟩,⟨⟨Z644,Z4113,Z644,Z644⟩,(R u96 Z1588 96),Z2404,Z3247⟩,⟨(R Z833 u145 145),Z1852,(R Z2593 u122 122),Z3604⟩⟩,⟨⟨⟨Z185,Z3941,Z185,Z185⟩,Z1058,(R (R (R Z2141 u10 10) u58 58) u170 170),Z2788⟩,⟨⟨(R u74 Z473 74),(R Z4039 u27 27),(R u74 Z473 74),(R u74 Z473 74)⟩,(R u121 Z1276 121),(R u101 Z2317 101),(R u121 Z3040 121)⟩,⟨⟨(R u7 Z707 7),Z4133,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1659,Z2450,Z3321⟩,⟨(R Z889 u26 26),(R u101 Z1891 101),Z2645,Z3665⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3961,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1106,Z2214,(R u56 Z2815 56)⟩,⟨⟨Z522,Z4058,Z522,Z522⟩,Z1450,Z2345,(R u121 Z3142 121)⟩,⟨⟨(R u71 Z746 71),Z4157,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1732,Z2486,Z3388⟩,⟨Z913,(R Z1931 u166 166),(R u60 Z2661 60),Z3757⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3820,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z938 u27 27),(R u101 Z1937 101),(R u56 Z2666 56)⟩,⟨⟨(R u7 Z315 7),Z3968,(R u7 Z315 7),(R u7 Z315 7)⟩,(R Z1128 u94 94),Z2221,(R Z2855 u120 120)⟩,⟨⟨Z535,Z4079,Z535,Z535⟩,(R Z1471 u157 157),Z2353,Z3155⟩,⟨Z759,Z1750,(R u57 Z2497 57),Z3430⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3906 u27 27),(R u65 Z65 65),(R u65 Z65 65)⟩,Z982,Z2022,(R u37 Z2719 37)⟩,⟨⟨(R u7 Z340 7),Z3988,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u71 Z1171 71),Z2238,(R u57 Z2925 57)⟩,⟨⟨(R Z597 u92 92),Z4100,(R Z597 u92 92),(R Z597 u92 92)⟩,Z1568,Z2377,(R (R Z3210 u94 94) u122 122)⟩,⟨(R u96 Z800 96),Z1814,(R (R Z2562 u58 58) u178 178),Z3519⟩⟩,⟨⟨⟨Z156,Z3926,Z156,Z156⟩,Z1028,(R u121 Z2093 121),(R u56 Z2765 56)⟩,⟨⟨(R u1 Z398 1),Z4008,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u96 Z1222 96),(R Z2272 u124 124),Z2999⟩,⟨⟨Z654,Z4118,Z654,Z654⟩,Z1597,Z2415,Z3261⟩,⟨(R u65 Z849 65),Z1867,(R Z2616 u179 179),Z3633⟩⟩,⟨⟨⟨Z247,Z3948,Z247,Z247⟩,Z1076,(R u74 Z2161 74),(R Z2800 u120 120)⟩,⟨⟨(R u74 Z481 74),(R Z4044 u27 27),(R u74 Z481 74),(R u74 Z481 74)⟩,Z1381,Z2330,(R u57 Z3111 57)⟩,⟨⟨(R u7 Z720 7),Z4140,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u101 (R u65 Z1692 65) 101),Z2463,Z3328⟩,⟨Z897,(R u101 Z1899 101),Z2650,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,Z948,(R u101 Z1941 101),Z2683⟩,⟨⟨(R u71 Z320 71),Z3972,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u7 Z1141 7),(R u60 Z2226 60),(R u56 Z2869 56)⟩,⟨⟨Z545,Z4084,Z545,Z545⟩,(R Z1494 u94 94),Z2361,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z771,Z1754,Z2511,Z3469⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3913,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z995 u28 28) u148 148),Z2029,(R u101 Z2734 101)⟩,⟨⟨(R u7 Z344 7),Z3992,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1182,(R u60 Z2242 60),(R (R (R u57 Z2929 57) u58 58) u185 185)⟩,⟨⟨Z609,Z4104,Z609,Z609⟩,(R u96 Z1580 96),Z2385,Z3231⟩,⟨(R u96 Z804 96),Z1831,(R (R Z2567 u58 58) u178 178),Z3525⟩⟩,⟨⟨⟨Z161,Z3930,Z161,Z161⟩,Z1041,(R u121 Z2106 121),(R u56 Z2769 56)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z4012,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R u57 Z1253 57),(R Z2299 u173 173),(R u57 Z3010 57)⟩,⟨⟨(R (R Z678 u10 10) u142 142),Z4122,(R (R Z678 u10 10) u142 142),(R (R Z678 u10 10) u142 142)⟩,(R u96 Z1642 96),Z2430,(R u96 Z3294 96)⟩,⟨Z868,(R u37 Z1873 37),Z2627,Z3641⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3952,(R Z269 u5 5),(R Z269 u5 5)⟩,Z1091,(R Z2191 u171 171),(R Z2805 u120 120)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),Z4051,(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R Z1390 u92 92),Z2336,(R u57 Z3118 57)⟩,⟨⟨(R Z728 u143 143),Z4146,(R Z728 u143 143),(R Z728 u143 143)⟩,Z1712,Z2475,Z3372⟩,⟨Z903,(R u37 Z1906 37),(R u56 Z2654 56),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3896,(R u65 Z32 65),(R u65 Z32 65)⟩,Z961,(R u37 (R u7 Z1971 7) 37),(R (R Z2698 u120 120) u124 124)⟩,⟨⟨(R u71 Z328 71),Z3978,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u7 Z1148 7),Z2230,(R (R (R u56 Z2884 56) u64 64) u184 184)⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u140 140),Z4088,(R (R (R Z570 u10 10) u28 28) u140 140),(R (R (R Z570 u10 10) u28 28) u140 140)⟩,(R Z1498 u94 94),Z2368,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩,⟨(R Z782 u32 32),Z1761,(R u121 Z2525 121),Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3918,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1017 u92 92),Z2048,Z2753⟩,⟨⟨(R u71 Z365 71),Z3998,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1194,Z2253,(R u121 Z2938 121)⟩,⟨⟨Z628,Z4108,Z628,Z628⟩,(R u96 Z1584 96),Z2394,(R (R Z3235 u64 64) u191 191)⟩,⟨(R u1 Z817 1),(R Z1844 u164 164),(R Z2589 u122 122),Z3601⟩⟩,⟨⟨⟨Z180,Z3938,Z180,Z180⟩,Z1051,Z2122,Z2778⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R Z4036 u27 27),(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,(R u121 (R u90 Z1270 90) 121),(R u101 Z2311 101),(R u121 Z3037 121)⟩,⟨⟨(R u74 Z691 74),Z4130,(R u74 Z691 74),(R u74 Z691 74)⟩,(R u96 (R Z1656 u94 94) 96),Z2437,Z3317⟩,⟨Z880,(R u37 (R Z1888 u5 5) 37),Z2642,Z3651⟩⟩,⟨⟨⟨Z290,Z3958,Z290,Z290⟩,(R Z1099 u150 150),Z2197,(R u56 Z2810 56)⟩,⟨⟨Z497,Z4055,Z497,Z497⟩,Z1447,Z2342,(R u121 Z3136 121)⟩,⟨⟨(R u71 Z740 71),Z4152,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1727,Z2483,Z3384⟩,⟨(R u90 Z907 90),(R u37 Z1910 37),(R u60 (R u56 Z2658 56) 60),Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3900,(R u1 Z39 1),(R u1 Z39 1)⟩,Z969,(R u101 (R u71 Z1997 71) 101),(R u37 Z2706 37)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3983,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R u71 Z1163 71),Z2234,(R u57 Z2921 57)⟩,⟨⟨(R u74 Z574 74),Z4092,(R u74 Z574 74),(R u74 Z574 74)⟩,Z1520,Z2372,(R Z3205 u122 122)⟩,⟨(R u96 Z794 96),Z1788,Z2547,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3922,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1022 u92 92),Z2064,Z2758⟩,⟨⟨(R u71 Z369 71),Z4004,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1203 u32 32),Z2260,(R u121 Z2942 121)⟩,⟨⟨(R Z646 u69 69),Z4114,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u96 Z1589 96),Z2408,Z3251⟩,⟨(R u65 Z840 65),Z1855,Z2594,Z3610⟩⟩,⟨⟨⟨Z186,(R Z3943 u27 27),Z186,Z186⟩,Z1060,(R (R (R Z2142 u10 10) u58 58) u170 170),Z2796⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R Z4040 u27 27),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u121 Z1277 121),(R u101 Z2320 101),(R u121 Z3041 121)⟩,⟨⟨(R u7 Z710 7),Z4134,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u37 (R u1 Z1666 1) 37),(R (R Z2456 u64 64) u176 176),Z3322⟩,⟨Z891,(R u101 Z1892 101),Z2646,Z3666⟩⟩,⟨⟨⟨(R u7 Z305 7),(R Z3963 u27 27),(R u7 Z305 7),(R u7 Z305 7)⟩,(R Z1123 u94 94),Z2217,Z2817⟩,⟨⟨Z525,Z4059,Z525,Z525⟩,Z1452,Z2346,(R u121 Z3143 121)⟩,⟨⟨(R u71 Z748 71),Z4160,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1734,Z2487,Z3390⟩,⟨Z917,(R u101 Z1932 101),(R u60 Z2662 60),Z3767⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2446916 ok2446916)
