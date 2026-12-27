import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2296213 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 94568200896536) (lf 286725) (lf 286725)) (lf 53328528777241) (lf 1441187618913386528) (lf 203416228479026)) (node (node (lf 42334217805837) (lf 12080242740) (lf 42334217805837) (lf 42334217805837)) (lf 810742502202318980) (lf 1695823) (lf 3227927)) (node (node (lf 29138736029701) (lf 2031695) (lf 29138736029701) (lf 29138736029701)) (lf 6936768500368374268044) (lf 123709622493337) (lf 3375425)) (node (lf 119307280507029) (lf 1387141674136125476) (lf 7315431461) (lf 3539303))) (node (node (node (lf 2483101701) (lf 94568469331996) (lf 2483101701) (lf 2483101701)) (lf 123705863938201) (lf 1630403) (lf 25636626542)) (node (node (lf 9961593105864873607174) (lf 123157516910646) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 127005875314855) (lf 663569) (lf 3440925)) (node (node (lf 99516339658901) (lf 16644882534) (lf 99516339658901) (lf 99516339658901)) (lf 16040468655) (lf 53332555767837) (lf 3162443)) (node (lf 10404224882845128286226) (lf 105015642742935) (lf 1071984270166769830) (lf 3252619))) (node (node (node (lf 1105927) (lf 98967321215016) (lf 1105927) (lf 1105927)) (lf 6644129827) (lf 963883583311200390) (lf 3293443)) (node (node (lf 5435957257) (lf 13087801408) (lf 5435957257) (lf 5435957257)) (lf 97318121824421) (lf 1531270608053633044) (lf 3522857)) (node (lf 17044108140563) (lf 3288703017) (lf 69825498701915) (lf 3424599)) (node (lf 85837127663781805736230924) (lf 33539064504365) (lf 893035) (lf 11274616839))) (node (node (node (lf 2751602697) (lf 11543199788) (lf 2751602697) (lf 2751602697)) (lf 2751766533) (lf 7315529805) (lf 3211535)) (node (node (lf 1812127763) (lf 15033172035) (lf 1812127763) (lf 1812127763)) (lf 96218878664867) (lf 1540282755446358038) (lf 3359031)) (node (lf 100615985488019) (lf 797232803100295312) (lf 1585320401457348640) (lf 3440993)) (node (lf 12819112095) (lf 103915996946589) (lf 69826438324327) (lf 1105999)))) (node (node (node (node (lf 1204357) (lf 105563317338136) (lf 1204357) (lf 1204357)) (lf 35736342700049) (lf 869299194305052832) (lf 17181909208)) (node (node (lf 95118293082253) (lf 123157382692916) (lf 95118293082253) (lf 95118293082253)) (lf 30239724216359) (lf 909391) (lf 3375385)) (node (node (lf 46731190509573) (lf 117661971955796) (lf 46731190509573) (lf 46731190509573)) (lf 8707709976289488437388) (lf 1008925627905638552) (lf 3506497)) (node (lf 88520954912905) (lf 1387141674136010772) (lf 1603340847549022244) (lf 3375473))) (node (node (node (lf 2483200005) (lf 105563585773596) (lf 2483200005) (lf 2483200005)) (lf 123708011454617) (lf 696389) (lf 17249018081)) (node (node (lf 1695889) (lf 12885426234) (lf 1695889) (lf 1695889)) (lf 8486285992611741450374) (lf 5839167571) (lf 3178785)) (node (lf 117110136316053) (lf 12819226791) (lf 12839352759550854397980) (lf 3293515)) (node (lf 1286173) (lf 12282282134) (lf 136904835915945) (lf 3416479))) (node (node (node (lf 581639) (lf 11274838056) (lf 581639) (lf 581639)) (lf 93469629776035) (lf 5436399625) (lf 3416479)) (node (node (lf 9731940489) (lf 117660629778496) (lf 9731940489) (lf 9731940489)) (lf 128104447402121) (lf 119311307415701) (lf 3326251)) (node (lf 47830836387863) (lf 35737416572945) (lf 69825364451415) (lf 3359067)) (node (lf 8117414157133615939732) (lf 35738221977629) (lf 892973) (lf 12080021511))) (node (node (node (lf 92918464454789) (lf 13892943916) (lf 92918464454789) (lf 92918464454789)) (lf 88253503491431971867082756) (lf 7315628109) (lf 3326223)) (node (node (lf 10403111059) (lf 2031683) (lf 10403111059) (lf 10403111059)) (lf 26941055131685) (lf 122060287959238) (lf 3506487)) (node (lf 7895918115861830975622) (lf 3959857203) (lf 9445746397716005191888) (lf 3539297)) (node (lf 14966579355) (lf 106115691372719) (lf 7449976881) (lf 14362001415)))) (node (node (node (node (lf 1335431) (lf 13892780056) (lf 1335431) (lf 1335431)) (lf 87045020344130017658339344) (lf 1153027620231053472) (lf 2105565)) (node (node (lf 112710479093893) (lf 12214288438) (lf 112710479093893) (lf 112710479093893)) (lf 56628540137507) (lf 1958095) (lf 3490073)) (node (node (lf 83418980732527781374738436) (lf 14228111444) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7449485359) (lf 6241869851) (lf 3227975)) (node (lf 972861642219094152) (lf 12617949332) (lf 1612349146651181126) (lf 3482023))) (node (node (node (lf 13221568645) (lf 13892812828) (lf 13221568645) (lf 13221568645)) (lf 8265006124671624773776) (lf 46734412128261) (lf 141303889002688)) (node (node (lf 1695903) (lf 1695802) (lf 1695903) (lf 1695903)) (lf 22542605918217) (lf 5839151123) (lf 3227943)) (node (lf 117110136283269) (lf 1450033) (lf 15101304989) (lf 3375445)) (node (lf 51129237069845) (lf 1414163272303001626) (lf 7449976939) (lf 3441023))) (node (node (node (lf 1630343) (lf 116559507521576) (lf 1630343) (lf 1630343)) (lf 2751766563) (lf 180325276237832) (lf 3514795)) (node (node (lf 14026940553) (lf 12885934144) (lf 14026940553) (lf 14026940553)) (lf 1044928033423917192) (lf 118761551593620) (lf 3359023)) (node (lf 84022336846697872777953286) (lf 91880723694654925561987088) (lf 123160269275294) (lf 3211615)) (node (lf 2214846491) (lf 11658617006051033448476) (lf 15906472108) (lf 475143))) (node (node (node (lf 756683911430455428) (lf 126455380754476) (lf 756683911430455428) (lf 756683911430455428)) (lf 99517413531813) (lf 14832771277) (lf 3457297)) (node (node (lf 29138736029715) (lf 14227767375) (lf 29138736029715) (lf 29138736029715)) (lf 33538393350181) (lf 122060220711062) (lf 3440955)) (node (lf 18143619768329) (lf 3691405347) (lf 9445746396616225063072) (lf 3457381)) (node (lf 1318945) (lf 105565935485086) (lf 202317522370608) (lf 15435874311)))) (node (node (node (node (lf 873787397950718084) (lf 126454038577176) (lf 873787397950718084) (lf 873787397950718084)) (lf 106113677910169) (lf 581699) (lf 17248788669)) (node (node (lf 918828892453707908) (lf 12214460470) (lf 918828892453707908) (lf 918828892453707908)) (lf 100616656707747) (lf 6510223437) (lf 3277083)) (node (node (lf 99516339626131) (lf 14362329174) (lf 99516339626131) (lf 99516339626131)) (lf 11142328842871013457958) (lf 53332555817045) (lf 3424585)) (node (lf 32437673631771) (lf 170427993702438) (lf 13208364209366475784230) (lf 3391859))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (lf 2885984291) (lf 112163408068740) (lf 3227907)) (node (node (lf 1140957193) (lf 15435874362) (lf 1140957193) (lf 1140957193)) (lf 10920688686960707141640) (lf 46734814781461) (lf 3408169)) (node (lf 7822230218758660702340) (lf 3288719401) (lf 14832738461) (lf 3490133)) (node (lf 51131384602653) (lf 1548349) (lf 7449960491) (lf 10200743943))) (node (node (node (lf 1677795333) (lf 16644374568) (lf 1677795333) (lf 1677795333)) (lf 24741763391493) (lf 1679555) (lf 3227913)) (node (node (lf 7674638256168252833928) (lf 14227767363) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 32438747504683) (lf 52232641470487) (lf 3424565)) (node (lf 118207768879251) (lf 106114751766697) (lf 53332690051105) (lf 3318163)) (node (lf 6375596059) (lf 12953559221) (lf 7449960495) (lf 1597447))) (node (node (node (lf 42334217707533) (lf 12080070708) (lf 42334217707533) (lf 42334217707533)) (lf 810742502202319010) (lf 15906611405) (lf 3490067)) (node (node (lf 46732801122323) (lf 15033172047) (lf 46732801122323) (lf 46732801122323)) (lf 90673421238059478307602444) (lf 136904298930391) (lf 3244349)) (node (lf 1261025489527685128) (lf 1482805) (lf 7181492323) (lf 3408231)) (node (lf 53328528793625) (lf 175926223011888) (lf 202317387923504) (lf 1032199))))) (node (node (node (node (node (lf 286739) (lf 98966247473176) (lf 286739) (lf 286739)) (lf 35736342732817) (lf 106115691421873) (lf 141303956185305)) (node (node (lf 9887652997286160605188) (lf 13893009460) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 1368103) (lf 663631) (lf 3277079)) (node (node (lf 46730922074117) (lf 2031823) (lf 46730922074117) (lf 46730922074117)) (lf 8707709976289488486564) (lf 136903762026649) (lf 3408193)) (node (lf 88520954929289) (lf 1387141674136125460) (lf 195720318304324) (lf 3359083))) (node (node (node (lf 1409392645) (lf 98966515908636) (lf 1409392645) (lf 1409392645)) (lf 106113677893777) (lf 1613893) (lf 25636626526)) (node (node (lf 1187975) (lf 126456051843126) (lf 1187975) (lf 1187975)) (lf 127005875298467) (lf 6510223377) (lf 3490077)) (node (node (lf 117108525703317) (lf 15436071014) (lf 117108525703317) (lf 117108525703317)) (lf 11745452199) (lf 53332555702301) (lf 3195211)) (node (lf 10404368998033204142098) (lf 104465886920854) (lf 127558852591782) (lf 3449251))) (node (node (node (lf 73735) (lf 100066832859176) (lf 73735) (lf 73735)) (lf 11208532131) (lf 1035941177349128326) (lf 3318163)) (node (node (lf 3288604689) (lf 12885549120) (lf 3288604689) (lf 3288604689)) (lf 92919941079177) (lf 12544200348022960848916) (lf 3195179)) (node (lf 30238247673875) (lf 35737416605713) (lf 69825498701911) (lf 3473751)) (node (lf 121506840682637) (lf 33539064504349) (lf 7315742765) (lf 11275395112))) (node (node (node (lf 2751668233) (lf 105564659515436) (lf 2751668233) (lf 2751668233)) (lf 3557138469) (lf 5436448781) (lf 3244303)) (node (node (lf 82814444134824463330082835) (lf 15033983072) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11678351531) (lf 1540278906820018198) (lf 3408183)) (node (lf 118209782145171) (lf 864788446912544912) (lf 1585320401457250336) (lf 3473761)) (node (lf 14966595743) (lf 12685058221) (lf 69826438291503) (lf 1695879)))) (node (node (node (node (lf 1335429) (lf 10201096216) (lf 1335429) (lf 1335429)) (lf 53328528744465) (lf 1153027620231151792) (lf 16712007896)) (node (node (lf 112710479126669) (lf 126455917625396) (lf 112710479126669) (lf 112710479126669)) (lf 56628003282983) (lf 1712335) (lf 3408153)) (node (node (lf 46732801187861) (lf 123159530176596) (lf 46732801187861) (lf 46732801187861)) (lf 1433647) (lf 1117015867454570648) (lf 3522881)) (node (lf 119307817394325) (lf 103915996881045) (lf 195720318058532) (lf 3408241))) (node (node (node (lf 78582687194285503361908741) (lf 10469531676) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 123708011454609) (lf 5704818693) (lf 17249018049)) (node (node (lf 1302663) (lf 548922) (lf 1302663) (lf 1302663)) (lf 8486322024707295297670) (lf 6107603027) (lf 3277089)) (node (lf 99516339626117) (lf 16040452263) (lf 15101305045) (lf 3342667)) (node (lf 18143888236565) (lf 104465886920854) (lf 16644907238) (lf 3359103))) (node (node (node (lf 1122439) (lf 13087604776) (lf 1122439) (lf 1122439)) (lf 1351717) (lf 5436383241) (lf 3424517)) (node (node (lf 10805715085) (lf 123158187999296) (lf 10805715085) (lf 10805715085)) (lf 128104984289445) (lf 120960776315076) (lf 3391789)) (node (lf 47832447000599) (lf 4362477609) (lf 69825364418591) (lf 3178845)) (node (lf 8117414157133615939724) (lf 35738221912093) (lf 7315497005) (lf 12080701492))) (node (node (node (lf 92919001325701) (lf 116559775957036) (lf 92919001325701) (lf 92919001325701)) (lf 95119098552483) (lf 7315496973) (lf 3375377)) (node (node (lf 84672462880915) (lf 2031811) (lf 84672462880915) (lf 84672462880915)) (lf 59926672416811) (lf 999917878962077846) (lf 3522871)) (node (lf 1253401) (lf 3557187619) (lf 9445746397716005191840) (lf 3375461)) (node (lf 12819095703) (lf 106115691372703) (lf 7449747505) (lf 14362402902)))) (node (node (node (node (lf 1335443) (lf 116558433779736) (lf 1335443) (lf 1335443)) (lf 87046200935750735069642768) (lf 1153027620096835744) (lf 2105533)) (node (node (lf 112711552966797) (lf 105565330604086) (lf 112711552966797) (lf 112711552966797)) (lf 56628540203047) (lf 1712209) (lf 3522841)) (node (node (lf 86321931657363) (lf 123159664394326) (lf 86321931657363) (lf 86321931657363)) (lf 3154468903) (lf 6376087579) (lf 3342663)) (node (lf 972865490711134344) (lf 12148048020) (lf 1612349146651181094) (lf 3506545))) (node (node (node (lf 10000375941) (lf 116558702215196) (lf 10000375941) (lf 10000375941)) (lf 8265006124671624741008) (lf 5704818693) (lf 3162371)) (node (node (lf 1695919) (lf 14227767354) (lf 1695919) (lf 1695919)) (lf 26940786663433) (lf 1744981) (lf 3260711)) (node (lf 6641530511650192507012) (lf 35737416622125) (lf 14832804045) (lf 3391829)) (node (lf 18143888187405) (lf 1414163272302936090) (lf 7315742819) (lf 3473791))) (node (node (node (lf 1122313) (lf 117659019165736) (lf 1122313) (lf 1122313)) (lf 3020202019) (lf 180325276221448) (lf 3522821)) (node (node (lf 11879587985) (lf 1695811) (lf 11879587985) (lf 11879587985)) (lf 1044931881915957384) (lf 120960574849172) (lf 3178801)) (node (lf 84023517438318590189256710) (lf 97318524526761) (lf 122609909481630) (lf 3244383)) (node (lf 2214846487) (lf 11658630518499183001628) (lf 1957999) (lf 1105978))) (node (node (node (lf 1155085) (lf 16644407340) (lf 1155085) (lf 1155085)) (lf 95119098552453) (lf 15906513101) (lf 3490065)) (node (node (lf 46730922074131) (lf 14228774996) (lf 46730922074131) (lf 46730922074131)) (lf 59926403915789) (lf 123709622509781) (lf 3506491)) (node (lf 10330320810210796666888) (lf 3691405331) (lf 843875) (lf 3506533)) (node (lf 35736342749213) (lf 105015575691422) (lf 1657385143260282928) (lf 15436144742)))) (node (node (node (node (lf 1089541) (lf 16644243480) (lf 1089541) (lf 1089541)) (lf 123708011454623) (lf 680003) (lf 15906611389)) (node (node (lf 253969) (lf 13893025846) (lf 253969) (lf 253969)) (lf 127004935774371) (lf 53331750395921) (lf 3326235)) (node (node (lf 117108525670547) (lf 126458870415456) (lf 117108525670547) (lf 117108525670547)) (lf 11879702699) (lf 53332555816989) (lf 3457353)) (node (lf 32437539397651) (lf 170427993702422) (lf 128108608413863) (lf 3424627))) (node (node (node (lf 13221666949) (lf 16644276252) (lf 13221666949) (lf 13221666949)) (lf 6644080675) (lf 1630279) (lf 3252619)) (node (node (lf 5435957261) (lf 2031674) (lf 5435957261) (lf 5435957261)) (lf 1333088032240467976) (lf 51132995510293) (lf 3424553)) (node (lf 7822230220957683957892) (lf 4362477615) (lf 1008927826794610844) (lf 3539285)) (node (lf 51129237020685) (lf 35738222026805) (lf 7181459499) (lf 10201653272))) (node (node (node (lf 2751537157) (lf 11275321384) (lf 2751537157) (lf 2751537157)) (lf 3020234789) (lf 13826097346) (lf 3178765)) (node (node (lf 1204243) (lf 14228676692) (lf 1204243) (lf 1204243)) (lf 32438613270563) (lf 47834326425623) (lf 3473717)) (node (lf 100615985504407) (lf 97318390276241) (lf 53332689952801) (lf 3342687)) (node (lf 6375596055) (lf 106115557073053) (lf 8523735143) (lf 1105987))) (node (node (node (lf 24740957888517) (lf 105565196386356) (lf 24740957888517) (lf 24740957888517)) (lf 774711505958748292) (lf 14832738445) (lf 3178773)) (node (node (lf 15944596496389) (lf 15034081376) (lf 15944596496389) (lf 15944596496389)) (lf 97318390243469) (lf 123709622509721) (lf 3277117)) (node (lf 1261025489527668744) (lf 33538661834789) (lf 6913024035) (lf 3424615)) (node (lf 53330676293663) (lf 175926223011872) (lf 811091) (lf 1106046))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 100065759117336) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 53328528777233) (lf 141300197744817) (lf 140754200363224)) (node (node (lf 9887797112474236461060) (lf 116560312827956) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 30239321546787) (lf 647239) (lf 3293463)) (node (node (lf 46732801155093) (lf 1032271) (lf 46732801155093) (lf 46732801155093)) (lf 8707709976289488486540) (lf 136904298930329) (lf 3440961)) (node (lf 119307817394327) (lf 1387137825643986964) (lf 195720318304292) (lf 3457387))) (node (node (node (lf 2483134469) (lf 100066027552796) (lf 2483134469) (lf 2483134469)) (lf 123708011454621) (lf 5704884293) (lf 210015244632158)) (node (node (lf 1302673) (lf 16644489270) (lf 1302673) (lf 1302673)) (lf 127005875364007) (lf 123159329751244) (lf 3522845)) (node (node (lf 99516071190661) (lf 2031742) (lf 99516071190661) (lf 99516071190661)) (lf 12819226795) (lf 51132995575837) (lf 3244363)) (node (lf 87421711769747) (lf 12752183462) (lf 1071984270166769830) (lf 3187075))) (node (node (node (lf 188423) (lf 11274764328) (lf 188423) (lf 188423)) (lf 11476967587) (lf 5436399685) (lf 3326211)) (node (node (lf 5436219409) (lf 13893107776) (lf 5436219409) (lf 5436219409)) (lf 128104447402149) (lf 1531274456545656852) (lf 3260715)) (node (lf 47830433718291) (lf 4362477613) (lf 53332690001951) (lf 3490135)) (node (lf 6936696433977169445004) (lf 33539064438813) (lf 7315742765) (lf 11543085063))) (node (node (node (lf 79790579942186610048679940) (lf 13087637548) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 3020201989) (lf 6241755205) (lf 3260687)) (node (node (lf 10134659219) (lf 15435874371) (lf 10134659219) (lf 10134659219)) (lf 11678343330) (lf 1540282755446259734) (lf 3424567)) (node (lf 118209782210711) (lf 864788446912512144) (lf 1585320401323032608) (lf 3490145)) (node (lf 10671579287) (lf 12685058205) (lf 16040706222) (lf 14227767303)))) (node (node (node (node (lf 1597573) (lf 13087473688) (lf 1597573) (lf 1597573)) (lf 53330676293657) (lf 1153027620231151776) (lf 140754200363224)) (node (node (lf 112711552868493) (lf 16644472884) (lf 112711552868493) (lf 112711552868493)) (lf 56628540153895) (lf 1695943) (lf 3424537)) (node (node (lf 46732801122309) (lf 126458065109076) (lf 46732801122309) (lf 46732801122309)) (lf 3288719403) (lf 1117015867454554264) (lf 3547567)) (node (lf 720660063086346376) (lf 103366241058964) (lf 1892455) (lf 3441009))) (node (node (node (lf 10000343173) (lf 13087506460) (lf 10000343173) (lf 10000343173)) (lf 7084274890716363292816) (lf 565253) (lf 17248821441)) (node (node (lf 1433735) (lf 1597498) (lf 1433735) (lf 1433735)) (lf 1384489) (lf 5704933395) (lf 3309861)) (node (lf 117108525670533) (lf 16040583343) (lf 123709890928797) (lf 3440973)) (node (lf 18143888236557) (lf 104465886920854) (lf 15638249640) (lf 3383707))) (node (node (node (lf 1237127) (lf 11274936360) (lf 1237127) (lf 1237127)) (lf 24741763391523) (lf 180325276237892) (lf 3449251)) (node (node (lf 11879456909) (lf 126456722931776) (lf 11879456909) (lf 11879456909)) (lf 792726454291169416) (lf 990910679573102740) (lf 3457325)) (node (lf 47832446984211) (lf 3288670225) (lf 105784551419033653416149022) (lf 3195229)) (node (lf 8117414155484147122316) (lf 33538661785629) (lf 7315497005) (lf 12214255623))) (node (node (node (lf 92919001391241) (lf 117659287601196) (lf 92919001391241) (lf 92919001391241)) (lf 99517145063587) (lf 100344827939109294114897932) (lf 3408145)) (node (node (lf 1220629) (lf 1032259) (lf 1220629) (lf 1220629)) (lf 24741897609229) (lf 122060287959190) (lf 3359035)) (node (lf 18143619768341) (lf 3557187603) (lf 9445746397716005126304) (lf 3391845)) (node (lf 14966579351) (lf 105565935550638) (lf 7315529777) (lf 15033171975)))) (node (node (node (node (lf 1597587) (lf 117657945423896) (lf 1597587) (lf 1597587)) (lf 88521357631641) (lf 1597507) (lf 1941725)) (node (node (lf 918820095555379332) (lf 12214362166) (lf 918820095555379332) (lf 918820095555379332)) (lf 88859811084653856798556166) (lf 6510223437) (lf 3195163)) (node (node (lf 99516071190675) (lf 126458199326806) (lf 99516071190675) (lf 99516071190675)) (lf 7449468971) (lf 12765570287955625000986) (lf 3375433)) (node (lf 972865490711117960) (lf 103366241058964) (lf 1612345298024710182) (lf 3539313))) (node (node (node (lf 11074117765) (lf 117658213859356) (lf 11074117765) (lf 11074117765)) (lf 1335331) (lf 117111747289221) (lf 3187075)) (node (node (lf 927837191354318982) (lf 14362001466) (lf 927837191354318982) (lf 927837191354318982)) (lf 10920688686960707141640) (lf 51132995625029) (lf 3309863)) (node (lf 7822122132367603810436) (lf 3288719405) (lf 121510330736797) (lf 3424597)) (node (lf 33537319477269) (lf 11584825526706189451290) (lf 7315742763) (lf 3506559))) (node (node (node (lf 1140924421) (lf 123156577386536) (lf 1140924421) (lf 1140924421)) (lf 3557072931) (lf 12175328519692063703106) (lf 3547567)) (node (node (lf 14027071633) (lf 1597519) (lf 14027071633) (lf 14027071633)) (lf 1044931881915941000) (lf 990910679573102740) (lf 3375413)) (node (lf 84023517546408279781031942) (lf 106114751783085) (lf 1843297) (lf 3277151)) (node (lf 6375612447) (lf 106115557138605) (lf 7449960551) (lf 12885426183))) (node (node (node (lf 24740152582149) (lf 11543756844) (lf 24740152582149) (lf 24740152582149)) (lf 99517145063557) (lf 15906480325) (lf 3522833)) (node (node (lf 29139004465171) (lf 14362001487) (lf 29139004465171) (lf 29139004465171)) (lf 90673421238059478307651620) (lf 136903762043093) (lf 3522875)) (node (lf 1261025489527685140) (lf 3959840803) (lf 876643) (lf 3539301)) (node (lf 53328528793629) (lf 1581121) (lf 1657385143260282928) (lf 2031623)))) (node (node (node (node (lf 872488965) (lf 10201579544) (lf 872488965) (lf 872488965)) (lf 88521223381137) (lf 811075) (lf 140753327849660)) (node (node (lf 385041) (lf 116560447045686) (lf 385041) (lf 385041)) (lf 100617059377319) (lf 794705) (lf 3375389)) (node (node (lf 117110136283283) (lf 16644833376) (lf 117110136283283) (lf 117110136283283)) (lf 11879702695) (lf 51133398294557) (lf 3490121)) (node (lf 50031738724379) (lf 1396146124410372118) (lf 130857454854342) (lf 3473779))) (node (node (node (lf 13221798021) (lf 10470015004) (lf 13221798021) (lf 13221798021)) (lf 2886000675) (lf 6912925767) (lf 3260675)) (node (node (lf 2214731785) (lf 1032250) (lf 2214731785) (lf 2214731785)) (lf 1333091880732508168) (lf 1531274456545771588) (lf 3457321)) (node (lf 7822230220957885309060) (lf 35737416605737) (lf 1826911) (lf 3359063)) (node (lf 51131384569877) (lf 35738222026797) (lf 13355938164705535475754) (lf 10469212167))) (node (node (node (lf 22541666230281) (lf 98967589650476) (lf 22541666230281) (lf 22541666230281)) (lf 29139809902597) (lf 1679437) (lf 3195149)) (node (node (lf 1543675923) (lf 14362001475) (lf 1543675923) (lf 1543675923)) (lf 58827831877675) (lf 52232641372183) (lf 3506485)) (node (lf 118208171548823) (lf 106114751766673) (lf 53332555735073) (lf 3375457)) (node (lf 10551960966121102983190) (lf 12953559213) (lf 7449927727) (lf 1597575))) (node (node (node (lf 42333143932933) (lf 12080144436) (lf 42333143932933) (lf 42333143932933)) (lf 810740302977712260) (lf 15906480269) (lf 3277077)) (node (node (lf 29139004497941) (lf 15435874383) (lf 29139004497941) (lf 29139004497941)) (lf 130304007577765) (lf 136903762043033) (lf 3326269)) (node (lf 88520954929301) (lf 33538661720085) (lf 7315677221) (lf 3457383)) (node (lf 18143888220177) (lf 1441187618913386528) (lf 811059) (lf 85772107743256))))) (node (node (node (node (node (lf 1106053) (lf 10201022488) (lf 1106053) (lf 1106053)) (lf 53330676293661) (lf 141300197630113) (lf 17181909224)) (node (node (lf 95117487743109) (lf 117659824472116) (lf 95117487743109) (lf 95117487743109)) (lf 56627600613411) (lf 778319) (lf 3326231)) (node (node (lf 29139004465157) (lf 1695870) (lf 29139004465157) (lf 29139004465157)) (lf 8707709974640019669132) (lf 1117015867454570708) (lf 3473729)) (node (lf 119307280507017) (lf 11363464594523139899412) (lf 195719646969892) (lf 3285391))) (node (node (node (lf 4630618117) (lf 10469457948) (lf 4630618117) (lf 4630618117)) (lf 106113677861009) (lf 630853) (lf 210015244632158)) (node (node (lf 1433745) (lf 12214845494) (lf 1433745) (lf 1433745)) (lf 6715398561535624495238) (lf 114912791199888) (lf 3522847)) (node (lf 117108257235077) (lf 16040452267) (lf 12839366271999406669852) (lf 3260747)) (node (lf 10604470418) (lf 12752183446) (lf 130857387475110) (lf 3219847))) (node (node (node (lf 319495) (lf 105564391079976) (lf 319495) (lf 319495)) (lf 11476983971) (lf 4765294601) (lf 3350935)) (node (node (lf 82209907429036952849055752) (lf 116561118134336) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 97318121824393) (lf 121510599237781) (lf 3309867)) (node (lf 30238650343447) (lf 3288702993) (lf 69825498701855) (lf 3539287)) (node (lf 8117288054694580748428) (lf 35738221977645) (lf 893005) (lf 11543830572))) (node (node (node (lf 84122371432581) (lf 11543371820) (lf 84122371432581) (lf 84122371432581)) (lf 3557072901) (lf 5167947789) (lf 3293455)) (node (node (lf 10403094675) (lf 15436636262) (lf 10403094675) (lf 10403094675)) (lf 1417261) (lf 119311441649815) (lf 3473719)) (node (lf 6715326495144419672198) (lf 3691421747) (lf 123709890961569) (lf 3514795)) (node (lf 12819095707) (lf 12684992669) (lf 7449976913) (lf 14228185172)))) (node (node (node (node (lf 1204359) (lf 10201194520) (lf 1204359) (lf 1204359)) (lf 53330676293649) (lf 9445602264933595480224) (lf 2105581)) (node (node (lf 95118293049477) (lf 12080627764) (lf 95118293049477) (lf 95118293049477)) (lf 30239724199971) (lf 1827023) (lf 3473689)) (node (node (lf 83417800140907063963435012) (lf 16644735060) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288719399) (lf 6376104027) (lf 3211591)) (node (lf 972865490711134356) (lf 12617949348) (lf 61029808136231) (lf 3457393))) (node (node (node (lf 11074084997) (lf 10469629980) (lf 11074084997) (lf 11074084997)) (lf 8264866511433774596240) (lf 5704884293) (lf 141303956119745)) (node (node (lf 1433759) (lf 647226) (lf 1433759) (lf 1433759)) (lf 26940786663461) (lf 6107619411) (lf 3211559)) (node (lf 117110136348821) (lf 8781505959783715651750) (lf 15101305037) (lf 3490125)) (node (lf 51129505521691) (lf 1414163272303001642) (lf 16644907176) (lf 3408255))) (node (node (node (lf 1368199) (lf 13892911144) (lf 1368199) (lf 1368199)) (lf 29139809902627) (lf 180324605132808) (lf 3482023)) (node (node (lf 10805715081) (lf 16644571200) (lf 10805715081) (lf 10805715081)) (lf 1044931881915957412) (lf 120960776315028) (lf 3522861)) (node (lf 47832447049751) (lf 4362477585) (lf 105785658223678075989245982) (lf 3277149)) (node (lf 8117414157133615890572) (lf 11658630518499585654812) (lf 15906480301) (lf 12214919222))) (node (node (node (lf 684626317392527492) (lf 123156845821996) (lf 684626317392527492) (lf 684626317392527492)) (lf 99517413499043) (lf 14027432133) (lf 3440913)) (node (node (lf 15944596496403) (lf 1597566) (lf 15944596496403) (lf 15944596496403)) (lf 59926403964965) (lf 118761685827734) (lf 3391803)) (node (lf 13745439023113) (lf 3959873587) (lf 9445746397715736690848) (lf 3424613)) (node (lf 14966841503) (lf 105565935550622) (lf 202317522370640) (lf 15033491552)))) (node (node (node (node (lf 1597603) (lf 123155503644696) (lf 1597603) (lf 1597603)) (lf 106113677910173) (lf 565315) (lf 1941693)) (node (node (lf 918828891648401540) (lf 13087719478) (lf 918828891648401540) (lf 918828891648401540)) (lf 88859811120685952352403462) (lf 663629) (lf 3244315)) (node (node (lf 117108257235091) (lf 16644751446) (lf 117108257235091) (lf 117108257235091)) (lf 7449468967) (lf 1810525) (lf 3408201)) (node (lf 1269787) (lf 1499191) (lf 1612349146650951718) (lf 3359091))) (node (node (node (lf 13221601413) (lf 123155772080156) (lf 13221601413) (lf 13221601413)) (lf 2617548835) (lf 116561924366530) (lf 3195139)) (node (node (lf 1187857) (lf 15033172026) (lf 1187857) (lf 1187857)) (lf 1333091880732508196) (lf 51132995624981) (lf 3375401)) (node (lf 7822230220957885309074) (lf 35737416622121) (lf 14832803997) (lf 3473749)) (node (lf 51129505521685) (lf 1414162721943142426) (lf 7449960547) (lf 3539327))) (node (node (node (lf 22541666164741) (lf 126455112319016) (lf 22541666164741) (lf 22541666164741)) (lf 29140078370853) (lf 1695949) (lf 3383707)) (node (node (lf 14027202705) (lf 1695939) (lf 14027202705) (lf 14027202705)) (lf 1400875) (lf 1761367) (lf 3391797)) (node (lf 100615582834835) (lf 106114751783081) (lf 53332690051153) (lf 3293535)) (node (lf 2080595991) (lf 106115557138589) (lf 8523735147) (lf 12886007872))) (node (node (node (lf 24740957921293) (lf 100067638165556) (lf 24740957921293) (lf 24740957921293)) (lf 99517413499013) (lf 13758931085) (lf 3358995)) (node (node (lf 46731190509587) (lf 14362992726) (lf 46731190509587) (lf 46731190509587)) (lf 90673421238057828838834188) (lf 119311441764505) (lf 3195197)) (node (lf 1261021641035644936) (lf 3959840787) (lf 811043) (lf 3359079)) (node (lf 35736342749209) (lf 1441187618913386528) (lf 202317522141232) (lf 2031751)))) (node (node (node (node (lf 1409359877) (lf 92369446043676) (lf 1409359877) (lf 1409359877)) (lf 106113677893785) (lf 1614019) (lf 210015244632158)) (node (node (lf 385055) (lf 117659958689846) (lf 385055) (lf 385055)) (lf 127005338443943) (lf 6510223377) (lf 3391773)) (node (node (lf 86321931657349) (lf 15033417824) (lf 86321931657349) (lf 86321931657349)) (lf 12819243183) (lf 53332555767885) (lf 3539273)) (node (lf 50031738707987) (lf 170427993604118) (lf 130857454854310) (lf 3539315))) (node (node (node (lf 7231862348606289805445) (lf 94569274638376) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 6644097059) (lf 98531217821735768159698950) (lf 3285391)) (node (node (lf 3288473609) (lf 12885450816) (lf 3288473609) (lf 3288473609)) (lf 1333091880732491784) (lf 1531274456545771540) (lf 3506473)) (node (lf 1237015) (lf 26941055115281) (lf 53332690034775) (lf 3408215)) (node (lf 85837127663781805736280084) (lf 35738222026781) (lf 1941613) (lf 10470088732))) (node (node (node (lf 1677860873) (lf 100067101294636) (lf 1677860873) (lf 1677860873)) (lf 3557105701) (lf 6241787981) (lf 3162383)) (node (node (lf 1812111379) (lf 14362894422) (lf 1812111379) (lf 1812111379)) (lf 10994736874783114616866) (lf 1540282755446358086) (lf 3522869)) (node (lf 118209782161559) (lf 106114751733905) (lf 1585320401457348688) (lf 3408225)) (node (lf 10805829783) (lf 12953559197) (lf 8523735087) (lf 1695751))) (node (node (node (lf 42334217674757) (lf 13087703092) (lf 42334217674757) (lf 42334217674757)) (lf 810742502000967812) (lf 8707854109071898083468) (lf 3211543)) (node (node (lf 46731190542357) (lf 15436734566) (lf 46731190542357) (lf 46731190542357)) (lf 130303739076749) (lf 136904298930389) (lf 3350935)) (node (lf 84122774184073) (lf 11363464594523139899412) (lf 6644342821) (lf 3506535)) (node (lf 35736342732825) (lf 175926222913568) (lf 679987) (lf 92369177608216))))))
set_option maxRecDepth 524288 in
private def p2296213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17242c24b0590ea098c1b48b0387062c0636e86510e721b6c327877115ff10a44ff4afb917a23bc483845b111e24945778afa93ff27fc2c34afd924a22f4477890708b6223c577862b15e220f40858afb86d20e0c36e87670e72182457a891f15f313e448c8af78852281a57ac52115e710a42624af192660f7c30e4aef87762b14576c62b11a12bae309860695d308345704ae789fa1822572c20115c12b8e1a58a3e95c3018c0bd4adf8a0a182256ec6290802081c48f4adb87ba18ac30e4ad7917a0da4477890715ae116a56cc3e701260c1c18482d706620ed4200819703e2072a56bc60f0b9e2b144c0887495ab10ec214844c95a7241c214844d08762a9a565c3e715952b460b183a8959f04142604acd8116072a565c093039a0c1c0cb82d707692b261ef821f0c3a2b1e23e81ce8307060c1664ac5920e23bc1dc83c3078220f443a89331587173c30e4ac185320e92393c3bd07f118fe22a863f0e4d2afe0498308957b0a241cc42478646091c17241e583ca069a348c7670d212aee1d4813f02ea2ae61fb8ab792be1a3255ac5f7089a174c21d85a695670f041b48982956312742284aaf82be0ea24a5c94b0c392ab614683989557160c2c5857304c6097c43885a9107d2aa6053835d07e6104239ec045008e0e7233dc28d056d135629584ff09a90a06082838884f31eb439e400b84f2002c1404633844e0d7c2084111800a044431987a50cf52a9e2ce85a306561792552c15b01691eae3d587ad0da92a8e418882d08b51c860698321016918d631a872108a92a8625a8582953f176c54ec5430c492a6e1b483bb07012a662b98584952f1e9c31b4a95869e2a4e25185f88b6f16c42db8582952307a42a84a8f89521382546c44f01821132545c21501692a2608283830bfe1302543c5730b252a164ac83809507097c44647358f461cd2540c35914dd29fe19482d294fb176c2f747238e46115253dc12f14951a8e32886a294f3048453bc3e5072129d63248733098129ce44883c110bd29c643183c1115129be13582cc94db1c04535c6570dda0ec2534c68708aa191e323872a94cf150c3114a6582420e42531c6570f56188a530c3bb1089297e08c839094bb0f9452dc391071e046449f4a5991d61fdc1f2893694af0f1c1dd886094ab0eec41349d985a6090c16a477793b21dda529c29d016929464c784c0949f20ec526c123149714dc2674a49931e0e1a523c5870ee2193c36d8388948b0f8c1378394948709bc4f4469f8f521a7a520c9f1071128fe1c48a3d8dae19243818400947725cc2c54a398a42159251bc27113d128d6315860694670d9c1c24a318a0628be3158608945b08a4282819294570d9c1cc4a298ee21e4439b4a1f853a287a513c31f144b078405a4a238c52232a510c2990751287e1f483a2943b0d5c14e82d29437193c36d4a198a420704350864d0db21cd41c385ff09851a9632a86a48d9b1e443664a1786ae02d250ac78b14271ea43b64937926e2846136838e941f162c506c76d0c921e2c2fc468587b20e3a321c6430d09282e32687609413254430e4a0789521302502c6490ebe1592501c67f14031e9c34a46cb8f521b2a4ffc5fb098127f62b289cb93961cca4fdc115072125ce4b9876c93f31b6c4fbc64f0ee2161a4fac35904e20b324f9c517099527c64a1870293df19fc4f6c7a70d8527ae1ea838e93d30f8c1c748db91b600624f3c4a90c011dbe3d1876e915b22b43e980188d8b1a643c386c493cb21ec315888c8d671e1c35949a393460fe24f1c99507f9278630f89df93621d724eec9690d6d276e27a860893b31eb43c446e182ea1b843d6868893af028422a86610f4e1c8a4eac3a5075207ac0b449d38a5a133a4e8c52b099d273e38487658ece1d924e6c5030c15272e3d4875e939326c43c449c7823a0e424e2c613071d268e3108995932a1eaa385c70b1346188a3bdc7a30ef5270e09489c187b20e424dfc52b0a02133a375c6550dd526f61e489bb840e0fea4dcc521040e15824dbc619072126d60cb83b093671dac4d8c7ad0f5526be1a583fe935b0e3c1c8811d127d26ae3bd87a30f6126a60f280e902cd269e2a18560934b14f430f49a38caa1eda4d0c7b10dcb1e8c372499f8542168a4cec4e113371ec44ccc7a30e81265e10683fe932b1eb438046df8caa1b7a4c9c6d713231ea4345498f92ee1b724c6c117099d262e12582d493131e5c3004987825e0e524c2c7130cd3028432386689307095c1c0498184c60e024bfc247055525f6076839092f7097c1c04979841a0fea4bbc6510e7125d61848305048a0b924b9c7a90e0525c6281860892df1dac4b6c7ad0eed25ae38089698f5a1b824b3c0190552259607283a892c700244b0c01304f5257e3d1870492bb07040df807b033606644adc005014218dc3d386608c77001431cc63b0c71256636d89578f221dc24aac3670705254e32a870a92a314cc22d494f8e0625363d48732929714bc22d4949800a115431c87a10e49251e32686d8928b1b841cd49438f521b5a369c65f0f4a1b4a4a0c271071d24fe1368275003124f6459893b885212f249cc5fd073124de1c7839104ea24d608a8018926714e422d45dd852617742c94931829e1514497c4e10bfe0e6a496c4990a461592495c51b0a7e1582494c8bb10e60ef4493c34507f1) (ReplayFast.packedGroup 6 0x1324314891f0c56234445e88ef120e116c57784d908ee0794488843506d203b4309860f0ff60e0c36a86d70cae192437687030d2620740918117107a006456e8331068a0d2c43a885b04d60c22349c20d0e72100226cc8bd06d203b4264890711de0794488895108b61fec26589250c56140c27f860315de13d4468881d123e110448c820d093a2a9c1c189230daa1b5c2b984d88cab195434944c98992247c0f28911124a194627f860889932c7c0f289110ff623bc504885b093a132444789ad07720f641f188d110ea17241a2864f8bf21e3c327870707f913264928a0910b62c642d489230ae61274593881d120e23bc0f2891112a2116c45e8ac514b61e5c21184c9099e13d448c843d089a1c5c324865089931324304479791de241c0f28911124a282442d8b190b52248c2b988bd08b62b141b4849d164e207458f89510996134c27a80ed12320e0c36a86d709b3195c32487970d161d7c300817509b2158a330c6610141296e45e8369120e23bc0f2891112a2116c2df85cf08ea21d4269826301da2ca42c24a09924a2c9c40e8b1f120e23bc0f2891112a2116c45e87fb055a282430b85cf08ea21d426584d304b613d4076844114b6018c4688aeb111e2b1459a4aeb83ca244448387fb11de04740988019071e181c1218b0b0b592826593881d163e079448888ef120e22f450483b900c62cdc575888f07b20f8c4688875067a096c326c2bf0d76193438283f695d703b4477890703ca244450483b9164e20744a8845b117a097c07e8651107a192457883e70d72234457588749673250c38b4b3780c60ee459a888f07b20f941f188d1107a21d419e8ae504b6264415f4b3586d2097c1bf8b33932605ea598c28307512cbe21e8b2d8ae61642593c1e5164e2442595c12907212ca64ac8386963f07944888b1f103a2c9e4b88924964b0f94591c12f07212c7e477890708b6079448889511646247c0f88b1f09fe2492591c1f1120e23bc100820d107a234457883df081a11f40e581e7039e2c8607381a68ca30da436b86ef07060e0407e824b04c6194258fc57108de132a58ec1e9034d251632b814b12892c6e04983069633181c4924b178c9e1af258ac6290c112c4e4a983fc94bb23bc3fd8a5c96230c6c1714abb85422aea587c2a107492c3612189d492cf004c072896707520ca41d345ed840203fc2908565097e17b42fd858488e311cc238861c9617169c2f28321065a102a582c8d10c56249257ec7a30d752bae19e82be938b03fc572458f939e15920f2c1e50b1d1dc6314891e83cb24943b881e501da2712569c2bf12bf0ffc4af86ba938b181c30983908b1f24943b881e50b1e092c4e28606926f1274106845307fe1cce4af87188b1f24943b88aeb08521ccc324878b0ebe1c5c35c89250ee224dc42d8607124a1dc4214862b0c52234448f834b093a0adc2fb8ad3089a163c491493783ca1fec477860714ba24dc3158629107a2074468891f03fe148457dc49d0ac92be6125838e927f28a4260476d877e1db23b8c771124924d612583928e4b1c9422a476d83fe0fea399c7330eda27fa3b8c1e5117a24d446887710c2618a43018391071e247c076824b093a24fc42d89e7103a048441e820713fb14844fe8af293cf083452d493f920e1fec477893f0b520b14072892308860ea427788a712320dbc4f34a5b8696018c15f8a0582f6264635e87910d1d24ce4c887328ee3079430487710c2e0e441c780ed0496296a3b8c6090852079449987710c9e1cdc50280ed07220f9441e80ff103a141427e891f1232148425484bc940b131457c8517123e187429083e5107924ce21481e51266092c4f4887504b6216c2d489230b92252e2b98582926724d4468842903ca241c477858b0b9221d41f1839112961874076891f0a2e24cc4ff849d107a1ccc1038a04926b10a40f288ef120e1fec31583d90c120e441c780ed049600e452d894b0c3a247c28b8af30e661cdc324864f0e2e1dc42c3858b0ae6248c2d4885b093a1724229887500c6290c49a881c94b710a43fd88ef0b7e162c3b687710c92193c38b87370982131457c84a9123e246424e852109fa114c41e881d14b6018c42d4ad98b9e2b6a4f3c43d095210a42b989e70f2e1e6432b86490e2a1cc439f844d097a155c26f4ad782be13ba0f2c88f11de241c22d81e50b7e173c56b88750db6098c565c64f0ee22a2a555c55902e92a2e214858a8e730cc41a28875075e0fec16b8207060a024c41e46d980a60afa328c875159620f20f2c92515f618a448f86110c262bf446888bd11de241c22d888f15de0da4214849d0db20e0458286d70db61b7430186490c9e194438b87710e72114c55589ff00a603b40858105107a20740498191039a03a607481e48db30da448387fb0496098c12f887510b61b641c180ed0216041441e881d01260c1c18481cf06360d6c54546d98db2257c131887504960da436a86dd0cae1944376873915b220f4584c10b15e92c164928afb0c52247c24e88bd11de241c22d888f15de10a41b483810dae1b6c324864f0e2e1dc456985870ae6248a57dc8bd11de241c22d888f124a2bbc1b48afb021620f4499861d07ce21d413183810db6193c3b884290c0e2aae43a85c915552bee45e88ef120e116c447892515de2bec41e89330c3a0f9c5824b078ae6)) (q (ReplayFast.packedGroup 6 0x1c6c3b288db102e237e290820715f5236e31485710926235e2e485f8905b22cc442882d113923561ec862b07e71034209831f07e623060528360912f01dc43fc49f0cc5219612d82be905b21ac4198851102620b40098865118e0f6413d838e90cb0f143b681ff067a1c0438287090dda136457e880d00c61f9c425c285049a0ad2416c833078a204c09a8799046a2704463876d03fe0cf438087050e121bb426c880d0fcf23c446c806302f605e43f380fb158920361b787ef85b20eba3f3c0770942198a3f1c25511c223e43f6895a8fbb0d6420447d986ce1e8c1c187ad92861b8a3d4c36b06da18ea3d3c47908ea134a3d2c5750d911e8e1b3839a8f4300543cc479f883e134a3cec0150f091e6e007896680331fbc00c47918f761e423c7c7f70f1d1e1e3e787868f0b1f5c3c247838f961e0a3ccc7e711b51df63f5877c8ecf1fcc3b347598f7e1d623abc7fb0ead1d363e1874c8e931f1c3a4445b8fc6116a397c7e10e5d1bfe02086fe8843014421044158fb61052191c04f0645110624684408887123422147458fc61d1221fc485083210fa22dc7dd08b5005e00b845a801b003422d4015802a116a00cc8e300311e4640680188f1f23ac00c4787912e00623c2c8c100311e0e43f80188efb237c00c476791ce00623acc82d00311d5e47780188e9b212c00c474990ca00623a2c8d700311cbe46a80188dff1f6400c44218842006220ac4150031116622c8018883f107c00c46458dfe191237ec6ff0df91a6e37f869a8d0f1bfc34344558eb21152050c759014100163ac80048e5b1d643ab463d8f0e18f2358c7a10d611a063d086808e231e8438847238f4e1c8a31bc7a70c6d1c363d3874c8def1e9c37b465d8f4e1972329c7a50ca5077638681dc818f1c34063402b8e1a00aa360c70d0d811b3e38686ce8cef1e8c33b46418f46190238cc7a30e3119d63d486748ddf1ea437746718ece19c2337c7670cdd198e3b386628e531d9c3a2471d8ece1c72339c7910ce5199e3c886668e371e443c746d18f221df2353c7910e3516f63d685bc8a2b1eb428a43198f5a0c62071c7ad01c518063ce86008cf31e7c30046778f36180233ac7990c0116f63c185bc8ce71e142de45158e921452236c72d08d919c6397846c88ab1ca422a43198da20c620eec6a703b9038e33b80e28cdf19e407140c78cea031a336c66f018d19ae33680c68ccf19c406346638ce6031a32fc66b018d028633380a08ca7197c050464b8cc60282015c65300551906325802a800b1904002463d8c7a0012322c645000925761e2895c92cf00544b34ac5808a2b12554c0a5155128660858a18959314e4564497f86de0e6a14bc047052d05460228150852b011c14a454f890e153a2a6c4870a9901960218064887f012421f4155808a05520a9c04502a51c86248872080e3012c038406f809601ba253c48b094d129624584a482d301340b44167809a059a191c32312fd0aa602782a8854f013c15342ab809e0aaa2a8c48f0aa110de20f84368873107c21c45e5892217922a9c48f0aa511062108440888710842214b4980962d22548c48f152126a602689a8974f176c5434ba589e223da5d1c4a9029613825d0c6830ccb19940504a9782a6001454b867e973f065c0e546378c6e00125cec06905992e6e37787a90f5d2e6607681c8972f04fc2774b958bde17e42eb834d13ad2e4e2e9832e8deb1c3437a4b918daa1bb63d686ec944f034c5134b8f8bfa16124c4c163074d1b263d689888c7303e44ad43ef8346001431c869687db0fbc05783ec8c8f0b7c22a86470d911b0e29e84e88d2b1e9c34a86c30007068c00182de971b05941d34b8b94120e0a5c4c47908f60c125c3c27305991b66076837d0db206525aec8b116b92e1612f87fe970712ac4a44b818a9615244eb4b7f897212f2354c6a9014111162af844509bd2df62e985a696f7028410886a98cbe1e943544b79814e02941f94b778bb622e22b7c48f091615ba332c7870cc92dd61b38aac96e722dc45e854311692dc61c286bd056d12e62fd84b90b0d2dbe0ac84ec96db057c2764b6b895212fa529c3a7074a056c5294b698ba618825b3c3eb07d202d25b2c35f142d036603680d896c712a42714b61805e06325afc49d0bf12d763e980b496b704fc5acc53d09d92d5e257853f09bd2d56044821d039d2d4e18785f096a3052c0bb4b4f827e138a32cc7a10cb12d3621e8a0b889a137c13c87148e831584505874096970d642054b49819e00b40c4806e968f13e42764b458706263c25f4b43899e24425a0c3d907191cae3958454967f041459d4b3d84be0afa55ccab902f12cee0bd899307052cde1b483bb07052c9e0f28910963f0d9c1ce4a2587520e9c1948a2496330a741d24b0b8a6e134a578c7610ac92bbe1eb838c95d704140bd4add895210a42608a290b050fde1b783f712d61b5a562c1470286256a52dc25f1465252e214894a94370e14504c5ff097d26b629e84f08d7b286c35e49518c5e1e5e27c86088e730a644ea46d782960e6a369c43d0b291aee1ae835501690d461a886d301411a4e27f868d8c5e182221ac7fb11de13240f28435117a184c488812f025220f440e89250c5218ac48f88d104020efc1c789ad0496216c1a583fb0caf1c143d186bb0c93018c15f44d98f461a3221ac88f124a) (ReplayFast.packedGroup 6 0x25fc39e86210c46050c0a389ae980718742648c0312d21b9438087b10e4e188c29e8c0508e615b44254c05802a005c3a44c0386de1b5c4bf873d0732050c0a38289180621ac43684f910de08345fc884a98071c9c3808707136218844d7862285c7300c171804d00a21f1c3e9833d077a0dbc1fc870112d21b5c27787ea980706a44008807067a0ef41b783f90e021c1c4b489b10e36236c600c817103a25fc311882d03b6150c2a080e117ff068c501815285c718243148bff05c6212c442888917e31c14384820d17e12ffe43088b3116e0cf45fec20d17f70ffc5fcc7050e122fc626c8af18e3229b63b289b580c612745708453097615924d7c48903520cf441681970a26072c0d180730d322804332875100ba082433384a30a990b8e425870112d20f943df82e303c9259e2df85f890971c9c43787bb841a26ba171c36f07ca25fc36b8399027e0a0c171886d0f76244a171c3e509da14f454885510c4607240e580af014a1edc076811905c6025c4a984590492092c393884a91d70cf41de882d07f2065c38181cb0d9601cc17c484b93ce21ba416c33d077a29b41fc47bf86de21ac48587bb867a0ef410683f911d61c0407686ed136a0722393c33d0e4d153e1cb882d0f76212c4b388110a9e21a23ddcbad0f7e23bc3dd49c58402148457889c497df18742e78bd897bb0dbc5ee897e97c72f8c5f7890e97c72f8c40388031026202c3dc880f0ffa0dbc1f183bf17d618a452188170f221484103834b07f2036c38087030e120e444b486ed0d3e25343b280ed07320ec40e084c50aca0a2414281990176009c4ad4be397e22f8c413887901fe0f8c5f38629116e27a412589e697c72f8c3148bf3104620dc1f1820d17ef0d2c5fac3ff0e0a0e4426c80ed15c12fce1b781ff0eda1c0438187050e1225a44a684d90eca2f7a5f1cbed10460f8c5f14bf185ce22cc44288d911e220cc1b783e3077e07fc3b68bc50e021c2431489690dda26c43b2890b122224b41d783990762188418a85b9050a06743234bef903622ec41d8bed81fe07fc473876c93df27bc0a94beb8c3a173c5f4c017002a1e425f3c61d0b9e2f9600b801511592f8e30e85cf002e00543ac4be183fe1db438284d906de1c044b487090eca1c0c4a6862917bf03fc0bd817500ae01745ef85210aca1314241841717b92f7e47088f917bb2f241cc4bd780c62ac25e2c61d0b9e1e8600b87a0909720b45e2884b10822114421881f10b22eec46a884697771ffc07f836f03fe1db438087030e0a1c244b4894d09b21d9436b817b10a613e442a85210aca2eae22584c4909720b4425887310ba20045d588d510c52eae4108bad11dd212e416884b10ee22944028891104a2eac46a889297570f145dd484b978a20b4425880710061ff440d88df11aa202246fc36f078a0cf41fc870112d22ab440c87090eca237c40b84f908820e6414181e513622df4310484b905a212c3f788cf11d21fd448088bb107622341b780ff078a0f645eb862d123a14841008bd302f605d402b805d17920e6437186ef17552f261448bc897af18745ec847306822ec612d850d00c615b45d882bf0d821eda3f7cbbd0fde0f14414862b17ad1fbe5de87ef0c56288c5ef88288fdf2ef43f78bd790462f5c4144bbd9152235443c47ef978e03fc3f7814b00c62f023f7cbdb09f22f7403182010a4203fc0bd86890d161a3c26c86ed0d3e253458b8761038213142b0807700f6105c2438bbd0fde2f025efc2010a4203fc3ea88bf1186018c57286890d161a3c376869f162e070403b8bbd101a25725eec8cb17ae22225edc8c9110e2f5e1ec83f290972eb419e854f11d2240445d883b01fe07fc1fc87010e0a13643a9c17b179e05d22a7c33d175a23bc41387bd105e20ac1b7806307f21c04382870912d21bb44d884d915fa1d9436b880d106a13e441b820d11d605e40798103028e2f544258147158a18ec24f87530aca158c28c854e97ab0dbc1d783b10c460b6c5e6c51307dd2f164168967179a2f545eb8bc5114a28bc4494bd9802e00543c74a238c56288a5ebc847145e21625eac873179728bc4314bc597962f125e6c809145e206a5e5cbcb11760f1441d4bcb97960f145e64bd386de1a2434589690dda1a7c1cc880d03820a1403b895c97a30b644ad4bcf80ba015c1b789690dda0e644068bc9850a2b125e2cbc9119e22ec41d80ff179e18b45e2891c979f03fc031890111d213245e0814b122e03fc1b78063027e13b429e86230f6e1ebc37586f50caa25341cc880d076205ec14281af03fa2b1421584c497932f245e6ca2f10512f2e51788a8979318245e3c0ff0c5618a44658bc58a422f0e1008ae515e3127426c8af0978305dc344896912fd2efe1a085f8977b0a1412682ba930b12144c2843e92cf20b45d6896710be210c402882517770cf45dcc1ff176f100438284d9176b03fc5704bb3868a17e25d8c53d0c4624925d6cbad10420ef44134baf81fe14842b284c50906105c562496792ce208441387fd103e0cf41de806307f21c1457e886492cf259c5d6c3bf079621824b3c967107e211442688490ffe0dbc3b680ff03fe1c0438286ed09b205d40bd805900be2eae3f78ba985b60eba3f7c36f0fde2b124b3c8ef11c6206a477c0ff03fe23ae1fd88e78e0a136457048e390020cf41fc87070e12))) (q (q (ReplayFast.packedGroup 6 0x203446188bf0faa1be437d871117e61b5c556897f073210fc0a182850c76015c600c10302f61f9c5584bf38dd21b943b287b10c4618842a385410bae199431f84a30a3e159246dc20103f2082c1e986f70cc1203614485df073210ae4d0862082730e5c404862b135e2354401862b135e20041e0836f1026260c36d871b162e1b744bb86d50dda25a4408880f0f72202c40680330ffa042c09c8beb0a42205c12b880f0f72202c1a088db09f2205425487d91456130415f814f08552fae36e86a30daa1bb40e080771752257209cc62b135e20041e0836f13061b544b486db02161bb4406871b162e1b744bb8139102e095c40787b910160d0446d84f9102a12a43ec8a2b09820afc0e9842b829a0a14215806112b504e636a89690dda18ac4d78801101a26c440787b9040a07d43328683103a0dbc4bf86230762150c0cd815280670f7c30e83b1032e07240e5803308fa005409c49af90220f745f5409d813a243c40d88bb135e2f9e0828be38776304c59b49af813a22ec40d890f111a2f8c43983bd135e23bc41d49af8e4e1c044d886ed12d21c1c1f289af12492f8e04e888d12062f545f98be297ab290c1f1839105c704ac08c878e813b0b8c1b3809d1166201c6068bd514ae2184504833d17c3250c38183f897ab0d9c5cc83b907ce2824413894303fe1c0c1fd4b9991622f9a04ec367077602745cc8c1314121f9446c88f110d61c9c12b870106fe25a437689b101fa04045ea891097330eec40087270d8b1c0c4a18982813b0eec1b382e717321b146098a09106603f41bf825d0139282608283828d8b2e6417383bb06ce06a41f38a090c522f844888c010e0225a437689b112fe28ac1d783b10c4618840a1814705120a142dc851303461b1416f4be187760d9c08283830daa250c4b4870307f608345f0891e97330eec1b3881317321ff408583831827250c3818c1186960fe25ccc3bb06ce0f9c1a583f90e021c0c376894307620e0c0cb8b9897ab25fc0a18bd501362f72607c063069624da5fcc26f071d1f9e353868e85c70b8c3f383e717f222c44598807181a2f9e2a78be6981b18a4603cbfb116d2fe61f38bf91006301c047812b039d301e1f38a4314be1e425f5c54f17d52fe61f38a090c522fe400d808f039e03b4095887d11022224106834b07fe1c04382896909b22f7402e817a97f318a4605820d06960ffc5fc8c0698170f9c4448a431813297c00c4c0787ce22145218a5f0f31300e0d180df028605d2600c7bb12152f861b78399051225fc0a3873d155a1b5c47088f906960ffc031820902da2f74332898508561d5422787150e2e26c44a68623098a143c2a64ba58932275a504c61d099216fc2e78ba50a9e28243044ba586de123c245848d0ada0d2c47d820d07fe1c044b4897f0dae04fc5d24a09802a005c1a58a0908420dbc4bf86d7155a0e6409f877d0ece0a0c27c84f10b4e154405785e494131b9c4b486e50e361c043d885f907fe188c249820d0a7a15b400c47e785c61f9c41388b11166201c43c81ff01fe2f8c1f1854f0c5222dc290834b07fe1c0438187050e1225a44a684d90eca28245ef47e785c60dbc3f3880310161ee440887fd07c62f8c1df801b0a9e18a440b881d06960fe438089690dda26c44bf83990762188c0ed80e1050a150c54b47e785c62f843f34bf387c609dc1c74be18c520b9c5f98be3003602745f0883717f708341a58bfa813b0dbc3f288d911e220cc48883bf0eda1c044b486ed136225fc5ee8399075e18840a1809d050a16e45fec0050d8e0b7a5f9c8f317c220c23f3c2e30fce2f8c2a783e3110a2fb441147e7891e122c47988310ada2fca2a7c61d0b9e0032171c2e30a9e1f9c5fe88788fcf1f9c5fe88028fcf1f9c42e8bfd87ca04ac0e7803507291f9e00d87270e0a1c2426c87190eca1f9c3148bfd18121c9c38089b10dda25a438383bd06de06a44d7897f0e7a0f940a1814710fa2f525fec7270e0226c437689690e0e221448883e5135d1f9e393870314261f9c1f2888511c7096c46fc5c915151f9e393870113621bb44b48707135e13222a7cbad0a9e209c45988ef100d153e5d682e300360dbc3f386290a9e200440587b9101e1ff440b8727040e1c04384882d12d21bb43b2819b033a0e641d7892d050a0b744a4454f8c52153c4108bf310d5153e2a7883d17c224422a7c36f0c52212c380896913621bb42a747e7975a0b8c00d80070fce200440987fd11be238a3f3cbad0fce2084477886a8fcf1324393870113621bb44b4836f0a9f2eb41d7897f0e7a0b6c0a181470f7e07fc39387010dda2eb4406870509b21c24477854e8f7f20ac5ea454f867a1f9c41942e38a9e0b8c22b80a90162220c04b83e5039e072c08c81a685c70b8c43088b3100e21e419e87bf0c522ff445b47bf87ca18745f2847308fa073c0e5825b01da04640d381e90ada279c45b42e383520dbc17188011006202c3dc872707ca1c044b489b10f7e18a460047bf8e4e1c044d886ed12d20ef41b781a90c3a13242df882d12fe23ac07081d704b22f52171c36f05c61efc1f2885d110a1c9c38087050e1225a426c87190eca1b5c44384f9180e22223dfcc030c52212c38087050e0e1c244b486ed1362136438c8765181626bc3df8c0710dd302e4888c09923e301e10689b4935f0ef4406836f0dae) (ReplayFast.packedGroup 6 0x94492881b1202243c474807f10e60d0403c888d020a0f0412b8ab30fb21b5436d8bcf0b972c5c15f4079921e206c03f8873068201e448e890307b218742e18473176215c22e1c00d17b101fe1ee807d920601f203cc9010fea23a412c807f10760f7c03c85bf0c390966481887307ba01f62a78bee804b206c48087f5121e23a4467836f0c5a249448e880d04b20414012807f156620ec36a86dd07be01e44d886910b86172c311813904990096082836f101a24043fa88e90cbe25a437689b112fe28ac311862102860a142a085d700fa01741a6820b094604e43aa868b0d1e250c333838508d600944a4407d8a8228ac142897f028e050c1b78bdd049a1d4c12e807d08620f0c1008a188eab0d3425181390d1e1c6c2fc475381421994363869905be068c1db465f820a0de41b786d515060e1212cc90f1036233c316891d124a24043fa88e9111a0f644da807f1076172403c424d8a82151c4eb413980ba082c0bd407f86de0f1407f82010a421d545e9875280f30d041b7880d12021fd4474813912d226c44bf83990c4618840a182850a82175c03c80ed020605b40b781cf17ba191403984a30e56199c28f87630ac901e64bf814300f22f7412c807e80f30d0402e820b094605ec347866700f201d44a4407f92fe051c5ee866900ae1cac24c851f00fe10c4320846c82730d041b7880d12021fd4474813901da03cc08181cf039201cc0cb865f0dc61bbc1db82db05ba191431d824c8cbf25fc5ee816d02de0dfe251865e849b1b9c37287b10c4615042a3872b0c96126402e820b0ccd04e63c4868906820dbc406890111d204e412c824d06fe082c5ee86e50f62188c2ad85f8827324043fa88e9027126d6467888d0c5a24744398bd5138a20ea3aac5210402203434487310eba2f7c49685610aca1b942a087b10c42175c2a384a313ad0dfe0bd817500ba2b1209cc7890ed61cc435b836f101a2ce42c585850dca10bc2fd87b1097e188c28c85470aae2e52001c09d02720dfc00146fb895a050c071437f936a1bec1bf84c8867f0cfc03b82f886ff0dbc3aa8b9f10d6095c1bf86e30e2e1ebc36b897f0c46242409f853d00c62d1c278890b08762ac21bfcb9f10d60f04479837912861bbc1bf803301fa20ca5cfc8f307ba1efe2a78bc48eab0dbc5cf8bdb0daa26c4311848712d228ac142897f028e188439e86d70db62c5c36e876512ee1a44376880d0bae2fcc1dc83df075e0ec428987bf0a9a1d443aa89ed0cca0b7c19f805d04ae0afa3dfc62306de0ec4289848712fe051c0a1873d17be20840d187bf0d32015c332820b167d2fce1b78bdb0daa26c431184870a7a25a44bf813f0dae1b6c4ab8b170dba1c7430e85bf17e6095c59c4bdf8aaa08045ef4bf390da13c45a3843b17ae21ba5edc10504be0e125e3c00d18092e7e082836f15b616fc12f83850daa1b6c4b489b1162e255c31184871673162c20b843317ba01741a682be8df726d44638105118622fc37d88630782095c55987d90daa1b6c5e78a6d962e0d0415f46fb820a0f4c1dc87d90296232430484f90df6232a4dac62b1446231c37dc36f020a018c24e825f08520bce1c28b3908a505c657684c88007000c1cb817111aa223c1cb88d5110a1bec1b789b511120e5c46a885d06820bcc36b8b9f17b51fbe4e485f885e70e5c46a885d06821b9c372871b0f62188c29e856b0ada1fbc24983df05e526d61cb88d5110a2174440887d0f921bec1b78341101a26d436b8aad12fe0e640a18147050a018c4e2849d10460f7c30e85bf0bf21e3438d871914da2ac41058984936b0e5c46a88850dce1ba437286a70d221d943d886230c42151c2a085d7136a220c440887d0f92082c330872308ba259e00b8015001a1e0a0b8c00311a205c446586fb06de218c463834112ce1b5c4648b9f89f215c42b585c9092614f42fc89c90c45259e431834110f60e5c37386e50e361ec4311853d0ad615b43f7849307ca0bce4b3861c82e3234437d8863118e05c446188bf0faa0dbc1a0880d05e505c60b884c88f3b005c00a800d0f091bee1b7862b1446231c3ea88bf1186218c4688341101a05c4179c79d0dae2ab44bf839902860a14031849d0df629b458b871b0cce0afc17985f894db12743b1868f0f66159457086210a32147c08185d712911e7637386e90d4e1a44536417186de20341a088c3117e1f540fc820b0cd21e7436b8aad12fe2f744c2817104b22ac415f88db8d821c7a3cec341118622fc37386e50e361ec431186210a82156c2eb872b0b9617e2001c0030e2721ec4f286f991060f7456d866b8a9e173c00b80150f05000e17383e305fa18ac00188c685fb0f8c30e83d308260bf44f443d38c3a173c462854f002e1e72001c62b144623441e98003178e0dbc40688c3117e1f5441486f90dae2ab4031849d0df60d343898ae101da07240e7819700e60ec4377866a8e271a2434786ed0cce0ec40398b9e8df7018c4bf814717ba261460046f986de1b8c37486e517e61bbc34887b10d320ec431181d90a26300a001c36f101a230c3ea820103f2082c33280a10cd21a64363871300061b5c556897f087e050c0b88ab10e2a1bb44d883b10c46144c0d140038dc61b9437787b107620ebc31186210a2616e400143d386de18ac468880d1446230c3ea88db0df22f1c1e946f986de)) (q (ReplayFast.packedGroup 6 0xe142ff8ace94d304fc1d449e7833618da4d7c413081a19be1f586ba88b726bc53489e7020a116c12f8b0107120e141dc8a7306d218744548861079a1744206882708fa0fac0e78b21039505060cd81410cdd1e76462879c88b7279c0828c410c3a0f4c5cc85cf09920da4610845b04be0e14209840d0daa0cc41aa835d13622dc42f28b6716720a0c24685a711fd31061dc83dd11520da412f8b01141130fe46584f9119130d661a8b368b971b6c03185ca97cf1b744bb8ace95970114021817694d30d2c4f3810514d207fc5f3882704be30f452b88610502172456586da94d330dc5348b9904be0ee451f4c3d87ce2e6261cc2570c9130de59b83bb147930d64f883fa93cf18ac4f38c35115105960b284ee986b0da4082825f16020e124fbc51913ad279e3148105069627dc4f388b6981b26c459c4bcf8da21b6a534ca5710c2095c51f49e7820a097c4f34a05940a2cf24fbcb3707762f8246aca130e2d1c4e4fb873685fb0bf460346a58eea161a06bcc31080101fe5e78003135e01fc46a8a6910f621e4389885d0c120d0406b83b907be208c07f86a5186a221a352c0ff110221f426b84f90d4a222206bc60910ba104c206831f06c20fac06b8c0d0aa615b42844c0d84b613e4606888894d301fc46a89af05fa182460383b907b20f944318829068230dc53488a8986f0f641f2882901fe0bf443188c9186b12a42e4825b085224fe49f8a8a985b1b0432a8c0a94d303fc46188bf09ae13e446586a584021484031849d0aca1da43b186a50caa1c6c0df81c102e617e42fb80e10332067423581550b6229a2603c61d071e0e4401c85d104f611f40098243026a0ea407481ca91ab21dc449865785fa235203fc9af069601fc448887918620d2c32b8b0d07720f9420081ff104d2c363e98b99071e2c341c846578c1213e4603407f935e0d2c616865700fe0ee461a8887186e1c04382870713622bf438d8c391112018c15f82bd046e223c440887d17de188431183170bae14f42a482970ada1abc24987231877171c2fc4c39986e1c044d88657110e299c4474c37877230424b3c88312cd30d632b807f077230ce1a583f918631c1426c8afd00c6302a617c25b0b09302e15f82bd04960a0c1c983a901da04fc0bb407f869618742df84c91816221c335885d0e4e1c0438389b10e36299c31188890a7a01fc2b64c0b871e092c6054c2b874a0ea40f5816981ca05a2605c61d0b7e2fc61a58bb580c60afc61586b88caf0d2c32b83b9176a0fe4382871900c62fec44484f90ae2124c2148452976b0ee41a583e50c1213e442584010e0a13645f88bb5106d212e10681ff106d195e1a5861d0b7e195c335885d0e4e1c1c38d8bfb0bf2222424984f90ae119ae441866b0c39195e1c786090722092c27c80390cae0ffc3b6884b041a302c41b4c2d90ee0d2c61683b907ca2ee44124c2d8c3a16fc61085cf10be1c9c12d87031857284c5454c219136005c00680150f0d2f3e4d78bcf0c5618a46104c29874e0ea4194824305512bc624e85f70f2a1e343c9865515e1308660388a8979f26bc5e78c2113c9309e50a85f082cb05942a884e897b32f642fb4c258eca1e4a611c1190f09308661180631841308e315824b13d2096c4314c21944618ac24e8429141e114c431871707c62534509839101da27fa5e7cbcf135d307e1c883e304f530661f28838979f0d2c3148c19183e2fc45e74c1f8496222412d8c1d93d221ba60cc34b00c60afc58b8707179f18a442583f907fe1db41dc820d111220dc605812b07212ef6533889e95570a0c2d1432b865617924d7c80715562f3c5de8815170a12a41b48bf3101226bc40083c10682306260dc0f9021a252260cc5c9151610a43ba87730d9e1b7c4bb82f9070e12f403981bb01da1ff460bc3df039d2fce1dd834b17e5305630f8c139336137a5decbcf177a20244d788010c12095c27c8817181b10a4507c3410b9212745074c058ae610a42c34c03897a1914600c5190a3e1caa5f9cbe115352fbe1fc8bd3932a2ce231cc20f049e097431c4bcf8c5620245dec3bb06960fe43818943170a2a6a555c80315562f4c5de4b0d807209ec0098b0c977b20542548bcf08522ef45e28a8b0eea1dcc3678977098212f4076839107720f8c1f288010ffa06ec17c4be58aaa14225e9cbd310052f7e24f849504992f4e30484f9102e12745e78bd297b31e4c3b2856497a72ef45e285f9142a2a2a5e7c34106960bf44004bc58496096c4f48800977b16fc2e4861d07c62002555caab100d2ec6214849d0e3a25dc2268af313fe10fc28c851f0ed61c3c4d88621168f175c3914aab8c5620241a58aab0e061c1c384894d14261c6c3b28629102e18ac404849d168e092c1c783e50ffa14841038564968f18ac404834b0c52205c24e85f915fe03b41c883e30b92200259cc5db0c412aae39383f910020ee41df89e904de09dc1c887fd02321e423aac14b09521b5436e82790d2225dc3aa4a198e321e324dac5730b291d565d18aab097d027628f824c80f31c643d84003813a0e5c00188a9117622cc403862b004a01e45de465f801a2f9203fc4930bf101e6315802510c2095c1b38105070a1b7438e86910daa26c44b488bd0dae22d41cd813f00c62b84311853d09e22d1c21d88b70ab61142012c3dd1731000e04e8003119e) (q (ReplayFast.packedGroup 6 0x2e460ea8622968f1224243861e90ff106c20e86c88f3701741a6887e8caf151c31143358bf217c424c8b4680ff177c310403391d6162c21787228007000c422885110b201fc019885b10861e6c1b787ff066a195c5c88bbb0eda1c044b489b112fe1b5c311813f16b2214a5c8c81f07ca18742f685cf107e0ef43594657841a07fc42a881f07ca18742f6847108fa15c42b681cb09f207a42a945ed909e17b219ac8430ffe210408283bb11ae1f64106814b10aa1e5c4294033908a214403f88430f36211c32b885b10a21e6c1b787ff10820414019881f07860e0c3ec86d5027e052c4b486ed1362214c1cc83af0c46188418b823d0a7a0cd4276814b10a604141c186dd0eca25dc27c8b3b10aa016402f8bae866b08045d8856b10a900ce3ff88511082041442783df0c3a00cc1e0883f0a9e173c19a403387062e440194bb1878608043ec8855029613e4429479b8ffe21243e0884d0c5618a4423885510b6083446b884117621e6a5eac5d30b3d2ee633b87b096fb25a44d883990c420a0c5be4bb1841a0dbc1df80ff0a421db438087030e1225a437689b10d3e1d941cc83af0c4618840e0892d0aca0c5c2dc80bb04991e6e40f83e50d660ef441f8a430f352b3613b838c8f370e3c1c882770f351ace1b783fb0e0225a437689b112fe0e641d783b11672188c3108143028e0c5c11e851303460a54359869891af041417ec3bb1869027626084c50952214c27c852110a901fe422807f108221443ff88d705fa2b3440f81ff00fe210459086090ffe21445d8809d10aa13e4429885b095210a426087310e761cdc4d8895312ae18841fe85e9068a162c41f824b13d12b3642783e5180e0e44521854f0f35027642887ff0aaa142426b81e5041a027217ec2fd108d235e422862b108e18a442a885b041a235c590809d97621f0404e8acc976303b407f839107ca207a04ec5fb0bfe127410688490f8221342148bb116721edc3d787b512a61bd44a68a130eca0ff41d78af30b06158c1a7833b0b6a02725d8c4290bf6127410688490f8221345dc83fd068a20fc4f4824b0b0e2ec43b94bb98bfe1c0438286ed13621c641d783b10c461884229844d062a076402f898496430ee41de83bf071e0e4441f881f00720464521874c959b127421484c10e621cec39b894d1362254c353875f16720ff42268563069e0cec2a3898493cf171c39248d78952299c2a187b50e521d942708561027e14841d4881f07ca0e3c1c8824300721e6e08c874c80ff214403f87fe8bdb003419ac017002a1d3203fc07f108e041419a8b370dba25dc30485ed10aa13e457b88528cdf10a426045ed820a0eec2f64335877618a42f6885480ff1f0c427862b04b220fc03f860906d20cd442a84f910a612a4082826308522f9c1c3433586d218ac03f87c3109e096441f810510921f04426849d0cde0cc419a841307be207c29082010aca2fac3ae83870dda0ba41d7466f86d218ac03f87c3109e096441f849d020a235c3ca86df04c60e1a12cc3dd135d01fe42787c307720f0420684130cde20fa013c2010a4212745ec4003800601fc45d80271036243c446810504b22f8c467447f8e361b6a12cc47f1036243c12c888d06d204144f383b907ba0e0c3cd887294d3176c30f49e7911a0da403e887317b61e6e12b85ca84b30d0412c45ed841a30d223fc90f10362294446810517c6233c316891d124a0da4481860f0b861174446810512021fd44748a83070a1b7436d869112ee1d944ab813913fe20b447584230e561e6c1a083390bda21cc12686691076024c0fc847f0926158a3cdc3850dba1a4409c86db0e361b544d88b7105061e6c534817492c3158c2f5862491d717042ba8584905b12ac28c84be8f3707e433485df0bee156c31241418bae17042f840279176240c40d85c3004e0ee41ec83e307ca185c467887310760d2c3b687030e0e1b2c509871b0b92096c2fc82f91642162a013c8bb0282240c2e184c9114a187403e85bf10e6009c4678391071e00e44b0402784b60d043fa88e9077a2c0439387030e0a1b2c5098afd05f20bd42c58585056e0b6c16c80270bfa0a5c475882d0d5e279c41d4141914a240c0a088cf07b20e441c780390f36170c4b0cacd12c204d2566c7f712060b8c12183a507522d9c0748acc8f370f641c8838f00721fdc4818a430f1e0394307879b07520e9c2e182a5080a2d9c046c08d12e92c860398423092611fa0a0c81b117624043fa890f11d20d2c5908873077a1c9c2e4825b0e061c1438387090d96284c57e871b05f20bd42c2858b056e17e423180bb05b60b642fe85fb0ae610cc14b86af0d6a197431b80a1010a03bc0a04b218696206c45d890f17aa20ec1df8bb886cb02bc05283649603176c59c87bf939217c222dc32d0bc901fe001807f1166204c44e845b110a0da458087bf118e2e7c43583c1110a2e7c43582570682172c1c047bf916622141b4881307761efc12f89f107011efe3df872710d51e8600687a08f7f23cc3df83e70eda20ca580c62b0c52231c48583bb0696083420087031286097c54d88c688b7204c459845b160221ac031825b1642231c17ec3d905f92c86580886b067a0ef415f8b170e0e0fe2580c8f307c61efa22dc62b0c52231c485820d069630c41ff407f8006116c03f4a738b0e1dd43b986df12ee) (ReplayFast.packedGroup 6 0x27f65368281116e127431588b10fa60d7c413813d840227f209bc137001204f21afc35f19622d9c10b8a1708150d7e111835f082525961ec838f07220b144b28cfe94e718ac30484f5116629cc536c10514da21e2539c281116e329c41383df085229cc43c838f18a6092c5078860994f0a044e288b698b314e432f4a6d87b225f23aac94d1a39124e082875514b50a06458865f0c5214bc536861d0b7e0a0401288611a4e22cc51a87970c1222d428288070852124c45c85a9108a096c6808a8b10f21dcc1c88977194d29b6458865f0a5e349c45982810c520f641ef8879104e042c51a87970c1222d4282880718b229b44224c598b523482536cd2711660a041ec88790c520094430825700c6316453686da85030a0468c4be78852340230dc1050fb10a065f385bf115218a43cb88b51a4e22cc140861b1172124e2b984a9092610a428b8583161b28a425e461b8c521e5c45a84a90b52182442285050852201c6918d0100c621e45868391112203b40a58932850318a43cb88b51a4e22cc25488a90c3622e42d48609108a141421488071a0221e414083e3104e218412d8d1a8c372f9c30d8d27116618a43cb88b50b7e124e21e84a90ae610a456e85830ed61dcc13c871d09c6137c226844f0a7a124c0b785690a0a201a693c6290ca134965cc85d099831b043244be78c522f9c32888b297cf22a45f38cc09a0304145394cc19a3218a468088b10f2e22d425486090a0a201c21481e50cbe117466084c1159e03b41c98878998310a43148797116a12a43e888ab115e1cec32a8d251172330414088269a4b1cdc4ab86a70e6225b413c8573087a160c26f8591151a16c42f18b809a4718a43cb88b50a2e14c468e88270e7603fc32a8cc11a43338445c4d1f8d921b52140c3b907ca0f9c43c886104c60a025f3c6291a0222a4303824b077218a43cb8609116a141425488070852346c41383e517cd346e3cb88b50952346c07f84c09a3b12a4259893c9a371cec39b865512ae330460288b8998316a430488450a0a33044034d01916234025f3c87905032f9c1404d198c52181a68bc62915bd3456092811511593096290849d040e3092679cb7319e533c66788b989a2733c430e4d11841a0d2c687c06302f6343626c870507fd33163148cc499e322c46784d0b840205d2684c75d1a0f26c45334cd3887a334a682c7290efd2bc61a5820d15e2340e2ed88bc9a03197c297861c9323018c15f899102f133fe13a826d115930962b28c250bf133f61c886190c1133ee353876299f30d2c3244cf789ea13a42778cf583da1542679c49d169933c6299865e99df07ec1fd4ced931e0e0a675c71b0e0d308e611886299d313d42744ce788522bcc514858a99cb099c1c24ba38dae1ba45d14ce382160f243ec4ce1885215cc21e8add140e1cc439b896d0d4e16442f3844c9513250c4a68a8899bf00e409a4a7384be29cc2fe85fb14a20e12539c25f14e533760ef816699b71b443734cd98996133c01d843899af015c07d817a954b2d9c1d283a7054a2a92617c5c5185d335625784b1129105260a4814512b50dc61b883730c6d334e66985fd0bf62ab437484de99a70a342ca87810efe1bac3948aad19a317fc26f4ccf8c3e27242f74ccd89b21d82629c38f072209bc6294ccb82f205ec09f80ed056b0ea41c9828304960ad2664c4c5105a10944eb4cc787ae0e42662c4f90c0924ce260893302ed330e21485830bf612f2660c0ff03fe2b82374c7290dd132fe4e485f6997b27842af4cbb9236254448a4cb99042297c3a44ca5907204ac6524cb7904a04ac3c34cb587c204641ca4c43890612146218a1908a132ce353873698470f8461149a186de299c4d086d698470e3c1c8803904de308a658cb67081932be39a876f0b16160c12585fb071a32b607684c099570dbc55689a1167132a60ce8514994f03b45034ca5907204643b34ca3895a1302617c575185d328621f8450993f074c0ed8560992b32541fd4c9d825604643cc4c9b86ea15dc33a4c9986ee12b433a4c97862e0c4415b4c9583a20ec2649c5750b052af61b78abc99230dbc0a3839a991f1c942bb863a991b1ef441589d6991701fc4eb4c89832e0722643c2a30b3d3216509894d086609844ff4c8386de0eda640c83707c221ba63fc1f9028e05e263ec5d70c4131ee41b81190256006263cc41b082e12f263bc483091217ba62ac57718a931d65658be313ad31ce12a8c6898e3017c0bd4c6f849600ca636c39917920e6a019c8eb0066171c3914c6b81e62522634c5c70b8216043958645095a03cc2604c6786960eec1fc4c658b9e1e8647987a097d320440068be898c718740e7847d12cd318661085cf10bd0f4e1e9886298bf0da45044c5d8b9e259a62dc3410696218a62cc3b907ba0a0412b886098af097c15b4c5584a21612629c119025622b25f4c81117d131461028564866b17e419a84a30cc126ee1df89ba989f046409587908bb318dc31d86610bb21c92626c24b0729312e1888620989321fc1b78894988f14642b04c4587b20f944144c43890612242fb4c4187c60f944104c358906121c2b14c318932147c2af4c078c6e1aba5f5c24307512f8e20d841709812f6e0fb83fa97b30cdc1fc4bbb97222ebc0ba4bb1820a2cda3cdc20b0f35145625585190a8214525d7c1db0c45))))) (q (q (q (ReplayFast.packedGroup 6 0x1ecc4a986eb19621c6c1ff83f9027e17dc2fc81fb040e083c3d185df0b92198437b83d093c30d2c45b849d117a1f4445588af13c2177c2eb8d210dce25a438d87010bf20ffc2e3820f1a5309343114d218bae0d2c3e888ab115e188c53385470a8234844a98cb1132e0ffc1fc813f100e081c1dc87a3104e299443c4d21893a1c7c3ca85f90b8e322c681c72500c21c4421f8ab09963254c36f899707fe201c0f88207031e209c076812114b621e24f0c62111791f4e45e88b90bb600944548281116e1f4c221849d1a0634946908cb119d2201c29e820d13c134963bd87b116713486459849d0ae6176c2c98283051a21142148b391a271ebc3da87b314261c7438d858708a617dc125805306620b32681c8bd0bb622dc45a8b73153e10f43da87b30e521b4426f8cf18bf61642658c28109de33a40ae8550994f134426785330871314e09384d1006206425d2c4a31749262e4c5858689c3052c36b85ff09c130f607e8ca6983717ec2c44b7781fa2b925a6c25f15311d5668387008cbf146428f8c1a856315cc1584027850222dc3aa8845093a2e6430488b9004e201c4b884fd116622d421484a9187a2d32013c755108a00944548027068a218432f8a3710f1197e01288a9050222dc10686090eaa21145cc88b9093a009c1a288610cbe2ddc45984f519e222d41f3843d104e03f461e85630eba1da413c86df09be17fc1c14c3d850222dc2a188bc96ef0094454865f050222dc106849d004e0d14430842915121d7c2b285170a4230f441340278eaa21145bb8879173222e414088b7093a00944548d03100e083465885f70f161e4c50987650ac62dcc4ed88b3004e252c41385bf07ca314a681c755108a2e6445c8609050222dc24e897109fa22cc45a8429087a12a45b98a0a96ef0a0445b849d0eaa21145bb8807196217dc3c4896d173222e430484fd165e22d2658c755108a2e6468188b8973316a43034b77850222dc24e8755108a0094454820d1732132430385a916ee17da32fc02511520ee41e48a57104e197c6294b99804a22a414088b70f2a1e4c4a98765080215941dc8a570a2e2e624b5c3ff12d61e8a64bc9cf07fd260e24e85f692cb27c41c1475592ca22cc4c1802511520d2c14088b70eaa21e41f183e510c2209c2e48c248eab260c1dc802511521d54448834b17c32f844bd4c598b9217c24b2c98307720094454875511220d2c14088b712ca0f8c1f38879104e28f64bd82071479259643085c912c925ee1b3897a930700944548281116e260c4598cf11a2616fc4b2c8610696096c24e85f90f2a1b044b2465f9162173c32f4983930616fc01288a906960a0445b849d0bf21e2c4a68a1319862a2c28b825b18232e64430498389660094454834b050222dc3e888ab115e1874629851703ca209c29d820708ba0ffc380870913621d9431086230bae177c12684a30ac924f64a684be8eab316440389711166182427e88b509520a0445b849d0eaa16fc01288a9069634844c1861d1962145c3af894d1279260e01288a906960ee44c1876912a60fe24c1c281116e0094454834b0bee30444c18b730ac5260e3828afd0e06250c1dc802511520a0445b87d1115622bc0fd8207041e209c1f383e510c221e412b89830712325c1b6836b1a4704344ad4c118772009460888a89a4300944548281116e1e543c989530eca32c41dc83f89963187428b81e50a86157a62cc02511520a0445b820d0eaa0d2c62c83b908021c0c4a183b90b9221841f183e710f2209c12f80fd0711316614088b70eaa16fc6898c53116627144134755804a22a41a58281116e31644308cb1100e18244b884fd116622d4612849d104e17e461e878b0a2e1d52658c02511520a0445b820d0696127403185f90f2a254c32a86c1080205ec67c8ccb06fa21e262cc02511520d2c14088b7093a17e43ca878b0d82284c12d8a8b1166259667c8971100d009614088b70c5628d4012880718b232c46788d1310c216fc4b288b90b5221141a0825b1a3b127468dc5f91a3333043ca4d15857e1adc35c8969142616142fe86d692cb259445a8c590c5632c468985bf050222dc2b9849d087a22f42ed8a7d0eef1ddc2c84cb1804a25943158281196133ce39b895715f2161a658c5090c11329e1c4899315c931660128807050222dc1ef882704020f6443c80fd07ba218451a8ca71172127462c4ca78b5221141a08063140931660128807050222dc1ef88270402259445b88bd16e6176c4f0c9e10ac5009662c8845145e140c45989650c560a0445b849d194e1cdc39a89570ec232c454585c910c2009428b8b730abd32c6125825f04b621e443083d9148634541c64ca7945e140c459842912ca22d4254862b050222dc68e84c10a2e1484076882707be2b24692861c85631cfc3a18a130d4e1b442c3844f0562165262cc965116a28bc28188b3095228d414088b70b5222e42148cf294e7164450bc77b0f622a724b2c62b12ca2b9c4034965946a18ac14088b714e621142d488b913b612742b988b3085225944488a1714da209c62985bf0b061dbc3c68a7d1179314e4588c590c3929b624e813d81fe04f250bc3d907be0f7443c882710c20d9c082852104c60e144fec98f15e5259651a84290b5222e42b98281116e29b44b2887913fa0f7c1ee882710c21484131871315e5) (ReplayFast.packedGroup 6 0x10b44a44de78ae610a46a28ddd0b0d37961d481eb0749378e0f784f09bc3253457a4ddf80de2762659c429093a32cc5794ddd8e521dca327c20d093a193a6edc5c904c62ca454c4dd981fe33823bbc7770bdd375e026804f0751375607689349ba734142714dd1859e00bc169406986b601a413982d49b9f174c6cb4dcd8112072a695c1eb1a55372e1418a868bc7178c3104dc986d2009249ec2070a4224f26e3c26d04ea1d5a6e0c12b1b812f4e5e983fc9b8b0ee46e1c9e314cd32de41283e5196d370613a838c996f209452f838f072209b465b4dbf94ce0dbc5dc4dbd91920d144364dbb8952150c50b85db050606826dcc8c7068a21aa6dbc8cd068a21c26dac62b118d36ce26784cb023a107a6d8c6570cc124f649e85609b5f14846a34dad87c20e3250bc5db142e2a1a6d5c41b082e130a186c20f075e08e4186895a9b53040402c817a9b4f13cc4e84da585460ea26d1c071032536860c7802d0325166e2cd8442971f2e3c1c34d9f8012004c13e4d9d821603f44094d9b8b520a842cf82a11b33116c1d24d97854216a42cf4d95885217dc3c58d93929a284c4ff4d9181fa0e0a6c7c2a11b1b16a42d14d8b8c3a180c5534d898a2a157a60ac5a90c1529ce21e854314e617ec60a4d87864a0ca41244d85878a0ec24c3c3e1130d360e12f836d01e20e126c0c4c10bf6160a6bfc58118d212ac2604d7d8a3615042b04d7b893a157a647c575191d35e62c38d3181da34c26bbc5db0b250eae0ad83aa837b057c27b84ee836b06d40de85649aeb146c2a0855e9ae7056c0c94d71832a077c0c84a47899e132c0768423148d35be358864a9adb095413387a90c6e35ae07a83829ad3095431d4d6784be162a45dc025117535961118d6482c305841d54d65842e02d26b1c0bf018217e205ec0c1017a158a6b0c3670701357e27a860a9abb13d42674d5b8c5e08942094d5989ea182c2d4844319ed355e317860c9aab10f42724d5385120a144ad4d5184f213926a7c1ed02cd353621184ca9a9704fc21d84ee9a93083453381790caa1eda6a3c62313be15826a2c14b087a2d8a6a1c13f09d91efe3df86209a8303cc0818636943317e450c845293a704bc4e942af86ce254c36f86eb055e0fe2215c5a30b3a0a0c2e9842b145534fe09184cc91ab160c46a844c855f0e6415783809a7b1de469dc94d0979282e2148a0a8a7f151429f89d69a731b4439b4b3396660e2269bc6610c9618dc3d480f1070534d65c7838096e7088c10b8b6716e534ce5288388895f12bc2a485db087a3052698c42309a534be2ef85d713ad2ade1fd8ab702f134b624e8a7c8b4b16a42d24d2b865a0fc2659ccb308a534a638e8452927b24f43af4d21884a1132681c5db051626ae59c89ab0b2d11163b28445097933d627683a9065207bc1f84b2d8bb62cb2597c5db165d32fe13b88ac96e71aec20549c9893a158a370c6e10f45267627784e903da03940b3496592ca25e21bec7690ec2254c1be8400916b18944e489828fa313bc67a8ce88cb717ac31046538dca0f463d88a6686fb2bf426c817b06fa0afa140c9cf0ac506861d4813f133a1892042c2a10751009e329865b010900961e88281004a22a445e88b70fa222ac457802715e207ec1068207041e201c27e8503116a22cc24e84a9139631bc32586610cb228045b981a10e4531be2ef833b197e18924e5c51f084a30c428ac9cb0979068628c855f0eba09e428a8a8f01c206825b9c4a9093a175c54e87af0f6a1ecc4a6871d0e3617dc214834b08a6130400f806495e312744f0c563126f298c3ae47638952137a013c3d105022dcc27a88b3085222bc45587d1050222dc01388bd07a22dcc27a88b3004a22a427e8807041a180c49b89e1093a15042a3876315e2211468186a712ae1c6c22985f700a60cc419d82d518de1982681c7b3167132c6226859113cf25b438a4763915e22ac3e889e1093a151c2a189e70e0e1d8c2b2851f13e62614126844d0e321e342e085ee93e70cec1ff49e78d4e1c6c22685f7067626124f0c49d0a8e150c2ed85df0bae2614126851f084a159467d844c926f0d3c02f8429126d1f4e2e089e68def16042fc43d185020094454860b117a22dc3e888ab115e0f4442285a91172176c2b9849d0dee0d3c19d87d316721ed43d987650da21c6c2c985ef05061704689824d084610a42af89f311651f4e24e85730b8e109c53e8a150b051bde24e85db0bee1b66606878887a30094454834b0fa6224414088bd116e1f4445588af07a21b642ed85df0bae12744f083ff0e0a1c1c38487190e361d942fc85650ac6171c28785430a8e340c37b49e1915e00944548281116e22f43e9889107a21b642ef87d1041e176c24e85d7069622ac4f085f90b8e34a24f0c02511520a0445b81fb0fa222bc107864b0e22081c413820d100e07c424e88bd0f1a1c644f08a67087d278622684510852014c459812303291bde2a1824d130a109c22646d9869622f445b86250a7a2dcc24e89830f2a1e344a98719132e0ffc40381f102be13ac0c9843b00a611421e8c34b0f6e1ecc4a986df0d821c6c4cb83ff07f2201c0f881fb040e083c4c187d1115622bc2ef864b0cc21bdc24e85f90b920f4412f8b3d0db2016c3d483848fa70a0401288a90c1622f445b87d1115e1f4c2c685a9108a12741a589e10f6e)) (q (ReplayFast.packedGroup 6 0x271447d8173118a2044106801f1106331c1a5850900c62fdc09783b90726092c3264cc782e62314246848f19d223cc74384fd17f62042616c4f909d127160b988c5003e220c4e28221102207c41f28bf693d7115c1f28a5f0c3a0e3c73b85d0938b122c2478dbc82e7007c44182ad016602a422b89c502e62a8c1eb8d5b14be0d8473b838e82e727ac40889c50f2e23dc61688f302e6226c0a580ff00c605dc345894d15ed30b632889c593d620440b9889b11f6241c4e28b3111ed27164f5881102e6007c441848d0162123c22b8ce911e6271455183d714be059c2784b31934222ea0b9c173102227ae7378e9311f505ce00f88830c0e0ab422b817311f627ac551820108ae0ab400f88830c0e18244f58aa3120e05cc47d848d091e018c4e288f319d223dc741854310d227241a08c2d0ed127ae246849107ae297c663838f02561d1412185a70b5905ce483801f11061e5c34988f711e612a4031842913d607c40b949eb91e60ab405980a90916123c2b68e950a2e0cc41b084bd07aa27ac73b873b0722092c07286c116620ae20b9c69311e610a422b8225154603fc50387310e761cdc4d886550d4e05cc22784dd0c453a561ec84129d273a4c4b888f29d272b9c47b801f1106241c254849d08ae150c713842910d236241ea852113f62a8c73b812115dd3a0e1ea89eb072239dc4fd811d0a11372628b89b38a8635ea00fc48d091e007c67488f315ce3a0a00fc907003e231447b8dc911f6150c749881112e223cc254849d1c4e10a44348d890a2e2b6c2df8d671366299a749c90711ee372447d80630a86007c46284571d221edc3da86c10eca2cf44e48331068207c4100886908260f6c5514e9194ce23da6e4c01f118a39bc6e4881111ee0ab4245848f08ae1a4c4798105095222c47308aa307862d140318517167607c40014e8d86d222ea00fc907003e3a2c715c34b17dd33ae67585f6803f3a34745825f0696234c3ef83f90e061c144a18afd07020e2459e8c5706d60db44d1801f0c6e177c7154e8f86960fe4383871b0e0a2bf43818a1312861c044d888d30fbe120412f8b3d02820e041c485fd0c460dac1b6801f0b0a150432285c70e553a361a58be11d170eec45d4e89995622ea743c48d091e13a2737c5051cdd3a1621484a90a8610f415884de9d072f9c4084e8184ae0e2273fc3f1158139f610786689cf70dbc1cc4e79825e331a73bc26f04ee1d1273ac3b90c39337e1ec838f19be0e42739c121198d39c629585689cdf08a42b74e6d9426252a735c34907f939a609483929ccf098c1b483c1150a2a621fbc1ff07ed0e761b981430739399629c80169cc7017c2294e618c5a08946dec5310ad9283624e8a0c984f176c6de888910de0d146134dbd8bb638346de8c271cbf29cc4364dbd87ea29cc6de4c278b92309c5834e5d9abe110272dc4f908813966545876f0f1a395e24e85ee9c5338a454c49dd93e2255233dc9dd0cf53956090838c9ca70a8c1d24993932605d2728ce291699393e4b489b10f4639365ad86229c970c842f24e49820a206a723c305060216fc12585849c8b0d2c4204e4386962152720c3670dad38fe46588d114e6233271ec5cf002d261e13789869c6b21544298e3510ad38ee59c888a977b2ef44504e39877622da71bc4fd088138d6539885a9c6714cc6104e31820e1ea26bfc10519ca35fc1c24c8582063212717c34d06720932716c5410c3e179c2af4e2b8d5e0a5a714c5db184d304e6098a669c4f10a45074a6b832e29aa712c6c1057d286e4a68a1a9c4719943418154994337941d28249064a0fc2354c25d049e18ea109c6a90425257e1a5806307fe257c382828d05120a1426c871902f605e40818d4102962b1438784a1194138863d8862292bf257c15e499d89d226740f68ca70012059a5eac28317a936ae290810b09522d12645c06d0319283e12d8a0e8df703cc37d4c77968e322a5cacc77172933266d58cc88bb312242ec4de9882e37a25efc48717bd2dce1ed8b729a5f12246974ba589062e9229fc4870a7d354e0238d52829301140a44b81890e2e02126c4870499335620d8cd4991b20bc6464e1f855a000a44bc205112d28966eb8a248e73004439c46fb86e61bea5cec35b173926160248984993b04bc64e4c4f8242313a5e3c869178d170e48185c28b37013c2cd444380a2110a70ec20f0c9534e63348c008b2b15cc254843d0852165469c84c0936b0a0c4da4e1b824a09d41c94e198ed6161a70bcd3b0e2d381e21e876b0ee609e4703871d09c61754226849719a9385606780709c27052c6854e11893a1132707c42d04ce161a706ca73110d382e1dd80249c1311bc2534dfd87b20e441d480ed1bf9381e21e8cf184f225b467884e29ba304b43c74b9d84e62e72167cdd1059e09ac3c74e05825a046c3c14e038b5a28d2700c62b13b537fe4d886209bfb04fc0b94b9f973e21aa6bfc2551afd37ee2e48b07142a29f24eacdd713a911060288440971b2d9c5c680b49bf3150c4e44df787be14e430e4b0784c62c1a6e5c62b07be0d7a5a5c3dd1695344e59c85730f66344c3688dca94e7176c5394df581fe2bd26f9ca29151537c614d859e8e73004c39c45bd85ba16f26f7c16309e100b613a8393005a0b5224fc49f041e15926f6c49f0ac51b4e2b986d29bd7127c2294de9884e) (ReplayFast.packedGroup 6 0x24743fa88e91202057c04880db01d6065c45d836907760ec437886ed0dde251c38087af07022f641fd86570d523872048c4fd10b2057c0488eb59b4a1e3a048c4fd111a233c48e84f7121e024451fc83b091f081c085848e812313f4446809110e6057c0478eb4812313f4467891d09ee243c1e3833d04ae28fc27e815f1aca024475b81ce812302442e14a3f9076081c0858a3e9d6f087447f4eb59aca073c5aa88fe9d67250c6f7ca9b11752a460b180eb152237ba758c26f04ee1d5a757c26d04ea1e3a756c39304ea329a650c2a104da328274fca1107223a7c1c74cc78026331a755c26310dd314e0af84f7037a314c2104ea9821624f206fc0df06193a9e2998be89d4b173c1844297808e0a5a751c2a107453a864c284509d3f00e43c74e539ca61e3a74ec55109e13a6e113821901693a6630e8e978b9e2fa20aec18f032a057403680b49d270cec1fc4e91843a0634747c11f02261e3a537cb9d06b629bc3c74d3f8a6e34fa743c0a70461273e4e7840080cf019c0ca4e838696260a73bc06b1b4206444af8039059939d60af8e7189de39be3058e658b52110a05fc0bf049939860e780930b8538f645d8e31840e0bf26efc3e711761c9c4394dd9908e36d45118dd19c4e218a4c4c9890f1d372e22085a69adf046c6e84a559ade0f2452a4dbd91a20eec45e48ad877622b26c5c8c7077622ca6b7c8a9078620a21afc3df06bd359629c85c29ab70edc16b83009a9f14cc6894d3d801a005400b877c9a2700540068017003133ae00a8017001a1d9a663c2a313a93146026804f0745263e50a89ae85a3263c1684c2d9296246a5fbc90b0a6220ca5c6c5bf0a2e28925b9c603159d0a9e12182a696cf14cc3ce4281841a0a041fd499d933a13ba5b2c26304be20fa5adcd4f09d12d0e38c844c959f079421a86111685007e00f8e64954f007c5b24aa5803e38f2529c01f1b95289e00f8b8c944b007c6c5435f803e0d7a50ac01f16e527de00f8d64935f007c4d749eb803e2a9212cc01f04b1003600f800c802b007c00a454f803e153a35dc01f0d75005e00f8016938b007c5b3495f803e289a483c01f14a5240e00f8aa691ff007c51240b5803e02d247dc1a7038923de19c898491e70f041c342cf859e21ca469c17516b6272201dc4cb0076133a462c5330b8522c62e089d6913718ac4664883931e2822418cbe71211204607081a3140605523a2c0ed091d124648a8d5d1219123e17e88ba891b243c29b883a88bf158422f8562891714dc2998aa285a310a4567402d87760fea00fc9030916123c16888fb0c52007c47984ff1ce1007e16888fb0c52007c5cc88ff005a0b4447d848d102218a46ec8ce11062041429889eb110512363148907003e122c2478505173215a447f85170a5610f44798b2d085212a469e42d1803e123424882d111a50d8e2d489cc85a300b45398906805b123424788f7005a059e27e84e882cb252c058ca150bdd02a63148796805b23dc4e2890712be23144fb858d0bb602c431488fb093a2044106802d066202ca016c48f091a37bc00f88110c5223ec1068ce911e602a40b28603005a377c3a2402d803e00b445840b399d60ffa058c95f1136007c40888c50c5223ec106848d016602c4054848f09e213a409f81670c060024009806f05560b4c168833106c609c44b5888293ef123400f849111a5271600f89f711f627145cc88fe93ef12342478c2c9163220c46b88b0938b1274246848f19d223cc48385db003e10a4689495f938a257c47b49c58c56007c5cc88ff120e27dc73789c493ef18ac00f8b9911fe241c245848f102229cc47d8e611062376434988f2938b29cc47d495f920e18ac00f8b9911fe176c246848f19d2254447988fb08521274689495b869e0cec2e085c70499234e47f85a90b3921a60858b36909f0f1c49346738bae19ca186c1fb06191f7e2518c508d5b00f421c468784ea035a2b7c14b0c3509a600286ad04d1007e00f884e8a7708dc4ad401f803e240a270c28d174d12063438c0088af38c41c442979ade0a5a1bec20d11ae22ea116c9b114d105ce106834b00c60df44e4401f920e05cc441801f0c5218ac47d88c51d1e007c31588c502e6382c4414173845a05cc1f1886882e708b40b988c50696007c246848f08ae0f943148aa311f6241c1038dc511ee33a471388f2845b007c483862911f608b44348173118a0d2c246848f0b92127471385f911e61e2467489b11d2108b60b988c5003e123424784570c5223ec483822d071e0e4473b80ed023a37bc08c88f311ee2a8c2548543127908b6483889b045a3a2447f422d855a1234059849114860a9c2d341738c56007a06bc1250719007e0b988c5003e226c483834b01ae23ec66388f70a86138440889f70c11035e0b988c5003e226c22b89c51546234c3ef8481016202a456f8811045a07fc2b784ff12be23ca00fc173118a115c4e28aa3003e220c1a5853b102207fc5fb83b901ad2fde0b988c508ae2714551801f11060d2c29d881103fe2fda29dc45715462b7c4b888fb11e614ec1038521093a30942b285bf0ed2254c73a8400938b271430444e1932e1c044b4827909c127de0b988c5198e23dc2a1834b11a61f7c240850311e6127445a84a918de0f442eb86e50e322664498842908a636244e5806113ed271600f888314f2))) (q (q (ReplayFast.packedGroup 6 0x37c0488a791076081c290802f0a8612a46e1839101da24f2017ca791076081c49087f511d2240448b8d1f02be0ea41d388bb06520fc4154802f046a290c0768873067a0ff438087030e1226c434f87650bc6127c4ae4d1f87720e441c781811851037e04880df10f6233c46188bf0faa234442388cb119a13f428188c9118e150c254843d09be197c39f40df8122037c444891d0a06242c27e89130952215448d88bb06d2097c2b98d1f15350ac629c8d1281bf024406f888d111e222c42084fd0a06221c4428543095210f426f888508520ac206fc0df124a3c0e2818b2681bf024406f8ebd90b2215c27e850310a62144609c543095210f460940df8122037c75e8efb040e3c0c27e8f011dfd3c0e103890f09ee245c780c8bb14ce26540164efb9076140c4194ebd947e13f475e848f10693af6259854309523aa441c843d0ec63bbc39f4b8b928625345c540df9d163bec75e8eff11760da453387b712a61b7c37a802d076207c40cb8f010a06037a780c1a90a0e12346ef812303913bfe48b850312113af677d80910966141c0128ebd1dfe011476987e89d7b3af448a4eff9df20da453384a90f5e15cc33a4ef991ea237477c8b389dfb187429c8d3c9df7024427e84f7121e110c3fa88e91202057c77c89ad0c453be632f87ae8837106420d88dd0a86137a77bcab311513bd61b483bb005a2f6464a821301860fe2779c43d10713bc610389bb07f621e652a88789ddf208c41587bd105e197c41948fb91f6079c0e24eed878e3bae19e83f89dd30a841d4815f1bca0e941f88ee7865a372a772c277003100be01783929dc714840858b6a9bdb08146f64ee183e6080c32546a98d52115a3b1c5430ec5115e22b83809dbf299c41a4edd8a42253457a8a6101ee0424128863a81bf214447888d90fca22cc1b4802d15362cdc1d883f904ba037a75ac1231d69197e2148a13129a097c32f46398c722cda52bca5710f20ef442e4b7f861a0fe2456c8ad0f05197e2c38a6115fe15d42bb865e94c310a4509894d16fe2bca28ac1fb0ac108ee53088408123024428a82a104760ea476dc15703023b4675783928a2b024428a891d119e3b4441d8207124a216476d890f09ee04a41c889171b870ee41f18873067a370a76dc4b30a0e057c1d483a7054a0a8c76c839307e200be05281e1031a00bc0384ed9822a04943c74ed194f2024228aca790a0613f428a88d11192232c4638ecf105138f62548521085212746c445158a0629e427e85151226242c41b8e43095238f41c98391049606ce1dc842907c621bc2e488df0eea1dcc4a986cf12ee0ff417c81b3098138f608a81250302369400c45158a0613f471e8919122220f425482070a4210a428a8afa9c7b140c27e8ed1121238f44194ed7872204543cc4ed189fa3b445b0c39107c62d8409f8ed310a63b56713886c9da7150c533899b151d2d861c883e307260ea41d382a505460fc413d81e116c13b4627e8115024a06041d482a30eb21df4767c5211a67150c2228a668123024411d891d119e249469987ef89ee245c2a187ef1076081c761cd0913911fbe091891d124a233c318849d1d860f9c43983450b921fbc5334ec3835212cc246807d0c3a1e9c2e84d8d8e6a1d8457d4d3385422abc283823b854238dc6c64091812208ec2818ec31a66222443d888f110e22144118ecd8a863b2e10385211a121582699cec30a0634cc46888c91196231c41485430952042c29084bf0e6a1d846bd4d338a063b2c42d8919122234cc41e4ecb8a063b2c4898855121620dc699c4a90792042c12f84291a653b2e2818ec110a6214440f8ec98a863222761c5031d8637447648889108222141f38e2710b9374642388cb118e0f9c6e84ec99d92247c42d891107ce389c43a4ec99d9221541f3886f1c3a0092764cec11d8f214c42883e7107e098c53387af1426237a761c5031d86223c48f88d110b624441a5849d04be10a40128a9b0dba1b6c38e8b170e360adc1418ab49d873b0c44488551d82232a762cbf3004927c64f88a9a9d87140c71b8ec3110e22142a184a918bb2214420849d0852389c6c4885d0a2e31745124ec38a0638dc76188c9172a211a69dc4291a75111625487af0f6a25343948444972b231c25485430faa22fc24e89cb04be10a46c485170a3228942df8e591516177c3b587730ede09e43b2878d151e27240e98b949d87140c7608d3990a6214425485430f82212442681d1893a31bc01283690776299c3db87af0f6a1bd433a8765075e0ec42dd89c90abe07441078d389d83009475fcc670e06250c12f8a9a9d7b299c3db895318cd06160c28eb69d7707ec4eb4eb98226047c3be4eb58226047c3cc423b81222474467892510b2245c11d8eb5122e299c3db89531bbd08ee48e89250122245c467823b1d6b20ec71ec8bb1a471d544dd4c8989523aa211dc23b03023ad211dc88d119e249448e8091122e08ec29b88bb06d20eec53387b712a61bd401683b103e2322211dc88d119e2164492891d0122245c3fa88e91202243c25488bb06d20eec53387b70f5e254c36f86f50cea2f640168b370702325411d820f01f2348a048c15f09fa13dc446891d119e21644878eb9012203b475a8e3d10753ad6089811f1d693ae651f83e710e622ec70ec257153627c4393409189fa22344678859124a) (ReplayFast.packedGroup 6 0xdb46b5492b97b23b841fd4215842a233a43cc45f1256275a10ac01b042a216445d8879024620ec2f08d23122d21e62c6801b127a245c43c8a3f872229e46e18207107521e600d858d0966311a2f1c3bf10f117860af8cf5074d08566c680ed121e22ec10a89170a86299c3db87b50dbe1d944dc883b02422cdc44642159b1a22ec48788590036057c2f08ed914f20ea41d38a4310760a0c10a8873175a081c0c9833d00a60ff43828afd04b60ae22f0c8590fea23a448080ed111a3a2c59b859906d2387417e8a3f0daa1edc0fd820f023e044c37686210bc602843c783af0bc21b1c11a82de848325b41204d8d8036363442c888d14f2033c1c8883b122e081c6e14d8d8036240447487f510b2243c45d8639122e033e0af8191031e033c47f4c47961a06a477887011362299c49e8916961b243c24684ce927b057c22184ee8b330eec2cc46398776299c3db859992a61b7c0168bd919de18e454d40eb8a82311a06fc6770de1024645d802f93e200b200dc091005e006c48f892301be24647438599111e03ac08a8125030224f2075c599111e140c48884a90726092c58680eb0a4220f22ccc8d10a0624442cc883d01d6060408f8113127b28843ab40eb887a140c48880eb027e2d8c3a186a7085238422ccc4a9040e042c2908d8d097d03ae51087fb127a166403580eb0ead279e4f3844e9d0f006c49240dd89620374271435b84d60b341a9835b0169037e27e89248037037c00d809112363a1c27e8913087a176c1d489ab850626aa53ac4a9165e1de42148a749d0f13f4489843d0a06242c09f8b630e861b4459740eb87520a7407549b58ae6180659786d10c01006e06f802f0122006c4da8e3f0a86140c539890d14f2347c41c49b589fa26d408a8125030228843be49b589fa0e4c5f58157074e0ea4161818d0b32085200dc0df09fa00bc048801b030228844da88cd1bc729cc46449b58a0613f44da888b121a245425485431d5220e408f81130ecd26d653980ed09fa3bfc4438eb914aa20d410388ad8a4216ee57d8b8b0ebd006e06f84fd0122006c034ce3f1191006e06f850309fa024400d88ad0a0613f47438a7309fa20d410385ba8037006c09f80df0a0613f40488069121a3b4c48a40698036037c0178a73030e056c0ab804d09fa3bfc4da8de315821df44838069184d378e02683a105a60c7c05a835b184d26d63018c27093a176c0b285bf07ce3bf200dc0df0a0613f4048801b119a2324463843d0ec61d0c3688241936a0ea200dc0df0a0613f40178091003609046f1890d122a3b3441c4de394e613f428182411d0e20d41038de29d0f221c44288230e83150c3a04de394e616ee27e8eff106a14846c68b0884830ea414e800f127a03ae05a81a501d5006e01780df1442140c27e801b0b7601ac12048ad9116243448a8ec9107116ee3c1877d0f323b243ac4241803606341d3821583c23a1c1f84185877e0eec411401b805e037c510850309fa02440128215115a222c3f888e511fa243448a876706d212a4769854314ce006c0c287b70f5e147c28c86f50cea0ec41d785bb048203844a448ad81be00bc510850309fa1664035877d18261e6210ac8ad14ae001c035821506a609cc14e82cc9b5f09b413a801881bf037c48e4a0384da09d43c240df81be00bc76d8a0299a32fac1c94c2984da09d43cc4beb84da09d43be4a0381be00bc0488a02952329e4765883a940724842218a03122e141c2a1843d096604a41c982711d5e21cc075819714f23bec45d8a670f6e1ed437a872919a23612501ca211db22a44768495d822a04943be45999d6e063206fc0df119d0856035811f127a063410a80b481bf037c446890f09ee3bfc0488921087a1fd44748901072e05ac4ae8efb117605461e482070a8610f453383691a8e1edc3da87b30a46146c4a986f50e521d9436883fd0762139426f8ded033203842fd81510cfe1a0c39186650bc20c3c2cc495d8a860e5c0b581a91176299c1b483bb0f6e1ed437a8729076213945ab80e103ae068c5018150927b01b410e818c81bf12cc048802f01be141c0af8443107626b468f40df8966141c0af80df0226047c1d482990f1d037e25985070886037a0c2c76700d606340f88d4681bf057c6eb83a707520614194818d00da378c05a402f805e3c0c492802f812200bc42388cb119a233c27e850311923a14463402f805e215406f893d12ba0f8c437833d117629e441b8091123613f4489850312162fac28e8525185236bc1c94c29923610f41258ebd0f6a1ca45b1813f18513af61df87ed11c223e42f186230c42152c2f089d7040615cc21483fd12e6161a5f5c93d01be00bc27e89130a06242c254809112362fac6d7c0ed03020ea4141859497d70e4c1258b0d8ae610a4586858692bb0e3c1c88115024a06045f58018927b2474017c0911d7a037c048802f09fa140c49e8eff12ba29e41f1883310d6081c19e8dc48e8310f410385210e821d8a49eca79127a150c53387b50e521d8c7798d1f840e36ba49eca7909fa347c3f488dd122a20d410385211a8e24f41f1886d067a0ff4380870913621d942f186210aca17845ef493d89fa0e441c78115024a06045f5877c805f037c0178a79127a243c77d8129040e370c1c8495d87220e3c08a8125025206045f58798927b245c27b890e805f)) (q (ReplayFast.packedGroup 6 0x298457984bd04a20984256863d0cfa043a567ce7b17aa1882555caab1cf52a46125858693c70ee47758c808dd310f45ba86e90ec523fe4298c1310ad18e61f3802510ba1f1443386388bc321dc3e6889511322c322d0c399073605346a944d18ba60a0c2d041518866161a03cc06b194d00f654c85e90b2100c6653803d09a1006e018807900360544567897082a300c44924097959e132203cc03112220794018c01b006201e404b8151182a110c56b8a3714f2178448d890b122621bc59785c90ef2284c61645e1842a23fc2a185e114e638f448648ff922a24242ccc5db093a17240b24097939a025c1ad4151919e01e4018801b02a2012c03689cd11fe166415089071bca340a4e6c06b0252329a47fc03102a201b403c801b139a04540ab88fe939b006c018815108862b5c03c891d139a278c49049cd80d61df4510817f19a1054603c80310036025c1ad8151123a025c548835b825206441c98e1b009a09b420f84d082a3247400d844315ae01e448b854314e624342548429093a36242908a791071025e08a8157032101e6018801b02a201e460a809680f3006c0188151182a01e473a82319226246c067cd25165d01e603c803102a2006c73a895c80f300c40a8801b00f201ac5ac89cd05920ea40bf8ca680f301e40188b6100362d640678b8702ae056c1188543184e29cc41c8767093a081c1e482990ac60d6c3b48db71625309e5c3815702b608c42a18127032a07c47614231906a23d43f488dd122a309c118877d05320d6a118c49d0bb615cc103812704e6065411880b701962e7401f828308462a1c3bc877f12da284c3b287890b0627244968d750bee17042a3833b13ad2e1e0c88a21022e049c656877c96b300c40a8801b00f239d45ac8835091e24225acc54314e62434644883880f300c400d8b5900a601ac036807900d6048c6534079803600c46238b87027e355448a89090852127459c807908a52e1e5108b8711ff23fc0c74b87822633f25acc01b149a006c0188b61188e36340ad813f16b22e1c05a821d032a047c6dd8a731cfe1d9a5c3c29d170e35562a18a671da61ed448687291aa92e1e48a8c2706b60d4c5c3877c9b77056c48a8eb905320d6c6134d8d96b20644510811f19fb3ae4656ca730ecd05460a8891c819f057c0678a21022e314a0a8c8cf19fa006c018815116c232b46b5c83b1a73081c48b85431d85340e77380b499fb006c018815116c232b415083a9122e04fc7698a4d121d32b6150815f15ae2b447518a211cee1082623c0cf0226311a628c1270f1d054600d839702d6110c56b888d18a2054448b4c518036110c56b8c5100362932628c92113c6245a0a8c90111d21fd449088bb02a220ea623c15f019e2b5c510811f08412d8605580ad07e231425acc157022606424f1cc13121d2576706888a842b397c43841b395361b544a386ed0e0a3bd2018c0311196215410a801b12ba29e43bd8837121622dc4f18599122612a40d9886f07c6290c4f483910072045400c41b3885229e441b834b04b6237c0d98773072225dc65649e3877e0d2c48d85db16722c043db87b50f66254c39486d10e360ff42fb820308c2246c2ed87ed11c2110c56b8913095210f426f8d030b2215e45c0495d8062215446588890a23097c5f988b68063085400d803114f21dec2888829118e148404b849d0b3223242148543095236223bdc12919fa133a2f0c8331b7620e2288c215003600c40128a790a2216642f0854314ce1ebc3da894d0eca1dec53c883309522d842148cac8bc3214c4848c4716c2290c4ae451188862b5c71a85110a86299c3da87290eca17843bdc207139117864198ef30ec5144648a883516720d2c10383bf13c500c6018887b108e006c28885e11192150c12f88a906d229344148a5514ce1edc3da86df0eca0e1c6bd85b7836e27222cdc5cf0f39144610a801b0c1600c443d88470faa22fc461816b118e10a424e865f0b361c5c3af87af1192114c32b807f0a8601844e4855f0a422dea0e3c43b165a1dec3d88b5914d1025e2218e3f15ae2322018c2150b6e12cc00d85e11a7221343e0884110a6150c24e8c6f004a08ec1b48a670f6e1ed437a8765076227246bd81970a2207c40fd820f040e145c330881f0e1a048c69f81c90a5206540e383e708ba00c406480969a73006c2db85e11a72221c2a18bd90f6a1d944e48207149a208a69ccec1042933d638583fa96db29cc41c45b7842a006c30585b71082166c69c45b7803608543058b6d004a3afc3e4887d11022214722888717b212a421483d1093a150c3db87b5088a1c643b78c6f139622d44a987650a32114c2db83ff017a3aea646c543095210a47548eef069612744e587170ebe1e2c6c4845318de158c0a08519017a07ec6464c479daa24225b6c01b0b37057c56b859b07512c3631c8024947f29cc4844215923a0854467459982be033c2778da5022a04942104215842a006c49088590b3224f448b8a91025228fa548c93d122e150c548890e927b057c0678da51db1166600d888d0b3224f441d8207117600b438089b114ce188c48b853d16d924ae4a986df125524f6259801b0352048c5864599921e216444687f511d2240400d88bb0c72166448b87b702be24f25ecca67110d24f6276853d0c45085610a891c92570f2449586a98d52) (q (ReplayFast.packedGroup 6 0x1d7c3d784530f4635ec618862500c2074c4ee4639918e211c44987d5117e230c744849d0a86151c32f8429125e1c5c226834d11ed156e32987a28aaf043c46388470faa22fc46189c90cbe1d7a087c0230036043c421855710a2148410387c11092156c2a085470a8600941df836f093a2bec3ae87690ec21bb44d889530e320ebc59c862100fe0ff42dc834f18ee2614690455b9a3e21422abc10f103e006c19b870b0c7214f42a188530aae156c42889390dce1a9c56a84e8916b10a470b844c8aaf210c29e854306f2155c45a885293c734bc3104939908622d66a187a291630d3c1ff87050e322a32385c10f10a22bc40fd820f0f822124426849d0c461ed43b28c311af614646978c6f1162333a2abc9690e02155a2d0c4a9095a054a2abc23b07f5043e0118337021e155c385853d0a8622d44f189090e0e2dbc38d8939110a0d2c24e85f90b9221ac52185a113d124e64f1870312860f244bd48b5840e14841a588b48d8b290c36289e8916b2d841ff470b8e16278a2abc10f0046006c44e8d1f0a82151c2908207069600941df8289912a1f341fe87010e1226c43b2862100fe175c5d28564821f0cdc49c810f1066155c29e8543106a2dbc14488231c4e20846208a430eb212e60928acc851320ac3de84b90511155e0878833105620bc3de834b11690a262a18547090e10a432f87030dc61c5c3af87af0f4628ac1448556821f24e40118337021e009454387b70c46299c29e890914f222145ea8c66950f254c6338a791109043e0118939066e2a1c5ba8543021e29e4443410f804a0dbc406834b0a8e1504243810f0dce25a4372871b0e021ec439383ff0c422d14107855b0bae29943e4887d1876275a087c16b133225fc09f8a790a7a13ac21d834b10fa1274214844d0e3e1c5c4a9810f0ab20ffa5bac939004600946018b0d8f6e188433ec3bb06ce19f46338bf3101a175c380824f04ba25a4376887f133225fc1d883af01c22ff225cc25f06ce2dd42b986e31286284c52d84b90ce9155e2ab8b0c950f008c49c8337150e00925a2c3e507ce2172543c6230f6e1bac4bf813f1332254c1a58c6707fe07c45438121031d2a1e1a5887d110222d24eec5191a5d22d624f849d116a07ec1078c6f0bae19a46008937926e35ea4cdc485091223d43b1899b0c4926e65c387e89273008c00d8825003629e47608876925f197c214849d0e2e1e2c22985f7089a01842ef85db130916ce2568b448047008c4674319851a2a1a011c8590632008a2aec5431371106e1e4810b06ff27741fd402390762164487855d08361ba448b854314ce1edc37587b50e5224bc0a689310f5e26c409087f511d224041f2837902d60e541258a13129a10a40878aff0b0e162c28f85190b6624e4391872b191e0a2433085b100b6008c1a4837e8abb2164374890f08360f9409083370aba14f45b78395172a389c4394b95948a09dc3c7455d921e05ac5ca84290fea23a41bc86230f6e1ebc3da8953021e1c7445d8e7b12fe352c2ae415184c205425eac70112d2350c4bf4b958dca38825c6ce4d12fd1b1613b87668aaf15642ab83ff06920acc750441b8d8a2162060c0c10ac90cde19b8503123a0cdc28188cf066e140c27b841b096634e477d449f8696325c4e443378836006c19b88cb106e127c450890b09fa244c2548e43085222dc1b783bf07f21c0438186ed129a0ec426081b1836212f24b9c25b11be25cc24a449f866e247224ac33d07960fe219bc41b066e231c41488cf09fa3b3c464433788360cdc428881f0a42081c42c84fd092a214a19bc41b00360cdc27e849f171a24243aa89e2971b081c29089e316c31c243b28afa96b3042c4aa49e39376009224fce3709fa209477d88350a8612a466988390852127c24e8e2707a236246208b8d195d16c60fd8e7c893f20d46468822892b150c6a34337883620ec18cc6e9040e243c29087f511d224044f187010e061c244a68a130eca35f44dc8565093e151c24a8edd1986192c39285b10b6a0cdc144831893c726ec45d4999808a011c1cf48ff824a290c3ac46e98036229220dc6e90836140c48e46e98836140c467841b0a062c9442c801b0836140c27b88a5122e223453387b7180622ea01bc0370871106e00d841b11961ba453c88888dd3228442a8e431c722f822f0c1a90242278c1c8441b96b238dc27e801b0836210c42888ff0bc218e653c88408bc321444298429093a150c2548ec71b12145c51285bf199e174c2d38a6705061edc3758a2a88372d6400d841b09fa224c71b85e114f221ea2f0c8c9118e178437488cc8bc323246e88b948b4309dc3cc441b8bc238dc27e8a790836221446c88f112120d9c1a583d104be2bf43728999057e24c4030805b0b41106e5b083e7004a2f5453387b70f6a254c3948727083618e25eac8871c3a21b25b0cb610a8612a45ea8a67004a1edc601c3bb055d2f566698c5d11152e1e329873c96c3221c3f483670cfa21b469e85cf0a723be451289148bc313f444f8a790bc222725acc85914f21b144674b1394ce2322362c6c5121d1576227844d056615741ff4b0d893e327c4c2844f089a0acc1ff855b0c451b16446801b114a1fd44748901150610a432f86e314560a146f786dd0db625dc4ab89ff0b0e12e407c810d0aea300a33ec3c70d8a3bb2087c429129a) (ReplayFast.packedGroup 6 0x2db441a466787ca1ca22ccc023000a0744040809b182a006c33f8667104620e42cc8c408ccf0f94333888a8cff182c1dc82c986ce135c0b583ed0592009204dc16b09fa026c39483e5188219fc76f472990462d145ec867f8f66157638d81678b9212745d94081800a008c0408a1113f61a1c2108a650eb2347c29e854302ce1df2040c1d1000a008c04082070a42106c1868c1515f61d744d88e3a861b148427e88870952157469d875e810307440118005061a3054040888b10462574333c5db110221f43e487cb0eaa12740b284290ae617242e085c710ba00fc012878306de2ce411a87af0f6a284c64c86750e3a161c25584530e5600843224081800a07440b58367010207441b380050046006c0b584d70c160fb401283bb059324dc36a8701166e00b41fc80ed03e20cc40ca818f00960b2409f815d0f461b8c37286ef0f620ebc31082d7172500fe139803e861b13f471b830d110e299c3da87290ec610f4445849b8b52240a186c4fd01bf05ac04dc367010326e401280810a8612a42ad8a67133636fc0a687b7083a254c36f86f5166e043432d408187760d9c4dc88f511ba24dc36a8701166e2a6c0168cef07f2043407c820f061a1bc437786e50f5e1e8c04d8a2a800b243c46781d1000a008c0b5878707720f941f1890111d21fd441d88bb10e6081c1b78d2313761c0438389690dda26c4654897f1b0a0ebc32b819b05b20b6c16e81530cfe1a0c39186370cca020424d80550686199a002c88d03a20d9c48088e90fea001448b84a90ab605344978d070daa1c04398893b0a3e146406f88ba926f0eec1b389690dda26c43d183b10cae188c070851317fd037e64780df0cb524be086843314a224aa28ac5470a29196e1dd802d16fe2a6a2d9c3ff0cb61592147c0f90b65026e04d8153051e2e82062c20f07fe03142b2492b821a339206bca1113f61e6461480d691ef28444fd86870f091e1e50885e19db20e42247c3450513273c57d41fb97d60e3204fc0f91945026e31e86370d06054c04f809b1b61043e54d87ab14cd00160e8802302d6135c47487f505120954133848f000a28ac37189691d16250c380895519de03e454b40058fea23a4156816b1d1600144aa86d50dba251c4d889770e0a2bcc08783fa800b0d9c07c80050c7a1ad43418153013e151c67781fb052a351c3828573096e19da247c26704aa1fd447489010f4625a437287010f623a2c3ec8cef07f20fec07c820f0c76312c325428989ae07442f08289091e28aa144c4290fea24040b58e8b1ac21b744a389770e0a33bc1fc83fb061e083c14445e18f46123e75986e28513199434181530b4203e426041d18046006c449889d0dd2074443b8cb7004a0a241a285e085130efc290820707fa1c044d88ca90cae0a220e8c01b112622740e8885f04c60d4e2e48345141a237a0e8c01b113a224c0e8848f1049074600d80230dd2074444e87cf11ee24ac01f8787046a0d4c01244378b520a6c2d1435386d2226444a87cd0c1616a424e88a30bb62ce42b981650f5e32642e085c71426087633a8e0f170500fe1f3806b023e023c6b88195007e087405a83531d4a10da495c27304d61e1a47bc01b0046044c3aa889f177a150c76987b5027e1d940c781f113911d560ac8e708e17399427741d1913a224c44c88950f9a13f444f8543095207422f0ca3710bd0cde10382af87960fea087c5590c45008e1578023021e222409483371a9e133a157c023121617844658855003622840878889055e21bc1f18a430a220d2c744891b116e11041b783bf07f22df438042af855e232a087c023021e232a2f0c4d70046242c4658855003622840b5810f11120d2c157886f07c6290c45b836f101a14441df83f90e021c1c4b486ed13621c6c1cc839b075e0ec40a08285175e0b7c0cd89ee8a2320dc63d8a5f08d73b941c642af84b625cc46f88370eea254c2f0410f8a222152011c023055e043c19b846b0ef621ea2abc031071911ae235810f0036008c19b8a4d1192211c4498a5514ce1edc36f897a88d7043c423801b066e008c157846b10f629344498a551c9e1b544bd42af919e043e00d82af1086008c2ab8337021e214c0128d23149a207a19ac7551379043e526846b103e043c42042af866a155c0118337055e0094526870b11ee348c411812907c629141c689c704ee1d6247bc88702520f8c522838d138e09dc3be470b8e16299c69187b71042254c393470b90da20d419e84950e0e1c6c2e48b5e8d5311d42e846538e0226c45de43358aae008c19b833508d704a430489b71ab90cd60118337149a155c00d82af10ee0cd4380896913622e3401243359de2208a157c01b066e008c2ab8335149a009452a82af16190cd63e68899149a209444a892b0f2a0f2410383fb0e061c244a186a9069633d42a08547130612742eb85df066a1c94325846b00c2198a2abc023066e155c4468129118a133a31cce8b122e299c3db895307f6081c527455790b2006c45283790aae081c1e483fb0e06250c5418d608aaf008c19b8a4e83a720ec087ce8b040e0fec72787008047008c08788c7066e155c0e9887b0c7214f42a188c916de18246ec83e3148612e43c246398a4224da2abc10f1052074c43d8c4514c9074e00d810f0c72155c463884711261f5445f88c3093a197c21486e30e2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x284c28c851f0faa22fc4618c690dd2323c55086748dd332642bf809e8d8704143ea88bf1186188431e86230bae224c2ac8c010dc2050c322468386f6232c00288090faa22fc461825f108e22a41e083c30d061cc439a89690dda26c43b0865700fe188431e86230bae224c2a08ba512fe0e640a18565046e082c3a94683820a2bca33dc20f119d196610788c70cb21b5436e89b10d2225dc3b280051012232c082865b0a3e20b4333c7d5117e188c29d855918e1196e41687d5117e230c31186210a8e177c2eb8ba50aca082c6644659800a20240828639070918f63108b390ba6365c466463986d222a229dc6210a76188a312c4ad0d9108c609c8d36841f08c4002820f1026242c10680251b160da401687010e061bb44d88943075e188418a85b911b21f9459b8a9b04aa099c078826317f9178e0a5855a88af2ec44a38705109d0df65f38854841f00141078817020a1fb447088f908ae22dc5d888d706d21b5436e820903ee1bb44d88977076201fc31185130cd2278c3ad854d085e281a107c37d041d166621784c48933147c24c85648a8b0ffc4f1854712c114ee2a38d2e89d730343ae420f84620014403820f1b3a38c2107c545170a09541078b370a761b52107c7b91016203c08680f90c7a18ec34180690f6e299c32b807f09d6054c3258805041e0d3c4b5406986d201a22a2ca9b17e61b543ff853b936214ec27588048a77341c49b44eb967218846e78818893714e45f444579c1608c2147c943143508c6002881b123a0df4487414f86da0a3a04dc5410c45006e1f0801b13f63ac200dc1211b590016002801b111e08c40f289110a061dea032c619099d008e08a81250ead006e00d8005114e234448f890511da1fe40b582310046140c6de849b055a0d8c05f8923123215cc21e849d149a20f410384eb06760d3c22b8267029e192c04d86590dba019438e8450829f33bc0a785451aa21c0222bcd6108ae1b5436d842712d209e44ab893116ae23ac4eb44eb893a100438187050e0e250c38c871b1ac21bdc708449b90b6140c6de88a711a20d2c5268a3d1079123e07c8ced013d115e4fc8d60859319ec5564231800a249206fc3f907f628ac061830f0a75008e59380058592001401180df0a060d8c05f823088630f2420dc3f907f63a4c06181f301350b2600288cb00460b2406f8c151236106c444835b07c6123c437441b8036008c16480df182a001448d890b119622843f688f902d60d9c45b808187762ce45f787b7069e0cec4a986df0dea0fec1c18c9501010b2600288cb0036228401180df09fa38dc48982c9111222dc1ad83b907c621bc1b7890b0952106c1b78345136a0fe448d870112d22aaa20dc5a9136a246a1adca110d0e0d0e4fd80188593006c00280df004622841b3890b09fa244c2548e37136a246c10ec5a90855074e1a28bee81bf001448e40818216084a002c081000a008c0e988c901be0d8c71f41d3800a008c27b80bf01bf233c040c0050046020406f850306c602fc4ae81291d5907464dd8d2303a1037e06f80050046087416481d31ad50b26164833316de27341ad433383c61542164c129139a065210ec7ef000908160d485e283a7048c53b40df911a020600280230102140c1b180bf0356037c4de87011362299c4de81d18e0226c459c891481bf0d8c5b680de8357140c52640df8a06293441a40bf9cde1f42040c0810dd2001431c8a4d03a502063748005096613dc77f855b029a23a448083671372020445d409b8cc2192c6b68456807f20ec44682711ca900160e8803f118e008c002809b077202fc60a890d1cde037c44283e507c620cc6dc820717a5037e2ed88c701be20cc4de870112d226c43d18625153e04fc29e84eb1211037e1dc88c707ce36e45f740bf877223c446c87e509fa24242a180bf110a0f941f18833004a21ac103836f14ce37143db87b506860ccc37a8765075e0ec416e819910f102fe1b380bf07720f9c012886b14ce1edc4a986f507f20ebc174810e8137074401f88c7000a008c06b88850136305448685db01be26f4380896913621e8c3128a9f027e14f44848e6f09d5037e01f8023000a074404d8c15121a035c51f803f0046001444288c703a2006c3058d8b0591026e06b888509fa24242ad814d013502fe19a8832813713f448488c701ae22141b388f111b21f94012808194ce043c3db826700d3254c36f86f50cb500fe002802303a2020446188bf0faa01a41dc809b007e305443d88cd07c631142ed88a910c60dbc59c87b70f5e1ed437a894d0eca0ebc1d882d905b60b740cc819b033a2e942908cbd0aca08140d5824d0c961314218863a80d3020401188f710f6026c01fc0810046001460a80690102008c0028c15119a176c3ea88bf03a212740b285731bf617042e38863007e20a4290810b161232cc39887370e6a25b438d87610bba17dc05f8d7a807f008c60a88cd0ae61d541b387d70faa22fc461803f11521e1411a8b390f5e284c64c821c81370204011800509fa38dc464849b1c7d020604083b903a2008c002809b040e106c06f8c150b32199c68f83e30a8621b448a834517a5199e44387411115166622186c31a3d123e1a2830d8b922c0206fc207083614841dc84fd061a347c1f18543091e21b204dc08103a2008c002809b182a166406f86670cff) (ReplayFast.packedGroup 6 0x83c0608803020603cc10680c502aa0bc438087090eca068c383871b068a220443e87c905c6128c2fa85d71802094c32242e387ea0014259820f0182200c10680c502aa0bc438087090eca126407589b110fa1f2429d41a3893203ac2c7842482ab03041fa84b3041e0014401820d10fa1f240aa81a30a32147c17187010e0a26c426c835398e214ea171c20d110221f43e483ff13e60d3c29d87b50f661d9438d82e30a8e2722171c9d71a5e170472b41a3841a0b8a0aac0c107ea12cc10780c5000a200c0aa8371041a220443e87c901e6040c01281a30a32147c25b826919361c0c3af87af06a5068e106858f03461c043818709136225343b286f6834708346a385410a8e163c07989f30cc228046a081a306ea08e41db86f30dde1d943d785b2884b14542a24371841a1f2407f852105c71b0c212415581820fd4259820f000a2fec40140c1818214440aa82e3189a0312171c0c10a2205541b880c10cb2216441d8a1105c50bc6106897905e20ffa1b8c51106e222ea32cc511018205540628511041a092c1ca80ed11ce1eea288c0c107ea1962212c20d0b1e351c2a084250cb50306062824b01820e3a1d9c9df1391030601280c107ea00141d987ff0b621ff44dd82070a422d82060c0250a220dc4060866795f20312288c3f5000a2f14062448185c620ea062c3f50966007a03ac0451c45007e062866700ea120400f85110d2e0d140e988a1079607fc1fd870113621bb44b482ad116e0dbc73d8c91075e0fdc59c807f0762188c16d819d052a1a662a6872d0d691a5e51b886e83a728dc6cd886f12360f2c0e9451190aa03fc0ff8e431a1d0c9e1938974803f01d4333883707ca007c02bca111b82302200fc0750cce120406280050d2e007c4508855067a20dc02b81f10a21015e1ff870515fa0afc02e80570e0225a447088f917ba009200fc83707ca0e441c78c7b048637941d283f1014e08cc00f80028d2f20dc43783e506ed14461588002890301d448e43779486144203ac667018a01d41bb8025076703041b8c52101fe0dc43b640c187ca1ef4415882f188200941dc820d07f61c0438489690dda26c43b286570c4203ac1d9882506de25fc73d8143075e0ec418b823d05ba068c34b86990d3618ec3328c01020603021d9c3b907f61c1457e84d918820f941d98d9b03a620e21d9cc4107ca207c19e806319950dde3338075018a05561f2883b07c60ddc439407580ea0314333872902aa0dde07f852106e20cda0aac20d004a0ef41fd87010e061c1438486ed1362253426c8765168e195c53380eb0eaa0e5c1c8838f01da05d409f881107520ec41d982430bfe0ddc16e875b097e12040aa4755841a0ef41fd87090eca03ac38284d90e0226c43108657168e1c0c4a6807f093225f43b187550d6632dc42143718e121d9410683708e832d1c0138db08e53031433387410e511d561068139069234323a0c20d069e0ffc38284d912fa31c2394c0c50cce01d439485190a3e14843a080250eaa1c0438187051362253426c8b470cae188403f87638bae31d23aac20d12f20ffc1a587548eb720ac08c812b08291d563a98b208e8325f433340c18e0a1c2426c8765018205ea2c7c34f0946163c1ff44258eba1d7c4d8894d0c42131420b84251a5d1ca6012820d0e521db43a08753872228441c78a37007232e23a0c025041a1ca41ff897906962c82394c7090eca25f41b846f79a8e150424c8c790a750dc62b287030e0a253426c83708d87151c6a34371975605ea013c37118d9007600e802680eb01d441d8521018a03fc10686c30e061c14384894d09b21d94262817b08961592361c075107603143b688ba80eb0314318890111d21fd4361807510e51ba652f8e9f10b101d61a2820d07fe1c0438187050e1226c436584d90eca03ac24c86e90a2e187445d85bf0a760ef403a46e9841a1c243b2849901d61c044d885150aca128c4f146c39aca01f2341ca5f1d3d01d617c82f500ea02e416e82db18d605ea33dc41d0b09199e1078889018a083443e87c90cce147c28c867b0eba1da44d8895307fe0d3c29d467b841e222406286670a32147c106888110fa1f2424e89c90a8e10a433d87010e0a26c438c8e630a7519ee1ff89f306a60d3c4eb87af142623aa333c65b14c21d7a32dc20d15f5151643e87c91362278a1a9c3ff069e1512062c005102e083c40180c50a421ff42d883530ffd16c61f2865b07210d4e0028817018a1ee4405880f06a603b41a585190a3e12742148d950bbe176c2eb8c010e4a16c4388849f0a86093421f88b0818b083c002881710061ee4405835301da03143ff865b0ffa081c68f85410a8e2bec3ae87690ebe26c44a9894d07fe13141a7842513c5196e1f28a11189d03161a980ed000a205c3dc880b19ce171c0624353841e001440b880307220f8c1a98800818b2984381875f0f161ebc0628515013634bc7414659800a206a31ec20111590dee697861e86d7175c3924231960e2332107c005041e232c32c8809118e041433d837b0462147c28c88a918be1b5436e89b10d22199a118c1050faa22fc4618b8b0d161d7c3d7865b0e761b7c504895506d6188c44986210a8e18f42ef884704ba08c21bdc67b041e232c0028659118e20241bd868304be211c454825504ce1b0c3d7894d108e095413386c30f5e)) (q (ReplayFast.packedGroup 6 0xda288ca79072227ec47f42b98bf6130a145c0f904830db41c1421d948627a44fd8cbe840707fc07f8174836308241a783fe807f20ec01f888c81bf073c047878e813b0fec31081f7041234ba040c1b10102007c705809d0482087406f84f9198a39942d482031145037e082842915121a2c56586e30e060a2c1b3861b12aa15bc24781470dba1b6c47a88dd12ee255c4ff826701bd0a2e2148a890f5e1c0c082889f15ee1cec36f8a090bfa0fe431085e915b9087600f809d048218a41458797003e18a404e844115be087440c428b900a0a2c45142418c522b7c1788797103224540828af70e761b7c288420388522a243718b970f4502060d884291c16020454487af1671020600f8d170aaa1ee440780808363080c00f809d048218a40d8888b0b520bc43028cc510ee396c443814b0a9a00920d8c429003e18a404e8b9907ea28dc6db88710b9200941de83f90e021c0c38286ed129a284c65781b1183109063148b9915be2062101c579003e18a43cb8241013a080c15c853b029635143a386eb12fe009229dccb701fe29d2120c09d0406090415cc43d095210a415c8b2f14ea05bc6e94241895210a42b9853b048203b43b58a910725080e44385db146e080a2bcc01f0af20272101c20310d915e63148adf1006176c51b8203100114ee2548af704821cc220dc96913620e7c31082830ba61692120c43d04f22d3c120428b8a0a30520aac1f702a909a62148a8b08a6160c6c080590aee03cc134426186ce28220c2c9530dbe106a04ec185003e0a2c04e88410a22251c382816b0966009446b876d03e2098440f45119762009204ec185003e18a4012809d07720ef4288883e813b007c0c2828b162a18a4012816b096610a404e881f0a620f94001861d03e216fc1fd8caf0e09027607f876d129e0272145c18505161ffa288c5150bd9068630e89670b9e295a0c2c1a117ce0612130c531000506160d0801f030a14441dc8429072e018c0b5801f0c5212cc1a58c43004a0efc29d8531000618740f885bf07fe2fc450c870104c212844b48c4917b914ee1dc8bad154614562978ac28a2310a4031834b07f2310c3818705190a1c64229844f0832145428841858c52061429d8579077200941df83bd104a217c298861d0b9e30822bcc34b00c605ac31484b311de209429883e5000618740f88c210c9a173c12d885e830b18a47228579077200940c28a568af3018c0b584b311de208c298800303e2193412d885d168a19aa29dcc3307720e441c780ed049614ea25bc34b096e0fe215cc887165e10f44f341a1803e0ae40d042e387ce1872040c08100490ae668b8b851d890a2e68b801e8343068400f862915be0a2a0c2c1850a6219aa145c01f0c521ee4405880f100a201c0a083b9077e0ef43fe88010a623a620d0c01f0c520fd456f880306961e5c0d08815103212a415c8cc718562754171828a8a9b25fc37287b116d2167225bc4b70e0915160ea82128a7710a467c8d930d7114561a583f90e0a1c64031842908a6179c4d145118e06284c3808969085212842c185fd18d912de26c8afd181505061b7834b07f21c04381870712d21bb44d88a130e36050473d8abd12fe0ebc1d886210c460a145d7851301c212dc2e385c90c8d12de54585f904c2128424b85d8895f0ebc11e8294893312fc2fd8592818b20fc1f08a5f018a0e3a040c369010100ae03d826500b200ac352446195822622177c4290ae61bbc17744258f7e1c0438386ed13621c6c6c286230bf206740ec84a1092e34ba0d8c5831b0217f42fd81b107610bbe50983af12960bbc2c3420384061724736878a86e301b40ca4203868a316207bc01f01ee0fd468b8ee9124103de00f8d17124221641b8835310e6096c19e8a7910760f2c21489010fea23a448b84a9084a161c617858b0bfa173445d80f70e621cec37689b112a60ebc310862304060c545c040f78852161c57f84bd021203dc28e8c8e884b1dd43b9895312ee0ff426081b709790dc627d893c86a70f8c52185e0807f0f8401f4203840639aa178c5a9182a396c4cf42e38012307a15cc7ff0c521e5c40a84a90516331c2598283054a0ae41d383f103c2000c2978be88573092c259813f05c60e441f188010b92237c3b587750ede09e4360878d16c60ae422485f885c7313c01c80e502690a2e21489e90726200407685c904b624fa0d0c01f0c521e5c40a843d09521ffc407880b0f720d2c2ed8c0d0f120d4c1d481a1027e152c1718b6305161d0c36882f086a7176c21e89aa85e310f42ed84af0bee17c42c88461094215e44eb42e38bb610f45b18d050b2d0abe12d85c91c51074e75788588347207c13a8758818b0314138826d04ea1d22062c83f04ee09bc3a6401f818203141fa84b3041e222445b8005102e0f944258837003e068c42a83e310de0ee447088f9055e1c0438189690dda26c434f862305c622840e9891c85c703fc1b78c911b0a1b5c1d7819d0a9a0b7417687510382149439142af906e212c15741a381820fd400288170966083c44480c507c621bc19e83b907ca20dc4258bb682ab082433040eb92d226c456740c581820fd4259820f0cce2222060c3f50966083c060888d07ea0014259820f0182200c106887d0f9203140aa82f10e021c1438489b109b21d9407584990b920d4c1fa80050966) (ReplayFast.packedGroup 6 0x8764d88969171907466868178807700ec6d941a186962f5c399899682a7158c67d8450829b132c01d811b083d01ae46e889511c2052c6a44069829625a46ff84d1073d00be08b8c50805b00b412580691036074444683f5000a068428089010fea23a4541826304ce095442c88730a562634526883b079222ec01788a501f61edc59c807f00d625a4376897f02a606cc0a68c0680d71b543808430805f1fdc10e89170882033c49082a10752056c145806b173a0b3405a83211b9500b60e88069111a088415682fb114a0fd440d80050aaa22ec1dd8a9b005e1b544a389b10e0a01fc257802c85f70884034881b03420fd40028501043a110448b852b131a033c49082a10752056c01d828b9ca60fc419685a6844301a40e88859111a2fcc45d421d837a057c0428442835b176c2c841a180d2049e01f890e80cf049c033415587720682034c21d00d1043e282800480d3074403482210ffe02044098c15162a0552034c2210ffe200c3dc880b101e020440984ff102e13d440a81ad100a156c0a6880714ce043c3db826700d106b627a844109fe205c0d68d8f1031088640182ad170a2fcc40341d784b6172451d849483a300fc1fa81d103ae243c094822084d3172412d87030e0a1c1c5098afd0e36162c15f844b0bf1075e10e81d1807e204c40d81d70ffe09a460a88190b621ff4403828b102e02e40e8428b8c52276c067881484d3075c3ff84ff09ea205c40a85b10ffa348c40341d7869609a458a8817093a29ec3fe820707fe1c1c38d85f90b9220041f18a4303ae155a134c4ff09ea205c40a8543093e081c59287fc82ab205c05c8155103108864df8004843b0fd4109cd170009075e098811d0f2106b627a815594e62052061c36f075e0b6c16c87010e0a25a40d986af0d6a18dc050810900f6099421980550c8100fe0618081007e22ec3fa89011762235c1dd845706d21b540ff81f70dda26c41d783b100fe1884311851302aa175c34a40c38186020444641a583ae038403a4141989222aa06fc3b9124e3102061c0810186037c0c240f78b9e170a06fc1410b1a03dc26b80df0102229400f8555007e030c45d836f0eda0efc38089690dda26c464883b100fe188c0ce86990365050606180810282061641d83e50dd105060408921007e22ec59c89950ed903de06f8081114a00fc06188e90fea0de448b814b11760dbc4bf8ba30dc61b9c4b486e50a92152c4a68a130d4e1c043d881b112520b9c4f185c7092e09a206fc0810186216407b80df107503de1f2868281bf00fc04080c310b228dc439834503fe03fc1e583ff0e0226c459c8abb1241030e00f8081007e0d2c0b584b3018620ec1f285311c3e07c45fa40c391762fb401fc14101be00fc38087030dda26c44a180811176206c41d885914b222341dd80f6807f020400f8555007e050406f802d907606940c288bb017e0eec01683f91d26030c0d6418587720f9c1fc83fb10ce21843e2885f069e0cec1b78213043a06120d2c2e7068a0fe41dc83bd14ae201c422812113f633fc1c640df8a220fd401f83ed0282020400f88bb10361fdc41d836f044214c42a2870112d21bb44d88e7b0c420a0c2e9828b07ca04840e781c9032e0ec41db83bd05ae21cc5aa8a4501be32d40d282fb065e02d22a2c8bb1252377c633888d02423982288c03f0102229206fce8f01bd054e1b7897f00fe06cc5d786b50c860ec40708152895f25a437689b113322d1c77086b1167206ce1b784af1cf5050601f8081114a22ec3fa88e912020dbc1df814103661c0438189690dda26c434f8e7b12fe0ebc1d8807f1672188411e80e10b72067414a86af0d6227b431b87231dc20b7c03d8525021207020d9c14111760efc040892907f20fec0d9888d07c602fa145c0810cfa22320a0c8bb077e020401f88a5120223a43fa814084bb26c403f424f936207ce0ec8622836707cc19d83c9021600fc04088a50fea24041b38ce312aa3b8436a86df0d021ac44b485a1145626c459c8295047e19e205fc85910361e1c446403f8a8a02fc01f87010e061bb44d8894303663a2c07bc28b010222ec3fa88e906d22cdc54d8623075e0ec4086823901ed06ce040883b14f2223201fc03f1d16020400f8555017e00fc1fc834f067606b20c2cb470f8a06120d6c3fb11761fd4480824e807f151405f8081007e06cc446403f835a02fc2a2808107f20d1401f4185830a188a01fc03f10e5093e109818506d2188c10ecb9b192906ce1dc8a790a222eb20d6c0bf0a8a007c2aa8081117621643fa88e9120220ec53c888d0776319c0d983690e021c0c127825d0dda26c44a183b10c460a2c07bc1d9179902fe2a28081017e1c0438189b1128622ec59c80f710d2223205fc545017e0fe41a283fb03e6030c2c7808111761fd44748873146e22341b4810b07061b5436e86ed13620ec431081af033a06b42f485eb1a5e10bc33840bf83520ee41df8bad043a02fa2c7c081117621641df834b07f21c0c4a1886911760efc7158545010203dc44645458102206a0c2c3fb07f2030c2a240fb87920612015c0fb00550abe1a082ae840b31043a9401d8086007205fc3f5040900ae216802a817313d405f401d81720072247c41d191d0db61b6848e86ef0f8c1bb43f7877e0fda2bcc227191515362958d4e8a770f64508403788ee))) (q (q (ReplayFast.packedGroup 6 0xec00f890e807f00a41f2883b07c621cc01d891d066e1574383403b805200fc487806b09e614ac3fb803b010a290c4394085805201ac042803f121e13cc4e9883b117600b43b6834504d2020a04ec3751751021601483e510760f8c43988bb077201ac3fb80850a5613cc01d84cb084600a41f2883b117600b43b6870113620f8c439806b07ea2ce40eb892110b2328410e88a4810b00b43b6870509b21c0c4a6870113621bb401481ff00d6135c48087f511d2243c21480ff17da080c0bd84c100be17fc25683af07620bbc5d780c305b20692041c3f110b101ae0148917005a01ac4468083123a08347804083805201ac446802d122e24043fa88e90aaa22ec1dd8369010a020c38087030dda26c44a183af00fe188459b8a9b0bae03c4080825517f9020e042832f01520da41dd81b117b60fe419d86610cd2197438680b304ce095469b81490c6e020c36a86dd128e03c425880e3033e09e44d8869102ee1b24271809d0a4e15f42bf844908d902ce54d86d50db626c44ab86210c4623ac2f485490e56109c2c54091911a024445d40a989520b445d84091805a00a4197883b07ce21cc042c26313e2213a035c069117601ac01483f10052245c067892100d61fd4474802d02d60ee41f183e510e620ec1a285c903fe0fdc1fe8425114a1c0c2fe82a114261614615893480d700a4016885900d624741068085111a2a0c0484085805a00a4035891d02d6142c03484b3122e22ec691883b091a04bc267406b917600a40348859005a018c22089170b5e0d2c06780d512422234035872707fe0fb4439406b8e021c144d88afd0c42134415e4069824e00a6014806b00d202a405c406980d200a401680851176051422082ad01f60eec05981a901be08344bc86b30ca5037e1dd82ad122622840a586b30fb2037c20d81f7041203c408086d50e02358474987e2828b110407d83bb028a25e438089b11672299c31089150ba60a842d241458882244c0678d8f123503ee444820d17b2277c22b40b381f605140a585e3016620da0a2c88705f620d207dc877113e228419a882481bf222448d87a319b62cba042cd2700d501a603580291a4e02e4014806b005a22ec693844101f602142c6806901be08341568cb70d6626841dc8b231069037e24e820d1a460efc3b688f511ba1fa444f82810e021c240e8854113621d9421f8621125a1c441b540698b52244c45080690e021db441b80df00ad021604283e304e2290c4e3838d02621df4067876681f7110451b8d8f010b08541de85c9068a0c34327891a80d702140a280850052110403540b383fe03f4370406b87ea020403588851212033c48682f10b5210ac44e4085805200b41fa80b3117602043f288f111b2242c10680fb121a021444e81a108760c840e8883286430f9411dcdc114be28443cc41d186de12743b683bf0e021c1414089690dda26c438c85411cf625fc1d78621089a050c11e85d71bd1068621b81a110660f9464e8390834316a43b680eb0e0103ee24e85db16721ed43d987650e362724696895b0bed02166cb8b0f1a560212059c0290c521e5c5cc80811212033c4864029805200b405980a907ea0684420820f09ea215410688490f82213424e80fb103e1d1452540fb841a0f2407e822101f60a044b282670ed21edc2a087a9125a0dac31041a1816600b401480a90102214445d84f514f6207c1df8855041a12743b682810e0a1c2429e87190eca13a457d843b0a2e35342264155948632941c840b3805a00a40aa88bb034202cc27a834b00c6074452580ed1a22035444441a1816613d453d823b034210ec67b423b8696018c42583ff15a6092c1348c1c83a3212c1a583ff0e121d940e881a1139210ec19041d1911220dc1e484308167018c01f834b0fca23644858997041a1274607870715a6127c05984270b021c6c2a38541152a34ba0aac0a9005300b401488ba80d7083c4424029805201ac0aa885310aa08ec24e85430501055603184af06960356633870515fa2cf2035c029010218a4035884110a213fc295815503e215ac29e86230f6e1b7c06a8b3682ab13fc17e80d581da2742035c02900c601ac29584ff0c520d2c06a81f10ad614f431187b712a6319c0aa83f880d7020475f88848053129c014885310aa150c533820d076500a62538495164a018c425834b15a60ffc0e887010e0a1c244d884d915fa1d945a3817b19960af4014806b177a2f240a584a10cc6244c41a81bb0ac9129e693849481ab14ac27f862907fe1c0438289b109b2188c0bd853d01da15ac2b484d508de03542534495896e02044288909092a242a25bc6290aaa05ac040885112120d2c03184b710662fdc1f28e1f0c3a07c43d083ff0b9e09a443544b786960efc1fb84b71139144607e8b32895f221c44484958a86083424f4457910e37e4444445181fa2ccc1c4805f0dba1b6c3b28957139224b4475824c828b0fd40a280a9041d051601f888480b3150c07e8b330712016436e86db0d221d944ab817508be35f42b18145091e112c2c34215842a21ba218c34b00c6212c12f864c883f04c408e878e87f704c41c943f1938e3a7a1f6c1f103fe20ec1f0852d025e073c1bfc03709a50cbe0ff80fd05f90c8629e8ce885f707fc07e83c906fd05360a684ce851701240218450844307fc07e8a4107f5) (ReplayFast.packedGroup 6 0x20b413182f7003a2cfc1058c750aea0e6217bc2f905ee0d1c16e8c74886f031c44583b90c3a33ac45c85cf078221c2060c42501b60eec4868429093a03b457b87370d4e114c39a87610e6226c413c816b124624342aa88fd0fe203042a189b3151e272405e8521175e01fc5bd442587762434061889a87fb18ac00243bb917224841fe80c711160ee41dd83c30782233441c88710c5604b408d82150ecd0ff649083fd018e222c45c836901da10941c186d50dba1bb44d886910e3a206448a80c711160da42aa87f31246087432b84371ab2215a21bc139086326145eb442587362334518892087ff18ac1ff897110310ffe063888b04020e0c36e8765086227221fec0c7111622e41b480ed07061b544d88a6708690fde29c8cea877f20e41e188b8876b0da41da42ed80c61442063c0c707910ba62998cea82ab066c37d40c787b2031a06dcae71229031e21b88fd11ca1fc449080db10e20ff41df891b197617243038651121a16b42148155195e20e437880ff15ee2b7439d87370bfa15dc4ab88df04ca22e41e283af06c60ba417681fd00be128406341f783ee237a1dfc9211c06036c43885c9086e1094486815510720e3c1258df31be9055652f83fe81b7248421b83bf121a055447e87f10c560fdc48d8201085237d4398873b0e6e19544ab84c919d60e3c51b86c511721174125885701b632a466b806887ef145467543bf938e0efc5fc83f7071910de490862b103227ec21b8921087316b4303443794221a1c3b344318a86248a212c9c714221d9c13a841b82620e321ffcdc114221d9a1fec62b12410fe6209840d07d62a9a171c73505c50fde098876687db248c00f889a87930e6c46643bf84ee09bc3b340b38c5602ca1d9c123182d0e6e00f892284830d0440482570b963bda078c0f104810e6616e867286eb1cc44b48e4086d70da4364436387620ebc0cc819b17a10d266d08da2866f0474756417d82fa039466e43358b36218a197c5cd05f2119c2c5432187be0c5629b861d09a61e9c006843885df0bbc2208603119229cc48188cc85e30ee417842b784ae0ada187c05f041605e2186c0fd1c250bf66428a13129a298457f80f302890bee3ce853910510bc631c838085df13e427a820e85c71d844d342d18e262bda15ec9f9070d0aa64ed88c8841f083c46842939342224a140cc9d106507ce0f983b084d30da413183c10701091610383cb080108fe10784c8846f14dc171423390c6316c61c42318c52083c5764029805230aa101c01f01862442099c10501fa231c29b88288173233c05c8203007201640058d9f04260f9c09940b9846602e4135886300b20ee4101887b01da092c1c486db12ae233c2d482308467233c101887b00b202e413580ed0772092c1c486db12ae218c72e8437046102e646780390f0a01641dc820310f6092c11980ed00b20ee4101887b04960e2436e8691023620a408b8809058a16a446680b909ea13fc4648c2b046d08ce1198606846f232c7098892846703b41c486d51362046c414811710121f5445f8aed144601fc1008450843b0ebc18a8620842b2a9430e40b38c52001202cc20310f600e412580b3042a08741358785022e046c41488cf10121f54461823309ea13fc46488cb0402016421a4233982a233405ccb151196234405c8de2843b218c10e82150166080c43d8039049609fc009813301da233c1b188cd160e1dd436f8639070d087610a80b3040621ec01c80ed0496046c3c288a906d20e1c36d8957160e23344678c15086e13d422042158166080c43d8a71040621ec01c826b0f0a046c52a40b3840600e4005827d1b3e091410a8123154a14dc3ce861d0126233c314830506ca069c05981ca842b04cc10988ce84072d9c1014027878a1adc35c89690d962af4648833f05f2198403d80268407092c0948203007204743c2826f0486218c4238c5b0b922024467821519821dd210aca990b16233421182150ba634642f842158b4e1104104c4f50995080e08e8a0283ef28a457b41db8a861edc31141d7825a046c3c241d1803e21cc31588628363140c65341a584b6211a0d0c1db0f45067e27a8d5f1cca26720c2c99312a905d64d689c8812302444aa416984ce35a20a2c51f0a3212ec0344127847e08dc2c240fb885224ca067c0cf122903be22184f081c7061444640e184c62a2a06fc51f0b3103561b383691121033e445856f114500a601482a88187007c0f240b381a608ca054c8e90fea24042e1845d13ad02460a58992810b20c4429405780ae2152035cc1b098501a62478586807f003c003879080770e641cd829305222b12016c243185500a661580af065205a41d3401f805a00a447487f51202007c44688bb07760da401d891d041a25e438087030e0a1c2437689b1128613643b283b1075e195c31086231b5200fc2dc83150a822f7c2b2806904722a6a034c3ef0c76148c392403b805201a401d806b1b4e03b429584f30996007c44688bb06d20eec0168037065e0e0c17e883b0daa07c453581ca807f03c40708174807700a4048801f805200ec01f83f1003d00ee00f802900762c9441d403b805a00a4035803b007e2474106885900c622ec26b890111d20efc3b68ab70e021c144b489b109b22bf45708cd701da03bc1ca824b05762b4c187834917ba195c03a401f8052)) (q (ReplayFast.packedGroup 6 0x12f439b895711c611aa013c91d0c56182402b8837102e009c48580ff0032145c0408889123a0f64315860701ca028c2b9842919e61312072c08111120f641c78817004e142442a83fb00c6015c41b890b01fe006428b824b007204d40728429098a1cc439b89b10d4e255c229844f1516179c21d81e5134a13c2075c1ef0819009e2a6801980ae20dc0408889123a0f6431587ed11c223e430e8025146a16fc4e0838f0a22092c43780191142060440b80eb138e36bc42a80630682009c43240eb807218ac304813512c6039405182cb0a123a5419980ea8303020444483d9123a18ac1c7851110de092c4e080ed0c12140c573890b03ee244a00cc08111120f6448e862b0c12270400c835b030203bc1df83428033020444483d9123a18ac1c78a350a22182402b82b10a760b146d7801915a21422158c3d9071e270401c862b12c609ec66f824313b6275202bc081111224741ec862b0352015c1c78377049621bc158861d1ce616fc591881712160d045da446b90de290c235834381022224092834287f702044e088888033271c00c8daf07f5151604e83628a5701b40c9443988a210e2293c5df0a2b2d4c51544959cf625fc14a8143180d0e661b483c307010df622884108643125412c40818102247215ec369021a042c07c8bfd179a0eda15bc341056d08fe20283ab095d031e0ad80b481030c8448580c7144602043b840c78642031c1fa823e818f0c84465890b0a2a205c08288cb08520df41518573057a145c262873712ae0e642c385bf0496098c43783dd06b22d2c184830308f60c9406342bd8ae610a40128369057a18742df894b0a221dd443786df04c623ca15ec3b907ba3aac15e45158a2a2b9c4898d130a2221bc13181f701da042c56488368a2b145c012836915ce244c2548429097a1cc439d836b0dbe15cc151885504be344c29c8837021613be1e183868643247c00f8a23003e232c277885505461534288886f004a0c8413444ef803e232c2a6851110de00944b884ef102d14461ee82150a9e2b6c00c85cf002913be03182690db62c5c1a0886489d303f41e6826306420e22247c09f021a123a26ac43d16c637744a544d189ea1c2c6af44c3881a0c740ef80d3016913064ac858a87f337a42c14007800e0fe21afc00706bd12ee003898e829b001c0a644b7800e1e7a258c0071d350576003815c895f001c55344a7800e294a24fc007144d12560038a148923001c4fb4467800e26ba150c00705410966003825888b3001c35d4457800e1162228c0071389110e003895e8873001c4834437800e1c8205ac00701690d8e1e2836288630f34740442b8a8e2e442b0442581fa342a1fec4f507f90ffe56b815f09f63a721fecb5b09dd03be2c684388053163401440eb8b1a03ba00ec0eb00390fde6f8801c87db305400e43c98b1a19fa1dfcda500390eee663801c87372c3c00e43998b1a30b21bacdcb00390c8e512801c85d3366c00e42ab88560072152c5a500390a8e5cc801c854327ac00e429f990e007214dcab500390996152801c84a70a7c00e413785360072067c2a3003902b6150801c815716342d640a38b520072028c58d0645013e2c682aa809b169c00e404b8b3e0072020c5a3003900fe2ce801c802316342d5400f8b1a110a003c03f00821fac05187c30022001c00780190fee02b4028804f0ff6179453985a50fe50106174803f8fee00fc3fd801f12a21f5a01fc0a30f860044003800f0fd600fc07386930fed00fe3fb80cf0022001c0078799009a141401f80c30fae18bc02087cb020a0dd457b404181861f5c067814b0fee013c02587db0fc201045cc89f5003a1f1c6f384290b9209941298e0712950136008800f000e1e643fb80cf009601341cc87d7145a355c01f85a9003a33846f380ed020a03fc12587cb15de1d62051c0ad00a2013c2f281370ff6033c1468ba70f021bac05680ab014639ec5ae4399803e1fea1bdc9810643256458342f787862d62174c0ab00a2013474e41018202339209bc5a70fe5039e3c280db803e1d5a067cdd70f9d031e00b82e48043039c58e401d9242008400e891b073623343168ade804324841e4801d12360084693890c80432064063888b05ee2064063888b020a007448d86290f2e32ec01088a306ea2dac28b8437019d008600e8cbb1032031c44581050fe6294c41c88b915ee0da41e18882803b24840108819018e222c2aa83fd1172036c1b48137003a0ba44868dab07ee20e2174c2e90039008600e802105d22432010c02110720804063888b01fa04dc00e85170b7504de063888b077e00861fb801d92420fb4063888b026e206400e8921004224341cd88cd064220e407e88b906d2124421b83fe8043031c44581371032041421b88b918be1b744bb882d0db6255c38e849d00410bde5f388568043031c445810511fa23943f8842913fe3604229802118e507d66488139157a10c209bc921003a04dc4868503099d04de063888b124204dc2aa83fd01b6007417b88391dc61cd43b0852103e90bde5648cea83eb26cc49141378aaa0012060c49d1aea26cc2a185230ac637b40fa837a803b248406383bb121a03b444588fd084a030440c8137018606a446683df086e22e430e843506d2317c67585bf0daa1b7436d845d0b9e1bb44d8869112ee1b34438821d03e6) (q (ReplayFast.packedGroup 6 0x12e61ea84b91dad12ee1f084ba8a53086c11580b48a0f14a4283874a81af0f6406b456785d21e822b0c3250169157611b860d044a156e488801f118d155e1108440814b0ba42184027814a009a2a8c25706821542102c0fd040906ae11b87710c1101960b981ab107a155c4888b2b0252140c03241ab835629744888e2710b5155e1a285c9184a1dc22aac3d714bd154632488db17ad152e31d84f8894b0da41e1810b070e303436a41e983d20dda01ec03d0949123e01e848e852f00f414b4549807a1f4a1b1c03d06c50bf601e82fc828b00f40a24545807a2522034c03d00d100ee01e803a80eb00f403a453f807a2dea298c03d1afd0d4601e83508a5f00f46f4452d807a3002288c03d1b61143e01e8d528a1b00f466a450b807a275a019c03d0065142601e8c7488ab00f422a4507807a18d2282c03d0e45140601e866889ff00f433244fb807a1982050c03d014113e601e864a89e700f45ee44e5807a2b1226fce49121d022e150821f011612260e780a50446000c0e58113034d0ffe1f583fe80b3052402c448784561142164c36f059108c63158230821f043c30444858e621cdc4d886a714ce0d92241c10b0c790d9603f8657093a1134229806113090c6e05788c085cb0ee452a8309060e0d9418d82e500260d22218c01f0f3908161a082570b9610c20f3c03d0f8a10a4031849d05fa1c5c22940bd823204ac05e80c314861e12078c01f103902f60618862807b00f407840b18c3a0854354403d807a02c40a48901012f0884304405985d2187201ec1e7101e016401e8881012e02f446180b10912120c480862b13b623c40b2813d0b9208120f3c059007a220404b80bd118614ec1ec89fb0d0e1cba04bc84d0162121448080bd118618ac573880f17ae025c38a40b191ea01640588a73120902c648080bd0161078e11b8608816301640f1820f0161078e461815382921822075c55303c603aa02cc90502a60164440801f0d0a230a0a9c0591102121c24284830496240400f88c307b218ac1518609109a079c26f88f112e2203c0318c4302a60cc40f8841289bf122424284831c4e10a472c8867089a16fc56d87170a2e29820f3c487090a120c107822103cd12961e2854488d7016432f43b3843e0eca070c5c901c111a62aa850688bf1554286422f8aaa08ba1fdc5550a150fe62aa8630875b155425243778aaa154200cc56d00310dc62b5801886b715a400c434f8ae20062115c22b0031086e10d80188677159c00c422984520062199c4f300310bbe27d801885d314bc00c42938a5a0062144c5310031091e2808018846f141400c42258c5e0062110c4f90031083e27f801883b7089400c41738c5200620a4c62d003101664808173029201620b9c1db109a097c107880f090e12145f388f10ca2276c00c88f502e62f5c46187150e3e09e436f86550d82137c2728b770c9217fc0a5882f06820e0444c8867077212ea107c487090a120c68b805912e22b9c0f3c8f111ea12a450541db807a06e60518005946a181c3148004836f25ec5e783188293240431780f1918602f600f8904807b00f4058c8f1091212142418573085232c201ec03d0032241448084ff003e1a34461403d807a1d7404bc9b1168e241201ec03d1d1a025a01ec6d512da15cc01e4097890e120c2af8c351202155402c8097105e06e40db8382812f121c2448483115e09a443384c9046e16fc66740598c56001201ec48509121642002c059003e132402c801f016200f449280050406006405e80f109ea025a078c01f124a20741068919107a03f404888a705d2216c12f8ae2817b016400f8925007a080c29b80bd1aba025c307861308820c8a05ec01f086902c67458058807b01647458059000a007c00c849d103a080c10684b311da241401e828908021c1c384871b0eca17e42fb89c908d21754287863f11761d3c61b80fd0a5100f600f892504060cec1a78019093a003c40e820d11da1fe44828573007a09541338cf7123210f40a480b103b61d743b4875f04f233c436f8a1316ae17a407883f8816315cc2e085d50eed00f624e803d0b8223ac2ea80b0807b15cc19d834f041a23b43fc8221107a14dc05e80ed1aba246421e81db0eba1d7c4b68a130079076e24e89c915f614fc232846911a902f61c489470e0a25e202cc01911a2233c00288bb00b209a412086db108e255c58383ed05de0a8a02cc019000a233c10781e7117602f443183e700b102f64688809105203f410080bd09ea091c464889314e6076c174865515c2211a05ec809040203f41b488bf0faa23441c186dd0d221d9405e8293119102f607e836907061b544d886570dba1d941008543153a2cec6be845f017a34ba149c8d31011091e27a88c903b6195470941e783ce0f0445d41e78772295402cc005041e233c43188bb0a6e00644688809066a18743ce82ef0126133c02c811b157e2c6c18d824706920ccc0e580e9163a079c149433380322344199844303be0a4e27683ad052623221a4c1a7016a034c0e5434387aa0e42152cd990549060e258829d0306287a165c009023e023c47d42a78ba601320c0c22706e1039618e82a6810315e422883a680af11441cd402782b60d2200cc0191196007c48f4019923a0204444862b07b2006428b802706b627ec5738855122625c448584290952) (ReplayFast.packedGroup 6 0x2661d6809901b1060e040815b095e06041d082d303be054c00841818292061a040ca1f096201b40c98081122e0604123890f143e12c4036818d124a03b453a81de8303020450f84b100da06342348a21005d02060368503010208da036c007058601b422883a28103287c258818d03be0204484816194e62442040c0071176288404080db0752223c16280048103077c06b80c714e6020206bc0d714e63ae2063c3c91079020600380390496077c3be891901021294443400783be05840c18283053206040d58193031a03b400380c71d72245c77f8835046e08346f08778818f06040b081ab03260634076818305320a0c0ef819f09fa0bbc49282071d222ce42ed883b0f5e1ecc290894d0da21262003c1830506001c0ef8161030206ac0c6806581da1652003c1ab018e058400381df030606040c6819300ca091c1d38451016e0a6414183b9017623643f28eb51166221441983690ae61b4c3c0877904b21bd4509886b1c1e08fe04e83628357060c0b080c700da0b1c1be418183060a7406381808307031c0b08007035612bc20183aa8303056c1d086330169019606381df030225c45398911093a0194290835f107905860b08182830f0a4c208418183be29cc49240c787ea2c140a48187047e0a6414e80c70962060413a81df0a861a14315888d040e3a3c41d8ee3045a1cc2149cd73095d09d631589168303057c295819e818f12c40c080c7031d08fe11f82cd048b01b421c418783be061c228840500da09120c3c1df074e056c0c384af048b0b543018010841b2e9c48c4207805e243a0ffc3c11bb5077e0568aaf054206c605381b08377042c0fb41b18bca0dd20d5c2cd030601b41be40d1899a382406881948317091c2a6898c82cf0f644fd881f0a761d640d18125168105861ab84b082a3047409884568223290c08841298292001c221821b095e102a088c9c70eb209dc20d401b8ee2006c42d80db0222223a077c60300090196254843d1169006e576811100ca080c44780ef10ea006c1a5849d1656207403181290bf2054438f876917ae114c57d85630846160428b82091322137448c41518caa1b045748dd519f104a61a5879512a6265a077ce2702ce096c488879516561b0467c881c80cb04444478aed07c6186443a8e27122203bc032881c82232dcc0024109821210cc15c8150810f0d7404383088037006c094881d040607fc41e8293022104a60d5801b841a081c40e801b107904461078987029903be06d885b067a018c1068111107a04bc6ae891901de0ef445e40ef81b6216c2008ab90e0a04fc0a58afd01dd044610680db10b60cf403183cb048a2ae4382813f09b22bf457480ed1aba24640a580ef856a229a06ec0dd0221036e49280ef103a0584061891101b60e4c6e38a3710ea04a41dc8337068a1724327820e81b7062c51b887501de20740b080c3122204a41dc8131023a036c492873913b60d142e4864f0ee105864688161164d067e2288b19093d062e077881d03ca24440b088d1114e04a41f288bd107a0dbc3b6870112d21b5c48c819f124905861ec8129938e28446e3841b0ead03be59381291cd209d40d88924810304540ab808081af047c089875681a70fac0b040bb8376243c0ef88c707b202ec42888b301a60e3c4e0896301da00e413d82430c12035c409813501de062c44e83bb077e11442738223009a392c209418b837621ac1a0825b06de192435b86bf12d21a4438e86d7121207d404b40ef817603bc48740d7921e02ec077890f03be231c57383d9071e06ec05d89c1007209ec121885110d60d042e48441009a24442e987be81a7243c0ef88c707b2102c0dd80bb0636103421b80d306c20c740f888b310a221ac1a0825b071e27044b180ed007218241d2818b113a204c09a82c915c2076c026868f08761a9c5eb40bb916624440ef88c701ae0f644878561054606ec43585c9017608ee24e82f4817702ec198840b037621ac1a3823b10660a8c2e487e511b2025c2218909113a0dbc197876b0b1610b4597803d0dea1e02197c94510250bd636c8a7c81770a8c2ed81bb10d608ec41983c50b921f9446c80bb0be61e243ca878b13621b3c50982f505f20cbc16e82d900ee15aa05dc2a30bb606ec43585c901761e542f840bb8546176c0dd886b047620cc1e285c90fca236436782f505f20b7416c8463017615a44d8856b8ad60934534456b8fca236404b89091702189a2b4c5c90ed62a622b0c1df118e12e61ec8af88887114411580068677066c0ce85448503102c206821b095d06ee0dd890e807f110401f41bb9222007c46383d517f20e4464e88330972204c07681bb0b7e187428b87a105d208042b441df803e24420ddc90f11661f9446c8911003e231c1ea8bf90972204c19d833106aa0d6422c88510376119c44e836f101a1efc2eb8063072203b45e0814b1212025c0ef8ae50501077e344868f13621c6c3118bdf0bf106ee19887e511b207c422184910436077c41983a7113a0dbc4068063093a17e450c87890f2a1e4c2168969136219543b2874115c22bec0dd879a8677244400f88c7121e0f545fc84b91026319420981f1072203b430e85170c1215a419d40cb86120c0c06581e0811b102c1f4808d08a107860f08560864f0c9c182456995f61d743b489b10caa2ce457082a310a1))))) (q (q (q (ReplayFast.packedGroup 6 0x87424e85f90682021c24a88a4833f015c452418382c601dc591887b0306233c0eb8123086a12742e482411bf6211c05183f71152174c134847f0bdd060e591887b02c614dc5858183099d064e131858a83071e7423a861d01de0fe20b1c1630a6e060c0b988ce830702c410788ce82c714dc0a481db02c6005c00a8cd9001a083c3c741638a6e187423887a708fa006408d8b1d0395051e0fc8147049e151c0ee415394b634c46b3414d8292187209dc4f709d903ae02f84e481c71ac427c40c989a61e9c35683948163187435484ca81530dcc312409182921032045c4c3081500fe2d7803e81130ccc265407b83da0dda03bc07b019221cc044808b00ee21741ec8091104202a441f82a30a760e44058886b07b237d439b895715f23012058c9c702621d22054c08b01120244410807710ba0f640548063016221ac09883908163148407f8cb281530ab4048807710ba0f6443980c90112022c0b5860909920e441c782b110c2258c42f89a1026a13d4436409180ee21741ec80890116024441f80a9025e21ac1c7824b03cd02a603b89c110b902460d483d90a76370465c407790e6024442f80b107be21d4054883f01921824044808b02d62f9c43584f50a6e21b430e8bc70f4e01dc08d812d08ad02c6410808b011208040548b65107e21841e182ec815321cc064809110be022c151835f104221841e180a910e9024606488730112024441080b1054621d424e82f50b7e37dc5e340b1812220841ef808b0192022441f80b110da124c43585370992268460840b1907e0324439808b17ce21ac27a8537029a02c42654091819221cc044808b012221b44ed886b1bea218439d83c30dbe0982048c08b01fa022410080c9061a024426c83b907861d846088517134e21d2044c87301c6083c435822102a601ec112813b011220fc045816b0c2e18545e38be708e621741c8838f01d600e44b1801903b604d20a9c87300f6089409d8089107e022c5e3805907b221745f380d310d504ee439807b0276038c107886b044a022c0f28bc700b237dc1dc83d9104202a442e413b90e6038c110886d087a083c43585bf03ca252c4b78b2c81c701ec0a9887281a7083c304408b8192038c43581e5011604ec43980e31002034c00f886310d6058c4358ae71a6621b20b1c52110420f7c10f83f2811704ec43980e310d62004069883f0c122b9c71b886d0952058c214849d10ea007c2a188631b12145c290882107be0c8c04585d082c72b9c43a8e8510d904ee43a880110e608dc00f8bca81c72004064897110e5034e43a80d310e6007c43180e3044a04ec435800710be15cc573886110da0dbc2548600827708944b840e39cbe13f451740d3811203260e88874815303f430480a90442276c241886a815321b472f8a75041e21aa044c2a310e501ee43a801f10c501de26b8a730775019603d807706de08fa02bc8590276021c0c9808710b2034c09d80570112245c14183d907e20e44032890e8113021c1bc88590276060c40d80e307b2032410083f1121e14840b189251a8e14f422f84ec810f249442c818300ae02a409d80d30356243c141881b03620f7409480891696021c2308a17122d021e42c813b07ba04a40e9891704e60f740cf860f010d074e0698283142e015a0d8c29d0356243c40d808903620f7c2488408836321cc446883b09d2206a06cc9fd00d9034e0c1805701a6036448781ab903622ec492888d06d21fd44748b390f6e1ebc36f894d142614c44a540d981a6216409d80a900ae060c40d83a50113223445d836908a212cc06c87b70f5e1b7c37a8a13160e21cc1ee81b1078620ec24682230112073c0d58d6f032e09ac6ad41b186d20ec40cb81ab1b2220ea0d5c3dd0a6e088c6e640d996722492069c8590276034c0d5890e81a7034c0e98ad1122e092c02b83a9027e03620c9c3d90251034e342813a815304ec02b885906b221cc06982c10d0a02a2069c85900ae12bc1ac887301a60324054c0a9111903260e9868481530de458387750dbe064c45d4057827621641cd88590192015c43980a903570f641f840a99176249422880b7111a0da41e0819301521b520c9c269111902a637689b1075e0ec410e81f30c460b7428980a88193060c40d890f10b2015c43988bb015a03240c980ff01c5064e44681930ee625dc57b891715a20f6474f41938972237a064c90f06d2098c1e084df1652038202bc05706b202b45ce819315a21e3c537826b019203dc1ee8308832702b40d841879dc6042c524418390b2001c09dc13b119d060600f888e82c306740cc850a82b7007c41e413b803e249206bc3eb075502661b481fe81031ebc533406d86d213ba003c00703be003c040815f143e01b42588193031a13f401c83ff08c1020606b892501ae001c04c81df0496020409f891701b2243c539824681af020404c81df046e140c09f80070496035c0b080d9887a2d8c6ee8c0481af0264040823702ae001c12581df1dfe2fac2148573110e161c3b989771612129c41a4099848a02641138438813302040ad84af000e077c0ca809908a202d42048181143a0e2c0088ac101ae036204cc007032a00e4040815b095e055c0ef80990f1e00444ec409983060654253808102b612bc003803902ae0364138826d08ae026206cc007007202040ab8a310275) (ReplayFast.packedGroup 6 0x1dd439d810b15fd08666928ba682bb02bc10c815c845f0c5c51541f3860201da0efc25f0731069e05d888481e3077c21f40a79036069c4098ea7014e01dc2e48235103a08bc3fe808d100a201c5f4845d07ea1ee4405825101e21ffc12d81f30b16108c10488150a860842117c0a707ea002c0d3c0a700ee207411a85c9103609440788e270ffd03c611d82a2814f2fa42e780f10ffe0d640538adb1035029e5f485cf07ba08d4308849b08f62e244ba80a7015e0c94117840e81e30f740d380f10496097c1c78802834f08d440e8be90b9e2054533881b0f6a2b6c3b28dc881e303c440d82510c1103c640e8be90b9e03c451a881a81e3135c11a82ad015616bc56d84f50a2e204c53084290e2e1ebc1b2408d846a206c12487ff04a203c4517824517d2201c0d3881317ca389c12980770b7e0f74046835506ba127a0d3c45d103a09441fa82350f72202c25989db1d4e069c40a87fd0a86084456c8076842312742e483c50482333c3c487950f26175c2ef89b10d9e1d9432b833f0421094e11a849d04a22a2c713877300ee1d9419082590ffa07c451c42518c5603c2127c3e300ed092640e881b046a007c404862b145e0a8c2ed849d14e6205427a881302ca16fc2e4807717d20f741ac808c848b092c5c28685100509062e48bbe8423127427f824d0a161aac4e48d75042108fe228840a83e70f141b7876b0eea1bb44d886cf1b0a07cc032819d13c60d1c17c4235903608d4078c0f1101108e6070895904d108d611a823900ee3a5c56d4239846a08e41078813044220540b98be9047e200c1ec89c1071e03b412581f6847f098c0fb80ed02161ff46fb81db07be2b1a11cc1730c1108d61748be8837f290c03b40a18786028428586c70a3606740df869d0d421bb44a383b5071208e416f4227871e02e41c8420d8bf20c442f742079cba01020ffc2e90b8507d600b800d002a1082012c62b07b2270430480ed0882018c1c78025049607fc35b86b90d7e25a44a68a130d221c740fa8aff041e24220ffc2bb057e0a0c198804d08b6102a009c25b0682127400941f98ae62ee453441ed93b2013a0f5ce651abd07a6109880881cf271c07341a385d20a24551418186de0eba081c57b050e35da02dc05b030103ce12c807680b7223c00f887b00b6200c24e89e515ce221c7068543054625c442088850852389c25480771b120f7428b866a80b7223c24e801f10f6040c411805b1082279415182f50b7e37dc4b3405b911e007c4f28063111e0094081882300b6221424e801f10f621f43e484291c4e114c03b87150e3e1c5c19089690dda26c432a82fd190a21dc31080f318fe0944311836f04ba175c0a18bfd0a820fbc1db410380b629b4442405b911e127400f887b0966016c4438543034621dc08181a7104608044f041a78642002a0d1c05b110e2cc4447405b89ea016a081c88f003e2792079c063061e05dc63f810301e6143c1cf41818302069c02d820f110a088444384a9046e200c0d181e90cde338439b82a312ae210447186f900ed07a607680ff10460f7c0ed8c62834f0ba44b341a3834e279202dc05b0303060443d405b87ea016a0b3c40d08262de40f5831f016902461ec82290121031e063883b07ea0ab4315853b188a0a8c0d180bb02ce187441e8aa30bb628dc1c782e900ee092c2e48e5882cf0ab40b387fd0c560a8c1fa8c450b7e07a404b8129106a20940a584d483d316fc31582a307ea311441e85db071e092c72c40c79076031c41e41e587ba01da063c8230c560a8c1b480c703ca20d40f3c221145d07962b9862b165e1de433a84a901a620ca063c62b0546176c41180c7093a2b9c4ed8dfb0ffa20cc03b810502ca0d641ee8b4b0b7e104c56d80cb0c42145c125828f0f5d068e4e381a308361d620efc7110a91077621884c883af17142e6850483a7150430f41d18a3212f20d5c4bd095a12ac2a241a7803e006a0c9c3c51b0a027419d41918956147425e418f831e38540c841838dbe284c5c74163868e2a4a06ec7750dbe021e13488a880df2684454405b945e21ea005c00b00ee01bc42888c7121e36d403b8341010e221412b87e511b206a42e481630f121e543c582790dbe1b045098649167a16140c98c551026016c2fe844715ce0e1406e890882c701dc043888502c61b6c559802482c717241a08257162e255c15b8649167a2c1c0c982831026112c57385f308820a9a043c0bb0c56243a037c90f118e36d425380bb0546227444288b306ce0f041bd400f95ce28fa005c07700160f7c1f2887b11520ee400788cf10f60da41bd82410372211a007c8cf0a0634fc21182630b921304134400b82c6060c007806f0a6e18ac30e84c9062a04bc08d8e050ba211d41048e0d001501be0c1800f1cf22232009c5c91a35003e0c181630a6e01dc1bc8087062a18ac26784d3006e073c0e683b3042e1244111840703d203a41fd81a709e20024009843b001e01bc13f81ab0363094c16641ab9036154442c408786f2060c29b80770236021c31580250c3a16fc0d58e67001714dc315861d002e11f4151800b03622c4418d8249063a0d220d8c4130816361c24841ab823604b422b85d0810f046c096878f02c601dc11a8123117609a436d871b12ae1b544d886ed12d2098c2e4867b03262a64216836907820de43fa89251036)) (q (ReplayFast.packedGroup 6 0x3b41c782430496000c2e487c11092010c46f842903ee1dac3b9876f10a626c438e89770f1a079c06f882d1cb212742ef85d70536195c1a3850a818b0314001815704f600e41c840c582ae0e3a005c01b003e211c0ab8b2b0ffe12cc001800b0c56025c4ed885301a6150c062415787b2043e03888468167055c0c7408b87ca025a038c01f00350086059801b03b6022c010801f02d601c402d82a3000607a41ec8ae70b9210a47138caf07a2214a038c01b03b6022c087823904be22ec0388097021608ec0b3c6df00d901c6087801b03b6022c11c80211c4e079405e842915ce0a8c10f82b7081a059c165848500e206340768af717c61fa40f6889e8473008457382a310a6127421484a90a86362428b88bb019a0ad411bc2710bd908be22a86c684270f4c174879c842308e445d408b8036076c014c01f02d600a402d800303d2172404580428053176c2b9801f16721ebc3d987b114261b44583802909523a3433b4029896608c457388c9017a079444f831910a60b8413f80290825080e707854483db11ac38b8429093a114c030844d0f5e1d7c37181ed0bbe175c0d08501130a14b44d941a183422e444e441ed88d61c5c214849d08a61e2c3718983056628aa0f1c5b517f9061e2ed8164819b0da42a184b304c60f040c38097043e0f7c209840d06060c7c31180b5088a033428b848881831b5436e89b10eca03020edc1db034d06fe36a89b11c9e2c4a0d3c01b003e231c6da8ae71212069c0df816b0c1208dc12f854303c62e7c28b81eb9a1226ca0f1c01f11b21f940058a0f012e109c10888ba837f006c00f81db1b6a231c4288ae70546242453982290aba2cbc3bc8a13037e077e13f81e50825076e5188212837f069c58380a2835707ac67441238246025a0bec253012d056e1058d6302f504961e383cd0016025a010c17303c500660108018822b076c04b401b8036249207dc1df1175039e117851481cb149c1a885f8809f0ca402740c7817a029a04bc097107502f60f280f309620fa414c840a812f20f404b80e5106602f440f801f1052031c02d80030682096c2e48e2703ce078c41a87fd0562018c68a8824818f007c414809701ca20cc2148609017a207c5f387fd15ce08dc41a849d0952150c5078d890a2e031a072c097017a207c06989710ffa20f400f80131052122c06340978c56025a065c95701c1031e15a8271154502f604b80c7104d025e0ad88288117092c131868500b500a64a58c050b7e092c13180ca804b022c1d3402383da0b4a001c029017a02ec07280ed004a025c08a80e704920bfc0018c4f024a1d642908ae70efa12a425f87350ec226cc01140978006029c0734043953230343b5400381ce025c01480bd017610a40d580e501da0094125826104ba000c5798a610e6e1d7c3d789570b0e162c20e8575196635ec03f85c70086017c1264003804a05ac01480bd01ce18245f2824905fe039428b80fb00060c142aa821702fa10841bb84f0835702f426440e7804a039c0f480290ab6308c536882881870b8c5b540bd817a18ac07381e8817b030c05e82610571030e01480c302e3156c1fa8db48187030c0728119004a127409e862b105102f60b580e5005204d412882ff193a18ac05e40e78052080a072c24f0721036e475858b13fe161c2e381450aee06aa03bcafb199a2b82014c029049e06fc073813104c20e32014c62b005218242638300805300a41278171004a18ac0df89c713b62cac16184b7014e1df4097854300ee03161008ec2814b10ec38a8ab0812f09241c74029803e006e00d84c8804b05cc3048173041e08dc01480c5012e181c1808245014a205442980ab004900a60b98609018a05cc04b820f046e00a444f80a5138100a6062824902e6025c1c882f9005103160b9830905cd02960b980db061202940b980e5018a0916124825d050209fc209852916920ca416640c582e6031407d82e90bd903ee12482c3056a04d4138801481cb0884156802904920e3c1258173017603b4072857301f503960b98249071e0ab42ab824508260394725804c85a3052c5e0424582e609242ab85290532102c194832d009903ee21482d08053092417f81730051036e0b9830901b6234442d80d30c12025c1248911046e246417f881d072203b407d8029858e00a41228c2a81f7018c25488a7029603ea184c0d304050b9e46880a5849e02941e9427988ea11e4265411188262de418f827881630b9c058400b85ce002a03bc11100ed0c1e1938076860b12ec03b40cb819601da181c2e706350b96172807686030d0c03b42cb859601da158c2e705610bfe5fc807685fb0b9c4b1423385ce08ca10ac21500ed03de07b807685f3250403b42ef86a601da176ce4700ed0b865a58076859328dc03b42c788ce01da162c2e718b50b0e2a7807685831f7403b42bf88b201da03ec07d00ed0ae64f48076856f2aa403b42b595b601da153ca8100ed0a76170807685330d5403b429385fe01da144c2e70ba1023e0478076850f0f9c03b427f86b201da13dc2e704f509e6173836084ef25d403b4275860e01da139c30500ed024e049807684e3173c03b426f860601da136c30900ed09ae135807684d309bc03b426184ee01da12ec27100ed09661ae807684a70f6c03b425187c201da124c3d500ed091613285288477) (ReplayFast.packedGroup 6 0x176c21487f511d2067c14880a906f2056c059802b01fe19bc26288bb0bfe14941e281db021b0cec1d840a98036243c2e4894b0ed625b45d3819f052226c437685730bb61fd447480c506ce22ec03d809906d60ec4054810b021a189c25581d907dd02ee0b880ba812305241ec809081070f64041401988fa00620ccc62b0545056e122800b142212044e040e7921e05ac06284df0fea23a400d82630b92067c0bb86d50dba1b6c4b489b10d2225dc4ab871b105a056c07380330a21050e1e2836f0302050c3104161878a05840c04193808627020a1c5b90325038e1ce8143052a0c3c07141678816104c111845081af0a0c06b403d84c62d3401e81670ee900f60838369079a098c5a6876b0eea1bb4367833f007904b6096878e82eb0b24005416d827e05b40ba4183851a15cc1b3825f14b62dc436a86db12da255c18c85e90b0905761e1825f14562af4142806f0b0a10bc2ba818e8243347440d4079848a04841c8403189ee00c403c815d032a12bc0d884b082ef03140cf84df1465002e0058858823f01e401882d4804729fc0114113823e044c3c74173930a1c442a4820c82d310a439d877503a215240b48b03021a036a047c08f0f1d00660d181cf0032072a0abc859040a031209ec249010504d60018185103504ce3a381830e7d04ae13181ba800b001446740ef82fa03ba088c2710255021e0d18086812308a4088809081d30b1c2438094812f087c0c680e9012d046611d8093039d03be163821704460afc11f40958816103414c8528806b09cc13780350129037619980aa817f251c3b78d34813b07d4026407b91760f040624069871e270417e80390269015636a86dd0db61bb44ab81811b0a02740ab82d9033606640ce852f0b161734175806900f6015444b40b984c6042c57a83cd149102ce06283d9017d022e12782390c39021e127861c80f713ec28581d7192501be12f8a851acd0016002801b00de022c43d808700f6211a037c1190172156a002c08b10f601bc00240ab84f2336203bc06304be03f41008b77140a01dc34584d90a46284c3b088eb1c5e2722037c08b10f604642ad80a3108e008440480ab066a01ba055c205002604f4245820f02e602c2037c1190ab60084404808b10f6028c423825f003601bc107854d02e6077410980b309961b5436d842308de26c458b895706b619246b3853d0bd2187a037c0a3108e04642ad806f004220240318397011621ec12f801b093a02ac454836901ba232422080ef01da03f41288323099d03be1b4806304be0e1436a86dd0db626c4348871d162e195c03f817702722f5c15d84db052e15dc1b540dd89ea357426580ed08460bca055c517091604cc5e1406f8232156c5b3801b0232156c04580a300de02e427a889310f6211c6ae80ed037e296a037c8930232156c05c81e9119201bc00d408b803604642ad808b02e6037453988c909ea01ec05540dd811605cc0f4801b01ba232422080ef108e06a40378892835302b415240ef811605cc0f48013000503760f4808b02e6127400185c90232156c27a83ed108e0b140318a1908462d9c104408b803604642ad808b13b6232453980d2811704642ad82a90546211c0f48003003604642ad80b9093a150c12087930eca089c4e48201011502e60b980d280f704642ad8a73119206ac03d84d0810f021c0d4894301f5021e2b981c5169a1dd436f81190ab6122c04380b9066a15cc0e280dd1699021e04382508173097c15685730232156c30e879d003603bc26784cb148e11dc15780b8838b04642ad848b04be0ab42df85c904a218743ce80ef099e024c52380b981720b920d4c7af008d06961168688827b095c11986bd016504660f4813d108e04645f3887a827b07a408c887b020a04f44648ce1037104f608c887b0966006c11882a30c12176c1298221093a059409e85bf04a20bec30e412b812609b208cc1a903d2000c2e481190546211c0d2812a823304640e28c4482330e3c12581e90352000c2e481190546211c095c2c5176904661c8838f049604ac5088119038b05cc53681e8825707a44238003058a17245da4119825604643c241a9838a006a0b7c5c912961dcc38e8429087a33840d4816f089d071600181c504a717244a5876b0ede25b43c68b2f1a5a30fa0e2c5db000618242e48165093a05ca055c0ab0c1506a62e484d4826b06a409a40958352025204bc1c5012d072e0e58096839b073404b41c98392025a128c287012d085e10b80968387070c04b408f811e025a08fc11f012d04b60968096825704ac04b42238446025a10fc21f012d093e1ef8096848b0f5c04b41138226025a08dc11b012d046608c80968243048404b40938126025a11dc535012d08e629c8096821f0f140874065878a0192059c07105e1002600480b2846701c411941d189560742117cb9f0ab504ce0388132830b000c177415182a21e9a059c117016503ae0c280eb1675011e59c801a804b00941d24045808a011c58f87cc809f0b54166804f014507de06289551149073e0e7809683b717142de41319cf61eb417b406780ce0a82025c2650095047608e81310ef9063e1d783b105be0674117416185b60b742a241578aea17142c2412f8a9a159a087c3af1b0a0b640b040c580b62232021c12f012d002e087801b001621440ab80c50722))) (q (q (ReplayFast.packedGroup 6 0x188c697855900be05ec3f38452804b04143db87af0dbe253450985311b01008e00d8b31020a1274214800b15e632cc398873b0e6e1cd402f89691362051c353871b0ec203942268e2d01e1006648780011036015c0cf87f511d2006c03880050016176c214849d14da05940ad85c1018a04141b380190a5a1bf401183cf03ee0db436f81688033006c2ed849d02ca17042e384290ae6131465987310e76017c4b689b1028e17740e9850a801f05d4062400180160614062801b00e2001400088590f8221443158429017a2b9c06a88530952150c53381eb13961ebc28c894d0cea123c57b4001801e0004487817105450006007800b030a03140dc8429001e002c0c280c5003623a424e80010a422c2439b87350d4e1c6c3b0844d0fbe26cc6ba85650abe10fc0ea81728003127400d8071000a002c2148001122e11a453380190f6a014c69440018016127400d87f511d210a40c280c51176009402984530e2a1c5c37689b1129a284c32b8623013631f403f809f004e000412a80da804f027c00582bd01be27fc1338544804b087c0f280130226063404b8159011d006610f81950226004e09b82a6801f006c009890f02e2003a009c0190025008e2b984290036176c24e8cb1083201240b285c10b8e086431082910f5e25345098c9903a2080a00cc0290035004e214857300e20014005827f030a0314008849d0026042c2908b0919661cdc02989571315004e0f2800704fe087c204802300a6114c38a89b1008d002e01280130036007c002822500160ab401380c500421824107801907b201a2013c0130016009400c82050059004e00d800b004a007c00280210026029a005c01b003e00140128039044a034c01280270016006c00f8005007208941518573004208d40f385c9017610a44a5816f0ed61dcc3f488dd0dda25dc00c83d9032203fc01581290cde131444f88bb095a14940b04039804e002c012801b003e00140cc801b003e00140138025001600e47008a7307b214ec4e3811d03f500e601380250176006c013800b004a007c002849d033217240c3801a804f009c01c801b003e0014012822501a500e600d801f000a009401384b3018a098c2e4862b024a276c24e8dfb0546214c2a180bf1c41009e06280270036007c0028025044a00640f38021046a367401c82a310a204ac0424027818a009400d801f000a18ac013849d1bf60a8c42880e114522c2201cc0991175009e012801b003e00143158027018a1724127849d1bf60a8c428884301c21dbc3c685f90662059a013c0c5004e0094131836700320f341bd838103721b6c0658850805b008411a4019804a006c00f8005044a0454127808700320a22013c01b004a031424e8dfb03721f040628025003612746fd802703722122013c0c500f6013400d801f000a009424e8dfb117618ac0dc8a2f10a21ffc27e80cd10a50096012801b003e001401c80430292153401383d90c3a02c414488bb01ba03241238151122e03b440d806305a222940168684804f006c00f8005004a010c02a854d029200e415684b30fea23a42e480c502ae049411a8229048e062c1b8853d117600f403288a5004e019c2a9878f019e2aba032c01b00ca25ea021c0390682009400d801f000a172424e85f90f2a195403680c500f2229434289c11386010c20f881b0486018c1008dfc80f3006c00f800500da031401c825b0b9212741a085f90f16284c2c5842d084e1e244d886ed0fea23a40908079028622ea036c5c9093a00e41a085f90f1a096c01284b3024a02fa01cc0250966006c00f80050b92067c04180c50072098c09283670a9a0154036881b01fa0e0409986dd0db61a444ab858b0b0a108c2fd8089122e052c5a8844709c501b62a6801f000a05241b384b3024a08a4123834f06e214f4032838701da0342032ca630da901560a4824f022a021c2e1801988e2006201cc19f004a12cc3fa88e9018a0494026881b007222ec24e801b1bf6067c1b3826310b200943fa88e900aa01b4076810701ea019453381eb0f6e146c29186f502c1019600d801f000a00c448b404d893a006c6fd836704c617241c080bf0daa1b7436d87610f1a1ec44b4869112ae058c10681a10b161614288842d0aee038c31b4039804a122c00d801f000a093c40d821f02460dfc0e74025921e006c00f8005015201341568e270b5e052403280c507b20244452838f0722009417e803908b60a7c3c740918682006c713825b055a007c00285c9072e02445da881a80cb0844487404d921e10a43fa88e90036007c00285c9033e013405c837902b60f640598caf11761bc41b783c500ca0ebc16e80e7021e07f41a3805f094219b2073c525092e11b205cc01b003e00140cf890f018a098c07083670ed61dd437686df02ee08a445d807b070e0ec4076810b032e093c0d181c8809b243c00d801f000a01341bc815b14da02ca026c90f093a006c0cf80a9085223a400f80050b920314073826301c20d9c40d8e590ee61dbc05c821f0ba6177c2eb871d12ee1d943c6844d08a607440b1843b00a6013423484d7087e2614387854718621412026c859032a044c09b804c8153243c00d85c90bb615cc4a5876b0eea1dbc4b686c10f1a06b405483410be6112443240a98036007c00285c9121e252c3b5896d174e1dcc4bb86ed0ae6) (ReplayFast.packedGroup 6 0x2c01a8057055a00ac0058019006a05f42e1809300ae0ab42d7802704b20a6424f4027860e012c13b40198016009424580370036006400580251176122c0148cab004e031401d85bf04e2010c36a876b02a500ee00d800f19560ab400582b50b5e0aac00e80630149009e0c980248033002c00c8c610052009400588bb003216fc01380c5007600f43e081b90fe900ee00d8369001e2ce417a87b709461b7c3758101007500f60058025117600a40078027003209c42df80c506d20fd424e80450daa1c543ae876b0f120404106803d0f6e1bac020403d8036003c24e85ef0bae17e410680050016195c04d803d06a2141c6b184651bd5011600d804392d226c473d86210506174c04e40198036003c014800b004a22ec245816b02fa0ad445288590b86268413f80930222245c13b827304d602bc16b801906ee134c0e6849d0846065c4d48c8309e21bc421d8b42808339ec0938494807b003c0058565041a17e4105828b06a100ce05680a3040d00a60538025001605f410f8123004204642e14025800a002c4878171004a08ba011c8a500422012002c00f0966000400580230006016c12f801b0066148408580051a02080414784170866030c371868b0ebe1ebc09c8425193e22ec1e1807f09e6053c03a4005804601c4002800b005218ac06340338016008c0388005006600d631580ee8067003c25980010036002c011800300b6097c01481051a02105c21788bb06d20e1436a86dd0db625a44d8869112ee255c022807f0cae04e441688eb0a1500a600784b30002002c011800300b6097c0148417083a050470c40298052006c00584b300e20014011862b001e000c02d8001100a1f34573889f08d60202014c00b0046000c02d801b096601c400288bb06d218ac00780011956029c57389b903d9008e014802314da003a014c023001e12cc000800b003601c4002803302d6031426f8a8311760da41c286dd0d2204e436a89b1177625dc6808029085e12d428b85191c3e085c11180b506161e9428440338d0a270413484808053003c2598001004605ac00d825f09be3404147842f0d161ebc09c88bb06d22eec03f83850dba1b6c4bb8957105a23ac2844023801604d406280230216003c29084b300022a0c06c88ba8047206c2598071000a087c0078001001604d454180c503ca1fd44748023114a22ec1b480290a32147c0198943142624ac1c280f9028900ce007801b0d721ebc32b80330812114405b89e28067002c19882bf01ae315a014c00f0966000400d8071001604d406287f511d210a424e846b0e2e1d7c3d784530856159403f80610a7d008e00784b3000223a43fa800b026a0314007801b08d607b43bc84e0801f002c0148071000a003c4878225025e08ba007c00f0042002c0388005004600d2015c5af007e110402040238016003c0c288bb004603140388005045203ec36a86db12d21bb44ab802b008e2292015c0230016003c0c280c506d223a401e815c8047002c0078071000a08a40158858801f08d40058071000a00cc007811502fa010c112804917ce008a024c27f0825010e0058071000a003c01ac17d0292068c03e400f9176003c0388005001608d4019825f01f60f0c1b486d50dba1b6c376887f0d221a8c4bb8957006a01bc2c28c55085e10cc2ba8369078603fc565810c806b002c038800500660f0c1bc80ff055a16fc0f28149029a016428b8109008600d40f282c7184100d60388005001607c410d85290456070415f803500e60a74136800d04f9010e1b4887f0dda25a41e1800b02621cf40aa8abd03020a140f14033818a000c124814903fe01f2007c071000a002c11a80ff001e0f0c1b48c5f0daa1b7436d89690dda21fc4bb89570066012428b80430262060439e8313047a00f44a5849504ce10cc035403d8b8e170401e4043829207941638042807b0da41e1800b02620604189803c8093002c038800503ca0f0c62f86db12ae0da436a887f0dda25a40a680490b7e04c40c0873d12960c4c11e81b3092a1abc133843313da16242ba82de8067002c0388005001e0f0c62f86db12ae1b7435180ff03e2086c294822b057e07940a480330a2e0ba40e08073009a00d40f985bf046e03dc1258a990545013603880050292002c0f28325012900ce03880050016003c0f2830b029a16fc019804983ca0534138814901d23082019c3c318be1b6c4ab83690daa21fc37689690262060439e83b1047a06744a581b3092a1abc1338032808f052407940438056210a014c01b0052007a020c32b008100f611e818e80730924001830105fe107a014c00b005100de4528c61056900b600584cb015600dc13a401f803e0012015c14903bd00a60f2814901a6153403e4027800604f200cc11b025900060008071000a002c00c885910a21ffc3158a6d004708dc04585ec8033002c00c8003018a06e400c8001003601c4002800b0c56077c0f88023045e145c2758afa804b08e43d04023803601c4002800b000603140118d9d0a42031445d83c316722e2c3d74023801618ac0ef81f105c207942b9801b0006031413f80ef0446078459c87b70f5e195450982ed0386024c15a82150526013c5f4805315d5006600d8071000a000447487f5121e067c40d8019085229b40ad80c5020a0d9c01185190a3e009424e86570c42)) (q (ReplayFast.packedGroup 5 0x4c005801b003e00e40628019001e001c0108027011a005c00680150dfe01da003c00b0036007c0088039018a004c12f82ad0032003c3fa8023103622ec1e18369000e245c2a18029070e00ac3da87650b6e26ca015c9170036003c54e85d3007d00a600780190182006a011c7f50022004c00d800f0016007c01c80c5003203f4100825f01f622ec36a86dd0db60f0c1b48b350dda26c43b2895700ba087432b892d11d60282009c0570026007600d801f001e18ac01389db14e634f2009c0570066009c2f64011800a004400e80131025007600281a7121d004e00280110032006c005890f0006016c00780010fca01da008c0110036007c0058e33006d0046009801d018a00440108027002e2fa400681f5002a008c1fe877c804f006c00f800b04e214cc15a401180260074062801b0032003c008818309c2176c3bf81b70eca12740da40118026006c00f800f0016216413f81e5004e206c0088a73122e13dc08f802f022e09ac1678051118a00b2013c0130036176c00e88bb0032031407e801b078618843d581f68047006c00780190a8606941864013803a031400d8019001e004c3e6802300ee22940dc88428027006c00e80c5003e0064007801304be009c01088bb078630f40534027803a0314009801b0032003c013881b01f61b544b489b10f46299c311813f122e14f409d40278036007406287f50026006403b800e8027007406288bb0026008401381b90ffd009e00d800f00320f0c1b380fd13420e0c0dc86d510a613d4727401380360074062801911760f0c1b3800f10b200a440d8013122e150c53387b70f6a1bd43b283b103d606bc4e440138016006c00f81e5001e13dc018802f002606240bf82c1004e13b2014c01b001e0074062801911760f0c1b3820101fa255436a86dd12d21bb44d886911cf608740c08da9047a03aa00ec01b003e002c001813d114a3a240058003114a04d400d800f003a2cc448b401d8036003c00f800b0006229409a813d00320804031801d0d121c543ae8ae502f22f5c21d816c803b22ec00580030036007c09e82ad0b5e0072004c01b09ee057c0e381bc800f001c27b815f00120efc629402783de0dda00cc01b003e0014005801911b223a40be848b0c560ad410a82c304e2009600a84148033002c007801b00520064012848b007222ec0628369006a1fd402b8a83004e00ac54c8e510ed61dd419c834d12da26c436f81030cae04046c1854a805715cc1b4801b001e00ec32b802a80771edc3d786df142635e41c2402b8b82171c00d85db001e01fc53481d31c5e09345d285f700ba38943ca40278016006401a80f70032) (q (ReplayFast.packedGroup 2 0x5c0068024800300440028007121e006c00f800b0006016c00780010fca00640b880bd00ee204a003c007003a001c00880090046206a004c01b0016007c2ed800f0fea004c01c80c504be006445d83c306d2002448b8543153a07e43db87af0f661b7c50986d1070e2d344758103020e171c28640078022) (ReplayFast.packedGroup 0 0xa000446c88e9004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2296213 : (runProg 6 (evenMask 217) (s2296213,get4 s2296213 0) p2296213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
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
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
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
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h28 h31 h36 h44 h50 h52 h56 h58 h59 h60 h64 h92 h100 h125 h126
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u61 := (R u125 Z3105 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2296213 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3941,(R u1 Z6 1),(R u1 Z6 1)⟩,Z771,(R (R Z1632 u28 28) u64 64),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z267,Z4023,Z267,Z267⟩,(R Z916 u114 114),Z1958,Z3425⟩,⟨⟨Z454,(R Z4126 u60 60),Z454,Z454⟩,Z1123,Z2262,Z3614⟩,⟨Z576,(R (R Z1310 u28 28) u58 58),(R u50 Z2560 50),Z3792⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3961,(R u1 Z38 1),(R u1 Z38 1)⟩,Z797,(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4043,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z952,(R u56 (R u36 Z2030 36) 56),Z3454⟩,⟨⟨Z478,(R Z4159 u60 60),Z478,Z478⟩,(R u71 Z1165 71),Z2342,Z3661⟩,⟨(R Z620 u5 5),Z1384,(R Z2643 u113 113),Z3854⟩⟩,⟨⟨⟨Z88,Z3981,Z88,Z88⟩,(R u1 Z830 1),(R Z1813 u100 100),Z3325⟩,⟨⟨(R u7 Z341 7),Z4066,(R u7 Z341 7),(R u7 Z341 7)⟩,Z997,(R (R Z2141 u44 44) u58 58),Z3515⟩,⟨Z494,(R u56 Z1195 56),Z2385,Z3719⟩,⟨Z678,Z1505,(R u56 (R u50 Z2754 50) 56),Z3899⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4001 u93 93),(R u36 Z160 36),(R u36 Z160 36)⟩,(R u50 Z880 50),(R u37 Z1908 37),Z3384⟩,⟨⟨(R u1 Z398 1),Z4089,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1050,(R (R Z2193 u44 44) u59 59),Z3572⟩,⟨Z531,(R Z1231 u120 120),(R (R Z2458 u44 44) u64 64),Z3760⟩,⟨(R u71 Z739 71),Z1543,Z2817,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3945,(R u65 Z21 65),(R u65 Z21 65)⟩,Z775,(R Z1653 u92 92),(R (R (R Z3101 u92 92) u122 122) u123 123)⟩,⟨⟨Z287,Z4027,Z287,Z287⟩,Z922,(R u37 (R u7 Z1974 7) 37),Z3432⟩,⟨⟨Z458,Z4132,Z458,Z458⟩,Z1128,(R Z2271 u100 100),Z3618⟩,⟨Z583,(R (R Z1314 u28 28) u58 58),(R (R u50 Z2566 50) u58 58),Z3826⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3965,(R u1 Z43 1),(R u1 Z43 1)⟩,Z803,(R u50 (R u36 Z1726 36) 50),(R u126 Z3302 126)⟩,⟨⟨(R u71 Z322 71),(R Z4050 u93 93),(R u71 Z322 71),(R u71 Z322 71)⟩,Z966,(R u57 Z2067 57),Z3469⟩,⟨Z482,(R u71 Z1172 71),(R Z2354 u62 62),Z3668⟩,⟨Z652,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2682,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3985,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z859 u89 89) u113 113),(R u36 Z1825 36),Z3331⟩,⟨⟨(R u71 Z361 71),Z4071,(R u71 Z361 71),(R u71 Z361 71)⟩,Z1006,Z2158,Z3525⟩,⟨Z500,Z1199,Z2394,Z3733⟩,⟨Z701,Z1512,(R u56 (R u50 Z2766 50) 56),Z3903⟩⟩,⟨⟨⟨Z179,Z4007,Z179,Z179⟩,Z885,(R u37 Z1913 37),Z3390⟩,⟨⟨(R u65 Z424 65),(R Z4097 u60 60),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1077,(R (R Z2217 u105 105) u123 123),Z3578⟩,⟨Z541,(R u57 Z1242 57),Z2482,Z3764⟩,⟨(R u71 Z746 71),Z1584,(R u56 Z2863 56),Z3923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3950,(R u65 Z26 65),(R u65 Z26 65)⟩,Z779,(R Z1657 u92 92),(R u126 (R u125 Z3187 125) 126)⟩,⟨⟨Z291,(R Z4034 u93 93),Z291,Z291⟩,Z932,(R u101 (R u71 Z2000 71) 101),Z3437⟩,⟨⟨Z462,(R Z4139 u127 127),Z462,Z462⟩,(R u7 Z1139 7),(R u37 Z2285 37),Z3645⟩,⟨(R Z596 u92 92),(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R Z2615 u52 52) u59 59),Z3830⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3970,(R u65 Z65 65),(R u65 Z65 65)⟩,Z808,Z1730,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u71 Z331 71),(R Z4055 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,Z973,(R u57 Z2080 57),Z3501⟩,⟨Z486,Z1182,(R u126 Z2371 126),Z3707⟩,⟨Z659,(R (R Z1470 u31 31) u61 61),(R u37 Z2703 37),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3990,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u50 Z868 50),(R (R (R u36 Z1843 36) u44 44) u52 52),Z3337⟩,⟨⟨(R u71 Z367 71),(R Z4078 u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1020 u92 92),(R (R Z2167 u105 105) u122 122),Z3536⟩,⟨Z514,Z1203,(R (R Z2432 u109 109) u127 127),Z3752⟩,⟨(R u7 Z707 7),(R Z1525 u62 62),(R (R (R Z2802 u114 114) u117 117) u120 120),(R Z3907 u93 93)⟩⟩,⟨⟨⟨(R Z190 u100 100),Z4012,(R Z190 u100 100),(R Z190 u100 100)⟩,Z901,(R u101 Z1933 101),Z3395⟩,⟨⟨Z443,Z4114,Z443,Z443⟩,Z1087,(R (R Z2222 u105 105) u123 123),Z3593⟩,⟨Z551,(R u57 Z1250 57),Z2487,Z3780⟩,⟨Z758,(R (R Z1603 u93 93) u127 127),(R (R u56 (R Z2881 u52 52) 56) u64 64),Z3929⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3955,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z790,(R u37 (R u1 Z1672 1) 37),(R u126 Z3200 126)⟩,⟨⟨(R Z298 u69 69),Z4039,(R Z298 u69 69),(R Z298 u69 69)⟩,Z945,(R u56 Z2025 56),Z3446⟩,⟨⟨Z472,(R Z4146 u127 127),Z472,Z472⟩,(R Z1151 u31 31),Z2330,Z3654⟩,⟨Z602,(R (R (R Z1363 u28 28) u31 31) u59 59),(R Z2620 u59 59),Z3835⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3975,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u1 Z817 1),(R (R Z1761 u100 100) u114 114),Z3321⟩,⟨⟨(R u7 Z335 7),(R Z4060 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,(R Z993 u52 52),Z2126,Z3509⟩,⟨Z490,(R u56 Z1189 56),(R u126 Z2375 126),Z3713⟩,⟨Z668,Z1500,(R u37 Z2716 37),Z3895⟩⟩,⟨⟨⟨(R u36 Z156 36),(R Z3996 u60 60),(R u36 Z156 36),(R u36 Z156 36)⟩,Z876,(R u101 Z1890 101),Z3353⟩,⟨⟨Z386,Z4085,Z386,Z386⟩,Z1025,Z2183,Z3566⟩,⟨Z523,Z1219,Z2439,Z3756⟩,⟨(R u7 Z720 7),(R u126 Z1539 126),(R u56 Z2810 56),Z3912⟩⟩,⟨⟨⟨Z263,(R Z4018 u93 93),Z263,Z263⟩,(R Z912 u114 114),(R u101 Z1939 101),Z3408⟩,⟨⟨Z450,Z4118,Z450,Z450⟩,Z1102,Z2255,Z3601⟩,⟨(R (R Z571 u28 28) u44 44),Z1288,(R u57 Z2499 57),Z3786⟩,⟨Z765,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R u56 (R Z2885 u52 52) 56) u64 64),(R Z3937 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3942,(R u1 Z15 1),(R u1 Z15 1)⟩,Z772,Z1634,Z3095⟩,⟨⟨(R Z268 u5 5),Z4024,(R Z268 u5 5),(R Z268 u5 5)⟩,Z917,(R u37 (R u7 Z1962 7) 37),Z3427⟩,⟨⟨Z455,(R Z4127 u60 60),Z455,Z455⟩,Z1124,Z2265,Z3615⟩,⟨Z577,(R (R Z1311 u28 28) u58 58),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3801⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3962,(R u1 Z40 1),(R u1 Z40 1)⟩,Z798,Z1712,(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64)⟩,⟨⟨(R u71 Z319 71),Z4045,(R u71 Z319 71),(R u71 Z319 71)⟩,Z958,(R u56 Z2031 56),Z3456⟩,⟨⟨Z479,(R Z4161 u127 127),Z479,Z479⟩,(R u71 Z1167 71),Z2344,Z3663⟩,⟨(R Z621 u5 5),(R (R Z1388 u89 89) u92 92),(R (R Z2644 u113 113) u123 123),Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3982,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u65 Z840 65),(R Z1814 u100 100),Z3326⟩,⟨⟨(R u7 Z342 7),Z4068,(R u7 Z342 7),(R u7 Z342 7)⟩,Z999,(R Z2142 u58 58),Z3519⟩,⟨Z496,Z1196,Z2388,Z3721⟩,⟨Z693,Z1506,(R u56 Z2757 56),Z3900⟩⟩,⟨⟨⟨(R u36 Z161 36),Z4002,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u50 Z882 50),(R u37 Z1909 37),Z3385⟩,⟨⟨Z410,Z4090,Z410,Z410⟩,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R Z2194 u44 44) u59 59),Z3574⟩,⟨Z535,(R Z1232 u120 120),(R (R Z2460 u44 44) u64 64),Z3761⟩,⟨(R u71 Z740 71),(R u126 Z1544 126),Z2824,Z3920⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3946,(R u65 Z22 65),(R u65 Z22 65)⟩,Z776,(R Z1654 u92 92),(R (R (R Z3102 u92 92) u122 122) u123 123)⟩,⟨⟨Z288,Z4029,Z288,Z288⟩,Z924,(R u101 (R u71 Z1988 71) 101),Z3433⟩,⟨⟨Z459,Z4133,Z459,Z459⟩,Z1129,(R Z2274 u100 100),Z3619⟩,⟨Z585,Z1331,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3827⟩⟩,⟨⟨⟨Z61,Z3966,Z61,Z61⟩,Z804,(R u36 Z1727 36),(R u126 Z3303 126)⟩,⟨⟨(R u71 Z327 71),(R Z4051 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,Z969,(R u57 Z2070 57),Z3472⟩,⟨Z483,(R u71 Z1174 71),(R u126 Z2367 126),Z3670⟩,⟨Z653,(R (R Z1392 u92 92) u123 123),(R (R (R Z2694 u100 100) u114 114) u120 120),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3986,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z864,(R u36 Z1831 36),Z3332⟩,⟨⟨(R u71 Z362 71),Z4072,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1009,(R (R Z2164 u105 105) u122 122),Z3528⟩,⟨Z503,(R u56 Z1200 56),Z2401,Z3742⟩,⟨Z702,Z1514,(R u56 Z2769 56),Z3904⟩⟩,⟨⟨⟨Z181,Z4008,Z181,Z181⟩,Z891,(R u37 Z1915 37),Z3392⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R Z4098 u60 60),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,Z1080,(R Z2218 u105 105),Z3579⟩,⟨Z546,(R u57 Z1244 57),Z2484,Z3775⟩,⟨(R u71 Z748 71),Z1585,(R u56 Z2869 56),Z3924⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3951,(R u65 Z31 65),(R u65 Z31 65)⟩,Z780,(R Z1658 u92 92),(R u126 (R u125 Z3188 125) 126)⟩,⟨⟨Z293,Z4035,Z293,Z293⟩,Z935,Z2011,Z3439⟩,⟨⟨Z467,Z4140,Z467,Z467⟩,(R u7 Z1141 7),(R u37 Z2291 37),Z3651⟩,⟨(R Z597 u92 92),(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R Z2616 u52 52) u59 59),Z3831⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3971,(R u65 Z66 65),(R u65 Z66 65)⟩,Z809,(R u50 Z1732 50),Z3317⟩,⟨⟨(R u71 Z332 71),(R Z4056 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,Z976,Z2117,Z3503⟩,⟨Z487,Z1184,(R u126 Z2372 126),Z3708⟩,⟨Z663,(R (R Z1471 u31 31) u61 61),(R u37 Z2706 37),Z3884⟩⟩,⟨⟨⟨Z141,Z3991,Z141,Z141⟩,(R u50 Z871 50),(R (R (R u36 Z1844 36) u44 44) u52 52),Z3338⟩,⟨⟨(R u71 Z368 71),Z4082,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1021 u92 92),(R (R Z2168 u105 105) u122 122),Z3545⟩,⟨Z515,Z1209,(R (R Z2434 u109 109) u127 127),Z3753⟩,⟨(R u7 Z710 7),(R Z1526 u62 62),Z2806,(R Z3908 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z4014 u60 60),Z247,Z247⟩,Z902,(R u101 Z1934 101),Z3397⟩,⟨⟨Z444,Z4115,Z444,Z444⟩,Z1095,Z2250,Z3595⟩,⟨(R Z568 u44 44),(R u57 Z1251 57),(R u57 (R u50 Z2490 50) 57),Z3782⟩,⟨Z761,(R (R Z1605 u93 93) u127 127),(R u56 (R Z2882 u52 52) 56),Z3930⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z3957 u60 60),Z35,Z35⟩,Z794,(R u37 (R u1 Z1677 1) 37),(R u126 Z3204 126)⟩,⟨⟨(R u7 Z304 7),Z4040,(R u7 Z304 7),(R u7 Z304 7)⟩,Z947,Z2026,Z3449⟩,⟨⟨Z473,Z4148,Z473,Z473⟩,(R u71 Z1158 71),Z2333,Z3656⟩,⟨Z605,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2630,Z3837⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3977 u60 60),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u1 Z821 1),Z1765,Z3322⟩,⟨⟨(R u7 Z338 7),(R (R Z4062 u60 60) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z994 u28 28) u52 52),Z2135,Z3510⟩,⟨Z491,(R u56 Z1191 56),(R Z2377 u109 109),Z3715⟩,⟨Z670,Z1501,(R u37 Z2719 37),Z3896⟩⟩,⟨⟨⟨(R u36 Z157 36),(R Z3998 u127 127),(R u36 Z157 36),(R u36 Z157 36)⟩,(R u50 Z877 50),(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3372⟩,⟨⟨Z387,Z4086,Z387,Z387⟩,Z1028,Z2185,Z3568⟩,⟨Z525,Z1220,Z2444,Z3757⟩,⟨(R u7 Z723 7),Z1540,(R u56 Z2811 56),Z3913⟩⟩,⟨⟨⟨Z264,Z4019,Z264,Z264⟩,(R Z913 u114 114),(R u101 Z1940 101),Z3412⟩,⟨⟨Z451,Z4119,Z451,Z451⟩,Z1114,Z2256,Z3602⟩,⟨(R (R Z572 u28 28) u44 44),Z1293,(R u57 Z2503 57),Z3787⟩,⟨Z768,(R (R (R Z1629 u28 28) u31 31) u64 64),(R u57 Z2926 57),(R Z3938 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3943,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z773,Z1641,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R Z269 u5 5),Z4025,(R Z269 u5 5),(R Z269 u5 5)⟩,Z919,(R u37 (R u7 Z1971 7) 37),Z3428⟩,⟨⟨Z456,(R Z4130 u127 127),Z456,Z456⟩,Z1126,Z2268,Z3616⟩,⟨Z579,(R (R Z1312 u28 28) u58 58),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3806⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3963,(R u1 Z41 1),(R u1 Z41 1)⟩,Z800,(R u36 Z1723 36),(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨(R u71 Z320 71),(R Z4047 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,Z961,(R (R Z2058 u100 100) u120 120),Z3458⟩,⟨⟨Z480,(R (R Z4166 u60 60) u127 127),Z480,Z480⟩,(R u71 Z1169 71),Z2347,Z3665⟩,⟨Z626,(R (R (R Z1389 u89 89) u92 92) u123 123),(R Z2645 u123 123),Z3866⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3983 u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u65 Z843 65),(R u36 Z1819 36),Z3327⟩,⟨⟨(R u7 Z344 7),Z4069,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1000,(R (R Z2143 u44 44) u58 58),Z3522⟩,⟨Z497,(R u56 Z1197 56),Z2389,Z3722⟩,⟨Z699,Z1508,(R u50 Z2760 50),Z3901⟩⟩,⟨⟨⟨Z162,Z4004,Z162,Z162⟩,(R u50 Z883 50),(R u37 Z1910 37),Z3386⟩,⟨⟨(R u65 Z415 65),Z4093,(R u65 Z415 65),(R u65 Z415 65)⟩,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R Z2195 u44 44) u59 59),Z3575⟩,⟨Z538,(R Z1233 u120 120),(R (R Z2461 u44 44) u64 64),Z3762⟩,⟨(R u71 Z742 71),(R u126 Z1545 126),(R (R (R Z2856 u117 117) u120 120) u127 127),Z3921⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3947,(R u65 Z23 65),(R u65 Z23 65)⟩,Z777,(R Z1655 u92 92),(R (R Z3103 u92 92) u123 123)⟩,⟨⟨Z289,(R Z4031 u60 60),Z289,Z289⟩,Z926,(R u101 (R u71 Z1997 71) 101),Z3434⟩,⟨⟨Z460,Z4135,Z460,Z460⟩,(R u7 Z1132 7),(R Z2275 u100 100),Z3620⟩,⟨(R Z593 u92 92),(R (R Z1335 u89 89) u92 92),Z2594,Z3828⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3967,(R u65 Z63 65),(R u65 Z63 65)⟩,Z805,(R u50 (R u36 Z1728 36) 50),(R u126 Z3306 126)⟩,⟨⟨(R u71 Z328 71),(R Z4052 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,Z970,(R u57 Z2074 57),Z3495⟩,⟨Z484,(R u71 Z1175 71),Z2368,Z3674⟩,⟨Z654,(R (R Z1393 u89 89) u123 123),(R (R (R Z2696 u100 100) u114 114) u120 120),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3988,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z865,(R (R (R u36 Z1839 36) u44 44) u52 52),Z3333⟩,⟨⟨(R u71 Z363 71),Z4074,(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1017 u92 92),(R Z2165 u105 105),Z3531⟩,⟨Z509,(R u56 Z1201 56),Z2404,Z3743⟩,⟨Z703,Z1517,(R u50 Z2772 50),Z3905⟩⟩,⟨⟨⟨Z184,Z4009,Z184,Z184⟩,Z892,Z1931,Z3393⟩,⟨⟨Z440,(R Z4101 u127 127),Z440,Z440⟩,Z1082,(R (R Z2219 u105 105) u123 123),Z3589⟩,⟨Z547,(R u57 Z1245 57),Z2485,Z3776⟩,⟨(R u71 Z749 71),(R (R Z1601 u93 93) u127 127),(R u56 Z2875 56),Z3925⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3952,(R u65 Z32 65),(R u65 Z32 65)⟩,Z785,Z1659,(R u126 (R u125 Z3192 125) 126)⟩,⟨⟨(R Z295 u69 69),Z4036,(R Z295 u69 69),(R Z295 u69 69)⟩,Z940,(R u36 Z2022 36),Z3443⟩,⟨⟨Z469,Z4142,Z469,Z469⟩,(R u7 Z1145 7),(R Z2299 u61 61),Z3652⟩,⟨(R Z598 u92 92),(R (R Z1339 u89 89) u122 122),(R (R Z2618 u52 52) u59 59),Z3832⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3972,(R u65 Z67 65),(R u65 Z67 65)⟩,Z811,Z1756,Z3318⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4057 u93 93),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,(R Z991 u28 28),Z2122,Z3505⟩,⟨Z488,(R u56 Z1186 56),Z2373,Z3710⟩,⟨Z664,(R Z1472 u61 61),(R u37 Z2710 37),Z3885⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3992,(R u36 Z154 36),(R u36 Z154 36)⟩,(R u50 Z873 50),(R u37 (R Z1888 u5 5) 37),Z3339⟩,⟨⟨(R u71 Z369 71),Z4083,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1022 u92 92),(R Z2169 u122 122),Z3563⟩,⟨Z519,Z1210,Z2435,Z3754⟩,⟨(R u7 Z714 7),Z1537,(R u56 Z2807 56),Z3909⟩⟩,⟨⟨⟨Z259,(R Z4016 u127 127),Z259,Z259⟩,Z904,(R u101 Z1937 101),Z3399⟩,⟨⟨Z446,Z4116,Z446,Z446⟩,Z1098,Z2252,Z3596⟩,⟨(R (R Z569 u28 28) u44 44),(R u57 Z1253 57),(R u57 (R u50 Z2493 50) 57),Z3783⟩,⟨Z762,Z1606,(R (R u56 Z2883 56) u64 64),(R Z3933 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z3959 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,Z795,(R u37 (R u1 Z1678 1) 37),(R u126 (R Z3210 u122 122) 126)⟩,⟨⟨(R u7 Z305 7),Z4041,(R u7 Z305 7),(R u7 Z305 7)⟩,Z948,(R u56 (R u36 Z2028 36) 56),Z3451⟩,⟨⟨Z476,(R Z4150 u60 60),Z476,Z476⟩,(R u71 Z1161 71),Z2336,Z3658⟩,⟨Z609,(R (R Z1365 u28 28) u59 59),(R (R Z2641 u113 113) u123 123),Z3839⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3979 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u1 Z823 1),(R u36 Z1773 36),Z3323⟩,⟨⟨(R u7 Z339 7),(R (R Z4064 u93 93) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z995 u28 28) u52 52),(R (R Z2138 u44 44) u58 58),Z3512⟩,⟨Z492,Z1193,Z2382,Z3716⟩,⟨Z671,Z1502,(R Z2722 u61 61),Z3897⟩⟩,⟨⟨⟨Z158,Z3999,Z158,Z158⟩,Z878,Z1905,Z3373⟩,⟨⟨(R u1 Z389 1),Z4087,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1032,Z2188,Z3569⟩,⟨Z526,Z1222,Z2450,Z3758⟩,⟨(R Z728 u31 31),(R u126 Z1541 126),(R u56 Z2813 56),Z3914⟩⟩,⟨⟨⟨Z265,Z4020,Z265,Z265⟩,(R Z914 u114 114),(R u101 Z1941 101),Z3417⟩,⟨⟨Z452,Z4122,Z452,Z452⟩,Z1115,Z2259,Z3604⟩,⟨Z573,Z1305,(R u50 Z2548 50),Z3789⟩,⟨Z769,(R (R Z1630 u31 31) u64 64),(R u57 Z2927 57),Z3939⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z3944 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,Z774,Z1652,(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z285,Z4026,Z285,Z285⟩,Z921,(R u37 (R u7 Z1973 7) 37),Z3430⟩,⟨⟨Z457,(R Z4131 u127 127),Z457,Z457⟩,Z1127,(R Z2270 u100 100),Z3617⟩,⟨Z581,(R Z1313 u58 58),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3823⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3964 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,Z801,(R u50 (R u36 Z1724 36) 50),(R (R (R Z3237 u31 31) u59 59) u61 61)⟩,⟨⟨(R u71 Z321 71),(R Z4049 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,Z964,(R (R Z2060 u100 100) u120 120),Z3467⟩,⟨Z481,(R u71 Z1171 71),(R Z2352 u62 62),Z3666⟩,⟨(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z1390 u89 89) u92 92) u123 123),(R (R Z2646 u113 113) u123 123),Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3984,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u65 Z849 65),(R u36 Z1822 36),Z3328⟩,⟨⟨Z360,Z4070,Z360,Z360⟩,Z1002,Z2156,Z3524⟩,⟨Z499,(R u56 Z1198 56),Z2392,Z3724⟩,⟨Z700,Z1511,(R u56 (R u50 Z2765 50) 56),Z3902⟩⟩,⟨⟨⟨Z178,Z4006,Z178,Z178⟩,(R u50 Z884 50),(R u37 Z1912 37),Z3388⟩,⟨⟨(R u65 Z418 65),Z4094,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1076,Z2205,Z3577⟩,⟨Z540,(R u57 Z1239 57),Z2474,Z3763⟩,⟨(R u71 Z745 71),(R u126 Z1546 126),(R u56 Z2862 56),Z3922⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3949,(R u65 Z25 65),(R u65 Z25 65)⟩,Z778,Z1656,(R u126 (R u125 Z3186 125) 126)⟩,⟨⟨Z290,(R Z4033 u127 127),Z290,Z290⟩,Z928,(R u101 (R u71 Z1999 71) 101),Z3436⟩,⟨⟨Z461,(R Z4137 u60 60),Z461,Z461⟩,(R u7 Z1135 7),(R u37 Z2278 37),Z3644⟩,⟨(R Z595 u92 92),(R (R (R Z1336 u89 89) u92 92) u122 122),Z2613,Z3829⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3969,(R u65 Z64 65),(R u65 Z64 65)⟩,Z806,(R u50 Z1729 50),Z3309⟩,⟨⟨(R u71 Z330 71),(R Z4054 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,Z971,(R u57 Z2076 57),Z3500⟩,⟨Z485,Z1177,(R u126 Z2369 126),Z3677⟩,⟨Z656,(R (R Z1469 u31 31) u61 61),(R (R (R Z2699 u100 100) u114 114) u120 120),Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3989,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z866,(R (R (R u36 Z1842 36) u44 44) u52 52),Z3335⟩,⟨⟨(R u71 Z365 71),(R Z4076 u60 60),(R u71 Z365 71),(R u71 Z365 71)⟩,(R Z1018 u92 92),(R (R Z2166 u105 105) u122 122),Z3534⟩,⟨Z512,(R u56 Z1202 56),Z2408,Z3746⟩,⟨Z704,(R Z1524 u62 62),(R u126 Z2799 126),Z3906⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4010,(R Z189 u100 100),(R Z189 u100 100)⟩,Z895,(R u101 Z1932 101),Z3394⟩,⟨⟨Z441,(R Z4102 u127 127),Z441,Z441⟩,Z1083,(R (R Z2220 u105 105) u123 123),Z3591⟩,⟨Z548,(R u57 Z1248 57),Z2486,Z3778⟩,⟨(R u71 Z751 71),(R (R Z1602 u93 93) u127 127),(R (R u56 (R Z2880 u52 52) 56) u64 64),Z3926⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3953,(R u65 Z33 65),(R u65 Z33 65)⟩,Z787,(R u37 (R u1 Z1666 1) 37),(R u126 (R u125 Z3193 125) 126)⟩,⟨⟨(R Z296 u69 69),Z4037,(R Z296 u69 69),(R Z296 u69 69)⟩,Z943,(R u56 (R u36 Z2023 36) 56),Z3445⟩,⟨⟨Z470,(R Z4144 u60 60),Z470,Z470⟩,(R u7 Z1148 7),Z2329,Z3653⟩,⟨Z599,Z1341,(R (R Z2619 u52 52) u59 59),Z3833⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3973,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u1 Z814 1),(R (R Z1759 u100 100) u114 114),Z3319⟩,⟨⟨Z334,(R Z4058 u93 93),Z334,Z334⟩,(R (R Z992 u28 28) u52 52),Z2124,Z3508⟩,⟨Z489,Z1187,(R u126 Z2374 126),Z3712⟩,⟨Z665,(R (R Z1473 u31 31) u61 61),(R u37 Z2712 37),Z3886⟩⟩,⟨⟨⟨Z155,Z3994,Z155,Z155⟩,Z875,(R u101 Z1889 101),Z3341⟩,⟨⟨(R u71 Z370 71),Z4084,(R u71 Z370 71),(R u71 Z370 71)⟩,Z1023,Z2170,Z3564⟩,⟨Z522,Z1213,Z2437,Z3755⟩,⟨(R u7 Z716 7),Z1538,(R u56 Z2808 56),Z3910⟩⟩,⟨⟨⟨Z261,Z4017,Z261,Z261⟩,Z907,(R u101 Z1938 101),Z3401⟩,⟨⟨Z447,Z4117,Z447,Z447⟩,Z1101,Z2253,Z3599⟩,⟨(R (R Z570 u28 28) u44 44),(R u57 Z1254 57),(R u57 (R u50 Z2497 50) 57),Z3784⟩,⟨Z764,(R (R Z1627 u28 28) u31 31),(R (R u56 (R Z2884 u52 52) 56) u64 64),(R Z3934 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3960,(R u1 Z37 1),(R u1 Z37 1)⟩,Z796,(R u101 (R u65 Z1692 65) 101),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u7 Z314 7),Z4042,(R u7 Z314 7),(R u7 Z314 7)⟩,Z950,(R u36 Z2029 36),Z3452⟩,⟨⟨Z477,(R Z4152 u127 127),Z477,Z477⟩,(R u71 Z1163 71),Z2340,Z3660⟩,⟨Z618,(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2642 u113 113) u123 123),Z3841⟩⟩,⟨⟨⟨Z87,Z3980,Z87,Z87⟩,(R u1 Z827 1),Z1791,Z3324⟩,⟨⟨(R u7 Z340 7),Z4065,(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z996 u28 28) u52 52),(R (R Z2140 u44 44) u58 58),Z3514⟩,⟨Z493,Z1194,Z2383,Z3718⟩,⟨Z675,Z1503,Z2753,Z3898⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4000,(R u36 Z159 36),(R u36 Z159 36)⟩,(R u50 Z879 50),(R u37 Z1907 37),Z3382⟩,⟨⟨(R u1 Z392 1),Z4088,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1046 u5 5),(R (R Z2191 u44 44) u59 59),Z3570⟩,⟨Z529,Z1225,(R (R Z2456 u44 44) u64 64),Z3759⟩,⟨(R u71 Z736 71),(R u126 Z1542 126),(R u56 Z2815 56),Z3918⟩⟩,⟨⟨⟨Z266,Z4021,Z266,Z266⟩,(R Z915 u114 114),Z1957,Z3424⟩,⟨⟨Z453,Z4123,Z453,Z453⟩,Z1121,Z2261,Z3613⟩,⟨Z574,(R Z1309 u28 28),(R u50 Z2551 50),Z3791⟩,⟨Z770,(R (R (R Z1631 u28 28) u31 31) u64 64),(R u57 Z2928 57),Z3940⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2296213 ok2296213)
