import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2287719 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 126457259802696) (lf 548869) (lf 548869)) (lf 3959840803) (lf 1826911) (lf 3440955)) (node (lf 3422724115) (lf 106115624206496) (lf 128108608430249) (lf 3539297)) (node (lf 10805829783) (lf 14832738445) (lf 1085498367919587536) (lf 14228185172)) (node (lf 1384489) (lf 999917878962077846) (lf 3416479) (lf 1409103))) (node (node (node (lf 1122313) (lf 16644694136) (lf 1122313) (lf 1122313)) (lf 11585104751532957909034) (lf 140202833862815) (lf 3227975)) (node (lf 1237015) (lf 1630279) (lf 16040943787) (lf 3285391)) (node (lf 10625612834976808763408) (lf 53331750363153) (lf 16712007896) (lf 10201194520)) (node (lf 1044931881915957384) (lf 123709622493337) (lf 3326223) (lf 14228570196))) (node (node (node (lf 756688309946753158) (lf 138552827412566) (lf 756688309946753158) (lf 756688309946753158)) (lf 105565599924380) (lf 123710025212121) (lf 3211601)) (node (lf 1261025489527685140) (lf 1477224663142137864) (lf 1957999) (lf 3408249)) (node (lf 2885984291) (lf 6107603027) (lf 68727732019293) (lf 13423050824)) (node (lf 16040452267) (lf 8255168603) (lf 3195163) (lf 126456320278586))) (node (node (node (lf 2214731785) (lf 139654889193596) (lf 2214731785) (lf 2214731785)) (lf 105015911309471) (lf 23891640356) (lf 3178845)) (node (lf 1270064574955216914) (lf 1794255) (lf 140203773485231) (lf 3383707)) (node (lf 11544076450) (lf 990910679573102740) (lf 140203773386943) (lf 109962437656616)) (node (lf 132503030849709) (lf 123709890978005) (lf 3522857) (lf 139650862661696)))) (node (node (node (node (lf 1335431) (lf 139651399532616) (lf 1335431) (lf 1335431)) (lf 20669939732) (lf 53332690001951) (lf 3326271)) (node (lf 5570256915) (lf 1613893) (lf 136904835670185) (lf 3457381)) (node (lf 14966579355) (lf 647239) (lf 1085498367650955440) (lf 16107233392)) (node (lf 1333091880732508196) (lf 123709622509781) (lf 3547567) (lf 15033794656))) (node (node (node (lf 40134925950981) (lf 17047347326) (lf 40134925950981) (lf 40134925950981)) (lf 94905178124557991190806554) (lf 8265145767599913156766) (lf 3408201)) (node (lf 1252017190694215698) (lf 12027736550504854511682) (lf 8389501035) (lf 3408241)) (node (lf 106113677910169) (lf 101553901350691461298487312) (lf 16712007896) (lf 123155503644696)) (node (lf 129205167055019) (lf 136904298930377) (lf 3326229) (lf 16107618416))) (node (node (node (lf 95118293082253) (lf 136354475212896) (lf 95118293082253) (lf 95118293082253)) (lf 69823350956091) (lf 1013431976714764496) (lf 3375445)) (node (lf 84122774184073) (lf 128107668906181) (lf 62129856897071) (lf 3506553)) (node (lf 11476983971) (lf 102157552558725185994768402) (lf 1711436586065690716) (lf 14362574934)) (node (lf 1450033) (lf 122060556427418) (lf 3178785) (lf 139650460008506))) (node (node (lf 5436088337) (lf 140200551833775) (lf 196819964190790) (lf 3342685)) (node (lf 10537312397) (lf 1679437) (lf 1974385) (lf 3506559)) (node (lf 1324083581899038754) (lf 990910679573102740) (lf 140203706269886) (lf 117659019165736)) (node (lf 106114751766697) (lf 121510733455517) (lf 3244337) (lf 14362001475)))) (node (node (node (node (lf 4630585349) (lf 14362992726) (lf 4630585349) (lf 4630585349)) (lf 104465886920854) (lf 69825364418591) (lf 3440961)) (node (lf 5704425491) (lf 46734143692805) (lf 1925227) (lf 3408231)) (node (lf 1318945) (lf 1695943) (lf 679987) (lf 10470227992)) (node (lf 92919941079177) (lf 123709622509769) (lf 3293449) (lf 16912842876))) (node (node (node (lf 40134926082057) (lf 131955623329876) (lf 40134926082057) (lf 40134926082057)) (lf 16980123835) (lf 53332690051153) (lf 3539273)) (node (lf 118209782161559) (lf 1035945575865442438) (lf 8389501005) (lf 3539313)) (node (lf 123705863938193) (lf 123709085556881) (lf 8389615707) (lf 138548666662936)) (node (lf 3288719399) (lf 9150593986187843240136) (lf 3326231) (lf 105565599039546))) (node (node (node (lf 253969) (lf 136354877866086) (lf 253969) (lf 253969)) (lf 69823216705567) (lf 1013431976446263456) (lf 3490133)) (node (lf 119307280507017) (lf 8560262138234951729288) (lf 110620845065368920025317422) (lf 3375485)) (node (lf 2751766563) (lf 46734814781461) (lf 69827243663455) (lf 16644276344)) (node (lf 35737416572945) (lf 68725718605909) (lf 3227943) (lf 13893107776))) (node (node (lf 11879456905) (lf 1581121) (lf 1612349146650951718) (lf 3318163)) (node (lf 2214846487) (lf 6241755205) (lf 1657386792662171728) (lf 11275395112)) (node (lf 100617059377319) (lf 1540282755446358086) (lf 3195139) (lf 136350717116456)) (node (lf 132503030833297) (lf 123709890928797) (lf 3375413) (lf 16643981379)))) (node (node (node (node (lf 1122439) (lf 15436734566) (lf 1122439) (lf 1122439)) (lf 104465886920854) (lf 123710025195735) (lf 3547567)) (node (lf 10182981044251920580612) (lf 97926090784102505085681668) (lf 13355992209000642732074) (lf 3539303)) (node (lf 35736342700049) (lf 53331750395977) (lf 3080313) (lf 102264782405656)) (node (lf 792726454291169416) (lf 119311441666201) (lf 3211535) (lf 1491011))) (node (node (node (lf 92919001391241) (lf 123159664394326) (lf 92919001391241) (lf 92919001391241)) (lf 12953428125) (lf 12986944728738600452128) (lf 3260747)) (node (lf 1253401) (lf 1477224663142154308) (lf 139104396091597) (lf 3506547)) (node (lf 8265006124671624773776) (lf 132505178546321) (lf 8523833403) (lf 1491100)) (node (lf 4228243495) (lf 6376104027) (lf 3473689) (lf 13893058618))) (node (node (node (lf 1433745) (lf 138554572243056) (lf 1433745) (lf 1433745)) (lf 106115691372719) (lf 1925283) (lf 3424599)) (node (lf 972861642219094152) (lf 876635) (lf 140203907735783) (lf 3473789)) (node (lf 335909) (lf 1531270608053633044) (lf 1720444884832075838) (lf 12215189544)) (node (lf 11215908654132681310224) (lf 68725718556749) (lf 3375401) (lf 126456722931776))) (node (node (lf 14027202705) (lf 175926223028256) (lf 132506789404873) (lf 3440993)) (node (lf 6375596059) (lf 15906513101) (lf 1657386792527724592) (lf 12886007872)) (node (lf 127005875298467) (lf 122610110881943) (lf 3285391) (lf 12483657786)) (node (lf 132504104607889) (lf 139103053717709) (lf 3506485) (lf 13893173320))))) (node (node (node (node (node (lf 286739) (lf 131954818023496) (lf 286739) (lf 286739)) (lf 3959840787) (lf 53332690034775) (lf 3522875)) (node (lf 5570207763) (lf 565315) (lf 136905372803273) (lf 3375461)) (node (lf 12819112095) (lf 8707854109071898083468) (lf 1085498367919587504) (lf 14362402902)) (node (lf 26940786663461) (lf 122060287959190) (lf 3449251) (lf 1695916))) (node (node (node (lf 13745036271621) (lf 16912449615) (lf 13745036271621) (lf 13745036271621)) (lf 11585104751532957909018) (lf 140202699612375) (lf 3260743)) (node (lf 47830433718291) (lf 56630687899719) (lf 1941613) (lf 3309935)) (node (lf 10625756950164884619280) (lf 62127843385361) (lf 2040040) (lf 13892780056)) (node (lf 1044931881915941000) (lf 136903762026697) (lf 3457297) (lf 14362787926))) (node (node (node (lf 900812294115631238) (lf 139652339056726) (lf 900812294115631238) (lf 900812294115631238)) (lf 1564735) (lf 123710025179345) (lf 3244369)) (node (lf 1261021641035644936) (lf 110514274869385) (lf 62129856929895) (lf 3424633)) (node (lf 3422855203) (lf 5704933395) (lf 1711436586065690716) (lf 1278031)) (node (lf 12819226791) (lf 6376087579) (lf 3244315) (lf 131953878499386))) (node (node (lf 3288473609) (lf 140200551866551) (lf 23891312676) (lf 3195229)) (node (lf 120407194837147) (lf 1925327) (lf 140203773452463) (lf 3408255)) (node (lf 1368103) (lf 120960776315028) (lf 17114710238) (lf 11274936360)) (node (lf 106114751783081) (lf 139103322218715) (lf 3195179) (lf 13422362691)))) (node (node (node (node (lf 1327238) (lf 14227767375) (lf 1327238) (lf 1327238)) (lf 169328146415636) (lf 69825498701855) (lf 3350935)) (node (lf 1220629) (lf 46734412161093) (lf 1117024664621465800) (lf 3506533)) (node (lf 12819095703) (lf 778319) (lf 1085497268139327664) (lf 16644104312)) (node (lf 1333088032240467976) (lf 119311441764553) (lf 3178761) (lf 15436447846))) (node (node (node (lf 22541666230281) (lf 117661971955796) (lf 22541666230281) (lf 22541666230281)) (lf 104466155389082) (lf 9371954918371161129118) (lf 3424585)) (node (lf 1252047977422446610) (lf 127008023060679) (lf 8389533805) (lf 3441009)) (node (lf 123705863954585) (lf 123709085556937) (lf 16712007896) (lf 126454038577176)) (node (lf 8707655931444491223180) (lf 123709622395033) (lf 3211543) (lf 16644489336))) (node (node (node (lf 112710479126669) (lf 138553498501216) (lf 112710479126669) (lf 112710479126669)) (lf 69823350956079) (lf 8302034753247350751392) (lf 3391829)) (node (lf 119307280507029) (lf 8560262142083443769540) (lf 69826572574767) (lf 3539321)) (node (lf 1368227) (lf 1744981) (lf 208915598770268) (lf 15033663584)) (node (lf 35737416622121) (lf 1810525) (lf 3244321) (lf 12885450816))) (node (node (lf 5436219409) (lf 140200551833759) (lf 196819964190758) (lf 3211615)) (node (lf 14832345237) (lf 5436448837) (lf 62129856946257) (lf 3539327)) (node (lf 1324114368627269666) (lf 1761367) (lf 140203706269886) (lf 123156577386536)) (node (lf 97318390276241) (lf 139103053766813) (lf 3260721) (lf 15033172035)))) (node (node (node (node (lf 2483200005) (lf 15033172047) (lf 2483200005) (lf 2483200005)) (lf 12752183462) (lf 105784551419033653416149022) (lf 3473729)) (node (lf 1677893637) (lf 4899512325) (lf 7449976939) (lf 3424615)) (node (lf 35736342749209) (lf 1827023) (lf 203417839091762) (lf 92369177608216)) (node (lf 97318121824393) (lf 136904298930391) (lf 3244301) (lf 17047060606))) (node (node (node (lf 9740061028098951421956) (lf 136353669906516) (lf 9740061028098951421956) (lf 9740061028098951421956)) (lf 12550774941) (lf 53332690051105) (lf 3162443)) (node (lf 118209782210711) (lf 1646665) (lf 139104396091627) (lf 3359091)) (node (lf 106113677861009) (lf 132505178579089) (lf 8389615675) (lf 139648178307096)) (node (lf 4228259887) (lf 8265118743802991411352) (lf 3375385) (lf 12482797626))) (node (node (node (lf 385055) (lf 138553901154406) (lf 385055) (lf 385055)) (lf 11732417495893935505438) (lf 1013430876934635680) (lf 3539285)) (node (lf 720660063086346376) (lf 8560262142083443769480) (lf 110621361578709332567638062) (lf 3391869)) (node (lf 2751766563) (lf 51132995510293) (lf 69827243532351) (lf 16912711804)) (node (lf 62126769446953) (lf 53332555767885) (lf 3260711) (lf 116561118134336))) (node (node (lf 14026940553) (lf 35738356162593) (lf 131407277777063) (lf 3342687)) (node (lf 4228128799) (lf 7315497029) (lf 1657386792662171696) (lf 1409159)) (node (lf 127005338443943) (lf 1540282755446358038) (lf 3227907) (lf 138549740404776)) (node (lf 106114751733905) (lf 139103322218701) (lf 3391797) (lf 16912449603)))) (node (node (node (node (lf 1237127) (lf 16107044943) (lf 1237127) (lf 1237127)) (lf 104465886920854) (lf 140202833862875) (lf 3178821)) (node (lf 117108525703317) (lf 117111747322053) (lf 16040960235) (lf 3359083)) (node (lf 53328528744465) (lf 62128917192781) (lf 3080313) (lf 105563317338136)) (node (lf 1044931881915957412) (lf 136903762043033) (lf 3244303) (lf 13423263816))) (node (node (node (lf 110511187435657) (lf 126458199326806) (lf 110511187435657) (lf 110511187435657)) (lf 16980123821) (lf 1585320401457348640) (lf 3293515)) (node (lf 13745439023113) (lf 12101424440460528091144) (lf 139104396091565) (lf 3539315)) (node (lf 8265006124671624741008) (lf 132506252353681) (lf 8255266875) (lf 12483526714)) (node (lf 7449468967) (lf 6241869907) (lf 3490073) (lf 116560715481146))) (node (node (node (lf 1433759) (lf 139654083887216) (lf 1433759) (lf 1433759)) (lf 106115691372703) (lf 15705358498) (lf 3473751)) (node (lf 972865490711134344) (lf 12175328519692063703106) (lf 132507192058031) (lf 3506557)) (node (lf 2751766533) (lf 12544200348022960848916) (lf 1720444884831944766) (lf 102265856147496)) (node (lf 11216124826914795094032) (lf 12839366271999406669900) (lf 3408169) (lf 131954281152576))) (node (node (lf 7674638256168252833928) (lf 1441187619047604256) (lf 132506789404841) (lf 3473761)) (node (lf 4228112407) (lf 14832738501) (lf 132507192107217) (lf 13422878792)) (node (lf 127005875364007) (lf 119311441649815) (lf 3293443) (lf 12886310976)) (node (lf 483379) (lf 121510330736797) (lf 3522869) (lf 116561655005256))))) (node (node (node (node (node (lf 548899) (lf 136352864600136) (lf 548899) (lf 548899)) (lf 3422855189) (lf 69825498701915) (lf 3244351)) (node (lf 1812127763) (lf 581699) (lf 136905372803241) (lf 3391845)) (node (lf 14966595743) (lf 1695823) (lf 8892402629997261095088) (lf 15033491552)) (node (lf 22542605918217) (lf 118761685827734) (lf 3482023) (lf 14228488276))) (node (node (node (lf 22541666164741) (lf 16913129596) (lf 22541666164741) (lf 22541666164741)) (lf 11585104751532957843482) (lf 140202699612319) (lf 3342663)) (node (lf 47830836387863) (lf 12027664488512367419458) (lf 7584194667) (lf 3342703)) (node (lf 88521357631641) (lf 62128917192721) (lf 2040024) (lf 116558433779736)) (node (lf 58827831861283) (lf 119311307448473) (lf 3178773) (lf 15033876576))) (node (node (node (lf 900812294652502150) (lf 126458870415456) (lf 900812294652502150) (lf 900812294652502150)) (lf 35738356244527) (lf 123710025179297) (lf 3342673)) (node (lf 1261025489527685128) (lf 128107132035271) (lf 69826572574827) (lf 3449251)) (node (lf 11208532131) (lf 6107619411) (lf 208915598884972) (lf 1695900)) (node (lf 16040452263) (lf 14967087323) (lf 3277083) (lf 136351925076026))) (node (node (lf 5435957257) (lf 140200551866543) (lf 195720318058532) (lf 3244381)) (node (lf 119857371906203) (lf 1925339) (lf 8855513644349823500462) (lf 3441023)) (node (lf 56627600613411) (lf 118761551593620) (lf 17114710206) (lf 13892911144)) (node (lf 132503030849705) (lf 123709890977949) (lf 3309867) (lf 1695811)))) (node (node (node (node (lf 1409359877) (lf 14228774996) (lf 1409359877) (lf 1409359877)) (lf 20669825044) (lf 69825364451415) (lf 3375425)) (node (lf 1677893651) (lf 5167980613) (lf 1080992019110232232) (lf 3539301)) (node (lf 14966579351) (lf 909391) (lf 1007699) (lf 16912539772)) (node (lf 1333091880732508168) (lf 136903762043093) (lf 3211529) (lf 16107536496))) (node (node (node (lf 40133852274697) (lf 123159530176596) (lf 40133852274697) (lf 40133852274697)) (lf 12953542829) (lf 9371950412022486253726) (lf 3457353)) (node (lf 100615985504407) (lf 963883583378350214) (lf 7584194637) (lf 3457393)) (node (lf 88521223381137) (lf 132505178579145) (lf 8523849851) (lf 131951596797976)) (node (lf 1433647) (lf 136904298930329) (lf 3227927) (lf 16912924796))) (node (node (node (lf 112711552966797) (lf 139653010145376) (lf 112711552966797) (lf 112711552966797)) (lf 69823350956063) (lf 1013431976714764448) (lf 3424597)) (node (lf 88520954929289) (lf 7969930299079227113608) (lf 69826438324327) (lf 3187075)) (node (lf 1400995) (lf 51132995625029) (lf 16980476124) (lf 15436316774)) (node (lf 62125695688745) (lf 53332555817045) (lf 3277089) (lf 109964048269376))) (node (node (lf 82209907429036952849055752) (lf 7084410014100092207262) (lf 196819494158374) (lf 3244383)) (node (lf 8117288054694580748428) (lf 6241787981) (lf 62129856946225) (lf 10201653272)) (node (lf 96218610196643) (lf 52232641470487) (lf 3162371) (lf 126455112319016)) (node (lf 132503030833321) (lf 123709890928845) (lf 3309873) (lf 15435874371)))) (node (node (node (node (lf 4630683653) (lf 15034081376) (lf 4630683653) (lf 4630683653)) (lf 12752183446) (lf 105785658228184424664121374) (lf 3506497)) (node (lf 5704458261) (lf 5704884293) (lf 7315742763) (lf 3457383)) (node (lf 53328528793625) (lf 1958095) (lf 2039929) (lf 11543969816)) (node (lf 128104447402121) (lf 123709622509721) (lf 3326221) (lf 12483739706))) (node (node (node (lf 9740205143287027277828) (lf 138552693194836) (lf 9740205143287027277828) (lf 9740205143287027277828)) (lf 16980074669) (lf 53332689952801) (lf 3195211)) (node (lf 819742003801809030) (lf 44535120453701) (lf 132507057873069) (lf 3391859)) (node (lf 123705863905425) (lf 132506252353737) (lf 8523833451) (lf 11275567144)) (node (lf 7449485359) (lf 9150562459341049888920) (lf 3408153) (lf 109963645616186))) (node (node (node (lf 1216014783430770704) (lf 139653412798566) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 11732696719070832476190) (lf 1925351) (lf 3359063)) (node (lf 7969714099905612644488) (lf 8560262142083443753096) (lf 110621361574202983892762670) (lf 3416479)) (node (lf 303139) (lf 1531274456545771588) (lf 69826438225983) (lf 17046929534)) (node (lf 62125695639569) (lf 68725987057749) (lf 3309863) (lf 117660629778496))) (node (node (lf 11879587985) (lf 1441187619047604256) (lf 1071984270166769830) (lf 3375457)) (node (lf 6375612447) (lf 7315628109) (lf 13577312605488510795824) (lf 1491079)) (node (lf 127005875314855) (lf 1540278906820018198) (lf 3252619) (lf 139649252048936)) (node (lf 132504104607913) (lf 123709890863261) (lf 3424565) (lf 17046683715)))) (node (node (node (node (lf 1368199) (lf 16107823216) (lf 1368199) (lf 1368199)) (lf 1531963) (lf 140202833862871) (lf 3227973)) (node (lf 14228324501) (lf 13691846853) (lf 1941739) (lf 3211631)) (node (lf 53330676293657) (lf 53331750395921) (lf 3080313) (lf 10201096216)) (node (lf 8560081976655523119240) (lf 123709622493385) (lf 3260687) (lf 1491023))) (node (node (node (lf 110512261177481) (lf 131955757547606) (lf 110512261177481) (lf 110512261177481)) (lf 16980123805) (lf 1585320401457250336) (lf 3342667)) (node (lf 18143619768329) (lf 1477220814650114056) (lf 132507057627309) (lf 3252619)) (node (lf 1335331) (lf 8855378520966094717072) (lf 8255135803) (lf 12886179904)) (node (lf 7449600047) (lf 8255152219) (lf 3522841) (lf 117660227125306))) (node (node (node (lf 927837191354318982) (lf 138555109113976) (lf 927837191354318982) (lf 927837191354318982)) (lf 140200686117047) (lf 7315431461) (lf 3490135)) (node (lf 972865490711117960) (lf 1695949) (lf 140203907735727) (lf 3539325)) (node (lf 303109) (lf 1531274456545656852) (lf 1720444884026638398) (lf 105564391079976)) (node (lf 11216124835161333678096) (lf 12839492374438441861196) (lf 3424553) (lf 136352327729216))) (node (node (lf 1543675923) (lf 175926222913568) (lf 136904835915977) (lf 3490145)) (node (lf 6375596055) (lf 15906480325) (lf 132507192074417) (lf 1105999)) (node (lf 6715398561535624495238) (lf 122609976533143) (lf 3326211) (lf 1409091)) (node (lf 417827) (lf 139103053717661) (lf 3359035) (lf 117661166649416))))) (node (node (node (node (node (lf 1161964990027153412) (lf 138551887888456) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 20669939748) (lf 69825498701911) (lf 3277119)) (node (lf 3422740499) (lf 680003) (lf 132506789159081) (lf 3424613)) (node (lf 10671579287) (lf 663631) (lf 1085498367919390896) (lf 15436144742)) (node (lf 26940786647049) (lf 122060220711062) (lf 3514795) (lf 14362706006))) (node (node (node (lf 40133852209157) (lf 17046683727) (lf 40133852209157) (lf 40133852209157)) (lf 11585104749883086422042) (lf 140202699579551) (lf 3375433)) (node (lf 47830836371475) (lf 12027736546106405347394) (lf 68727060930667) (lf 3375473)) (node (lf 123705863954589) (lf 101553901283135817486237712) (lf 16712007896) (lf 117657945423896)) (node (lf 1342130966160039970) (lf 136903762026649) (lf 3227925) (lf 15436529766))) (node (node (node (lf 147339658502148) (lf 131956428636256) (lf 147339658502148) (lf 147339658502148)) (lf 35738356244511) (lf 123709622460577) (lf 3227987)) (node (lf 1261025489527668744) (lf 114912455614601) (lf 69826572574823) (lf 3473785)) (node (lf 1351843) (lf 5839151123) (lf 208915598884956) (lf 14228357204)) (node (lf 16040583343) (lf 14967070875) (lf 3326235) (lf 138550948364346))) (node (node (lf 3288604689) (lf 140200551866527) (lf 1892455) (lf 3277149)) (node (lf 119859250970779) (lf 128657491869900) (lf 9372022478413690945710) (lf 3473791)) (node (lf 56628003282983) (lf 120960574849172) (lf 17114579134) (lf 116559507521576)) (node (lf 132504104607919) (lf 139103053766869) (lf 3178801) (lf 14227767363)))) (node (node (node (node (lf 2483101701) (lf 14362001487) (lf 2483101701) (lf 2483101701)) (lf 105015642742935) (lf 52232909938719) (lf 3408193)) (node (lf 46730922074131) (lf 5704851525) (lf 1117020816129196200) (lf 3359079)) (node (lf 14966841503) (lf 1712335) (lf 1007667) (lf 17046757502)) (node (lf 1333091880732491784) (lf 119311441764505) (lf 3227913) (lf 16644407416))) (node (node (node (lf 40134926016521) (lf 126458065109076) (lf 40134926016521) (lf 40134926016521)) (lf 12953542813) (lf 1843297) (lf 3490121)) (node (lf 118208171548823) (lf 1035941177416278150) (lf 68727060930637) (lf 3482023)) (node (lf 123705863938201) (lf 132506252353741) (lf 8389615723) (lf 136349643374616)) (node (lf 3288719403) (lf 136903761928345) (lf 3277079) (lf 17047142526))) (node (node (node (lf 112161730035853) (lf 131956831289446) (lf 112161730035853) (lf 112161730035853)) (lf 69823216705583) (lf 1013431976714698912) (lf 3473749)) (node (lf 119307817394327) (lf 8560226109437932765320) (lf 69826438291503) (lf 3219847)) (node (lf 1351717) (lf 51132995624981) (lf 2089087) (lf 16107405424)) (node (lf 62126769446959) (lf 68725987057755) (lf 3211559) (lf 12885549120))) (node (node (lf 10805715081) (lf 9371810785588751483038) (lf 1612349146650951718) (lf 3277151)) (node (lf 2214846491) (lf 7315529805) (lf 62129856716849) (lf 1278087)) (node (lf 100616656707747) (lf 52232641372183) (lf 3187075) (lf 131952670539816)) (node (lf 132504104607917) (lf 139103322218709) (lf 3326257) (lf 16107044931)))) (node (node (node (node (lf 4630814725) (lf 15435874383) (lf 4630814725) (lf 4630814725)) (lf 12282282134) (lf 105785658223678075989245982) (lf 3522881)) (node (lf 5704425477) (lf 5704818693) (lf 7449960491) (lf 3506535)) (node (lf 53330676293663) (lf 1712209) (lf 3080313) (lf 12215058456)) (node (lf 128104984289445) (lf 136903762043081) (lf 3162383) (lf 12886392896))) (node (node (node (lf 9740205152083120300036) (lf 139652204838996) (lf 9740205152083120300036) (lf 9740205152083120300036)) (lf 16980074653) (lf 1585320401457348688) (lf 3244363)) (node (lf 963857191877664902) (lf 40136939708425) (lf 139104127639725) (lf 3424627)) (node (lf 123708011454617) (lf 123709085524113) (lf 8523833435) (lf 1409180)) (node (lf 7449468971) (lf 1794139) (lf 3424537) (lf 12482895930))) (node (node (node (lf 1302673) (lf 136355548954736) (lf 1302673) (lf 1302673)) (lf 106115691405495) (lf 1892515) (lf 3408215)) (node (lf 972865490711134356) (lf 876611) (lf 140203907735787) (lf 3441021)) (node (lf 2751766533) (lf 1531274456545771540) (lf 1720444884832075870) (lf 11544100904)) (node (lf 62126769446929) (lf 68725987057741) (lf 3326247) (lf 123158187999296))) (node (node (lf 14027071633) (lf 175926223028272) (lf 136905372803303) (lf 3408225)) (node (lf 2080595991) (lf 14027432133) (lf 1657386792661942320) (lf 12483354682)) (node (lf 100617059360931) (lf 1540282755446259734) (lf 3260675) (lf 1491116)) (node (lf 132503030800529) (lf 139103322218653) (lf 3473717) (lf 13422420040)))) (node (node (node (node (lf 1630343) (lf 16643981391) (lf 1630343) (lf 1630343)) (lf 11584834533905444192282) (lf 123710025162911) (lf 3211591)) (node (lf 14228357269) (lf 14228750533) (lf 1958123) (lf 3244399)) (node (lf 53330676293649) (lf 62128917192777) (lf 3080313) (lf 109961363914776)) (node (lf 1044928033423917192) (lf 136904298930389) (lf 3293455) (lf 1695926))) (node (node (node (lf 110512261243017) (lf 136353804124246) (lf 110512261243017) (lf 110512261243017)) (lf 16979959965) (lf 1585320401323032608) (lf 3178833)) (node (lf 10330320810210796666888) (lf 1477224663142154248) (lf 139104127393965) (lf 3375481)) (node (lf 2617548835) (lf 5839167571) (lf 2072701) (lf 1278019)) (node (lf 12819243183) (lf 6241869851) (lf 3162395) (lf 123157785346106))) (node (node (node (lf 1187857) (lf 139654620758136) (lf 1187857) (lf 1187857)) (lf 105015911309487) (lf 23891640388) (lf 3539287)) (node (lf 1269787) (lf 1794253) (lf 140203773485287) (lf 3359103)) (node (lf 95119098552483) (lf 120960776315076) (lf 14093884496544365527102) (lf 11274838056)) (node (lf 97318524526761) (lf 12839492372788973043788) (lf 3457321) (lf 138551351017536))) (node (node (lf 1812111379) (lf 12953575601) (lf 136904835915945) (lf 3514795)) (node (lf 6375858207) (lf 15906611405) (lf 132506789224625) (lf 1695879)) (node (lf 8486285992611741450374) (lf 122060287959238) (lf 3350935) (lf 13423181896)) (node (lf 417811) (lf 139103053652125) (lf 3391803) (lf 123158724870216))))))
set_option maxRecDepth 524288 in
private def p2287719 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16ea51fc163043528f606289d504f927ee4fd84608bbb184436285dd147705640c745bb818e16ec33f85f9041128e645d87c8946f0c8415f4949842e08540e18948946b28a44ce8546946702540634a318a1e1524517c68908c128b619f828f06b228ae4a8845e94530f541ab4a27890628961d48528944714341ab4a218c960af436a8628943f0a3c22f45f38be6192c50ec20b143714441ab487788020e1a2efc8770bbd28664ce8356942f0e4c2924a15890a12ac42d4a138a8a23cc27c490382de240a436c2a308d907660ec886d00a928462a2895988be1a264ac86888b7b12ac2a245b78d8a16da2c4c5890b7916662cc805491ab23540634a0f854611a2506c47d0a41282e1d4852494130ebc29245858b0a177a503c32700aa18fc3668596940b1afc28e4a0382ea084a342c5170d0a1182500c33f0a3a249c1ab489d913a063a4ffc6c50bb9227644e85dc93fb0c7c21f46378c6e0b6a4fdc93f0bb527e6058838493ef00840c749f5823a03024f9c39b0a4d27c60e9827c93df0a3c49c49ed851e0d724f5c243042527a61cd852493cf00c406349e5875a149243ac51f10ea223a4f1c0b10429278604a8358819b03340cc49df890e142a4eec16f042518e6333857985b615e431c49db814225924ecc16308d9275e33f85ba93ab22742db430182560c024e9c0b1042d2446287891093a304744568544939f147c43a8206939b0f9c1b3436987de0e7c1b449cb812a083232ac6e10ca9272609981f30501271e02a82550b3a1a8430349c5895621f24e1c10500ea01722d2c007013215b436685a49383044413c46df8dbe1b842f841e583ca01724dfc6ef03f3115c00541e783f2079c02e49bd89720b9a319c2ab06fd15be2b7863305b526ee26384070ab926e63678570936f075c19284f8936b14b42a249b3916215124d8c6c50dad26be249845e935b0cfc1b949ab857a019415c49a9812a08242888358934f14e411049a58a1e156a4d1c50f08c6268644a8206933f13740f28508933b1b5c326c6c50c9907a60f4898c9337143c2a34999898e13c24cbc2ab070d26562448522932718d416d4991894615322c0c5810c960d62133c26504ce01724c7c41d0acd26360af819892ef026c4bb498b84c208522bfc5b105b615fc31e4989880e156a343c17104be08422c1c5830d0e118a4c3c4830a412616121821493070cac2294981866a0eac229497f91da1b420a2c1a1028a068a4bec3d5087d2426484868e92f7233c1ac497984c608524bbc3fd06c525d61d5812f01b525ce23186890b0a17dc106497189460f2c2a6496f83da12ec285496d83da068a17ec2fd05f615324b5c4d90ac925a625d854c92cf083447ac8f50be5188e2d786a10c452596155838491eb160447a49638c2e09f24b0c5330a8d242e0d081a3003a242a4afc25d042925760d0890b0345256e33b843c92b31abc36c49578746149a4aac25d0ac9254e0b7800a92a31a24357864e928705c44a1494f82de08424a6c67f0db5252e0df8949820601724a3c00b128b05bc10b494384b2084243bc5850bed1a1643b86849283078c02e493f8daa1a120b0c1a3034205140b0493d875e249214fc2d305a20bdc14f493b8b0619e249cc33f06b122fe2c186c30a31185e45f8616926f1b3c2e047098e12002a49ac70b001524ce1e58362926324c40f481ed0fb524c63bd81f50f1924be2fb85850d12118a496c463118e1a12495c8730c1d1bce379800a92531b3c2f1492791161b02492c4890a55248e1d7852a92430cd4169491f875e0e94419491d8e02203402e491b8df2002a48cc6c50d0d245e37b800a922b160c326835c92270ebc1cc883e8ba71a842e9491191de09da072c10901c9243e17d829c921b0e34292490b828a002a484c6e10d4d241e261890580aa0b6c2cc86cf0c69240e1098217021602da480c88d04f923fe144836491fb0fc41b148fb8802159a456c8ad04f9185630a867d8cfe19f247cc3a70a4d23de21d86d38da61b5433b48f58c1e09f2479c8ab0d5123c647686a691df156446cc8d90dbd1a4e362869291db1b8436f48eb8d2623a636286e491cf1b1436148e58d1e11aa471c46b11c3228c35f48df86e6237637288db8d8a196246cc6e10c19235e2c485fa91ab17cc36a85b491a709742b348d18a26151c35986e10da1233e2c385f8860304d402e404f8602013a466c6b30a25232e02a80370b2e1b342c548c98c4a168602a857f0b41231e2c088c58d821462461c04900f523062fd88bf8a3a162436548bd85120d6245dc1fb1173056410348b7867e144a45ac39b0ff922ce08e82789163220c36b45878b0e1942457c1fb041122b630788ab8daa1b4a454c3a70a49229e19d844e914b1a0c451c6e10d1d22862428522913f147413c86c3113b1b14308489b800e01542b886cf0b3115d600385738aea15ca44cc207112f118444ac5f711271abc34448918a3a1b042c085f30411223e0fd8206911b162430b488b8daa192a444c05700b209b2443c00705b615cc35e8636910b0fbc2a648838b0617d2440c5330a8921fe19d81f70a1115f6003857f0af921f62a2887b8a3221e636988778daa1b0243ac6c110e71b542f9487180ce21be02a81db10db165c36685e690d704c4093805c90d313742b2486788f605d40d048658f6a1eec431c28f06a9) (ReplayFast.packedGroup 6 0x14e44c44b278a722c4a592c9890f452c8e144846296431c6455f888f132317dc449899108c12c7e2ab88dd06e12c761e683d30c792c6e29c8249163309dc46c8b129577047c0a8815715752c5e55f888e962b0c645834b13898e1562588c57b0c420a9a587c48315f12c360ac8b0b851e118a584c62b0dc92c1e202840b12092c16015811b018d2c0e018818e937b1e0c4de878c96030d0c1ab4aff8726148257ec09504112bee23e8af9872e148257bc85315eb115c35d4af195e215d2579c62d0b712bc609e86ba95df1cac22b86b895db0c6c48245e5800e17940d34aeb88ee148a574c2af08ae19c24edc9db01812b9e52b843a91930f0c2b942a9861223241544ae593aa031a543c4770a41264e3b1875f11351c0619d84528dff073c25389048ddf14b435f86cb0d8223b444688ab14a209e413b854701ea0ee420980670ce7168433946ed82be05bc10b8213015a097c02e803903d60662370c26304551b560fe81ff0ae91b3e255876e8d9b056439a46c58aea12c431b46bd8e0a002a35dc70d00151ae6376800a8d6f1bd400546b58e02002a357c70300151ab6377800a8d431c3c005469b8de2002a34ac6fb001519fe37e800a8ce3007c00542b186220ac2156c31105590abe18882ae8c171bfc00542a986120aa2153c309054d0a9618482a485530a1415442a7850a0a9a152c2850549182630586088bdf182c2f745d78c16175a2e3c60b0b8d16c630585b08b53182c2d445958c16165216dc67105b501563388054800f19c400345918ce216422bbc6a10aed0d2635e83488ba31af42e845ad8d7a16b22d3c6bd0b4d188635e86208cc71b3c4c945718d9e15c230cc6cf0cc5165e36685968b7f1b342df45e18c3217822cfc6c50b3d18ae362862a8b371b542cd465d8cfe1972317c67f0c5d01b6357806c8c8f1abc356463b8d5e1a52316c6af0c59126637084988a271ae428945a38d76144a2cfc6b70a25166e35a851289331a6c24c43498c8e0d2216dc63b05b501b62d1806c80ab167c02a45978b2e01522bdc59b00a9001e2bd80068aef15dc003494d929a2a1a31ac30d0c6929562438a5486930a1c1a444d3861a134a193c307064d134618684d089ab0c3426a44178616105a209c30b08251056185841485330a0c14c4329860e0ca24e1c2630ad51b0e18989c28087006402140418032010219ec30f067902de00d80b6816b006c05a417f803a05fa272c31509c905f600e817c88570c4c215442d862610b2214c3130851139e18a84e6808b0064022464b8d861b0436286d50dae192c571ca230a8d2b8620e844c95bf0974140459d8b3a01524dcc007137216aa56ec51b0d861b1436b83d50a8d2b6e12e856a95b307fc0fe81570ae92b5e04a88ae8ae315c400345ff8bfe1b54371494b851e0af2474c6c311d21562301c6190c0517f637085fc80eb01d44a54ad58f622b4e0fd889094d3106c2b3434f94d207ec448834f0a6607ec28d88cd0d7d2b4620e833507221122567c1f103c20172566c0e1044d2b2e4578ac78be2233637088cc9577024444d48c38076230a55cc28906a9170e1ea8a688ae7038400385730b8518d616d84d10c6a1b3c34e4aab87560cd422545eb91da1afa2e6c5eb0d4217322e0caab0ef6170439b45e388020dfa2e0c22f15761de2001c6cf0b82178c0708003034d2aae55c8aab158d2b2628e85fb8d961b0430c86d50bf6192c50dca1b04112aae1e58aaa958f2ae439e4a199432151a53fc6f914fd1a3e370868f08d10e060588380958b006c00e8210958700fc0588974936314cc4e245f5936217d2560c4d70ac92afe0ac8712957308e455c4abd812a2242463c4d908e917ce04a88c70be52aee1e58a6895730f2c1198a690f612ade1a08886956b1044206890495672acc02a42b5886e0ad41b8412180aa0484559c5970d9a1722558c4df0ac92abe26084f6955b02bc20f8380955708b428d86c313621cea554c4c708d52a9e29685468b3b1a842ce4aa584721dda4d8c9b112c12a8e3df87c9080e1ef2461c339118522de25e85068d671b8435988b6954311e426c850891cb1b844724a9f89ae12d42834a9d89ba15a254dc159139d2a6601082d2924f0cfc493851a952f082c2ef8188952b12ac53b4a9388ba081a548c35108c52a3e19f8356951b0c54188847495171c1c0054a898a360a3c539404f809e29d252ec52d14b92a1e284850b05fe126c1734a8581420dca12dc0a10431096612d825900b928c651888989507007400f8474950310741bf494183e6250253fc953042529f6134826b00b929ee05880da94f3195435f4a7790f6152a53ac03900f5253618a830f0a111946328894d0a9529ce36186c10d8a1b5436b864b14e3151c286835494df0cfc1ba4a6d8036002a535c31f09f129a643d896094cf084c0b8805d015a0852532c175042d298e2968a6190f6151a52fc5111121296e52d889094bb17d44d8854694b721ec4cd4a5984c6159a52bc0a108020e0a52ac1f7007a0682529c34508060dc2528c52d0ab515b6366856d000d187635e861c8d571b0c36286aa949f02841ba458f8d7a163a526c3af091200fc16a4927924e0d5249dc2a305720dc432a86268cb324ec32c4a4b91461b42524c8a30bb1291e1048a45919e0d5a295c4850a5518f631e82da94871b5c4b04a41812a)) (q (ReplayFast.packedGroup 6 0x19f45734c7981360d8a63bc29d06bd31d61f6832f08a531ce1a28347110d31c61ba8377068e15d4207c637081e15ea637c0a50146226a636c9050c6e10242ba80a7135922de0f88333116d31ae1318ac0915b22b42a54c698ca6235c57e4c6789c21592632c9b511e723cc2794c25895605644e585f710e6220c323860f0dae3092631c24313b53186255854a98bf13042344c5d91261b642a24c5b880e155a62cc54511e613c25cdc4ab02b21514458820695230d745b9828b120927b61ea85470dae246432686d1051e27b450f8c4706aa12c4254851106862a4431e8b9b02b615f262bc3350752114a042c223010a171e1108223092a03842e3863c988f0d041e88c470a8d31561c98ae098a71e2411c874a98a3211450b883a922b0f5448a854294430a14143828314422782627c62d0c9d313631586d6989712ac508c28f142131262608500922b245436b4c478dae19341aa4c45848615a2608c8131821310e1a183589853303c6144c418802294261fc78504721d1a61ec5eb0ab503be12380ef04f130ee1dd859a9873004c2314c37837606d40c44c358402166a077c0ef044530ce0da863482d705ac0c54c3189ae158a617c51106862b32616c6cb11ae30ae0ac820c9853309c4828113049a09e2613c1cb049609da612c1d309e6303c2a2854b04fa09dc297853107b2044c611c1bd1209308649f8c1f852e056c2314c1d87aa298a60dc59902a215c260cc4a90a89305e4558880982b0d041aa4c138fde2412608c7eb1209303e0e88c0d823209f2605c8ab0b7918e631c83da81ef03dc1114c0987b212bc2a14c07860e0c2c21b4c05850e0a0c1aa422981f603dc1144c03976224125e9c7810efa241245ec08b117907560ea8bdd17a61d6a600c11911e92f4e3b38bd30e252ffe261846897fb075c4b14bf9823215ea5eec1d517ba2fe441a4bfb883a229c53e856897f31cc428f86cb11ae2b5c3e34025804a056c0c74bf78a1a14ec29e8bb90c792fd60c7813f0319069e24b81a697e7047413e4bf182d60632181c04d06052fbe5a8818c89ab1a7426a4bed84ba084a5f5c82505cd2f765ee8b6897d323b422684010ab52f9e0ac887497cb09245f1c1d304ed2f7e40682e697bb07545ee8bdf0e312f8611f871097bf147c36588d7162d2f760ea851f0d96235c5edc15913952f66197844e97af12ec25f881d05cd0e461c88ae097ab0cd42274bd38a3e1b2c46b8ad697a3028410a4bcf848615925e6c4010ac52f2e36a863682a7054c2304bc983fa07fc0ab8bc8947f090c51f4bc98aea2d2a101c2030686166a5e3c1d3178b14643658bc3911a09da5e0cba706ae199e5dc8666977f0c1c18684f6839b07340dc81bd031211742794bbd860e0c2c21e4bbb8bfa089a18dc31b07a610da5dcc35705e20d62333c5790cce0f72330cba70b2e1674330866f08260cfc49c835705e20f725dbc0170ae2173a5dac5cf02d52ece5d3841297630a1c1418358975f074c4b14bad8226091c13c4bab8396091413b4ba9822603f40604ba786820ee41ab4ba5880e02aa5d1c9b901552e8607980f50ab52e7e186830b0aad2e7614388cc96e314e42058b709737054c54888cc973314e412784cb0ab12e565ba8b9508c52e5e1a188cc972b0a5433141d583aa26464c8877297271d941734b918dce2e3e31d8468971b167c3724b8b812a2d4a5c4c4ad0c6d2e1e124855a970b09245934b8382ba118a5bec28f06b1264639a823f0ead07564c888350e621f1c42e81d516f92e065a188d904f12df642c8ad70bee224c0ac8b0b100e2a5e241852283ab1eb43e38731106a02540ea87df03a622bc47a85f10bee21cc08e86550b0a183c13b8249152d2bee0c68b5101852a5e430884b02b228ec58180bd100e0ea42268401083a26b442041d583f61cc404a81d510c2097414081c902b22a5c4edc1630425075656b85f7112617c44768afb039207340ea828104862c9c429815913b62c2c4038b4f8752283257dcad70bee161457d884b02b22c0c505880695f710bc0fd80950bf217dc46b89d70b0a2c1451d815913b62df40188a971082201c0b38afb10a5276e42581fb012a208c3f98159041617e42fb88d713ae161c4498b7d16e6118c5858b7510820a5414b88070c6e18f41cb8b4f0b42214c08a89da96fb14e45be4b7f849209da5bec33f0b452dee11f878e96f3131c2ab4b77862e10f25bac4a508c12dce1a083cd06ad2dc6128855a96df0a241814b6d91e213ca5b5c457126926464c88b6892d325a43c24b6996ca1e125b3c243098215925b2c23f0e8d2d8e307887311752d86231868d0d16235c2c3820b0a222782073c0e701d92c862fb8893161526464c88b2086f70dec10b4b5f90e608325aec7d105cd2d6e3e184830f6926460ac899113952d4e457824916a52d6611f84bb0e9d2d5e2a684a316ab056423045df8bbe063a47ac8f5115d2d4e495827896672ccc1c24b4f898e2d3a5a8c16304b52b9e57380c0969f188436a82a504162d36234863b0bed2d2e125824d0af52d26193856f0c7d2cbe59782bc968f24fc3144b458d3211a25a1c539049226225a0c163167f084c10b810b016d2cf6233848c967704743a54b398f3e0b9a59bc33f13ea0dcc59ac6550b652cce059842b06fd2cc601887cc965f18a4596c93f08c52cae0e1817e9653) (ReplayFast.packedGroup 6 0x7446a284770f820abc0ac8d0b0f7a0e341c2837f0142100406285b50b6e21cc33c820d0876351e04589329a1704743db8d09054602944e385a104f21a94306860f114624fc2348d0b08c1351648a87b10ca21eec68187b50062336c0e881cb023a153c3d987b70a420e343de815912d61f0468480a5138e15ec13c860f10e6350e10682071a83024c36a4d038746261a66dc9150f62047448a87b1195f056444e4c6d8b3215ec2b88b5b8daa023410449fb895605644fd8a3a945712ac5aa467b922a1ec465587c70ca21eec3d987b70a4a243445483a3073e1ef438c87b50f7e047418f8a2b03a6075c3ad8cd90f8212ac151867b19b528ae08e8cab0f8e09f43098647095613e248ac77904721cea27ec4fd12a921961ea8a448ca32d6c3e1852519561f1c25588650f6a0e5c1d783a90f7a1c643df8d0307aa1942432ccab0f8e2d6c3e184ab0a4a0a3c515839b07261c643df809510ca143448a4a2b96b61f0c65587c7095614943de833f10ca1efc1d68719196a1d6c66c8cae90cb0a3c15984ab06960f54515886496b714941a58cab0f8e1ecc3db8b5b0e320ebc1cd83ad0f6a1ef43df833f07aa2194324864f0caa228c316889318da2bac3e04c6d851e0a8c50f846314a626ac234846d096212a40ae8155037631b25adc52519561f1c5ad8a449a7b06e413b4a45812a291436e86d711ae193450d4a45812a266c2a38afd0a1a29125adcb5b012a32ac3e387b30f6e0f441ec8d3d0f6a0a3c6a086530c9a235c36b820d0412057428786d50a8a12a431b4d4199561f1c49c835d0f7a0f541c987be9a7f1b544664b5b890a2d6a1bcc56706f2085269eccab0f8e0f5451287be96b71d6c65587c702b2272c2fb889308c22c342558b5a9a77228c4ecc9d9042d32be65787c09a73056423289a318b934de0ac81889a6b25ec1064d318cc634c430882791a67092c12689049a63236c3498377014a11c4267859886cf0a241b34c29995612a43e346818a5a19d4340867711da22344558c2918b534be26484f69a5b12244ab4d29894e34a2695c1cf0dfe2414694c52f0a89349e26584c5120934961068ad9041128d619f83d51469348e29685b30b6a16dc47688ab0c22155c614c9b5092630a2681c33f012a28a247bc8f70a8d327e46b820693ab0474483c27913aa0312369ccab0f8e1f242968c9f0da6151a33dc409080619ec21f83d71a0613e427881cf120d340e35386b1114622342348d0304f119ee33a86810cf6228c446864708d209e44db8d038992340a66dc31f19fa336c33a86790caa18ac1bb80bb057d33e667c82169a4311fc23a4b1582c611ba15dc7bf023a1f242968d210f7600c43dc87b30f6e022c1b183650e760f2c17d83e90512151c59982e70dba1b5c36d82a109222234315867d0576309c6078b15087534861ea80950a8e2b9c36d4c4f989e0b0268fc4ab142534761cb892492ff2c4c255897f1369292e52589b499af0a8c2648cd69a3701f40544d1985460afa32cc65906e1345e02f8a7c9a2b0e0c10b81c3021e09ba689c4c7141d0b7e16f83c518ed27c608e89f09a23022c1b14d0f969609e2686c3630796151a685c49309a5342601882a30f661edc08e80c50b6616d42dc8655114622ac3168a5306ea0ddc15f850d081210c418c832108d2241465584930a861f1a683c0a10f2a058c10b4d05802a1692681c4070812271a680c4ab136933fe653837699fb0c7c21e40b5870a02d41bf4cd199a222ca05ac10d016933ee26384688c2b185421e4cf982de245a46fc213042e090c05088df0ab933de3df83a7071a1c64551811d087933d60eb827c99cf14d46734cf3867e0dc2678c2b908d2228c3134b89894a2e22480c9010d0133be14986d499db028406d4ceb810e02a2674c11f04f9339e29b890497872f0c3754ce587ce0d8a671c5370aad338645189da95db0c9457649db93b611aa66fc68f0d052d5e1e58b5699bb120c4914cdb887a19d4340865511ae0dc4288820899b311fc2914cd7921213da66ac5630aca1004121843d0c2a09ea669c31f09ed33464958208999f1aa4666c93f143d24264848468999712241d9852499930dc4663c6570cb624fc316863b08c60af40c2846c998b11a434b86930cba1b941b88cc38a1a316a660c15908c532fe1c68520997b0cfc1ab8cbb86e232e64458656996f2c343da4cb5851e2d82659c87315f932be19f8caf051e0f2c22f8cb192a20d52657c2a3067e0a3c516845f0d061a2c32a862f06ea0dc415c82bd08020c5c05d8449075a1c62656c28906bd2d8604a8b6099571cec11f877899530e7c2924b3586e62cd40604ca78cba1a5a652c62d0cf5243e487836299470bf414e4c5f98be158a650c8a308d9227644e827c993f1efc1c68aa3087532763ca85330f59326e2cf86d69933045c13c4c9781b60364096809e919f233c1044c958116324e08880dc948304745204c918c8e184a647c27912562b5a646c38d06fd322e0e181c50ac92b96049896704fa003c5724c7d812631f406385b510e6222c1058c89802e2782643c15d041531f6007801118f907960fb81e4990b148423b8483055d2a061c98a8099070a3c1518a2d1272192432788a30c5a11a427582b8990321cc44589a89837055c60d4c7f821a02da63ec97b041531ee310863696c305645b04ae793ae))) (q (q (ReplayFast.packedGroup 6 0x2faa6eac3ad0a55374e1f3854c9a5712ec3c94c2f8072034a5e0cbb117812bce1a08c2e8ddb00b4579462180121bb21bdc47f06f50ad61ea852d0a8e1b444768c5b0caa0cfc20383710dae19341aa86db0cfa0ad44c481bd135a03ec186843b086e01a42bd8621054e0bac2cb863f098e0c9a548c1d71a550d6e1ad8a908cc30c2c3304bc186162f026b5c3451ad5356e5de8d5a985f14346174da585063692693c30d1a4d2bb61838aec881f0c2c2074ab586162ad2583c30b160d35a61418d6898e70a1c6394c139036304a5eec18117b9252600e894892070024481494d89062532642c01f1909311e2988c46937b26f45ebc4b717ad37463c182e69b9f1ee41734dcd90420b9a158c01f05610abe00f82ae8f8b0aec3e24dcb84ee09f4122811f0af50a961a083430afa189431e82a517fd37261e583548cf70cfc151828f08da19ec1ac4c9384fa00846494dc785460cfc14784630d061a2c32a862f0b0e0dd415e83590142008404580d89b8b23343414915922a18a2579c32102360afc57980c49b87022c47f4dc1863e0ae25c1c293170536fe00980989b7b12ac69c4dbb85461a3a6dccb6b10a136de0b789348bc7178c21e4db58036007c1c242ad803e0ab26d9c17104be084a627cc4f06a92cce45188ed08d6318c4dd42df991a0b7c5994db1898e33126d7c8ab0a950dee1bd85269b5b0c8408f843e9b570c8421e4da99832292a6d3c9dd0d7136961468293110d368e20389890a1a0dc26d0c2170216084a6cfc52d0aad152614785489b3b098c2b24d9b86ea144e32e851292a7254c10b49598cba1a2a2a4c9590a912a9655287389b331d2411c8786921324242784a71911622ac5384caf829e3612487c36506c60a241e58cae8dc3243c1b2401d8036007410b4107820e1b826cbc17104d2084a653c50d08da329c1ba4d95895611b43488697115619742a2850d06e936162558c5d1b09364e15182b89b23069424c4d8f898e363a5b6c21312a700744a94101820202da353c4c709562db4279824319c21a9a6c7c59b0dc6316a6c4c24b099e15625b6c52d16d928962448a2498cb12ac6324d839b06084a6c0cd810425237e19f84071b12131c0b188de9b1b12ac3448d849b17051448d4d89898e11ac661869301421b9410a82431375361e2008a849b0b12ac2304d7f895614b46bf4d8382de1aba6c0c16f0d7535fe6bf854289cf126c2734d7f898e35f647286d09987101c263846b0d2e1a4c32e86e519860dca6bdc03f03450d6e143828306b535e601e81a29aef047c1398221028206bc44d4d75823a279a083c107016d35ce0498027018d05e60bc82168087010c06d4ae38bf2220c2c386d715c501c60cd8071033d0dee0ba837b1a4135c63a282e6998b0a8c2038cc49adf0c541898562983314bc60c4219815a08626b6c0b1071e0e126b5c403056935a62b6861b0531359e25588798a3221e44da4d6585560e644fc4d6380c6271a6b0c0ad01b5357e06e810101b135761f7897386c60d7c045828912e5356e0d9843f087601ac07f857a9ab306d40d8846a9aaf05640ed4d5582aa15d26a9c38b06fd354626c8563021e15921e4c06500c210f2071c0e30791353e0f685029a9b235c6364d4b827e081a6a4c3931502148423f8489055d1a2634489b491b3294446c88b29a8f235c6a2c155040d1bfe0eb84af0dfd34c615183769a470f3c1eb86629a2f0f2c1b34d0b8412351c2a3417d88ee05f2684c4ab08bd25361d4833505a60104037807118ae11441e2894c82fb13644b5847508ae070c0be40b5871a02d2683c93f08bd33de1e8890499d3090c13b42bb85761e525b6cb13098e12ac5b64b47879e152a529c45f168e0ae2340c53114a61a042a34cdb89560a3c1ea8caf92b2152a4a8c951143d31d623f852698bf0f3c2988546985312bc2a54a4b8a8e151417a83cf0c6d27562198a5093471a4448ac88b06a91bde0ac828f134627b2369c1d119d11a0645586568cb3196421b467b8c76193a328c40118bd0aee15d875b1142194215dc2bb0ca319ec3e142bb99561f1c48a87b10dee1f2429686510f7622a438c87b30f6e0aec23b8521071a0e7c3de87bf023a1b4c1e783d70d0233dc18b89d50946142c28081c9098209f446c8c5a93ab14b44e889b503921b4428488ed0982316a15dc6510f7622a438c8d030f6a00c465587c7122a1ec437b87c90f661edc3e089d50f7e047415d838d0da61ef455183cf07ae0a8c3408d2319ee031468383211a6230a4525846c857719443dd8d030f6a22a438c89d50f7e24543d8811d0f8200c465587c70dee1ecc3db8caf039607440ac88d501260aec3de82a31a12336c63781fd040d275632887bb1a061ed44548719073e275401881590e760e7c46a808b11f927560888c750e760fc463b46f78ca21eec45487190f721bdc292890d0cf60e7c3de87c30f7e22843ad8d451a2e275266dc5f10bf217dc45189d70b0a11a423680c5031e30dc0b281d118dd235646a820c93ab1f0c4ea815908ee1f0432887bb11521c6468187b50062153c48a87b119b6072c68549d58ca21eec45487190f86340c3da8031122a1ec43d987b70a420e341cf87bd0f7e351408e8cdb0486072c0e8827913aa056430780a510e6350c2bd4d458ca21eec3e18d030f6a24543d8811d0a9e1bdc0188cdb0396) (ReplayFast.packedGroup 6 0x14cc25585450dba22341708313062a0c3c40a856905ba090c4e0430f83de26743dc85330956151436885fd03f61b7444680ef0db2191c46b8d8502aa05743f28305136e0c3c3918bf30a93073c636430f83de26743dc85330956151436c8647136e1b5c48c845f05121b7446b88af01161b442fe81fb111a03bc36d867d0caa0b643b287e506220c141878313149a1fe42a4831f051a203427c8c59191a0e9c0e784c310220d8448283cb1ad50b864ce87b910520924170499d933a270c121879f10522ed440c81ef098e12ac4da8ce10da12ed60f782e3151b359c41049c3933a0b82171c2d90eca05d423f8a8c85c31e7c41481ef095614b40f782d90eca0c4418a89b50da223b4589881902ea348443c882085bb0c3c1898451089e0eb41cf83cb1ade1c8a16cc79f05c20b8c16e87831a8a0b644e18c6503dd0b6616c87d1104a08ec3c1481d880e26b216cc82505b2090c5da882905c60b8416e8249103a373a5e3cddb0daa024410442d985b220845e381ee9c4b14345bc4d6f948a2032632c1fb17352ed618983150ad527ee6ed8636933b0c4c18a8e2a92030c7c480843e9223222c4f7461b851e12ac1aa899d0a850b6616c87d105c20b8c16e8783047235c216cce250a2a0b6430d81ef03a6131c3c188ef104a2c6c11a87c48c37145412487c50c36209440ec2350f05186e0f782d90c17131c0e98c6485b307bc0e987e5060a182c2968dbd095627ec5cd8a1305b2004436a80651695182e28a82e105c60b7441282d90492186c3e242d982b207bc0e987e504ee183c308887313fe081c1068a3b1a6e07f40ff8911001a15c42658bb483df207418a830f0c160b640f787d085b30b64305881d061e0c546b784850a0135be16c860b103a0c3c18a87651ade14044148477090620643fc85251c82205471e872311520e6c406881119930a3c19f84070546332271ec81d05b2056418a830f0c16140424187f90a0e072471e4e41903a0b6418a830f0c16140424187f919520eb44068cb50e4538f6018811d113938e605083769c6f0f2c4b94ad995b2272a674c55508d10b6616c860b103a0c3c18a850096ff059c0c642d9904238e416c8825061e182c18a881d0a0e072417082e305ba35bc41485190d9622345bf8dcf0c3708dc6b842d98f0638e441087e5060a390471b842f0a321afc36586c10caa23b444688d70b1222ac6748829136a0bd430d82d902ba083404b8e3c85b314b41e5830505c20b8c187831305ba0b641dd83b907a235c45288def0aae20341268e431022391422583a1073a0dc439187f9054635cc26881191bd93916088812f0e46024c063800f0419390e18883131c7f0e241bf461b85c20b8c16e861b115e35166e782331ae1186e4558ce9105226d417a87e5060a186c406809107a212a431b86d51a8a15d230dc8ab19d220a44da82f50a5a23b41e5893f114610bc71f82d907760ee45288def0aae186c102859a8c370d2c0458ce910521f94182820703fa07fc36a856d000e169434f8b4b0c3617542688c0f08c605a4144829908da0d841518389102138fe1a582f50fca0c1471ec4a90c7138de71b8821103a205472085190d8222ac49f86cb11ae1afc7218765090e1fe45c18e3d1c7d390e41088150a321b04455893f0d96235c3f283051b520564103820d08c6005436a4e418a321b044558e370a8d33a6305881d061e0c4c18a85070ad207246744e3f8fca0c146d486d5112138f61e787e5060a2e0c6d48c1910fa1b5410388cd02aa020c3624e3b97a2030271cc7d1103a0c3c305831503df141c0f7878295b70c4c18a8ada8c17182c3c14e35829605fa305c60b103a0b845eb8e348a930f542a44e3585c2375c25184651c4938c612482788c1720743b287831c6a208471881ed090a066c0af860a93870b84171831305ba0c54299852d1b9e270c4144e378a5a389271ac51b0d8222ac40e878305c22f5c6eb84a31c6a26d44144e358d8222ac17082e306260b7418a85450a6638ac6e74e3382ea1e7a718c79f02de182a717c11d113d38b646b888e9c57270c3cf489582b22d5444a888e934305644d08b549c5308dc7104e278f121e1c6d8877e9c4b0c541898e238ac620a2710c2330f21387e6d08db300b938761d483930559386e18f84f09c3303ec0604e1790621cb4432884688cb1a245aa415b82b60a5c23245cb8b96048a477c52d11de2f8a70ac28f0f35384e04a83d50a861b7436b88d70c9a2872708cc05012215c2707c56d0b15383604a872e9c17025c04889b99372346a704c4c718c9381e0ac876e9c0b215c255885c85ab0b54166847d0561380e3b581d3108d380642d88591bff14b44c44dfd8fae1f6c3e687e11b621f62592cb250f4911962558464946f00bc51b4dfb8a3e328435f4df990e622ac4cd82089bef018c0634df5812a0d5a047c08f160137ce29b84050aae13ac21b4df18a120be42814045808a01ea6f7c55b037a155a6f6c0550d452f365e684369bb30e3405a8d031bb137ae4458a1c9bd316742d780aa9bcf1eec6f0cde10f09379625883d70a95378e3dd8de184661d1a6efc52d183226d42a384b1079e24126a0c873115608341038d411b51377600e81f89bb7055c0a8857495672acc09149f782b216144498b5508c6128c144850b05aa07244fb4dd9950e0aba6ebc4bd096a)) (q (ReplayFast.packedGroup 6 0x6473e4a018d9219f4603824d0d7e19542038a01135a10ec68d811f0b5a2d2a0e1c2171bba08540e18e349e231d1c7518740922f223c48b481d9082207441a4f0f9dc21d1a786cec70ee53c2e35f88ed1dad2a1650287d5080e05d454248bf917e1b92784c9ad1e0f19545024f058a2e1afc542c65511da27ac2868a85042d27ae0ba89eb13113a360098e8c9e0705d401f8481034207244f582768c33146c35f88ed010e16ac2d786190b3a37bc296853707bd3c0628d86cb11ae14441a38891040e055c0a885a49dff01f46ed4efd83a22d2a77dc27700ce2aca77cc1d1005e28ea77bc7891deb08cc3df4ef384661e22778c43b0f060f343314eef91da14d44c4824d19d62332311c51b0d96223477586bf0caa188c3a44ea1879e0f5c2498ea10c693bb676c8eda8c47101c77489ad054e188c0434eeb849a3262043cd1b0152021c4484ee9880e33ca588c30916213b9e3e48ee584661e4a771ced90f7531ee4768655050a368c3f442eb8d9219f435f88ed0caa101c4c48da3124e10dc29a8537054e0bac63d4c23879e0f5c2498c230c693b8660e87529dbf1d245a1873a93ab09244ea8e309dbb21045a187c69db73b543b34ed984661e1276bc78716861de276ac80b0fce1eec0fd8539049238c444788af044609dc0ab8ea69da7026c35a40f7911e22bc13b815701ed32de08f843302ae0544708859895772aec4574a9b8a361b0449f8a9b03f632da768cc1d0d75218e36b864d10c53b3e2038b2911ba26b2766c175042e36840688e889d972bac3ed4d3582b20a3c69a4ec9847e1e4a763c769056a1d9a762cdef0c6a155a761cb2d0dc53b06495888e9d6b3ad415d4ebf96c62f9275ec24903f614e442087f3104620d45a186eb111a235c3018ebb9c6209dc457888f012235de04b8d769d7308cc3c34eb390660ad47594eb78f8a3ad629c81fb171a2d0a759cb7b10b93ac629683d50a8e1b7446b86d111da081c106808103fa025c2b885750b322d2c2058a5081ef02446bb408581ee0212757c0b1128a2a2a756c25d13923a12755c2bd135600ca754c6711ad93a9e03f8d769d4b147c3608ea3927e2c32611c51f0d8e191c36088ab0d9622345d78be3060a334c694811718453a8618289049d3f11541734ab987962ae274ecddb051618da74dce9b0f1d0df61be856a945f28bc2a24e9b84661d4274cc13302520172162c451058a0aba1bcc3790a49386e2608e1a98bb12ac62e4689945612ac3444d4f88f6353a74bc4230ac53a561478a52815f035c06e80af00720172749cd550af53a46096805c9d1f22a44184e8d80fe1692745c09b0dc136de6db82169d130794433498d83d6263449a48c3825a230a03cc50100f2140a743c3ed1b993a1600e8a6714b93a0e1cd89f89d032f8438a4e7f93d21c6a0bdc01d14ce084c10a817b015a017273dc03b1cf535de08b8d769cfb00ec02e4e7b825a0372479c8f30a89334e0e98cd29cf30eb473bc0b1070a39d62938e7388fe12241574c33892630ca738c3cb06c639be04d87509cdb1f6422b891a9cd7124448248c788f6231a734c9dd1515399e3e8884486230c441034e6584721e2a731c23d0e9939861e786c49cbf008415e4e5d938a211a72dc26304351d961a583f90ec90a6e14d82e6939b0a244e64e5982e201726a3cd470db91e7e3cf83629caf12ac3424e55862e0afa71fc83f083a38fa34dc76d08ae1a6a729c4571b6a002a728c3fd0e99393e53385670aca109c726c4dd00b9392e72488069adf35bc4044e49996a20d21bcc25d06f1391e11e87409c8b202424487749adf35bc3ba4e43905a0fdc3a34e419a82183a71ec4b7172538ce13c8e2b81f60312711c2330ef5387e12182789b9f06cc6364d6f996a20da5cdcb9b0ed535ae23f87a69a8b08fc3bb43eb847e1e121f3c3eb05cd0d7e1f3835e99c31d3c11f878c999f0fbc1af4ca3823a185413c4c63847e1cd25fdc1590ead2ed644186d70b792b6e21f83b9082d2b3e60c8904951b34a460141ef83de387a4a0c1ef128107960f781e494fb07bc5fd462183de1882173c1ef05cd09660f7825880eb07bc03a4a6783de29f2133c1ef04cd29760f78a66949b07bc567494983de25220f3c1ef03cd0c060f7830080bb07bc02e486b83de21aa4e1c4570d4126de60c899d82aa1b124a8c09513e90d7e651835e91c7115c35a48298a56213a039c07300f20682412c9510e89208623f847d0ec120663a8881584661f12408ca5d040d20360ac89728ff3115c38447e5905632d43fe47d188ae1af23dccc6317c51e7e419875107fa21723c1c43b05da10f23b2c8350ea60fec1f48bea87f30ff41f383f91ae11d1614789e08e472144242884e8c37333c278431585160d52189c5d116950c460aa8c6c83df07bc4128783047e1d120a1c9cb0a22050c1ac801718da075c6064305823e33d20f7c1ef062220a2171c08d012615f216ec33f0c350b6626388e30a3107be0f78a8d05b20b8c40c42d986260c5471181ef09560b7416c83050a5a26d42638e090da2316445188ed00d635645bc8b1301fe0762188c2dd0fa22b6c3cf42e385c60c4418a8e331a410b8e16c876485bb07bc4ce87b90a660b7440c879f05c62714410430f85460dc2170c3bf0dfd0b764ce87b90a6607bc25585450dae239c16e851d10410b760f7899d0f72) (ReplayFast.packedGroup 6 0x254c18d87f110a2217429683d5056a2a9c41f89130da21b5c36d80b1055e2014476864d0cfa36b47988a5110ee0c5477f4f318486278a76fcc1d10813a460928e9092a73b7c4a980a10636244c20389ad0ea23aee46d86e5168608dc3e2431b83863b7c4a9801b015a37741cc80a106363aea78ec14f033d3aee41d84071e110c6e28d86bf0d9617f432a888d11ae3c9c18d830b080e3c7475d87bc9e3b101c3c386210d5d0c6e35f88ed0caa0c6c02e89ad1b662e1c3de431b80be1afc364865511da19f479389ad101e3c7441e84c716f20c6c2ae85350a6e34ca78ec03f090e07940a286ae92a7254c0e14e59958a396410848778a1a21da77fc5591b1213345834edf83860d2c1d88ebd8162254a61ec8510f8214e41248c3d0a352e1e29c8b8699630a3c65884629993074408f89629453147c2f58ede838737740e18a290fba1f843ae87d70fb20e6c1d783a70faa1f3466487d29453070c5148849109a1dac1cd83a7107220b419f8ebd109614b47868eff0f893c36779874a9d7b21241d3882d073620e419f876b1d7a1f1429c8eff83f6056476acac7111d3af611b874a9c230a3c6634a298386377478e8a2910be21841cd83a7108620dc19f83d50eaa3b943e2853303f62342595c21716560852514ca291c220e6c1d38f2d0ece1d1c3c282330f8a2d0c375888d11ae180c76a4e11923e207c3f888510ee220cc42e8805071e14b441f8cc5080e0a8c266875108de1f145a186eb0dc61ba446b88ab0cba223c4578a4b1dfe0dda514c34b1c220e6c7868e11075e0e6c5148f3106961f1415a8ebc9e670ad44294f3187360ebc51482b51e5f38a43a94a29901e1fa43fe8841107614b41ea8a29154d384640f87f110a21dc442e852d056a0f544898aa7100a28a636886dd0dae1b6c476888d0c9a19f46c48eeb1b5a3ac42cc857b02a2055c6ed8e11068628a278ecf1d1e4b3b243aa4ca7994e366a78ec1c31bba3c743b8876d07360ebc1d387690ec21d9c203833f05460dc432b88db127e1b941478b4308c61f1411a8bfa9e3b070c6ee8f1d1e4a1d441d387469e4b1d441cd83af0e821d241a5874d05463ba47888656943721cc4458a1a9e3b070c78e8f251e5a08dc3e28b430dd6223446b860316f60e9c76d4f2d907e0e9c4154f259e3a070c1a58f25075e3ace75989129e4b0d2c1d882371e4a0aea794c23f0f153c96792823f0f0d3c960fd853916862e3619f8b8c9e3b070c6ee8f1d0f8a092429c839b073220141c78833055e02c4792887790ee156a792cea30dc53c761cd846f84661e3a0e1cddd0172070c23787cb0fc21d743eb87d90fbe146c35f8655183a1f4c1c783a50faa3c743e64f239bde10ec21b8ba100d20482237c46f1e453a7613b827903a22aca237c1c31bba11bc3aa87351dc21d1c1d2851b0d7e19541c78f270e923a741868f25102d3a7628d86bf080e1b2c4468c271dd61b2433e86c1115617844768753154e0f5c1e78f2b0e9911be0e18ddd0172146c35f86cb0d821954476888d115611bc3ba876d0ec61d7c3b98eeb0a5a30743b3838f074a1da43b0840718b60a8c26683771847292c4fdc5ad010d11be0e1851b0d9218bc365888d0d7e228c32a8ddd01723a744fd8c230fea209c42a8843106e3c041d2880905460dc41ba8a370812021c2d7859d0396059c13b81bd08dd308e6ee81c31d3a27ec05c8eed074a308c1868817101e3c9666287f6984702e46ee89fb1dda0e9428d86bf0caa3c9c36088ab0d9622344768f251e52200441d8853080e26d45538c271846367a794c51b0d7e195479386c90cfa1b0445586cb0bc2223447680b91e522a9c6138eeb07ae27541e78f2b04662a8a795cd9f099a24140ac81d10792063a794cf2710823c744034f258f16146c35f86551e4a3c9e14282870fd2101c1b84f258f0e1dfc78ec4071e393bb628d86c111561b2c44686bf11da195441788351056202c3f3852d154e101c7808eeb18b60f5c1e78373099a2b7633185ab010d27ee28d86c111563bb43fa882710c2210c56e83d51bf2143c2978531124e152c04889cf05e627ea776c51b0d7e23b460e8e211db93a7628d86cb11ae223435f85fd071e3a7477688369d3b0e640e1851b0d823c943fa882710c2202456e83d51bf2143c297853114e6024474e89ce9e4b070c60e88230fe63c9428d86cb11ae223435f85fd04661f1c75dc539049207ec75d4f25983a1e420e1c1c30e7a070c11f877a9e3f14e40fd88cc9daf0abc1c341c39e463b5c3aa8ed70e6a37740e180b11dae0284792834b074a3c7c3a44f258a321afc32a8749080e26b43a34ed79dae1dd451cc51b0d96235c3c9823314713b5e0e180b1046e3b5a791c74b109a1464365888d0d7e17f43b5881301723c8477b406180c22aca790c53903f638c45d580ef1566092403382769daf146c35f88ed047e3b5a78fc51f0d7e195420380b90e9a1cfc3a08f1d85463c041b84f1b9b463c663a68f1385461d025a4c309050a0cfc20386c111161afc47689bb1312157429a8537099e3c4c18486c90cfa1b2c446827b0f062d240e582a30c693c5e3ad87691e2b22fc5a14f13822e047c6734cb78a361b0444586cb11ae223435f88ed101e20ac41d87bd0a72223c5b88e31115e156c6c48cb699cf339c2ce8bb90b5e346a5a4c27b0f0610f40e88b489cfb)))) (q (q (q (ReplayFast.packedGroup 6 0x1d525bbc85f0a361afc32a8855106e0e9440482a31146028405680d106ea1444236816316ee1c3c0cc819f03ca122a4ecc51b0d7e1954364862f0d96235c44688a30eaa0a8c41b870f0fea02e467d89d900421f2415e888f115e005c6c58f33868e01f41ba4d8b8b4a04fc23640cb862a217c28d86cb111a070c4c5834b07621d546c580cb0d0d387e0af819903be07ac02e4d8b8fc200fc67d80ad0d4227743c9816f02be18840cc81df04dd33ee4a980d30222049470f8e58931702c4343c9450d410c5618a8687038637744228cfb1315160619f89bb0d220a3c2c04cfb873620e41d787ff05460e9c4168705014202b40688a6f0cb618ec4dd8d8b03ca33ec4234d8b828a1af24ddc4851a26211a343c3150386377434380cb128a2a2c1d789bb1b071a546d888a10e1126ee1cd86ae8d0f0c541d7839b03863774343801b015a03444dd87d51bfa12140f28d8a93770c540e18ddd13761d341d78d830a463aee2428e018e8236c43a74d8387361d224ddc68701420c541d3839b0a2a37744dd882f10760cfc79984071d760dca4ddc68701a202b400d8315074e0ebc0e18d8313761fec6d88831090a3ce24ddc40701420ebc4d6865b0c7626ec10981630a46121446f846d0546200a4ddc0ad003614540508407135a236c3728b430f8a0344121820f13763cec0d081e51c013cee2428e01846e38026c1c0d1015a0ebc1cd85151e5a3cec6c18f3d8036083c0d081bf03ca01740f58ea09e771ff42428ea1107a0c7c263861b095608fc420468783862514343891a9e6f36c441846878386251435681c3128a3774545831503861a1c15d8945074e0ebc1cd86af0d6a1a5477dcb4305461ba432e8ee89daf36c43844ea19c4e20f26dfc17103311a1e4a98687042a098400e805c862b0c544248ddd108a070c28d86bf0caa262c05080b1015a034441c8dbf074a20b44d684110fae146c365888d0d7e23b440980b91d421efc29c82491c62362477d4ea1962a1af2746c6210d7936fe41c88490a361afc45186550e0a1ffc15183750d1e1444263846d108e058c0f2819916ef053c4e74b158c421e2253cc2430aaa2c541084a558ae2173c0b448c391da230a51fc34b0e0a1fac05c89d90f7e14e412481fb111e088c457822102823a324c5c9450d7919d65288752862b377418a86750802101c3ea80b107323b5a33ac3150fba37743ec8675014202c43ea898b0fa60e9453c87cc93171f5478487dc9187195445183710a1a156c51f846c8ceb0c5433a46e7807e1be459489bb0f621f6c34384871316079402e88c302c119d60e1831b928a246a18acddd062a0c6c40f87f110a220cc48f838f100a3cb415184070dce02841bb86570caa236c45586750dca2d0c3e28751046e217429689b5154e29446cf8d8905ea0f3c1268b7693b3026c4a98687042a098402e46e790660e3c7968ddd10a2247c4028a550dce18ec15189d89b5706c42384a55930a0a8c6d1865b0c7627622bfc4cd18b50c6e18a81c30302377405c8a550afe0c6c050801b016234c418584050816101c420883b0fd214b443e851b14c61afc365843311da22344b182791b121bfc1218dab00be29726d5c40b061621ba53cc2a30a2e29e41bb4d318a361afc36586c10caa23b444688ab1e4e34c440b88530a5a298c6cf89b51dd637bc7504d318a361afc32a8f270d9219f436088ab0d9622344768d3106e60ddc288850d068e0c241518557100e133452589cf1122169c6df4d31901e21043fe852d14c6367c6c48eeb07ae0f3c5bbc4cd120a047c6d5457f87320e94415882f10161f9c41a84070a5a146c53186bf0d961b0436483d7079e23b444688ab0cfa367c5bc8d891dd626d426084cd1062128c4828487023e2ddc280431b94aa0c540e18ddd06360ec400c84071082146c53186cb086622344c28278803302e42bf8f371e621d3405c851b0d7e1b2c360865511da22344558f271dd61d2404385ad0032022c448850f0a22316c5cf8371099a0a8c52588068aff34c461e851b0d7e1b2c360865511da22344558f271dba3bac4da8aa70a5a367c04382f5079e2e7c266857e9e6f026c4a98687042a090c130805d0e1a22fc5284a55862a070c6ee8a550142006c05880ad01a23cdc1d2882b105e101c28d86bf0caa23b41b9850d16f220c42438f3983ca051435a4f379b5a08dc79884070e913cc628d86bf0caa1d2478c83769b5b34c4551830b080e1fa479a4d31987a146c35f865511da36b42ad82490f6a34c43de4dad8a1a14e41b987bc94ab0c540e18ddd1b5a0e641d2882b105e146c35f88ed16861eec343898b123a1ad40b7894f14aa090c4dd88309b5b0c546d68f37080e3cc43a44f379b5a101c18584011bba0abc1c387e9046e2a8c79ac1fb1122273c28d8ea7802607ec12485390d7e1b2c2fe888d044638c475382769b5b37746d68c3d1dff08dc3a64dad862a070c6d68f311452146c35f88ed114600640458eff0486253c10886950d5e058c4364eff934a224200cc51b0d7e1b2c446898500322704069401991da1954343801900720174130894f0d2a3bfc3574f31871e1d1a6d6c31503860c6c1d882370136254c28d86bf0d961954476888d1b5a034c08881251c6239643da87bd04863bfe1518da29b5b00644a34953807204b4069431b871e251435a43159bba) (ReplayFast.packedGroup 6 0x7940d04ad586ee0a8c3fd498b819601bc56a8b3316ee00743a8874d0a3a1afc01f87491316308c3a780ad12bb121c0f2895c9847036c10a81110486227a470c8e10a2d2dde59980b10196085c0b189f905421d446fd874c966701bc065867112ee2ccc41f8833067e08dc75b4b338a321afc32a88ed1666101c5a182370f7626b40508cf8966708dc5994ad581960abc4fc8ad516ee1d2256ac0cb055e27e44bb8ad4980f0a8c2038af595ea145a56acc0710a220fc11b8ad4980f146435f88ed046e2ccc2038b43187a1ed415188c296ef1d442038f310a36028435f82150caa23b41218f1a8ce302c44fc89450ce12cce41f880f0fd23cd43de4af591861afa56ac80510663bec3e240f781ee1e2a55dc88f0be2220c2fe86111e412a8e0fd8ed49537143c44c48c38caa38e44614a29855e37f44fc87d493ab21b41518cfe9317131c599479f84f2183430788ed10e6269410346a79c021d3234dc1d30d4d188e065852480df032c292806e81ef1e1c3bf8db10f1901be03780f71bba211230cc8d706ca022c10642c381f60dca07bc0f700de39b207bc0f700de36e207bc0f700de1a6a129c82f183a214a07bc51901ee022c61640f78a3603dc3af876301961b0445581770eb63cfc3b98c1d154e24cc3b341778d96235c16140f78a361b0445586cb111a1afc476865502ee02e4311825301ee3b74775879f0a5a2a9c1eb8b9f13aa1ecc55187bd1e02332430c837281ef05dc12980cb017225dc35f86551b823c9c365888d11da3bac6138cc9131614e41248b9f01ed262e3db8aa30f7a16744d685af010d238e7778ef084a71b2c0bb80cb04a61e7c6e089330d9219f436088ab0d96235c6038aa70f8e1fcc161479f983a1f1c41187f31315094e065897704a5188e36588d70e761cfc3a182c3915e3a9c447425382ee37043658177019602c4037825312ca2a6a129c7ed102e262c3e041778a3601bc06580b90d7e1b2c360865511da2234455817706d6101c79382c30e86094c770879f0ea5094e3a6836b04a61d1c78882b30c450b0e0bb86bf0caa1b0445586cb11da08dc119888d01723bac1b58f27080e1e443c0852d183a26d41618d9e8f3f14b44da8d9f1dd60b0e780849318460dca0bbc6c1115601bc06581770e9a1d241618ee10ea61d1c4998aa68587094c6b28f1084a70d2c22a8b7706c505de03782370d8222ac06580d515ea307455383cb06c6238a06ac2330f1501be05c806f10261dac3eb884902ee03543df417780de3c3206ac51d0d7e1b2c2fe888d1e4101be06a87dd00de022c5008ad480df03543ee875d00de2f9c3d8406f81aa032c3ee856f0faa101c03787d30a3e1afc364865511da19f412980d51e7101be2b787d50a2e1afc32a89ad014201ba06ac17715760b0c73787c50196119c06a883f16860d2c3cf8f2b10b90b0e55d817701960b0c04d8a290162345410a42c3957605dc1a58edb157605dc1a58467019603541614abb82ee2aec04d8751157605dc1a58ce695773a6c065856f0d0e2aec3b487730ebe1d8c6c54abb819615bc55d851d0d7e195479387490ea61d0c6c54abb819615bc1198aba8d0f08dc11a873682ef05dc776808b0d0e1f1464b883f168632de37588d7115d325e0bb86870162325c49a4687996e3cec05c84670d0d32de06580b1070a02c43388c978296085a0bbce9b1dda05dc65b874682ef032c23381771e462cae39a82330ead05de0588385003a2cac10b8215055e05dc130805d1cfa325a776c0cb1e2e3bb279dc82b1e2a1eea776c0b90ade3bb4419885d056a20fa776c4671e763bb43b34f3b983a3b7c2bf87729e2f032c79d8f17103e1fc43b888330f8a27ec2b7883e9e2f3c5c6e0851c9e2f119c06580b90ade1a1e78b857f0d0d3cee6f080cb1d363cec79fc2370e693cee2b78f23817215fc75c87488adf02c4037c0d901ae01bc4a442538fbe14b410e87cb0f9e119c06580b901aa1f542038dff18b637bc5bc8f23099a0f5c1e7856f0af218fc303825300a22e8407d843d06ee0a8c1934f39846e1cf23cfc8330a7e1e7a795c6e3115639c45534f1d85e635a206ac0b101a93b6e065851d1b823c740588eda9e3b1b0445586cb111a1afc4768edd0a5a2a9c5cf89d50f66362c3de4edb88ce0352161c51d1b8225dc51440d5870a0abc1c1836306ca0f14161842b020a03526e0c6cb11ae223435f85fd1db5362e29684070a36298c35f86cb0d920f5c1e788ed111a19f46c48d9f1dd61334482811f04fa33ee035843c99cf147436588d7196e022c366820c996f026c76c46758d7e23b433a4b7787f21d1a55dc51d0d7e195479386cb111a3bac61386c90cfa178447687910f021e1c2968a6310fa101c17a83cf1e552806711873c81ef07ec44688d70c0603dc13c49fb96861bac4c5c88d11ae38c46138eeb1576223a2bfc51b0d7e19547748309080e26b41b58f270d9219f4360888b0d961784476833f169209341258a0113160f4c1e68a3b0792339c2bf8904931709340e889fb16951a1e65b82490f790c5671a821a83873b0471840cb9bba070c18a884d10aa262c42180cb075e202415183a7106e1a1c05080d114de195c32d893f0c5a18ec5bb828f10da118c0b18f1c96ef121442d828f1b81032e18a87e110be37740e1898b108621540658837074a20245bb89d90136)) (q (ReplayFast.packedGroup 6 0x1c3e2318671851e1dfa277c51b080e1afc32a88ed1312368c286837316921e820cac79b07321e8a065c2490f29006627788a900321d5400c87e1019613bc0ca885f1386026c1a5870f10aa19c4421881d101200fc73d80dd1abe0174088817112c607240cc879302be1a8240ec51b0d96235c35f88a30caa1fd405c82a313b202841ba8511068e2244103846d002604fc2d246239a4616620cac62303291be6106820708c611840fe81ff002a3c72373c20d17061b860fe81ff0b491a3e0fe81ff1a0919d62998aa289df006441b8623032a006442f884d0196146c364862f0ce2210c2778021007e2024147892705820f2c1ea831f10c2216c695854c89df0064065819510be1d5428d86cb11ae13bc04588af0b031a843e486210f2513be28d86cb11ae1c3c06e8d5f025a01743c981710466077c3e48199029e223a0cac01910be06543ba41f79756306a0caca390ea9049621882b8810f022c4f7406f83ca07dc05689491ac1006603780cb003231d404387d90f9606543e98125004200fc15787cd13f209bc3ea419598ea23e46968485145104964928c751cee1f543e987d914521f346e3814f01ee1dea043c0cb00de006463a801d010e1fac4228e77107204940108039007e1ffc137882d11f212140ca89bb108e1a4c3728b8503de1efa137c2a301720cfc1478dc7057a05540ae86270c5219544458a6f06e20d6407e807d13710496065806f003231d40438e771072211409288f91a5a12143ff88471376389c34986e5170a3a343df4125905a049449287fe824b31d473b8839108a149c4dd85810d32022c44681250e9503de242896c810f01bc00c80cb01ee00fc04388f9032a04e610b80c90dc1021e065801900de03dc01f82af13f200e4043801d0272028405686ad00ba27746d982430576149c3a48ebb1d9e20ba09cc9450d5903de043806f0032007407b88f91a5a0c6c2428139014202b413784ef151605bc70f878a89df1d3c6d88cc31c4e1a540b18e1e84df20ec75086af02de387a09cc9450d5e1a5476b8a8a81ef01bc00c80cb1cee0ac407b8489053d03de03780190196021c73b85270e923aec3a6408780de032c0438021007200fc07b803f1d1503de065806f0ce2006400e80f7014202b402e8db3057609242958139107620ac3fe883d051e0c7c5c28b09058103de4a286af1b062a2a043c0191152032c0378019124a032c0378019003a19c44a380ad014213bc04380f7151620bc4ee82b51c5209ba07bcd8302de387c12980f689df05c46d982bb0492094c2778139880e2d0c76786e9105e197409c44ef90763a8470f86ae84a712145994139935a2b52043c0ad10761abc0b789dd1c3e3cf42428ea0803300643e88086824b1c146af80dd022204b4718805d1b661efa043c0191092094c42587d700de032c043882d0e96146436588d70d7e17f453183cb0a5a21143828671013628fc41c8361015a0a2409287ff12ba3972092c5190d9218bc1518e5f09dd021e29688450fae146435f88ed1b12204c03780cb0e9619c441c8139010e04943ff408788221464364862f0d96223435f88a30caa02e415184ef14de00840508087057e29e42d7827900d21672129c01904a61d2a2e5ce2506e513be57a82a30a321b2c44686bf0caa13bc05083750d1e14442aa8891192a09e2277c6cb111a1afc4518a791382036a18dc0b1128a3aa2129c0cb12ee032c0378671003220e44228253024b1f5c01f8125015a1c1435e816f1c3e1e22129c0cb00de00643eb8849105a04e4208833f0a321b2431786cb111a1afc451865501721ffc1518375014229e40928021057e09e404380690b5a172a092c70501b2036c04586bd022204b40928b53129e017412f87be8273146435f865515ea26b43ff80a1007e036406d808b0d7a04445a98b150f7d006603780cb063600643ee8a850fbe1cf43ec852d0df201bc06586710faa101c3738af5015a1f344ae87db0a2e17ac5bc4019863601bc065801910ba14b409c8671107e0ad44f58f2b106504e64288671107e1d4442e813901420ad4419809b080e1c2c12980dd007200fc4028a5d0546090c1bb88dd1bfd094e42e82b51066101c29681111ce223da09cc2b5103a20ca00cc31b00de032c00c867102722ddc3a4413984a6026c40e80a1027221044998a6284a730b453280a10273308c5024019863601bc065898b04a63c3c77080b90e92101c09c803f0032028469841398e92101c28c86bf0caa19d4125824d0d9219f436588d711da245c05080ad1e620dcc1bb82b30a221434184820918b6022c06e81110272258c21e878300be13bc50349178a32261433a42538636262c03780cb003a094c40e80a1015a245c01c803f00ba36cc6d64917903a02b404d80dd025a01740b88db30a2e1b2c78588d71c3e077c0cc814f122d207604d80d712a62522129cc2d080e094c28c86bf0caa3c9c61e80a1103a0ddc1848d8a987b251476886b4985b3b7c415498b80de032c338431b80de032c4c587dd06362a163388a84863701bc3ec8ebd0faa101c57a87cd0df2145c35f865511da0c6c05080ad06e625742868b790fb51b9e2038af50f9a00fc28c80db0d7e04b409288ed1cb2090c3734af585462bd2611c4070caa23b41b9850d13d52dde203806f02ea3c124c5cddd1315257601f895c9667) (ReplayFast.packedGroup 6 0x61c54285b90e4a20b441a898b0492378415d4b4383fe23322c9c52d023a350c10685931696024c60781d100561834307861313a223b44558aa714960f5c24980470aae10c40364b2783a6055c5f989d10c1e129c43988ab14962d6c6ed495d910625724c5c52d10161f9c45988d90c1a183c20288ed10e622ac2ac89b5154e124c17a86371a8618dc0aa815d11bb1b1436a808d19a116e654281870b7223744c5884b164e1d2c1248b42964f1d2c5938ad716873bcc15d4b338a5a183430788ed1bf215641ec84cd02ba2c6a593c52d0be2220c47686110dae156413c8277136a2a9c0da811902260bd424983d118212c9629685f1110623b430886d70ab209e46138c0f136a2a9c089859905ea124c1e886629317061c54285b911ba21943a988650f2204745c5897f84660aea46ec0190e521cc44bf8243049a092c38b8da707aa2a9c36e888d0e3a1c8438986d311b925fe1ea8aa70db619f436e888d0da223b4296872114a21564205897f030209dc4c589f5836a21ba4bfc3d5154e1b444768a5108161b6c33e86dd111a1c743908713184e262c46e45b9950a061c4bf8243049a092c2dc89f510961e945928cd9042621142558163098e35f44da4b258fd6204c274876b1c0628fe51f815102ae2c944da86dd111a235c6078c6c964b025425784a71636183c6078c6d120a220c1e886d7154d2c6e4398df904120f445e54a3f8a5a02544e589671106046436b8aa7181234a467b45b9830e2a144bf8243049a092c4fa809510ca1fcc41187ad147e1dcc66c8215042616e44294a3f823a074c5f9896715ca183c308815110e616dc5828c6c8b7302840b184c712a211ac31d85b893eb0064390871d0e521cc438b83d5154e1b7444689f50e260c1446ec8dd1d6127d666c82130e56058c6bf48dd82ae23724bfca85030e006451f89f5003228fc4258b1b0ed614b466c897f10892c6e3f58813184928fe39487310a5a0ad41ea8727154e1b4436e88ed111a15645898be309821cac51f8712950b2da45428b158f122c4611f874a8517003c04a835706ba14341a085590996349c0ac828b11952c26119874a950b061c542811d17161a1c15d4b07846e1cda4fac11d012a09e4668860d0c1e1844287851103fa07fc4768873111616dc4c4855b13c2272c0ca89f50816005c5d14b018816349a56ac2bb156f08d438a4a85950a00645f04a8580321c5251fc37b0e2d28e64398dea830f061c41687e7101620cc51f8518830f28e400c81870e52212442580951122146c28886cb0d82235c44588ab041a278422e89b4830f2a1443287f3030e2172542c72f183a1cc251cc01914721cbc4248833023a2e2c53cc7c5046e1d42532c1ff0c6528e600c8a390e52204c3f5882d012a146c36586c1111a235c2c4888b15ae1efc448820d0a22278400b86d51de62cec13c8963018e018c5a544139752104a51cc0190a361b0444581951472202c51fc1771bcd28e600c818714721c420c3c51b0d9219f4360888b0d96162446b811d14662bf44e5895112c6061c1e44a398032146c390817714531c64503c2330e290f2628881fd03fe1d144f082970ae216342d5803700a22e941e449fb881626920cac28705061f9c4f0871c803300640ca87ae93d70e9c1b149d99dce1d524e1c0831199233e04888cf0dbd24ce2ff89a68d4f09e403381b517422aca0cac19512650bae29c8b8516361bac0eb81cf111a180c13c80ef1565065600c8797032a22a4175442b8d4e1d221c2c7a70f521e8c6d8879a86bf39d468e8c8d070a04341af842a93831e544dcc2350eed06560ca80190f4106564dc819500321eb415a89bf93d21e8a4ddc1c904ed26e60ca80190f5a30743d5497b812e0a5c4bd89848c670244319498b823e09ec035843e930b025c64346df8122310a35bc88f0dbe2d0a2d8c30d061615720cac0190eee006439c8019032a16c44c2852b0f521e843cb853f0d6e04f471482bb019614e40fd898b0f462e34592498b83f614e43ce87991a3a149c3cd847f063e1e9c2638b270c361b8c10184a5095a24fc2cd8b83156d26163d0879707361e8c19f873904663ad20cac019032a1e924b6c08b1121257636b8dde92a71fcc2968b9c8c6b26fc3a6431d95da134431a86a5063a1682472c4c711c9245614789150571253e0488b00928f08cc3c648e3896626f20cac5b1032a149246ec52d07aa151c36e888d184e235c2bd8bc71d6118ce1a18a468b63006417587968aff18cc3ec44ef88de1f12175c0190e7200643d585190f3a1e640bb82ea832b065400c8738832b00643d280190f2e065400c838f074e1eac3d18f1505d723743ca419580321e9400c8759032a00643cb839b0f46238c3d04195832a00643ac4195832a00643cb4195832a00643d587a10a321b2433e86bf0caa1e743cc824b049a02e44a382b307321e8c203833f0afe3ba42d889ac832b00643cb8019032a253c3d083991d660acc233801905d61e8a0cac0190172253c1598399032a254c41984ef105d254e3d587a30afe1e9a4a7c019128f1eac3d08ea50f3524ce00c87a4922f01a455948e38f321e7415a89fb0f5a08dc15d462580ce33ea2d8c2a71622187c312811f0b62238a175c36b0a321afc32a88ed18f63ba44c48309054e14d429b82eb0c3e0f4c33148dd84661dda40ec497160d))) (q (q (ReplayFast.packedGroup 6 0x2c6604380dc959f00945678a270afd2b3e5678cb50fee1f8c542c1591396220c59286110dae092c1268a85181e30641ec8cf6961309e46138ad9147d2b3e5678a170afd160e29685470b061b5a567c57f159e279438f4b0586120c341858b1e959f14b42bf89e50e4e0cfc390871d157e0a3c69a8d39188e025c25884a90c6e118c36a8dc48c6318c437582bd06de2942065c187019525361d48c85129925be06a874c8c1703d455940258c161dcc42c896f004a2bca51fc11317f124ae5f1892b139500964b7860b0ee6009442c40bf97ea2fc2012c7ad10461fcc0ac824d0496090c04a81d3139628fc05f85f10bee1a345a585990b0a2e540128537068234fa4b7c60b0e621fe64f2857e8c17182c4b787f8947f223451f4a318fde206c3b78e071396220c30886d7181e2b3a4b7c60b146225ba580c4ed04ed25be2bf852d169e25ba579cbe30c1e21cc5ed4aed8506117a573c52d0da21b74476888d0ab2294413b8279099603d40eb8ab2947321cc45582071a522f2a518c4ab02b236f451c8a3095b32b6457e40bf8232303c01586110b6e27fc5f780be959309f43078ae514fd2a3e00b86d4950b025429685471bf21b743078a3f91ae303c57e8bc91395259e13e89670c1e055c58d48f183a6092c1268a3e8d372e7c4788bbe8c171a6c3d6869b0eb21a6c30587a88f73309c13c80f51d39182e30587a68d371a6c3b987b90ed9276e52283d9012a32041488a7e8f731dbc263852d0d9e151436888a311da2c4c12189da8d371a6c3dc88170fda214c612884e94ff22ac6948b1a8f731a6c3dc8859012a14b43f7881b1c0e08344418897164a184436b84a90962092c1268c0f0a8e0f4460947b98d3602543dc42eb83f609241754313862605a23dcc159041a17c444188a30c221ee45544a39912e28761a9820c934b074c58c469b8afe14941d687130e621cb434d872a932f121c0f2899702e2066a4cbc48703ca35e402e496f8ec21b3c508416187e61532037c03f090e0cd44b7806f02c1262e15888ca931300e406e48c38e16085c06d81710601174e151833f114623b4466898908da36240fe85af0ba605a22a8c8a30aa2230a4c4c33f0caa230c4668a6f082233aa490c39513f115462a884689197121c490481d850a11a2333c33f061d19160ba8c7507262cfa319c3d10a8d17ce5628a5d007204d406e45b98a3621222bfc54f04e20d2c00843c9823216621cbcb090f7d0dee364835d8cfa2ef21adc9dd0de50d5e1cb8524863b251c3a7428b9b021eb2128cb2b0eb5082e3c78249103107363338a22830f1ddc1198738823706d46d5400d801a232a08ac02f031d00460c387d3002200643eb871b10ca1f7a047c1b908d500460478011030e05643ae8797048629fa047c1870fa6023c3ed811b0eba228408a411b830e023c3ed80110a7e00643eb87d30e3602543e7873d046e1ec40fd824f04a2082c2fc887313ae161c33e86c1160a046c2d0857b0c8a16b40e683cb07a61c6c58287db17ba04444f387cd064e2c3c21e84070fa9073604a8633151e02ac3ea80c3161e2cc208dc51b0fb9023e0088243030e023c3ae8a7f0f2d023e00c81870e361f4c3eb89cb0bee224c2fc89d7011e1cf41e68011012a1f2c3e78b05046e1ec41278251172a166208ac0190e361f7428d86cb11ae272a047c1870fae004400c87d30e3602542f98a390fba19dc37189cb0be217e42fe8587022a1d7439e853f13122a3c3ea808f06ba0d5c3e587cf1732094468e87cd063e0a4421f811b0b320d6c49b8571034a2bca08ac0190e361f5c04a8a390b6a2c1437186a90cee176c3e587cf196a2d843e68297052a073408a86530c9e235c449820b16ea1b542308df30c6d04562f987dd012a1f2c3e78b73143a2a3c2fc85f70faa224c1cb8b9515ce04542cc4011830e0044145831d0fb605644c5431d830e00643eb80110fa61c6c04a87cb0fba146c35f86cb0d821b244768589111619f41bd8891134a10cc0ac831c86f7006438d809515921f72145c019030e1f5c008871b0fa60a2c0ac875d1e721ec456b85f111da0dea145c1870fae006400887d30e3602543e587dd0a361afc36586c10d9223b42c4888b0cfa2dcc14583d31122143c4d285b908662c1418ec0c10792031a145c0950d82222c5b986c90cfa1b2c2c486bf11da1f2c3e78357151e14343ea855b0ab22c4c200840b099613143ec831d087e046c1ad828b0f9a030c05089968023061c00c871b0fae1f4c00889cb0be217e42fe88ed0afe1f6c40e898b91421d7240ec9d7012a1f2c582898b07a61cf411b87b10a7207ec4d3855b0ab206dc40e498b812a275c582858716e61f3c1ab808f0a2214342ad855908161cf411b87b10446269c07081b7126e16622bfc57f0eba1f5c00c871b0022272c2f888ed0e7a14fc4c4837b8a720dec3cb457f8fae006438d80950022272c2fc867d0be223b42c3857f0e7a0f4c5b989d70f962c142dc8539046e1ec24c4ce290f6115fe5b987cb0f9e0d5c286855b0ab2102c26584c50afe2bb43e6843f02360d6a1bdc9890ab22c4c3ea84c106f61f622dcc5591602156a2bfc357151e14343ea855b16260e5c200857e802302543e587dd0a3617cc35f86cb0d8223b446b85891116082c287851103fa07fc4d2898913c2102c2198a33018200445d141878032) (ReplayFast.packedGroup 6 0x5e6012857f085e09bc3f9882310ba216405f851b0d7e1b2c36088ed111a1624445809502f223bc2e5c87b0ab62ea43304179804a217441187f3049609340a1c0950a361b0444586cb11ae22340a18890817f09bc42c80bf0f5a208c012885d0b961a6c42987310afe10bc28c86bf0d961954446827704f2075c0e7817910822acc07a80f1135905e605881790d751a6e2bf842f098e146435f86cb11da22342ae827704f203d40eb81cf1565172e398802510ba208c3f9818104861eb44f188411406146c42986bf0caa228c47685538d36131c121855308d62d442e5469b8a361b1c32386c111161b2c46b86bf1146131c19f824d049615fc21788f1012e1a6c0eb8b4b0daa166a34dc69b12c51ee62aa849315ba26b2137c02504de215c40d80bf03021ee428d86ef8a5a1afc47685590d9622342bf842f10e209dc0da86ee90e314b428d86bf0d9623b44468a510ab209dc13c8411036a21c23dcc26f0f721d3a137c917117e009448b8947124a009429686d10dba23b44468a510ab209e407a84cb04dd251e01289170afe10bc4a38924934b077c02e4947903e2b9a48bcd67049a092c05f8025122e1cbc13789259c0a26d2137c81f0fe209bc36e491784921f1401287ab0f1e188449a48f1867e082410681fd03fe11ac0b48bb706b123be08c81d704f523a60508a6e917f14b428c88e90a321b2c4468b0110f912be5628a5c817f02fc257885890f714d429b81cc8cc315642ad84cb0cc112be3b98025124a21720e6c50d039902fe01280bf0ede206c3f78857095e21ec5928617161121ee2578025017e206c3b788570a5a15fc21785f30a3512be05f82490f860c7405fc025095e02fc3af87630ee221ec2968aa718120f4430b827704f22a4445f8ba0817f14b4012857f085e2f8c47781d3134a18343078611061a131426588ed10e622ac4ff88e7154e302428c83d10fe218f431b89470bae2b645d08061017d12be257824904a11a6e48b84f6895f0934125852d004a074c4d4809511e2146443c86170d821a6c25384af148a303c44583d1180523c63f8881f11e126a60e9824d04960924296857f085e253428c88790d961b04363869b094e12bc44685e11156191c13e8aa700c20f4448b84f7098e02fc2e7866312cf1cfc3be82330f65253612480251d361f124a3c1d30a5a09f430788ab1a522a9c604896707a2025c04886371bb628e2492c1d30a321b2c446827704921fe679787c68f7309244a387c28be71afc36588ed111a1ee42ad430184661cd2175c2330f85021e1ec84b10a85009601288a1010e00942bf82eb060217cc492857e8be728944f2864510010c062bf8025060217cc3fc8d6b15fd1fe61478c810dc6183c04a87a90f3a1e8c4f7865311ae2bf44a6850f04ee15642768a2c8be715fc01283010e2e2cc43d3430193ca191450b872b107602544f7865311ae2b5c77f82ba85d7021c175857f004a28944f28a170ffa1c7c19f897f057614e42f942eb810e0bac180828f19021b8c3d48b850ff10c06147857f010e0bac6408691012a02e450b8301107a2d0455442eb8afe10bc4f2872d0e420bac56a49258f360ea450687a68be707ec5638ad686030cfc4f785bf0c91021e18080868b7f0a8c32a8a4f1a750c06450802484df223446b8924810f021c42c826f0fde206c012857f144a200c1478c47169226a436f85f71106224c36b8a1f170626dc231426f8a5a1fbc012857f0e5a0eb463a884f0f5239e45128301107a200c15d833f054609bc0fd874f1b3600840978cec860300942bf872d075a31d442787ef030200746d98e79144a0c0441e880304de174c01086491631021e04382bb004a15fc2df80b90be62b5c2f888ed170a2c6a2dfc0250afe10bc2df88230e620eb41758c7510a516fe12485390afe10bc25585450da21b742fe88ed111a235c528827704f203d40eb88af03f602441118123078603842df85c896630eb463a4087810e3cba58dc8530c8a1eb21e4c11307912536125824d0f322492043c0870be717cc255852d017200942bf89b50da21b7436b88ed111a235c3268b9f163615645288279099603d4625894d169e19143cd4b1b8172092c126894d169e19143cd828f135125363f6892593962bf40ae81550daa31b451f8cf48be7253401240879e5e00944a680250afe021c63a83ad0c8a1c5a043c52d095626d436888ed173e1b5c32680250afe10bc39583ad15ce090c3d38e79124a17cc41d8087100125360c08313898e12ac29689b51b1a382462c86d103ae073c18388a311da2aa42ac813f0625104e2e88168804b104c2bf8025163602e429f834b1e7e0aec5c58111129a1cd2475cb1311d6344a58dcb1b082715fc5058413004a2b3e3a0823f0efd25fe11b8740882732d4209494d87ee0752320c6410651104e2bf89e508251fe64dc82ba88271c7c0128abf051e24bc4478ad4804b15fc01287f9129a104c3fc87310ee60d2c72544138afe00945678b31144e1d8452283d107b202543b1875f0a5a13a42bf842f051e32042da86e312fe119c5a489ef1352220c36b8c190af23b1433784129693194c32688d70dae2bf44e589b5183207f40ff815d0d8925fe3b0828f19021b8c30787350ec614b4274876d1b121d5c4bf827904ee044c08c886e92ff09244bf4b31959e2c6e2bf89e50e25)) (q (ReplayFast.packedGroup 6 0x1d6429587a893f3155423549e5823a236452b8906923b0e7c54342df871a0b7a408ccc71e4d1e7e20388d88dcb0c344078cc51025119632a88a308ca11a426686388c830a3425882ed14a511961dc834506e1001e03780b9004a20d4003876708ca20bc32087a08d27073c51f46418a9e09c4322801088cb00943b38313083f2284418430390222a9c28885bf0da1009e151852d0042009c01681a102c621b434c86910d2e1a4c46b893f11561974372820d040e118460c8d89017607f42588c70800f00940ac8d8d10621fec03780310fce107c4178477000e01bc22a854f04e20044217880b0fce05644a6898b1b1a20c42968785060634e476184a3095218e41db83b917be19042ab43038e8e0f2c3f3842f05120a4c0b58303076e2f7a181c3db136e19920b5c32f097a0c0a003c1591022160c55381fd03fe0a4c36e8007111a17842ea8c2702d5107e012880b0fce1fec4d483cb08ca12a44a6854f04e200440ac8d8d106200c4296842f1316236c3f283930c720ee420f8d43136e17dc4498b82883f202c2a7827100221e7c0888a3f08a611340d6833b083e24723cfc89d1dfa1e7a4dbcd430daa2b1a4d4c1590a5a20442c18aa703fa07fc14986d10dba15c42ba88ed111a362460783c91a1d236e0ac894d1316119425482a3135218e41dc83710cbe236c44688d70dca303c6a18b4b14a126a60ac858310222a9c0fe81ff0da2369432a840d06e1262e2888899102212a41dd8638929b0a342588d389187336442246a587c23a1a037c6a500de153c138872f0ea200641f883a118f1172e125824d111a17842e5827c8c830cbc62445d3875600fc4f18a03131504560e8811489df0a8c32a88a319d2199a037c6a51b721a943d586a51066000c42b854f04e21cbc00c864110ba13bc38585d300de174c352872f09de060423388330fe22014157828f13f220fc6e382a30aa205740aa86270c923aac36f8e0e8ba71a9439784ef030220cc2a7827100321fc41d58395100a20fc14782a30aa2189c3248683057a26ac36f8b8308c600cc0aa8e0e8aa30a8c2a885d28c831a943d586a509de119c419800310ae153c138872f003219044a6803f11960ac405888c2929b1a94397852d08ce207c3f88805055e0a3c50889f9095220fc6e3815d02aa233c62386c48c831a9439784ef0a5a060441980030a9e09c400c842f103e1fc41d58395100a20fc1478a110ba60a8c62384b10952189c15c89ab0cc61902277c6a509de1dc2442c539154513be35281590a9e09c43978019085e207c3a88abb09dd0bf6672836905fa38f444248ef8be204445f446b987e21d3a352c6a50a9e09c44f280188d4b14940128725071a1a94389871712061ae2464c2490d351a9629280250e4a0e7c1c687270e521c440c08abf0d6e28a234dc2330e3117fe17a85c68b9701840c744c58bae1a920bcc4b108bd03c642080b10e61000e07885cb012a05e401285cb0bfe03c43e2881f15ae2e2c29c81fb0be2044c2fe88ed134e088c5cc85590ab60f0c1e484c50005172e2ff824d049609242e587c48bff03c42ff869b012a05e234dc5ff049a092c2e5c0f10a361b2c05c834b0d82222c0ca88d70d7e23b457e81430a1e2e7a0bcc51b0d82222c5d880f10a361b2c44688ef0d7e23b42d886c1111616242bf842f02f214fc2e5463582222f722ffc0251d3505e627481788aa7317422f40f59cfa0b32078c4e90aa603d42ff802509d2154c2bf842f01e203d43d5879d0a321e5435f853911da26a207ac18701e313a42a980f101ea17fe306860f0c2217f4476887311ce146c13780250f8a1fc429c81fb115e223c2ad82210446025c0a088c881eb009427485530afe10bc078827703ae073c2ff81790a321afc4768635047e16c407a873a8c6b16c407a87788bff09e43e2881f0bfd03d629c894c81e3009474d861709d2154c2bf8025136e03d474d842f0a321afc32a88ed0b621a6c31a823304ee073c0eb82790f1605d43058ab3042e03c405889ad0f0d1a6e27485530a321afc47685b10d3503d64ff861701ea15fc21784e90aa609dc13c8be303ae073c3b1875b0bff2acc305853903f6156c2ff80ee93ff03d42bf842f09d2154c01287c50ee21fc440f853917ca2aec0fd860d0c1e05440ab85fd11da21cc111855b04de232607c88c881eb13a407a49b78afe10bc2748553004a1cbc29b85190e3214e439086bf0d9623b444689a9973225362ad860b84f209dc033860a854b0cfc152487b8a5a21ea340c3cf0d010d7e1c6835e83df00740f748cf83fe233a004c0091c3d251e0998c2e924b0e5455649178976375a438ce1d190914de50387108a6b143c10440f58aa615fc0128e9b0a321b2c35f88ed0b621b0449f88d7111a10bc13b827903a6075c0e7875f15662e8407a850f0a6a14dc2ae826f040e261427681550aea117c14a86368cc300e40cc455382f209244e0894d0cc221c412485190d7e23b445186550e321ecc3db81810486280c4f187c10aa61ef2438c661129a05e41218181156e278c501887104661e0428c86bf11da228c32a87870f161df42a948718a321afc47688a30caa1cfc3a1874d0aa61d22330c24902f232ac4a6857f02f2146436585e10d8e191c446824d049610bc79f81d3177e09f40308a3a84df0244059c1ff0411006e00d80b300b9) (ReplayFast.packedGroup 6 0x2e0217bc3ef073e183430888ed0b6e156c0638401011611241b4832f053909ee1f7839f04f6183430888ed0b6e156c063840101161134224836905ee01dc19e45b3804a1fea2cbc0251061164e00382490d0e1f122c1c54f04e2285c00844cb8ed60d761cf8cce868326d455382f5077230ca189cb131b1221ba181c5890bc22bea042c3d106822862003c0850302001c42e881f0fe201bc18984cb0f890216003880500de1dc4018835d1092047442e852d103e1fc418987c504920c0c459890706d6183430786110bfa23b445585b71b5226d45538d750b5a12c41e7807d010a27ec055435d800e01bc3f8881f10ba0c4c3e2835d0302132e124852d004e07ec7188bad04ee04641e184ab1b1a073c4da815d02aa353436e43c390de06d40d789330ab10d7618987c5085e001c42e88050ee201bc296881f0fe2056465a894d13162a8a181c81f00de20fc01882490a5a09e4483860d0c1e23b44558a5118322a9c1dc836d186a0c0a194c28d09620af462685448627001c74d4303806209e4483888d0146369431842df8b2e18fc19440f9803a240c005402783f614b43068b9d004d03de2498468804f07ec124852d0c1a183c2fe88ed10e622ac1118a51115e26d44b080f9078602342ff400d9a86376c0468d24800f01bc003800d004e1dcc3d680b9121a240c35d4027801a01bc0038159004e212c08e81c31e5e1f12013c75307e20e7c406400d800e00341c68db500de02e40138ae90169009e003800d071a03dc003800d05be009c1c6852d0606156c2008c8d1ca60aba181c52d0dd61b8c46b88ab1a1626d40fd84ab112e1f1216fc027071a153c12487c519520b7c1578c75165503de4b983cb0b062a9c14486190db9009e296806f02b20c0c01380f70fee1f8c55987fe81ef153c181802705be0abc037838d006227943e8402782b20e345168159071a14b40138b9f0e863b0c1f88cac804f01bc0ac80f7129a10bc1a5802713162042181c159071a14b4037854f0492093412587c506060b7c15083130fee1f8c3ff8d410c1e164c607895c86270d74125824d071a056407b80311e1a0474315889d0dae07446ef430384921f140378a3902b203dc013878104661d0a07bc2831c6e160a013c1591b1a0c7448e8a290e9a38dc4d4400d8d72001c037800d004e1e6c1ae80f7140e1fa41898aba81ef0d74296824d04961e643d187a5023a101c47b83d7079e03dc0ae8155060503de6c6895b149e1b92013c79b01ee05740aa80cb0f46132c0134465897a142a07bcd8d004f0e7c4ff400d8d7214b4037800711b6009c3fb87e30ffa1ffc08e84070f3e23dc121824d04960f5c10a80a1001a22ac6a08da9183205740aa86d518e6166a006c11d0c1e16d433b8bf3018a0304312800c804f01bc013814f02ba05541ae80f706261e7c265876b1142211a189c15502ba14b43f48839116623643078405115626d46d48c1911b903de037835d048609243e280f7155a0c4a1aec52d173e204c374811d06b90c4e125824d048614b41898a5d023a101c47b83d7079e0c0e1818c1909521b7436d89d111ae19f43128c6c862714b41518f0d023a101c3408cc511ee13341eb83038c6e34cc36a8575005a02342dd40f7849609341218769101e20e43c38a03023a084c10a883b02c60284189883d01ee00840628a3d0b6616dc43788a30cf227e4312402780de28ec01387e90f3e1faa013c52d14ae36341a58abb0f3e1dac4238485118636343cf884705460c0c320878908ca07b42f8860d0c4e009c6a18279057e190c08c8328957714b441c8ab39a82183c4594a3b80de14b452b824314761fa4556c75f0fd63c9c32d8213140618ec0b1886d0fd9295e5cf880f160a1bac2888c9e9477092c12682431b1a28ec52b8a5d12b61b9252ec76b140621124adc1190a5a3504203832112b5295e121824d049628ec527876b13ba1af2527c2a30a5a04746a08407198a1a0433b8783087a13341908d32947736342968839023a350410a860f0b6a02845f980c5005a21ba46dcca9000d132e29684ab064626d436886dd0dae23b446b89190b6215642ad8aed099610446364897863a22843ab82330d990c8e0eb83231a3d22161cf8885123a22843b648858ede31d442746e5849609342968b4b00aa350c35185f1110623b436b89b5183212c42688ab50aad1ae6296806f000e056435c86e50fee1f8c3fe87ff1a82101c30788d9181e309c7758a3a8dcb0564296806f0dca221445988d90c1a183c1858c7b1a812216037834b0fa2236a408c8850f891b96037803102b225346c6852d06960924126824b0f8a1b942338f0d023a22740e88a4f080e23dc1e7889710220154142828705ae1a8c2688b1e912f0c1c1848a109023056444b8d328dcb00c40ac852d11b6047444e81d1149e101c47b83cf1022295c372881690230a1414188110fd9295e0ac8031023a22740e8824b049a253448288978b2612a444b4a4f849609340ac880f0fd228ee4ae859291b71fac409883911b6211235cc159000e0e7c35c8a2c94730564516ca290e811ae6003839f02b23634516891d0d7225ca516c06f02b20e7c217834b147205641cf8a2c947328a439f874311b61d32516c74914530fc44b9462b806216dc3158d751b860af2508c43d194a0afa506c6d10b79281e3cf87a493ff))))) (q (q (q (q (ReplayFast.packedGroup 6 0x146c35f88ed06ba0da404a808486d32e7c2968822810b001c53183d90a361b0445586cb111a09f42c480c700c6222c5d8824b049a15fc217887b010a3064601435d800e146c36588d70d0e2b5c65540cb8ab2032c2ad4123807a01ea065cba913e902fe0fd8aca810f02fc3a383eb017e20d4296835d000e021c065842f0246146c35f86cb11da2234277435d86ba001c05f85190e8e202c04380cb085e17cc29c82370f750d7600380bf0a32032c4058087085e20d429685f2824722fc00340bf810e02fc0658123063b351439c426188be0bd41aa41c387a23052091c0070a321afc47685b1085e107c3d640bf838602fc00380870196146c35f86cb0d8223b444688d7111624fc130835d0246000c18e8ace8247000c14786df085e0da411f873f02450da63be812286bb22ec5868003063a0f0c3da431d866a0eac13b8279039204444c0845107c610042ae84c111c6141a130c087000e032c00180bf0386146c35f86c1127e222c36588d7111a14fc21787ef04c21dbc18e884f04de3c0c1b4828f024709dc13c846300ce05540ae856d0b92179c091805303b50c7606580030e9e04bc3b787ef11da16c432a842f063a0eac01f897501ba0284058808b107a0cfc4d6887b06ba2f0218ec4670006032c1b482af0aa2248441e426191ae22ec12fc31d0f85070e74080bf800e021c065842f017e146435f86cb0d8223b444688d7127e22ac2d88277038614dc3e385390d4e15620e1c8bb08b21f1a05fc44b000e021c065842f0a361afc36586c111da223446b893f115611bc29b875304ee07243b9812f0e1a02fc0e1825f04c2017419d8a7500921e420e1c773017e278c2e98a031082070c4034537800614b4277c55904ee09e40da80671742076c2e6812288df3cbc22cc2a7154d112e3988721000e021c065842f0a32107e2968007000617cc3774087810e09246558687010d0f0e660828f12fd0c9e55b871886270a3c28c86c11116069e52f8358810f001c0658087079609240d38a630f8d069e06580870796001c28c86c111562a9c79740cb8a9e09c400c857f0e49021e0038087034e090c06587e70f4220d4296851910fa1b2c36084ab11ae24fc41885d30ece056413dccc1041a1a3c10340cb819602fc12487f9049a0924003827b0e7604bc55584010e761ecc3db852d0a3221f435f86cb0d8212c432a88ed11ae24fc4558557154e0f4415387b90eb62b0c3de427b8486174c296842f000e146443e86bf0d961b0425884a911da235c49f88ab173e2a9c1e8827b06020a9e0ac8a1d198109ee00385190d96092c1268bd30eae2fec0e885ca810f032c0038243010e1c943f387fb0a321afc451827b0ece278c501882b105e0a8c6748af484f7001c28c86c1127e1b2c46b815904171b9c1034087800e092c12682490486069c04387b70f661ed43e3828f0a5a14645318c4710fa1afc36086c907b212a4445893f0c5e241413d8cc100be26ac3de875b054202c44928e58810f021c79741c38aa2214a043c0070486146436088ab127e222c36588d70d7e23b432a824b049a14b460c89b5154e2e7c04383d104de070c19f820b04f61f8c331861f0b560a9c054837484f70cfc14789ef119a0814231420b8a321afc32a833f0d96235c13788ed173e1b0449f888b114613bc46687e303fa18f43dc857d012e307c47841c38a5a2e7c0e189e30ff9070e5858b8302aa1b144f187e8834f0924037c5370e31009e21e8783064d004622c8934800f004413d806f0022001c424811d10ba207c3c7820b04f2009c40c4007802201bc40f885d0f1e14b410580070ea208cc3e2802703f609e413b8bad02320f0c0378011103e009c13b8279039e0f2449481a6800f082c008885d0f1e001c189839d02b21a2442b8751066a0fc411987c51176070c2f8811111da3104225435f9396005c49c4313802220cc42e80110fe2207c0378a85012a14b45b5885104161d4420f827904ee0d7c08981190f8a32dc189441f80de0254008881f0fe2183c5998b5e86bf0044237420b8022082a1aec4cd0ab1004600882fd000d004600885de85fb0e8c29241a783f614b425585bd0da217f44768899134e15640aa81a68023282c003c007002209ee5bd87508023001c13d801105fa285c2a7835e85fb09ec037835d1142336417e80b901f10d76008835d000d0e1618f8ca28023160c2d9827b0b26001c1388025002201bc4158747046e1f1420f8539017223ac41786450f4109ee13d890d070a177e1388010899732d44164385942e09ea1b4c7fb0006200a17ec3850f4909ee2c9800700de1a1c3e2802504f61d843fe87fb02b21adc3ff839f1ab909ee012827b0ed21d9c1b4842f099509ee13d82fd023a2cec2eec23f0f110bf65b18e308023153c00842f782b2177c45d427b885e00c413d80250a721a1c17e839f07de0bdc088844d0802156c375859791ae22ea17bc53905ee09e217ec53f017205647218635038509ee13d859705fa1da43b5831f080e328a2cbc8471c0e04740e142fd8062074c2ee8be484f7009429c827b0ece0e7c1f7859702221134200855b0dd6235c457875701160bf22cbc39f16a6070c04582fd17f509ee018859707de0e7c29c827b1c0e070c477888e84f70fbc1cf853903a609ec088844d08022f0c2ad45979d7e165a1b4c76b023a) (ReplayFast.packedGroup 6 0x2dc448851b0d961b042fd88d7111606540d38bb9078619941ee83b90afd02de1bd8303023a046404a8343067e19e4121881f0fe221242b38421016e1f141228ad703f616842f885f90b0e14da05bc36b017202dc4bc437b812a061c3d5889103f62702181c34306060dea302c67b10050c0e181830906160f1a1bdc7f10686025419f867900060dec2da85b710e6222c3088afd15ae24e413e83c30366181412a437b8fe2207c04a8343067e19e4063837b0f8a091456b81fb11ea17c42fc80630b0e168429bcbf711990dee04a80c1014225e43d54343830e02541218343131e20fc3a4889103f608dc3de4343830e0d0c08e80951676212444881fb046e1efa1a1c343107e203c181416189ae05821a1c5370686146c1bd83028687061c1a185b510e62b5c53c43438fe2207c04a80030c3e030406386e90366018c2d08de9138e09bc0ff834314ca17c458e879f8a762332374cae504fa183c439826f0f722bf2011c095018e030430f802315ae07ec47a85f10bf2018c2c385a11bd22fdc5cb40238006271c12a8305004618143db860e8a6f090c4c7884910260c0e04a80030f3d061e05f8095030e1eb429b86e9023a212c0018243022209cc3a98a690aca159c200830310b21f943b9833f0cf2208c08c87d1138e06e43fc85f70b0a34da3fcc0bf012a061c3d685370dd204744258243022209cc3a98a690aca159c200830310b21f9461587728fcb336451288531906201a3e8c243017e159c20085370f5a2b5c2f8865517a226b2181c4d709b22fac42983f518ae228440387730cce00c4181865e8f6f1b5465946e9848602fc3d680950a6e0cfc2b3840117a22cd229bc243017e1ba408e87ad0f6e1f1c29b87528f7307f45d147b7812a090c56b85f913ae38ea29bc0bf1c41061e05f885d030e14dc04a80bf10ba0cfc33c87f30006146c44886170d961b042fd81fb11ae222c3e381a717720f0c302866504aa06cc13e811d07ba0ee41658f088a6f02fc4118095000614dc425811d0f3f146c44889630d9607ec0d985890c3e358c5194537817e14dc42043ff89720ffc2a646ef9996148a10dc6ef04351e0e66c8d9709c91d6e25181528ddf322c71a431582322ff2091c2a3100d012e42c85150e1a0dac1a5855100b2015c098833b0ace1594534840109ae13645f583f500961c041da81230a3a1afc32a89ad01420c520b0ca6905ce12e40b046eb8ea60fd442546e99082263c42541878f5a02fe0018187104e1fd44328095109a1bac2998245048e2b5c0fd8883157a11bc42f885b0dd2210c19f80be8dd7000c0c389d88dd30e4c04a8003069614ac3ba8d6f18560cd424189f70bed18c60018ee50ea917ce0d28acc830f061c19f80950d6e1ba20c3c5f3030e090c43288130fd61ba4122824715ae220c36b86310dca177c43288390e0a0d2c05c8e170aca135c2b38e4f1142108c3b582e7099607c41ae44658c1e055c45580cb14fd07c619981f108c9132e24184cb0ffd1ba62f988650dca3c343e246e7948a0f2c04a8873111622ac57e850f0a2215141ac84a316dd1b964328095112207ec35ccf0d0f7d1ade29980be8d4f224428d850f0d961b0446b888b1156272c0d3845d0a89116636b8085103e1162347c30b0ab91a261428cbb032919e607f85cc8c7f276c32b86668c6b28943fe8633895620942868c4a8c63021422cc6110dae1162315c6d71521187e0798e188c3329141ec83d1012a14441c38afd014217e444180c10b0e1b5c0898a8c8bff27bc65c86668be7090c0c3841f8ace10844c7841f04290fae0428886859702844bc41878bce061c121879d0f3202544488a5b0a3607f40ff83cb07a20f6436586c10e72235c44589cb034e005c1448a7f110e1ea43bb849102d629a459c41878486061c122824715ae220c36b81fb012a179c3cc879d12c202141ec82cb1a522a44600890485971ea41f5833f0595179e43287a48bbf21944244187830e1f122e9c0950dba1b5c46b864d15fa0f0c49c449989321b422e6c0f301f62cd22e5ca4507b2025408c81d7159111be30886d708dd0b2e4c7856509b20ac426b8567080229a43d583eb16721e9c57e832f0be217e432a85870cce27843cd82890752120c16545c98fe2207c6e682e9120916ce0f284850a1516c63f287688b27017c2a84583884202da2bfcbd11e1115761848cf3101d15462b385650842393229bc243131d13be36586c1111a22ac237c08508b334a4065890515223032225c62d057d107e05c80b68247079409143c79e0e33ca072c3c701c90fae4c787a287c7021460c890507b212c42a5436987b20a54538435d8f12263c3c340cb87b230a2042c5310c65000e003851b0d7e23b41ae83690d82222c3658589111a15fc2178003010a09dc13c806702260fac3f983e3012a072c43d80ca87d7001c28d86cb111a021413c811304ee019c35f88ed06ba0da436088ab111614b453189b50ab20f441ec81b5092602546014085849a092c04283e3800e146c35f88ed06ba0da4360888b0d96162446b888d0fe602544e58afd034e07f400b83c318da28fc13e806314650216003851b0d8222ac4da8a6307b20f44296824b049a1afc476835d06d2222c36588d70afe10bc0428119012a2ec46018a3f0b3a124c337855717660cfc49c88cd07872a3c4e54085800e)) (q (ReplayFast.packedGroup 6 0x1d12148c75f0062288208dc5b5004609e408c811304ee29141ec83d1012a0cfc08d80310396030c51f8905014634942978ddb0bf2161c4f0816b852226da08dc6910eda21bc151811a817f006c45088711502289c1a585b0803705ac00d809509b202fc353834b01721c2c3a88a4507960b24098817c85931c2c53e83b50e020c0a13ac1c91789006e00d816b812a1a9c04a881f0fe21d4442b816b148a0f6413a860f10e6222c1af8a7e84eb1fc4011827906f609da0b5c42f02d6183c4398ad70f8a098c119835c82d71fc4011827904ee044c0e7878f08b2220c56b8814803702fc00d41618262299a05fc0bf0c1e184443988e715ae146c3e28263083d02fe04a8a4507961a9c011827902222f5420d833508a609dc0e487510f1e2a7c6e6816b097a0b24285401b803609d405f80950c1e37e41ec88731396320430b8017103e29fc42b40bf84ea0abc011827904ee044c08c831302c20dac1bd8abd0a3607f435f86cb0d82195445188d71156320434789cb017e005c4278d5918d90dee089881f10ae073c05f83438ba628fa189c02304f2044c13b88050fee200c28d81cf09dd058604a8313004609e408c811304ee207c41f8857017e10744ed81cf0dba1b5c2da8619147e235c32689e107862bf200dc34300361834308865511ce146c0b08851100a10043334343869602e400d836b076a008c52282790796044422684530e02100420d832f06062af41e381fb1e320ccc17382a318d61ed2199c0d50f810c0e385817d94ce154200dc023003620fc41d880f0fd21ff455e8bc50a36185c0fe86bf0d961b0413c88a311ae320408981191ab20a44636401b804610740be827502c209e4089801a82c3183c30b88730e161d4456b81610f8909d614187f11902231200dc41d004609e452281110796229c00d86fd1c9d05f640287410df62af40fd81610f69006e01182790232044413b841d09d20abc52283cb114e113c18b817d035a006c1c3417d948a0f641e880950af621bc48285ad0062003429785f10bf2275c31780c3058202ac1a68b4282e70ccc13a85e71416008c1388173142e1e643ce879b0f521e8c4ed85cb0c1e09e413b8113039e02fc2e9857a82e721c40be848509b22a0c4b58d2110fe05cc1338d5104d909d613a8a0b0bcd09d613a85e7055e008c001842f15021e643ce879b0f4e1ea43d1809513b618fc522860f0b6a2ea41e883d904ee105454885d30cd909d62f382af000610bc540827502261e643ce87390f361e9c3d18095067e0a8c18185f10bf219542c3866712722ee45d38415052219b433586d50cc614bc4664303812a1bd456b82bb02c2100467989110cad09d61578a81085e008c00187990e721e6c3d387a3012a0c0c13a860d0c1e184432a8873111632042db866715fa2e9c1e18ba90cda1052181c0950f3a10bc00181c9060617c42fc837b0caa275c5d4866686071bd456b8343057612140b083030eb10dee04a85f10bf2195445189d70b0e199c0638ba7005a10546ac8672868714841518ad705760584200844319e6142432d84c1171d0cce2f3834306f60cca1a1c0230f56146c365888d04f2044c1a1437b8e72008c19a87ab0a361b2c360888d111609e413b81110392025452281a707960a243bb8bd502d62a7c20d8b388687008c13b87ab0f321e743d481cf02850cce3d5879b063b02541894303830221c40be87a7054610047088cf284cb098c10941d58ace160c10a41618ace0994133886b114e0f940b0418785fe113a0b0c56309ae0b9c1fa8bd8817f032c0428a908047008c0018755017e3b2443040b7812a01960fd8a46805722845878d6e8047090c1a580b9012a061c05b85150aca159c260840100460dac19f85cd0d120194217811d166e058416a86ef0f8a091456b81fb0be217e44418a4718fa16ec32a85870c220f2c1e983cd0aba153425181d500560c145ac875683ab1684637890517ee36420b0c31d030d0196011833f06d602dc12181870aca145404a80bf069602e40b0811100ca0b543e281fb148e0f2c2a681d5093622843c142d58ace31fc4bc416181720d2c01180b70486061c2b38401067e02541b58515166a028403289790f8a2b5c0fd85f10bf217dc52385bb0caa161c44983cb00420dc449c854d05120adc25181610dde2d543b541618aca126c534816107ba0b9a0b0cdd10efe0be41d482d480cb02dc12181870ace1e94534806516720f743bb40658aca126c2a684410a49008e05b8243030e159405f834b01720c0c199802302220474032883902c21d241fb854d03aa126c3c14065823a263c59d823f06b9008e05b851506661f1456b85f90cfa161c4eb81fb048e091412181870ace10041a580b9068629044a8819500ca0f2c2a6802316b21e1c12185650936108c4de4023977a008a032ca6508720c1c0328de8868714543e28ad70bf2275c2b2856706f620e453484210e06203c04a80c106860b9c3c383dd87e612fc2a6437b931e2c441ae4343893613842a6805d0796017c5328de886671a1c0c34303830e02dc12185670aca145404a83430f8a091456b87a30f3a1e642fc898f0846109c4eb87a5023a0c0c01187a886071bd426e84d7161e0174173879b066612e44f38302868726e40c343038b661d6205bc095017e090c1a580b906860cfc181811d06f6) (ReplayFast.packedGroup 6 0x22bc44789610a8a050424a807f0126398210dc1830ee21eac11987c5048e09140fd8003003e212408e84e90fe2207c3858e4f00be21bc5f988f50c1e024c439831080e301c44d2819a83cb052c59f418383061cda0cac175118d061e4b088b1115d007e1b58833030e065400f82ae839b25e413189dd14d9070618f8aaf19a902d61c685211ce602d20d8c82d071a20e200fc4d90e16107474b8c31003e37320cac41d15a230c435241879c7e20ca0c1c0030f1e060c11b87c5030e1d9c1fe81fb0a9a128c5fd8898830f000c4508cd90a4612243c2878d0f161dfc1fe8ca9121a15343c4878709460c7c15189090982012e2b285630486012a0c1c78f0f221d5c450878d09561e4400187770f1e1d5c3c28ca90f120474696877f11421e340c18cbf0f0e061c121826304f21f1460b860e830f0854501821301421e2c0b182a31b29060e3ab88a10f1a34b43bf8ca90f120c7c3c0877d08fe1e2c486878705461a044848a530992130c149828d0c7a18dc2eb86d5113205544438169014636520b9c6370a62292a08dc8ad04fa183c30988ab0c8e151469484f50a620bb431c40e380061e82015c15d1aa9008e21280e280372f5c4de84b30f19000e00d800300462af40fd86310f91008e00d8003004600ac426811d04f2183c439811b17b61dd208dc003003600ac426811d004609e430788ab10be046c79288608237000c00d884d07aa152c50a85228057006c001802b0236210c19f809503061dd40b98861185617e42fb858711262d5c6fa41838006006c08d88430f5e0254015885b10be02e43228a2510aa320c4044173812a006c001885b0fea209c0118be308ca24aa08dc01b0006285c42f402b8036000c42f802b02e60d2c05c811a8057000c00d885f069600aa0b9c01b00060d2c4508a271add0586380817c828706c413b411b8a4a2a5c1d9407389b211ec0f280730a11040e19c89de80cb017453384e30ac9007e19784d908f637c42b4850100ea061a00dc01b003e019459d86870285019600f801b004608dc03282bb15ae220c30888b30bb90196011806515ae220c43986110d8222cc2dc40658f7e04740a1401f8206025400d80b9023605cc27481610ea2007c1e58a170e92060c19f80650e75007e04a82710172153400f874903061cec1208ad7097e12dc2fc8d710b0e27bc20d8a690e82158c1348b4f09c9060e13182d4803f2a044c7841d0726315400f8a6700ee11220b9c11b0e9e05cc3a888a1144e1cd465a874082e7006c0b0c51f0d96235c56b86870e75046e2178103012a006c29f834b017208dc11f877915ae07ec2f885f910e619542c386c10a361e3c0b08787067e0654347811a82c30fdc540898f18aa007c0b0411b919a14ec29e81cc8207006c39c8103004608dc0b58afd1106184445987a4820709c41fb8237047e15340b5810315fa17e443985870d82146c3d58a0b012a1e1c70a89388207263c20e811b0206158c0e3826c82d707ec3ca411b931e10741c888890ac6113c27d811a8287008c13c8c8f0c2e1f1208dc2f9067902fe24e82e6817b040c136404b88020e1200dc02300361d4c025884b023a1eb444f885d04f2323c30882bb0b6e0b2c4a8404b8f5a02f442c80950096217405f877300462bca05fc70d1a921f9442040bd80962174513880706962284724877280971fcc4118023009621645e28617039e09e40898142809702e40258abc807b00f4167404b89d207ec3e382630096263c420401b869602e40b9801b10ca02543f58813017a385c05f860f10e6222c45589cb15fa032c2888c8914fd02fe43288130fd6008c13c82770226073c2378a3f1106193457e85110786278205ec865012a1b942ef88a10ed602f43078873185502f637285df06962194450876b099613a4432870510261fac04a8023148a303c13c827707a20f6408981c9039628fc48282df1a4a124429785f10bf2220c451862f0dae151425184930a16140c26c84dd108a02f43ff8339065a299c02e82e7084a159a05ec03108d60b040c1834d02d5006e0b9801b017a336405f860f10e62b5c15d82630ace29a45628ab10aca108417384e300ba0cc443989cb17f61b3402686e6817f006c05f802304f2044c088827719b229141e583d107b23154181811b17c6073c3b1875f0625046e66c82c4817b05cc00d80bf017202f4307887315ae0aec131898f0aca127c3c184e50436070408340bd82e6006c05f82c900460d2c05c827904ee04440898119017a046c181833f148a0f2c1e883d905220ea44c1844d0802106c34482c517c6073c3b18e6b17250b163b781cb14610a464018be30ec1046e1c98aff083a0b1454040bd804609dc13c82c905660a441578a4515020f2c1e883d906ba0c0c08d8be30ec6276c05e4303907a2f8c3b442c9944a285c011827904ee291408983d107b20d7416483030fc61fdc1a1880286bb044c3f68817109e20ec1a1c1cf06270d0c5484303948a0f2c04a82c9122202f6151833f0222195c314866706ea100405e8e55089d0b2631a883c817f006c4388aeb1502228451380bf067e0b24306860f0caa21cc56b82bb04c6159c6c3821a859329141ec83d109d2008c13c82770226046408d87e30fee1d840e58a3f120a174c60c411b8522046c18383090d1e1d8c32d80310895046e19f811b1116))) (q (q (ReplayFast.packedGroup 6 0x1b61868ded09a5013647d862480970534072822a808f0a141438374803f060c0238c63003e011c0c1804d047e01b466c8ca91a5a243411a87c50e921d2c3a68f190e82012c18f84c1121233c4234845d1c5a1a62036c0470306007c11f88a10e9d01360018b64808f02d439a80b50ee6039c3b480e30f8a14cc3af876301c2007c05d876b023a03b4148808b012602341218245048e04241d187610226013418f85470a8a34a41e783d70dfe18f4482827d0b2a00b4309804700d9044e073801f01c202d43b980e30f8a1da405d876b0ec61d7c08e80ed0116024c046829104860914123810907461d840fd85330ede2bac3b682a302360c8401686ed14220afc1b688cd0c4d042608e81fb0a661d7c3b181090ede013468641098ebe1d8c5438d030eda04ec3b040bb81c20fc408480b5003e03841cf80e30f8a07ec3b980bb01ce1da4299875f0ec60a4408881130232114c18b81610ede1b3c16281a51132284c049808d044205540d7899282c31bc40b0410981c61f1405a801f01c20e7c1f887730212038c3e28247048a090c00f80e1073e10bc05a877301ce1da43af876300061dbc4428d030ec225cc151815d02aa05f40c380ed0d6e190408c834703a905f6378808d0b26264a084c5330b7a1b744468bad11ae1d7c3b181fb115e081c0458093011a055447e85750ed6372c182854881c702d4180818281771d6405ac0e1017202d407180e712061aec3e2801f1a5a02e4481810902fa0234049811d0a6607ec05d81d705920a44299811d059207ec0eb8245048e073410d42c9977a302c33b41d7973a28320e6c11d0a66075a05dc01f11421f1469680b9120604240be808d0126047429981fb0fde206c41e88030522090c12282470236280c42782a301761bb208dc11d039902ee1518093014202ec108832902c6046c236421b901e1fa43fe8d8506463a4a0e6c57b10de15d413e81551c8105f608e853303f623d445781870be217e444183d7079e2e7433e86110dae2ef45d682791522086a084c01f19521af2073c0e1121a007a071c1cd016b02d407387c502d604240be87990f3a1eb43d487a5193a1e8c08e80e30522024c0468245048e075e02685bc82fb0424073816b0f8a02d400f80e11a061e643ce87ad0f4a32743d1879b023a03b41488093048625ac3d3813b854604742b385650802130447b846907ae046e34888ab1a82166c60c815518e5042607387c5016a007c070839f141631d4295816b0f321e743d687a9193a1e8c3cd87a70956226419185bd054605740aa86d10dba228c466888d08d20d1c5d684c91135039e39c8233030502d600f80e1017202d2071c11d0412220c3088bad0f321e743d681090f510386001883501c6000c0c1874704661f1405c80030ece038448186b481c3007c00187670fce202c070882d023a0a4412180e681db0a4409d821a81cf277435a40e199b22a0451282ae81bf01ac0558625087e16b41dc866d082d01360fd86d10dba17f444688d704fa081c0eb859918da24dc0a088cd044e0d14070401f8306007c11f8750803f1eac00188330ee21fc440f870b0306217400f885701ce046c0888113023a1d4442483f1046605f43e2883f0a6607ec162808b034a088c06f80ed0092299c02641a583f614cc30085fd0c1a1b4413b85450dfe0d142cf404d8f8a14cc42b870b14d215942b38421034a0132162c1fb0a6622bc0c385f1110617f430886d7044609dc17085448237060c3b8801f01ce21743f8881f05222062073c11b0ea208cc3e2885d0a66090c13988570aca130470288f2809b373402680e6835714cc5da88ae82fb0e24570411b82361d4209dc2470355046e121856708021594260813b107e217442b80030fe2207c11987c50a6607ec12282470356024c046811b109223dc1eb83cf02fa0c14192861482fb1664482817d0ae1046e42e87c50a66159c2b288570e1610840d28a69085e1f142b2885d0a66130442b87f1103e381408d854503ae1b442cc857102fa23341a285c883ab07ec29985a10b3219a42b883db068a0efc33a85a30282180c11341ab8a6622bc47a88830dae151437f83450d6d04ee3a8885d000620cc12188570fe2207c3858271017215942b3898f0846109c42482330f8a14cc12282470212022c049808d02760696250849b09c2017402481eb195e06aa09dc7c503f614cc42b87f1103e37341fd804d0276017c2cc85711a8e16f20bec5331a52129c0d28498827704ec0734109915e061c47a888307ae0f3c315401f90ba060c3b887ab000620cc3f8881f01721d4411987c5003e05f4424811d02120a420bec3f103da1c2c0ea817d02620cec4538a9f0ac2106c45b8dcc852307ec29982790c1a183c2fe88731156088411188af111e25842a28141092a01fc1df80930d89086e123824503f6086a084c1830f561d4411987c5048e091412181fb0a6613a400188330fe2207c38585650ace135c26e84010522022c04682c5109223dc1e583cf07ae042402e805f10de16744828bf313a2171424a860d01c22eea084c425021204146e6804d01d90b162b284dd0ace05f41f8886b14d2108402480e68523091c12281fb09d2207c10dc8f510de018c2dd401f83061dc411987c503f614cc3f8881f0006007c424811d043609e4306860f0bfa21cc45582210446) (ReplayFast.packedGroup 6 0x13c42608bcc869b035442784ab04550d0e34584608207161c51140d98e9a0364429809d07fa20bc00183b481b302741e580d5109e040c3ec811d01b2146c717831512c6298c0e780ec81b3040c3ec811d10ca20bc04e83cb01aa213c428833101b2074c480880081b30e8c2948489066502760fb80d910a60d0c3e0853307d6027439580d5109e205c3f6833107662c9c760434387d6027439580d501b2214c1a187d906620604199c84f0956105206cc09d0e560fac06c8331066503661f5885101b20d3441783a31002027439580d5109e398c3ec80070766074c42a86130c8e060a1a6c09d0e56000c199ce630fb103661f5852510a102761f58851013a03644f5882e81b3040c3d383fb069a0fac428834b013a107c3b6833310020ebc24480d901620e42199c74d01aa213c213878b063e1f641ea8a65102e1fb419982330da21b7436d87c10bfa235c33e81fb0a66061c4478d7712f9109e06a884f0fb20f541a683eb10a20274480811101ba1d341cd883b067e218c199c4250665107e3ec80d5109e205c3f6878b0e9a08cc3e084230dba10921a6c3eb10a20d345048800869b10bc00c834d0eda0fac428841f0f8225e40688524883f0354427831f0fb2074c40b87ed08461ac436e84f90946107c212c3d512c1108e0fd888d11ae2f8c1378207048e037a20fc54d10a51056164876c865b056419643eb87d60fee1df885287d7035442785170d8222ac3a6878b0b7a14cc19043dd8a2e1b0445583d518c10d76119835c87a72d1c69489b50a960f5c33184d4879b091c122862312c10f1e0e7827313fa33f41e780ff1209033e74c80cf12850d3638380390699069e04b81a7002e083204ec74d013a214428b878b0d96235c04583c3846622bc3e04399805618da0d5c39914f502760d5809d035620bc04583bf10a60f541c38a3515c614d21dfc78b047e1d321c8c2b1053d06ae4b787c10116035442783910356214a1c8c74d072225bc3e081fb0116026c3958209110618441d983b5847a1f621d9c0d5109e27c4198439192de1f040fd896c868708bc3a641f78fb2040e732874c81ab1d3406a8e650fb103ee19c8059090e1424273810281ab03543a640df8da607da06ac0d501be148c42840d581f620bc06a87c101be2144274872309061db4400832982b22c8444740fb8f16037c428800710aa03ec3b68d03100203543e081fb102e1fb411f885306521cac01888b903f604742dd808d012614cc2f885f9110617f44eb86110dae031436980ef175625842cc8de918de0f5c1e789370be6198a194c0df060722a442840fb830222a419440df84e210bc30b80df0a9e006439583031165037e28c86c90cfa1b04365858911ae185c27488170fda215407d872b023a02cc13c896303661d3406a87c103f62eb479488530a660d0c3128063018a037c1b6859a868721bc006857a81f71d3406a874d0172146436086cb11ae185c40b87c103f622bc447801301f609f408b8dcb0b4e0d0c04c8f290106214c299859a8687146436588d7111e1fb4137802a81f7146436588d70f82223c0a787a7039205641a1876c818308240fe820d023a0304063827912c603ec031800f1b9d0e361ea8a76870f27a441d4385875e12321bdc003010d0d7e654882e85bb0b7441d435d8f821c1c0fd89cf029e1e9c1a181eb069b299c734434395160d060b7833d8cc23a12198c007003e2152196c8550eda122449183298a2a007c39540618bc2223413b8189031e03cc0dc80608647056428c86cb0d82235c49f88ab040e0834660899b0116345a190c2330f810c0e12487c10496146436588d701661b0445586bf11da000c40b87ed06061d34190823710a614b44da8a63183212c431c83b90aae1344188869e86431fb440b85190d96235c3a682490f8202cc3608313046e214a189c8ab0a5a36a40158d408607235c446831501660c0c188c02b1a850c0e5a582790d2609da059c08d01650c0613783ea839b056428c86cb11ae388c0e642f98d96235c0fd8afd05eb1b0445586bf0a6607ec4b08c190a8a0bd431c82f787762332176c1250fb90b864548c3e85bf24fc2cd8b8302f30d1c1a28c731b4a05e216ac86d114a1182111cb910abd01fe0848013134e088c2ac8497028201fc2f242cf8eb21eb4165c4ab0593056411542c58d9e243a148c003003e20dc421890d10bd08d601882f684572a6c51741d7816225e20eac4d91b3904963ed88a103ae14943e68ecb0fb21d740ea81590faa049438d80310f2e2d0410dc86d1492062a092c2a302b20e9c1d687d30fae0cfc1478e111d4632c41b886290249075e54b87da83ab24343e9875d196a39fa0e6c88f0f61070650087b0836f337c5aa40c3854600c40ac88d5041a17c42fc85f71146275c317858508d2030c15e82bf014a0a340348c3705bd069629784a90a85060e08e81c082fb14b435f86cb0d8223b444688ab14a2156413b89b509da0d020b0c0f300c105360fd85330b86223c457815d02aa04ee4e185a48237007c3974113800e20dc00187328213093c11081b70ab100260b7800881db1b2433e811d087603fc5de86c11156167430385470a660952073c5330a321afc36585fd111a08840778277035e21ba072c26304ae218400387de81c704d474c801881c303cc71540bb91c221b205ac2f108bd)) (q (ReplayFast.packedGroup 6 0x105a01bc51b0d96223418283cf07ae0474364867d177a162436088ab12c638bc0608173078e2a44049858f006e038218cc7c711761dca127c31907ae10fa114cec9059621820eece210f8d02460488e668363019c2f48a3f03b9014e0628ba300a60144070827903b9030e28e8dbb0d7d024624088490452030c1cb87ff01221dac454872900621ae4048876b02b208a4127834b102614cc0fd888f134217c42fb84b1095223342c2889303162e0c2318165051231cc0d883648187022c1cb87ff01221dac19482291026056410688730d82146442488a90e52030c4868838872f0e5c42484818d7202445f3876a872f0ca44238d0304510ca678683290f7d08a63c48229072d0ca61278533012231943b54229849e07ec2998229108e02445cd4229905a1d2c11488491dee0d3c12742298e9608a43c4882d1dea02443b58cdd06521ffa114c82d0e52000c62987d683d707ac0ef805c819b11cc0b880cd128502463a580910fae08e43c4409189021ca404887891d1a1e92048c7a501221264450824f0f7e14cc45788830dae123a048c49909021ca41f588a1108e1efc0fd824f0a66204c04884891ce61ffc741848f1b0a20e436886d70026055415188a3119a24645ff8178812307ec12785330e52204c3f588f90a4e20b41cd83af10721ffc151833f19360cfc04b809103f614cc6948085019615e444385a31b362a8c2d781410c0608a468d449b80723a1224cc849049e1efc40987eb030f0d3c0c34497890e35ea247c24f0b7a211a240c4810e96093c42488130fd63bcc3df82f90a31123625580030a32395c36586c102ba055446b893f1156117c059833905e235a2245c1bd09a5120628a8007109a11fe0c0801e88fb0e3c2b7426d8646158a03cc323070a15942b1850300f2043c13381bf08ce09b223dc259050111e6056805c849f2c5442542238a72093c2678222803b07cc53a4019803a0062067c01d019d038e00e80e288ef00747484073803a01ca038c01d00e1019600e806488eb00744cb444b803a112a129c01d04a507e600e81f888e7007474c40af803a02ba20fc01d083d11be00e894084b3007412c4075803a01d2233c01d14cd099e00e826688cb007452641e7803a079a22dc01d0d85017600e805c88b312ac418445788162e8421d4339983202cc4cd85470a96081c0c18531133900f624383390079002e00e800a83ab08f435d40fb88ce03ea007c1d5001d115674f800e80e701cc007406580ca003a0cac195001d10ae233842a88973b3400741f983f2003a220caeb001d05ee0bd800e8873280c00744279a9e003a20fce89001d1056410800e87fb31d400743fb92d6003a1f5ccd9001d0f8e6a8800e87872a8400743bf92ca003a155c2ab001d0ed626d800e876711cc007439189be003a1c3c457001d05d60ba800e870b11ec007435f8902003a1aec467091d0d3623e800e866711e4007417f88ce05fa198c46709c90cb623a800e86471364007432188ce116a181c455001d0ac623382b085eb119c24542af88ce0aba16fc867001d0b7623b800e83ef1a1400b845e8307024c643411583a6060c6488bf2803b007437a40d5829e2c8a007c1f7077e214c06a8115001e1db41918302801f045406a8303001e20041df885312de1f0429981fb01aa205c3d3851910fa3abc36586c1095220ec46b888f02aa0b7a007c0d5001e211408a83a1077e214c4b787c10a660b7401f82f510a21e9c18d82b11196271442742f5927a035216ec115077e214c3b683330646340c4284115877e214c4b787c1105e04541a78850822b0efc41780d510a625bc3e0853303f6003c42282dd022a37544278a170b7a20ec35986d0822b20041df885312de1f0429981fb102e1fb43b688bb02b217c42fb88830bfa161430886d701de2eac08a83e285bb003c42280d5077e214c4b787c10e9a04bc05c8087127a0cb4199888f18ae220c1e58a42854f146436586c1139e235c49f88ab0a1e0a9c2a340618a321b2c446806104f903561fd874d0f160c8406a885105ea003c16e42f581aa214428d878b0e5602543a686cb11ae0f0a16ec8170fda061e17a851a81b3092403f40d58e9a0364395851506621f640078845045e1f041af80d510a603643b6872b001e21145128801012a2b5c2fc85f70b0e224c14789ef107634241c9882881b3060406a8853001e211406c8a2706650366007884506be200465a872a81ab1cac007884501aa1f64001835e81ab003c422835f01aa003c505884481ab20040078c510e56025411887c113de07ec6344019807e02c40d589431d31003e00780d507d6214406c872b0a460e14292400f81b21cac217818710a6003c428874d0f1608f41ae8018813b081c03fc53900fd003e16e882f030e214c0c080d90e5602741e580d5109e1fb41c3893d067e2004532831f051e0d5462786530c9e22344498463001e05543c585710b1a00cc182823b0fb10b760c388531ca202720c3c09d07960354427834d0f82258436b88e70a660364395851910a2061c1d383af073620bc16e8800830f02741e5834d0f82258436b81fb1232061c299808b01aa213c04e83cb11a234241a8828906ca20ba1a6c78b045a0364395842f0032153c3ec80d5109e02741e584ab0a961b5c36c86db11ce191c33e851910a20d341968801063e) (ReplayFast.packedGroup 6 0x2f61ca858d0ac601dc05e84188b93158c2b380bd88ce099c0e380bc8b8f0ecc2e284670b19171609a8337012110ee186833507ed048621b8121087507360e6873c83c7078c2394437886e10ea2d0c12119f9166624984d08b2700fc1d280dc886f01a421b4587826e0a020b9c22b095221cc49f88ab040e118c677817289d71a040b285608727073c66b4343867e0a8c48a410387aa02540ac84ab0686040c709433d866a04bc1d583f68443336c72241ab927e34220bdc2a3051e1afc36086c90caa228c49f862f0cce29bc4368469143e26ac15c80fd037626bc275806c81c7145c42f40d9835602c40718948802f005c00a820c810b146c36588d704de1b04455808514c229cc2a5899b0a5e0bcc1cc8206813b0e4c2a640658f76036404e883702f601943928221048610e43d042218a321b2c44688d704ee223c0e4814f0f4205d419e406580ca20c43f385190d96223446b8bad111e02cc1108245084300ac2ae8bfd094d088636588d70166223c44687e704ee09e40e7802b0ab905060fd86bf0d9617f444688d7044209dc13c888f115e02cc0d781410aba004c2ba409d8f7607ec3f382490a322b4c35f86cb0bfa23b446b809c80cb1f9c0328421106e05dc28c44218f42108439285990f0a2f9c2c985a10ecd1086039817b97ce1d9a032c421106e0c8c3d08563078e0c8c1f180650676161c3c285930a0d01ce0ba807302f5108613884208b3f159419d8466827f135c61883ed0b3903663dd8be70f7607ec3f3851911221afc36586c10bfa23b446b888f002605543c285c5027e036441b413f8a321e1436088ab0fce153c2cf8187183204fa2e2c7470f7607ec3f385a50106166c299823f1069170e2cf878484db0f1c13645b9890e267a0a5c14b02fd16de0c48a4910d916d6244830b0a51091e1238c988b67306426545b184d60fb42b345a39832136a2d0c323084d167e5b288348b3b1194283459984da0fec1e382431c5d0b4e19a82d286ff0ecc1bf43ef86760fbc23d459589fa2b7a2c9c4bd096a2f7a221c487088516361d985668b0f11943c24583805607fc4668083041110863c284210fa609246f144218fa614643f3842102fa20d2210c42112d115fe01d825913c515ee11d87928af30a6430e84b285b70724232827707da31120b9c2db02e50e6616d839883630b6c0d8418785b6061a246c2db0919108e16d842287a70b6c1e9431385b60c4a030c2db00c10f3616d83cc81bf0b6c06f40c185b603020bcc2db02f10c0616d83008adf0b6c5c442f985b60be20b0c2db02c1039e16d80e68ac30b6c443455f85b634ca1e4c2db0791157616d8a3e8ab30b6c305455185b621ba090c2db024105de16d8176854b0b6c15241d985b607622a4c2db1b9514de16d8d408a6b0b6c6d4452185b6369227dc2db152113d616d8a4a89df0b6c63644ed85b631ca273c2db18e1139616d85c689c70b6c63744e185b627b226fc2db1695136e16d890489b30b6c31c44d585b62e52267c2db0cc5132e16d863c89930b6c2d044b985b6166202ac2db00a912ce16d8636894f0b6c2bd44a185b61b1224fce0d1065127619783f68933081c0fd873a85532e645b8831f05720b0401782a8891f0cdc166448180061c5a238c71500061dea22dc3d50c96145a229c16317d9114622d8416889f0cbc1d68416889b0aac6a94077883201dc20b4449876630c2223c3390a4911161c3852488870cd4285442f87660e02214c2db0ded0d0e255834286130c246f441098a7204220f2c3a703c901ce02b8072803b04cc00e40e380b2038a210c3931c850ec621783b0883b10bc214409188a2024220dc44f012110662268090882f112404843f788a6024209ac1350121049e0938090825704ac04843f5883202421f2c3e501210f861f08090826f04dc04843f3888a02421c4c38901210e561ca809087570eac04843f1888602421f7c44701210cee19d8090866f0cdc0484335866a02421f6c42101210f1e20d809087671074048432f865e02421d6c3ed01210ea61fa809087430fcc048432b865602421cfc3f1012104be0978090826304c4048439d87ee02421cbc3a101210e4e1f78090870f0eb4048433987260242194c39f01210c361ce809085b70b6c1c3867e86170ea404843078766084a16dc397061a0c2418384170672207c19482db0ec60e5c242830b0a510b6e19c881f078e1fdc19482db02b21a44454893f1616202a185c30b06120c1c1d3839b075a202c407809107aa0cfc32c43c7872e0ca419c881f075e123c29443298e420e5c184830708e21d8c1e383290fed0f1e1cb8721078e11c43b180910672207c24789570902202a247c339103e0c341848483103612ac0db448186160c241ea8095197a2be440744718672207c291830d06120c1c2428417903612ac48443c78e420f1c19c881f06160e4c1cf83a9101e202c3fb8003012a199c3e7865f11ae1d0c457822f0f890f1e19c8525103d0ca601882bf0652189a1cbc8230e8608fc3c043659e0e0c3a19cc8e105b50ca645182db86120c34234413f823a146c364867d177a1b2c36088ab11ae0ce408e851b0d96162444688d70d9219f45de80c1012602cc36088ab0d7e228c4b18e2f03660f5c1e7803702e615e416d88871a8619bc2f686a3027e076c269805100c6189423880c506de)))) (q (q (q (ReplayFast.packedGroup 6 0x149448681e5001507ce11e873683c732d43bf40b78f1e078c3c8820f030a07cc19c83290f0e1e1419f825304621de42a683cb016d094e251878f04a607ca0f1c1f303c612ac3c7825386721e1c1948785067e0c2c3bf88250309078e3c6878f03c61d5c242822483c71e343c78185044a120c3bf8cb503c50896291878e843f2b7c27e8522841f061405c878f08e2078e3c281df865214920d1c2cb0f2106160f187850e2a1e3c0ef8525075e19c44f48787067e06141aa864f11262fec2314185830a1c540ef87570796068c2a641f59c22199c2008563098233c423484311345061638a878f030a0e1c0f941858f1e1c540c2879103c61e1466d877f075e07ca0c2c1e30f0a1e4438a81df0eae1e3c3c681f3070e0e6c1d783d50f0e1dfc19f867106aa192432788a30c5a148c16e82a310da32c40c2894a83e714943c741e38e2a22a43c741df8f1e0fac49e877f11521e1433888a113d214943c68787070e336c151833f063e1e4448a81d592e2294a0d7c00708fe1e4a0d1c4a30d0e22543bc4107820e25e20cbc4a909620e6209ac1350f1e08e43a841358fba04d43978007003e217a0c8c487032104d63c781350ee1064e0f68496826b24d400c87dd000e217c24d816f131a3a1206dc05d1cfa04d424780db054223a20c8c03f07560b4a0afc1af043e143c112401d9d7a00720a3c145003a02c41ca89d302e205d40a3894900ba07cc08782af0701051e01c813501b505164f1801c81d712ac2998552803b00747428057007203ac3c3401d8e9200743ea88430172001c3f4851902123ae43de410983f6092429c86bf0d9617f4476888d02ee156c084855882670e5421740eb80121aba074c1bb14a903460ef8dbe819f03a4404849b019e03440b7869481a3034428a82f5033d03a606888030d2a00743e685190d7e23b45c287b50c421dfa068c0cf0d2a00743e687e30a321dfc35f86cb03da18842fe88ed11ae0d043da880903f6092403fc88f00fe22ba00ec00b028e0072027c807056a202200cc1d50032013c00e80cf8d2a057c3bf401983f200fc00c84891a5a0ebc158829e809f013c05889430322251423981a301b5013e00e80eb01d202b402780cf01a205140fc846f15be0e1c1d380a1003a053c0998197054629bc4ac8b0a828b11bc129820f050104ce0278387003a053c796828f08c6246436b8749045e08f43e284251081013e2e6804f0266172a027c04f04b2174a027c0e9015a11bc15981f903c6013c49a82f50289013e02781e3003a037404580e9015a11bc0a781f901722b7c13f809b047a064c4218dc7106d064e0fa8193080e20f213fc8a9013d07d66d88d8d1081078e29581d5803a03ae49a815f0f1d013e06e80e9015a11bc2e9820f03420754242833b131a0fdc075804e83ab0acc0fc852505e9064e0c98d8d107a17fc418419381e217fc41a40e9928611cc0c880db1b6e03a41c34191803a064401c8259042103a6450801d128611cc0c980e8832f3cdc41b419395be065c29140e9928a07e43508ed70d5d03362158754803b0bac0b7801d0d5e1774066819301b603a4175816f03470e6c49a40fb922622d440240e9803a0bac0b786af03f203ec07480cd0bba064c069808b01b60bac0b7816306360e540f1845b03aa068a0f1c2d91061068e16c874e81f70bac0b78ead0d4103a600e80cd0bba064c069808b01b60bac0b78ead03ea068c242893501d2210c18d8395106e116c2bd40e983f23ab406682eb02de17740c980db01a607d424b828104ae068c24289350486022c07d858d01d21fec22d81d50e8103ee06682eb02de17740c980db003a0e5435740e9855e022c2c683b10a2e1afc36088ed111621dc5be8f1f0f75007600e847b032603340fc82eb0bba034c07d81f30116058c33d8740803b078c06682eb0bba064c06980db01f6085413f825902de03a400e83ef0e1111ee0c980cd05d6177406980db01f60e5c0b78ed30e8d078e0c980cd05d6177406d80fb070e05bc49a81f91d5a0bac0b7816303c50dfe1518ca083270bac0668039032611ea0f9c03f0756036a07dc1f90bba0bac0b780cd1d5a07cc1bf803f127a036c1d280fb050207d442d8831056a07543a740fb8486096412b827f01f6216c42b87c30a2e17ac594437f83e60dac2ee82eb02c603340fc837f0bbe096413f8039128e036c0d1808b0762121430282e08bbf177410a437f86fe0baa2eec2eb02e21772175c2eb08de09fc10c437f915205bc1bf45dd815a083c4e4805c86ff24d41b58ead06fe07e22c6c58d126907ce75681f903e622a449e85dd106e202466d857b8af621822eecdb111be1fea0f9c0cd1d5a07e40f982eb0502058c0b7825903c617720f9c1f304fe12ba0f1c5170d7e239435040cd83c603322e9c5d3050117760fc8ead10be36c4402803f026607cc4e48199041e036c46f891e8ba7358423745cd8072172e12c84ae8b1b0abc6b6837f8d5e1a5460386a085d70664066803908f5097e12f829999c2216212fc5190d961b0446b88ab053214cc12f42998fde0bac0b9858d0a6a151c30e83d70532146435f86c10b062cb214cc017053105ce53083d70a3221f435f86cb0d8212a446b88ab02e6160c27a42f387120dfa177c2f305de0ae2095c13502560172175c7ef0f1a1d3c0c382ea8b1b097c670834f10b1) (ReplayFast.packedGroup 6 0x26c43a9420f8476006a034c6c90c5e1b2c2c4802d057e01a406241f38caa0d1446683c1061d07be316863b03610296151830f06ee0d1405284da83cb0d2c1bd817a837b06f421f41e3880a338a0dec3b9087903f608b811f0971015615184690376057c52a85d5068e01541ba80fd061d023e0de808e83b706e40b441b182be3aac2c885d4821f135c0878c3080f30f8c191838500f211bc28141af93421d820d5c1350f55069629883cf14c1068e502852d0a3221e436586c1095212c446b88ab040e2a9c2c18c3b0965014e029851883430e442b541998a6605ca0cac1a50a8612c4265411585ee1362087c565021e107206dc3230ad502de0aa856080b314bc29884b28037006c3bb405383561b0201dc33f0756016401d80db117a037200dc053022a02dc00d879280ff0cec20d401b8036090c12b87790d96235c35f88ed0bfa07ec3be807e830b1b2c36088d7028724fc37c411596da02dc36588d717f6223c39b8779045e006a05bc519016d014e00d80530ef208bc39b4053816e014c28c86cb11ae2fec4474053803609745b6404d981e13ba00dc01b016e146436588d70d8224fc0ac804d0df2006c05b85190d96235c45d87790d8224fc0ac877d198208341a980850d0e1e42026c04d003602dc28c86c1127e0564159870f016e146436588d70d8224fc0ac877d04f5013600d877b016e146436588d70d8224fc2f08589111a05643be8003009a330460786f9040e005c0188b0303fa1b540e581b11c6613ba026c0b70036146436588d711761de458381a2803702dc026871502861dfc28b86cb0d82235c49f88ab030a1e4460c80b3003616f472b84ab0a620554290845e8037006c3bd804d0e2a11c40a1877f030a1e44029879304c61df405b85170d96235c05983110d3e1b044558c190b12223435f88a30eae1e340bb81991cb604540cf819506460df4156419f88d6356469e419982c611ac0ba417782ee134a029c77d016e145c36588d701660c4434f86650bd21b044558c190b12223435f88ed0caa14b4680887914c60c4c25883db07720eec2ab8def14a213442ae84df061e258c6b980630b3607f4029414382861e440c2cb070035050e159804d08e21c543ab877b016e1df4246851b0f1a1b2c243888d11ae16240598311028605d408a818504ee090c12583fb0f25061605b877d039206cc717817d066a0f0c3c941158bd2013438a877b016e15744b1827903b6090c03181148287146c36588d701660c4434f86c11156306449f888d0d7e228c159848d0df205740aa85710b9e050c23584c102ee1574269896310f20c4c0e484a3066a14120bbc1bd036a09da0a1c1690372050a0afc46908da06ec0b440d5816629540fe8d4a809b1d5c3bd80b7009a1dfc01f80d502ea0d7c21c81a1048609d206ac757009a1dfc01f801d06d602e43bd80b70562057c3c9808706960e9428c86bf0d961b0436388a3111a235c49f864702ee0354243878d1552131c37c814f02aa06640e4896304ee13dc034824b0826137a06ac19f01aa0b420bbc16f0de5057e3ab801b04c60d6a026c0b70eae007428e86c1127e1b2c44686bf0caa006c3be815f0a2207f40ff8b830aea03a40ba804d042e07bc6d08265029e028401c841f0f2611841b9878d081a15ba074c0bb01d2030a0afc0b70eae007428e86cb11ae223435f86550efa08241038013029e055402680bb0546030c79980e8809b1d5c00d877b02ea10e40f78243007226ec0cc401b8eae1de400d8785016e11c400e81fb067e25ec3be851d139e1afc36586c102aa235c445893f04de15f4466853d0a76132c14a826080371d5c00d8715009a1e440bb815f0efd05de3bc8533016e1df40b9818682bf1de429980b703f600fc1d28519112221f4365808b0956235c6af878d111e053c23a404d8eae006c3bd8715016e01343bc851b0efa05dc3c981fb1122022c0c2877f074a057a0c2c77b016e1de438a801d009a21d40aa851b0d962234123877d02ee1e4c36386470d7e19540fd88910026053c1a581850b4a020c03e8f3306e60a8c201844b02ea3a143c6849b00be0c7c0cc88cd039214ec27c8277095a09145e94185816e1de40fd88910116057e7428d970072037423b8736809b1c541cb89770481006e0c2877903f61dec05b877d009a146c44886cb011a223446b8bad111e055408c8243049209143c98421013a159c1e3801a8233146c365888d175a235c35f85fd03f622440468093028214f413c8277023213bc2b9815e809b1de40fd877b016e1df408e851b02ee22444b186cb0d921e4c046888d11ae19f45d68279111e090c1228421009a15420c2c77903f602dc3be87910a6606143bc80b70efa0be428d4185939e146c0aa889114c21b0417183d7079e22ac2d9411584b60312081c335082d02de3c780b70f1a040c4508756820706140f280b70f1a1e3c291848303c502de08a877f0f1e02dc17e8784816f07cc3c881af0eae02dc0818184835f04543bf878f0912089208ac185016e07cc3c884ab0f1e06bc3ab81150ef6336c3c283eb063e24343c382a314a60a34149890909861df43408737096608bc11586d50ef20554015853309da028c6cd41af83e6068a08ac0b7030a001c0d787930eae04540c2878f00061e1417e877e83e706140f980b908e207963c2878f0eee)) (q (ReplayFast.packedGroup 6 0x1b629983d511a1003e00788a90095003e45087e7152e1fec02584e904ce04942a785150ece003c3e281fb02b222ec2f885f90bee1954451862f0b0a224c77c89e9088220ac44a886d054607cc507846317060bbc249816502ce148427380a700d9003e3d08a970ff6012c4f4800f04c625e4132882b0ace02840b1840113a9012e2748267024a03dc176804b05ca06bc4508767152e0744220821b0e8e1f9c0448ed905750226044888e8437012c0d788a102b21d9a0d7c4e904ce0494176804b05ca228400187130e3a2a5c07b842903a1012e45084410a2a012c3e284e904ce0494176834b152e03dc15281af0e3e1c743988b17011314cc0fd85f1110617f445186110dae091c5d586d312c2220425384c907ae0f3c2658493092a283c4668089044d06be17680f709d2099c09288a10a2a0a940258441152e24340d784c101ee13a413381250a2a012c3e288a1054a2f3c5b188b2835f14543e2834b0436095c0d742c982b224bc45d41af8a6604740fd87e3035e056445d84a90a6e220c30786d7181e0f3413c4257823a07ec01882570b760f5c1e7808d05921fa40ac822b0cea12a41a484b285930a8c2cb8b448437201c420831905462d32025c21b04c6003c56085670466012a10dc7171bb211042748267024a03dc1768a970a2a11fc15287ad023a1e6c018894d0592056425488d5012602343d180310546086c3cc84ea85db13a413381251d020bb40018b6885db243407b821f07f209042a642e58e62000c41a42d5894622543e240f785ca03da11ac05d07da172404841d18e3e000c3fd404b80960c8207bc0f70a4900a6151815910da16dc16a821b0d321a5c0e881cb096212a401488d70cba081c28886d5081e0dc20a4c159056d03de0ef84e904ce049428a838706721104176847f0006007c41587fb0fce056401882a307422cbc10d8149051a0a4c0b281670f8a22ec44a82350be2074432a88a309c603dc27342ed8882077c133838706721c7c393872505da228438942ed867e056458583a10b7e1a0a172c30b130d0ade585868b0c5e1a0c32a828f0546371c19f8667070e0ae42188cb0847b1dcc11e873484cf13a428a854f04e2040210fc2e5021d04061768267056e0de44aa810109ba148c23985948203257c080821e856f09d43aa4267954a0bb20edc2f70edd019e28c86cb111a019a0cfc15902aa057428c86bf11461b2c44681ff0daa15c42f4869f0b9e0354033c277113e35640338d5681ab122c0ed846a8103146436088ab18321afc451893f0d96162446b888d0d0a24b4106820709620a0c00b81fd01021b5418085710d3e169437c81770186067c234846b07920adc06a889f018a0384607830881cf1464365888d09ae0b6c1af8507067613a42b2813f0486099c13b889f02d6019c073879487632e743248c0487431e5c24087a086ab0cfc147835481a314540ef8525070e044a00dc0d10035064e0c9801a8733167400d42db85b6006a0f5c1eb00350e46213801a8013002400d407180e2006a1c0c91700350df6310801a86ef119400d41e983d2006a024c049003507860f0801a86bf12d400d435b897a006a0f6c1ed00350d4e1ca841885ef0b6412f885685b30d4c3ed851505b211fc3968e8f05ee0d4c3ed851505b211fc39683eb127a27a42928803107a0e1c19f828f07aa0d561aa825b0c910bde1a987db0a2a0b6423f872d10b222a41f5893d13d220c4401883d067e0bdc14784a304b615343248dc886a709d43a743478b5202621a2c797003a1d721a1c28508d90d062e0873d067a1f32194cadb087908e600d82390e210c1e12e830712a90c9e043871a82ff144c1b8414984ca367408381c5029205fa086c10d12a90c4e1828247061f15240e784a6847f08fc00d4077883201dc2e442f7943e096c341413f827e006a17ac6c11156220403742eb8e3a006c38881870d3509ce45b801a84970ecc2b440878e3a021c38c81a5800e042428c4087810e2adc3984087800e146436088ab0d96223435f88ed0a5a021c38e81a514c226d4388801b049609cc464827884e709cc219855a84970f5c13b827d023e10cc2af84931b3d021e00380870e621464365888d0d7e23b400d852d0e3a05f438888c90ab2156a0bec6bf11da14b46c4824b02f9021e57780070a2e1afc47680870e5a2e141934087810e090404e427f866a09fa05ec3b301790b8e1f2829e846708cc00d42d990b6001c09242d38d6620fa168c5f5111d0b0e2998b9d07990ad6393800310550a9600f8712853f0a7c1d086ea853f2fac1ce8d70852b145c3558a6a81e71024079843c85031024161427f8256024213dcdef086e12e213ac239003509861ea854284b70a8c32a88a30ca2199a086c25d11a6043420e82e50662322c109410d821a257a116c01b045a1f1212bc11d0a6623dc2a384010dba159c44682431165094e2338566827f135c2cf813e83eb0cfc14782a303e9090625d801a847712fc00d4231845a006a094c05702520434021408981120d2209fc4b5027d089625b801a83e307c400d41bf89ba14240df856482f308940bc875083ab0a8c14781d5068505e60bc822f841e1d4a0bcc3eb0a6612ac0fd873f1102361436886d702aa057445188cd1232117c1178747121a34b46cc874105462ffc0bc422f851e0a541524225841e) (ReplayFast.packedGroup 6 0x1b2c44686bf0caa258c13c81b3050212e2013c003199203842ba856d0ae2190c2c5803501ee040407e84b9113e03fc013410183962dfa07bc1d3175e06340b380fc818f1d0439c804f0e7a000c38880c701ee007439a40f781123a943a840e182a207f44e740c781121d443a0804f0e7a147c35f834b06f6096c3aa403b81121d44027873d0a3e1b0444586bf06960dec3aa873900061c4401d8735018e1d04157813304b61d22063c04f0e7a031c1a5837b0eaa16c400187110756171c3a482b1067e038407b805d1cfa0cdc2478ab907ed03de1348c670ace0f1c14f8d7106560fda070c0890ea204440958baf04d221a43a7403b81121d44027873d0a3e1b0444586cb11ae1afc32a834b06f61ce40018711003a03841d5803f01ee04ac6b0803b00b903de6d9801b029e1262070c04f0e7a000c3888739003a02243a887550a3e1afc12d8740818f02243a8851f0d96235c06386c11156151428782070e7e09bc2a580d187b203360158058818f02243a8873f010a02243a8851b0d8224fc44586cb111a1afc2a080c70e760f441ec8203019a144410080d1052e30e41ac40d187a20f6439f84a90ac103362fe804f0e7a000c388873f01de2334272833f04861d244f18738818f1ce42a083d907aa0f2c0448751009e1cf428d86c111161b2c46b81a711561afc32a834b06f61d5413180030e221cfc132897913c602843a489ad14de0cfc7898401119a0eac2b581fd0206071418084910661029612e8738809f013c107875301120d3c3a84089801a1d3c04480a5018e1d5406880cd0e8e148c59e83570e92237c39c40cd801a031c06880a5121a0bf406640d1814a0224006852301a21492063c0a5011200342918525018e03461858b3c818f1494052800d018e1d041d783a306ae1c443a380030e7a043439c40c7801a148c04480a505662cf2052c0890e6a00343a785230a4a031c1a687470e8203443aa8cb50e220e1c751860f0d52029439e8be316ce334a068c515000e1cf4052c0a5045d031e05287530a2a031c3aa8007041e1cf2063c8a90e72077c2918307018d029629f80a4818f1c4439e80890e6a00343a780a782b2047400181d313e22274307803110e6050a052c0890e6a00343a782cb0ea502261f5851501121cf400380a50eaa11fc4548710814b022439e80a50a2a001c3aa847f0e221d1c053893d0e81029e006874f063e336c3a989e903aa1d22052c0890e7a1454003875508fe11143884089801a1d3c036c179009f08c439d404b933622e200cc00d10be006479288610a361b043fa800e8033003442f85170fea1d54764801910c100b60d989e7018e187c0168550808707b4221401985f23b9a007c873016621cc45583110049003600c800f09d2003411c8124801f003c027806d00961104274800d024a022461f890d0086145411887c5014e07ec0ac89a1111e12a425887490e7e17c42fc84070546195431782230149029e4508734814b28dc052404b89d20034092804b0113148c242804f196a010c39a406d89d2003428a8100809f2a5c274800d024a09d43a0404b83be30fa007c00f008713a400682750249003e274800d045e0492006c019001e145400381130e66340c404804b001a013c01880430a2a001c3fa80250dba22342c48bf31166303c07081cb094d013e00785150111009629a8de500b100360078515000e013c012800f0a2a001c00c81131a062024399804b0fea00c40218159001a253411585f911062fcc4598c0f0952275c36b81cb01c2317c26d404b801e0342021c00f0a2a001c430800f0a2a001c7924025801e145400380190e661fd43078873114200343ba401980320e1c66e80250a5614a416e804b0b0e0b840368019070e337401281370a5614a402585870086003c19d809107ee0f144f4842c80db09643cd8759029226fa021c0570216010a025c13703ce13fc0948090804b3374007851509d20494003806d1012012c291848505ba05243ba4019888202e40078515004a03dc3e280a719ba00643d7879b0eb214e429583a7073630fc3d1828f067e101c15182b70cce17fc0bf80130cb608040f74019801e145400c88a913d21dd4763823c814f1454012800f09d2029a07bc025001e14542748231014f0494044c007009f22843ba402589d214540278007024a009411882ba809f003c66e806d009605244044025804a012e007851509d20b840928007115220da012c4e900960524027808900da0094107812480db003c4f48842809f012c0fd83d50a660ec4270404b99ba003c2748809004a27a409287fd1c8e013a007c00f00da228454b80f70ec2110402580a70ed20adc11f86cc81ef01b4220800f009603dc0ac814b03ea2c2c34688d711760aec11b89e90e91052e292806d11422a5c3b0804b088203dc1cd821f03e60aec0a5879a83e722543a084a307fe0f9c2a6414b9b3a099426e814a80db012c54b806d057607cc10d87fd03ae1e6a10dc00f01ee012c0f98089043627a43b487e90851086e02581f3090a00744f987a283e7228454b8441001e03dc03682bb03e60f541aa82330e8107ce40381f50ee501b654b80f7001e07cc19f806d100e012c220814911421dca036c1fb00d907ce007804b01ee022421286dd11ae22ec0538769035f00743d140a793d2012a044c9e91081))) (q (q (ReplayFast.packedGroup 6 0x27e00b8445005e12ac04d852d04c21b6c33e86d71232193436888ed19b60f5428a809f014a149c1a6841515da1ff40ad8153080e253c22b857104f5029600380b901f6115c2038def0241027e00b8445005e026c4f984ab0a5a098436b891919b62d5420a402f802e145400387df0fe6111404d802f15ee131c06c85270912201c052831f051e186c25284ad013e008416086bb0c4e18a409e88ed111624fc0f186df1706158204fc34b0d7607a40b68473015e09d404f40d9875e0e6c052402f81b2248c3d68445002e026c3b988071d4618a4147831f05720a8437186770a2a001c3ef802f1d060292017c31f058200bc28a8007017208c43e282a917322dc406e40d9802e145400387df045a005c04d84450ee6145400387df001a02e429c81fb01c22cf43d680d9067e363a06cc8410afe0362070c515000e0d344038ea3063e0a3c31486770dc60b041548b9916e200bc06ec4070b41035e097800a814b201c6d888408137005c28a800d0a4a0ebc1d3839b070e1fec4188f2d1b6207e202dc2cb0eb900de1e583610033026c00540178fea016c0388861003220dc1ea8017010a217a00bc017003220dc038886100b600340ed82210a450066038886100b602743f080170eea1ebc3fa80a5003204d40068d2d03b6202445483eb121a1ccc421811d0166003c15183110d2219dc3408bff049e12ca00cc0a500321ccc02d807110c21ebc00b8775006e20243fa81990b0100de00b87750f5e029400c873300e2218402d87f501ae1afc0a68580803302743f0807110c2016c00b87f50032047471781db0a360c544b186c1036622ac0768d29006d029600b877510e61b0405288091a5a038a06bc5191a5a04d2052c8730d82029439980170f5e145c4548134814b016c0388861013a1f8444186d718be21cc36086110bf219f400b87f5003204740ed88b317e6146c127831f052203cc27d409d84ea002a02dc05b00e308fc005405b80b62762036c39f0015016e430805b10be1fd40c3405b90c2005c3ba87af001a076c0368733070e051c052809d0116035402d8db302e21f242998d85001a076c3ba814f02ba0554102807101a6391206ac12b01ba035c01c847881a70a8c25588810a6603ac368828d114623345ff84ec814b0e1c1fe409d802e00340ed87750f5e12ac04486b70b0101b603688608113144428689b3041101b600b800d03b61dd40ef85b5106e18cc4044017802e1ccc00c806d10b5005e00b806d8452002a00bc0b900161fd442d800d1d92217c430851f0d961b0446b893f115605642318c19041a081c230801703fa07fc25883010b49004e119800b801608bc03686cd01121d440098e570e9d01b6009874f00da002a009c0130e7608c40054013801608bc39f80890ea2004c3aa804b83f6068a01ac88f0a66009e2c180248027002c05280890ea2002c28f86bf11460fec2b284c108d6114c39c400b81121d440fc873d0e7e147c35f86cb0d82228c46b88ab01c2002c60c8013004a317c6f285d10996133c2f7869d004e2a9c4cd854b040e12ac0ac8034804f02243a8873f0a3e1b0400787111156379462f8025127e1b2c46b86bf004e0f2c025854102e601462c186f8809702243a8851f0d8222ac60c80d3127e1afc32a81f9004e1d1c39f846103ee117c43e802b051215e4286807d06c20acc1c780510e91004e04487510a3e1b04455800b1832038449f80270e7e004c025806788be152c17884d880970384005801301121d4439e851f0d8222ac60c86cb11ae1afc45181f9004e1cfc25584b109b2132c2678aa70096175c2f7869d010200d6033815501a9004e06980890ea2147c36088ab127e1b2c46b81f9004e1d1c298854707960ee41dd859b040a24b437c828906ca0d841c487488017038404487510a3e1b0449f80270e8e1d4c005809d094608ec112845f139a35c2005c7530d0e1cf40448751006a1d3c39c80270e8e038428f86cb11ae223435f88a303f21cfc39d88bb15a6223c1898735002605542e8857502be02cc388801d1e260e9401f8d5f0012002a01ac739004e1d1c3a980890ea21cf428f86cb11ae223439f82410d0e1cec45d803d0e6a1d546e9854d013a1d94560810f04860c6c01a827881c302243a8851f0d96235c04588af0e76034c343875281a702243a8873d0a3e1b0445586cb11ae1afc451865503f21cfc448820d18321ce4287851103fa07fc366815902ba16f401585710e9e067c2f484f50b56173c033815f0486093415080d30e2202a40a2819100a1034e0fc80890ea21cf439f851f0d96235c10688910d8222ac60c850f0b7a067c0ff802b0d7e228c2f4806709be05f42c480c78aba37dc4b140519e260dd2027c88f02ae05445d58bad009900f6084803b8a7209240a04035823a1c42013c1f9009e1cf41a5837b0eaa1ce4001871101121d4439f851f0d7e1b2c36086c90caa235c2f0888b0cfa09bc01d81a7018e0acc0138735003a00f42bb85710b5e00d4028805f0152119c47d89ac807b04f43564035809e1cf400187110e721cfc04487510a3e1b2c2f086c90cfa235c137803b0d82222c0d380c70566009c39a801d06d60ac419f803f0d8e191c35f86550b5600d4088811701fa02a40d689ad086610d450d892701160a2406980ad00ba00f43a781cf1a5d00d604487510a3e) (ReplayFast.packedGroup 6 0x1b2c46b88af04de2234123888f0d7e097c03887f301be01ce3b9814f0caa000c0aa87ad0fe61cc400e8e0b00e6064c19f812306e9019601c805787aa146c36088ab0d96235c1c68a7313362a4a01cc0390015013610686e1040d00e603a80390ece147436588d711763b8a01cc0650e4a013400b87a11d0a015c01c80090d6901d641980650e4a01d450487fa80eb170c03b84c110660194392853f00ea111203bc5c310660034418804d002e019439282cb0ece1e846ce83eb003a1f14075853303f60a4c6c2815501a501d6419800d106220d422c831f18b214cc6f087c480cb013400b80b900ca20cc006847f10620a9416585c280cb3784032406788d20682026c00b1dc6001c28a8271043a0382016c53303f62e72007c53f0006003c14282830fce014c3f7804d1c5e04744b1851b039206cc35f86cb0d821b2432a88a30b1224fc317867d00ea019c3f1802d1356118c22f820512a62e742a080ec80eb090c3f78287050a1fa47938371002e100406d82d70506001440e83431982122c262816880cf0a0c1c58067125a20741a1845f1982053c260816309461d7c2438505033a0c5c16385e280cf0e2c199844d05560efc20080a1087a031418b8a98801f013428d800f0d81015664d8544809b013402a81fb12cd0156026851b0d7e2e742998966809b019c28d86c111563064365888d0006143c0fe899b0b7a151412f84a3096201d426c83b70772013400b808106460b6c283832f08a9013628d86cb11ae083404986c1115615142de888d0d7e23b40be8a510aae0934026851b02fa1b2c46b820d012602cc360893f0b12000c18884ef0d3e15742cc896300c61be40628055174501d628d86c11156143c2a2899b03fa306436588d70166162435f88ed02ba081418884a1076e0ee403a801702fa294406384de80eb1b04455850f0a8a056425185bd04be3064365888d0a9e067c191807901ce0b6c283832f1725019e28d86c11156306436588d7016624fc35f8003040e060c03a853100ce05542504075983229842a284b1022901a61d98016808b22ec44186d70c2217c40fd8c190da60b0c13c404181e6002a014c2e50fbd004600680af002e01dc018801108920e541d98dcd065e024420b812b05fe1374283807504950046034800d015e005c3d58135030201dc0088dcd065e20fc018807110ba1f743f88041100a0d740148163008a13046ce82d50a01011615181b70946142c0f8837708ce0862020c2b100ee00340088dcd065e00c405780170756010426e812b04fe12741f682fb01e9010600680af002e1eac09a815900ee00446e6832f107e01c442e8d9d0f8a225433a84a3067e141c41981e1075a038a008c00d002100c603b800d0fba02bc00b872f000620cc01883ad1b9a04fc3d54031801a1f74057801702361cbc001883300ee01140208031011703dc0054041801a11241c4844f1b9900c6006872f0fba02bc00b811b00ee010440280310bf218bc022883f0016028c20d81270115028e0068317065e0afc0588dcc811700343ee80af002e046c03b8041100a17dc2c28ef9008a1cbc3f8841b022203a2022c00d0fba02bc00b811b00ee0104402872f006206040ac807110ba0fb4005808b07e20fcc051805d01ee17dc2c2818f0392012402240e9806205642fb8585031e072c0c585f913ae235404980c509c603a40b2832281ef22ec079c2330f89028e00687dd015e005c08d84dd014503a601885f90bee275c2c28893018a3be4271875b0731028e0ac8399094608aa045c00d0e5e1f740578017023601dc0208805006205641d9883f00160fb400188330fe2022c02e81ad014604442ae849d07ee350c6e683170bf218bc15f80b185460c0a051c03102b2344446a408b867604c41fb4041801a1f743978003106602bc00b8335061a10ec20b83b3020a010403fc1310015010600681810fba02bc00b805d008201fc19981be80ff1cbc001883305620b34144829b05921f143d581a9020d01de00680af002e1f741e3807700fe1cbc001883307c20c34081407f801a02bc00b83c70756171412987aa80ef00340578017078e028c41983e100fe0e5c03b407f801a02bc00b826d100a028c41982af05e6022c1f083c70fba1cbc08d803102b223543d5811100fe094a045c83f054602bc00b83e10fba022c05883970e5e046c018815906ce2cba058c3e106c5028e0068805051e0d2c05186270162127c005812f07ca03a441f80f308360c5c13a80af002e364c13640f3878e005c13a80ae81d30fd41a940b18c9217c40068805115e27bc3e2883f01621cbc00182310fb902c61fa800d072a0e0c05887aa8147003440280a3017b0f9400540a3801a028c39780e90f8a08c400680af002e09b405e825b107d03a600680a30e5e01c442e853303f602740578017017a0b4a051c00d196a06aa034c00d1b71015615185170d7e228c436865501d20154051806881c70cbc228849c81c320cc03287d2811f0d2c1bd801700160cf404782e3063231ac3d640dd8b821f7a06cc7dd039a1d72057c0070fb902963b8809f801a076a04dc26d002d023e1ce833c805f005c0178515000e003404e87da805f01c404d80170a2a001c222802f0a5a12ac13086d10dae1b6445188ed1232191c04f84c714562de4589899909e6102c047832503b1)) (q (ReplayFast.packedGroup 6 0x2dc04b404f800601fc0c0813500ee12ac2da81d107d60a3c50f80eb0d06039c3e240438902007a004c01f0086018400e804f0012201c031806705ed002606b83ab007e358400486ba80c7007428d86cb11ae09bc360893f11161afc3f9833f100e0a3c4f7892708c60814015845f0ade0ef44664061809e146c02e82f70092007402e82f700c2128c031817b019d013e0c084450269010e02780430f59019e033851c8093035c0244067815607941c8809b0701010e02e851905ee0184251804300c61e8c0bd879a80c3146436588d704de1b0449f8aed08c229dc068887c80bb12ac28c86c1127e2bb445586cb11ae09bc23089c501960332027c4450f55008e330805c80170314011806d00b601843ed800b0f9a03843ea80ab009e1e5a031c0630721008e008806112621f6c00f853f00b60374033871b063a1f342438335008614241af835b00d62d7401180b30182106a033c7db00b61f2c1a0828f0a3a233c360888b127e070c23181971999018602d84ab0a321b0445588810381013e049808100f2017419d804f0046005a027c0b101d10046027875d0022003c389404f8022013c03080670117056400785190e3a022636586c1030a235c49f820a80ff3a0439840678696000c7408089005101860e6804e801701b421d8335061a002c03f841700ba008c03580b107320d6c5ae404f8022016c027800f1d01013e02d800f0e62003c16580768023013c4c8804f0022031405c815900c2097c038808d106a3a9440388c1011d01860e980608023013c4c8804f0022016c14c8159011602e40e985f711061614308818f03122f8c13e81b902c1016e02d87dc809f013c033801f072e0254144808d00a6097a046c397012a01b406b80da80cf013c06b80ed01e60eac033825f0d9e03d2033c33501220fdc0468023015202f41738067073103d63af8e5702aa057428c8a7710fa1b2c36083d90a5e235c455830081e703b43af804f0ec20a3c28f86c1111624fc1b481c3143e12a4259875f08c6233c01540ed8112013a024c3ab066a0fdc04880bd011a0ddc1cc806b1cfa012402e40e984e60b9a044c159054d013e0088445009e1dc202ac53303f612ac075805506a2022202fc05f0425039e02f821302c60dfa071c0d700320e5c06a8081131212ba070c38900d2113c63b40df80be085205ac411081a2ad426484b1016a065205fc77304860a2a026c039069601c43f9800f0e6202fc3e387ad009a1dcc1be86ba809b001c28c86c1127e1b2c46b800f02b201345c18184817f003c3f981a4817b02f405f40c9870a05d40cd40bf85fe02fa056c91b02de085c05680c90011036e24e843b0539034e02d81cd0fb9031e02f8092812b0064036836080b7049403887df00b6025400f88a9121a03e43cb4097841a081c04b81fd0ac1025606280950eba0b2c0924095932a1f340c08125012a1c6c1a280c70fbe11141f5831f03a9031e66d8444812b26543e68125012a031c3ea8c8307d5031e4ca87cd024a111c66d80c580e21f7a053c05f087101ee053805c8093012403d40c180160172059c07f017a106a058c35f073102ae26080c300c5002e093800a81530ea400540498092002a053c12d0015005e2b180168147159c00b40938aca005a046c3ed002d0206134801680f309ac00b406b89ba005a033c4d7002d018e191801680bf098c00b4045848e152201dc2830af100be0eb802e80730dec01c4031801a0b6200fc0390fa5003e038800b001e03cc018811d0076003c0038017008a007a018c03b000600e40ef8031001e001c00b801f009f0b2c42b4031801e02e413880308077003c42e8007001a216400b801f014e000c0ef803880470f1c00b400f807601c400580030072003c027806307d2008c0ee851b0d96235c007888d0fe616240608093023a258c13c81b3048602cc364867d048e223c0aa842109de097c02f862500ba100454e40638a361b2c46b8071001e22343f985890182024c08e896304f206cc12180b30d9219f435f88a30a9e000c03c824703f6223c0aa8421005613bc332866d0d3e356c03580630c4a0ca40de80c508020dbc1b683df0f3e0ba40bb806705cd013e0078071001607740fd821d000600e401d8071001e1fcc138851b11221afc3658093011a228c44688d70b122eb4027888f063205542b881190b56173c121824502d20f24277842112c6017c031825f018a02ac040830d066a16e411a4081900e21b41fd403b802e01e4038800f0fe600ec28c40798016003c03881dc80ef1cbc006872c80eb1fc400687ee80e701c4023c07500ca00e4023851b0d96235c44686bf11da3cbc3e38077111e22bc5c3824700e6005a03bc7f30f8e223c123826f01bd01d603287f30072146c365800b04be01d43b9842303b901d601c8065008e097c00187310a361b2c46b888d0d7e19540058e210f8e0c4c123826f0b5a1eb405489ad0039011e0328071008e00e41bd87ad0f8e005c2008a58808f00e428d86cb11ae2234447826f00ea01dc02383130f3200aa023c51b0d96235c360888b034e09bc4468247115e1afc32a80031d0201e4040801d062616b42ba8d1b008d02061898575180a1d7c2198bae80f3146c36588d702aa223a03bc0750072146c36588d70d82222c0d3826f111a1fcc578831280eb00e41bd80170a36) (q (ReplayFast.packedGroup 6 0x26038809d0016000443c809d0016000428c86bf0d961b0446b893f11560024553400b800201343ef400980060f5c1e780010a5a0014254801500a212ca002c34b000a000e00080090072000c000800b001200e404e801680170274000800900720312004c001013a001c00485190d8224fc0058397012a0a24660400b8012002c1a5808a801702743e58001001a002a003c00700b500260088001001201346b380068013002400180111ace0002008c011014a000400985190ebe00f41284013802202743ae40118022027c000809d015e002c00087990346004c0b540118036076c0f6801100360e5c04f8001013a02bc0ed81ed0016008400e82df02ea04e200ec01d01720004067851d15ea02ec06186cb037615544468558804300741b582ad072e1f3405680d5035a05c40108385076a0cb2010c0010a361b2431786c1115624fc35f88a30f960e5c29682a315ea11a426680b511fe26aa00dc00b013a027c00080af00020c9c0078001002f1f2c006c04b0381002e000804d0011001600580570009002e0008039001302740624005800200e4001c09d00b5000604e8071001a003c006800b0302000c0008731000a00841a5800905ee1eb400e851b15ee005c4038185029e064a00bc51b0d96223405f80c3113e09dc0da811f022e1542004c7310f5a007428d86c1127e1b2c46b86bf0696060400c80170012201c37c83a5007e164c0a78d5f003601ea004c7ad0fe60c7c151839301ce00243e34017803a146c365888d060a235c35f86550fe605d402f87c715a6223c0a78027010601f41b98401002e028c0e3807903d6008a010c003000a011c006400580021cc400288a910b900260fd888d11ae0c141238209040e129c0aa80270ba2020c03e8169194d001600087ad00160004398801d003e217401887f300060fac002893d100d001619f828f063e0a8c15b88cf12763a540158042800300340058003005200b40048001000a0d2c38e85190d7e1b2c360818511ae22ac01285830a6601ba002c2f700120004002834b03da146435f86cb0d82235c49f88ab0042150401780110fc500be02880248043146436088ab0d96235c4b0899b040e053c00981930f6900161a5822b0a3229dc43e815d0d820f5c1e7852f0076341a000c0010e3a06640374001805e147c364862f0d7e228c17b81ed030200cc00a8285000200141418799057a06c401082de8067147c364862f0d8222ac49f86bf11460bdc0c089611336273c5c1814f08ba05540198025050a1e643d981b1014d00ce0f681810b1e3aac0098795003a0a8c064402f8a3e0bd428f86c1115624fc1a58daf08be0a2401b838f183221f428788910a1a08ac0ae83d70a3e1b044558b47110224fc57686cb111a1afc32a84b30996169c304809900fa06bc1b984330812258c13c81b304a900b6023800980620022014c00d0006002c014802d00660d2c38e84ab04561464029887d152a00bc0ae86c70a6214bc1eb87170e32191c01d8e1b018d00ce255838d003d00b6255818107ba019454a80531cae21f428c804907ae0f3c141815d0a5e016436586c10d921b1c1c7803b0b1e2234455862f0c8e0a5418f8305039e13c401983d31a3206ba014c035095608ac0aa815d0696004c3e288810da200b40144035803e004c02a87c4804f091c015830e801b003400140158a8205ca006c0130019004601f84871215003602d85190d8222ac36588d70d7e1f7c3e580350f61002e038800b001e0042005c003002a1dcc00582510ebe14cc28c86bf0d961b0446b88ab004e223a005c00b002a1dc438983a700321dcc00682c4805f08ac0ae8155005307ec29988810da21b7446b813b04110056008800b002a1fcc1a581590052022428c40298e622174006885903a60e9c0ac80191e5e0c642fb88830b0a1844649818e802b00440058003069600a40ac851904561b2c36084a90962235c49f88ab117208342318c5f03fe00541418347099500a60018159059601d400987c503f614cc45d82d10be2220c1eb83cf0bfa184436b80ef0da62eac2d1400b8016004400f8003005200bc0398134805f000c3b983d5001a027c367854b0dba223446b825104de0c143af81fb111e091c4c281550056264c0e780448053004400180730016004400f800302b2010401487f310ba003442c81d3005e0aec18c85f10bee220c32a8585112618440c48be3060a2eac1238163048612e410884d5014203c420189ac805f217400688590fe60564072802f01be084c42080a102c634dc2ec85db0caa21cc49f8c21135a081c23086d50087100c2b7404182b20f5416880408017000c00580d9008e1eaa005c00b001a1ea2005c00300160044023885d05961dc2008c0d30eb9002e00682cf0f51000e04e80710016003c021800305d61cc2001c0110006013c07187ac809f000c1cb80430022012404682f68093014c4e28a950512143c1e5896d06c1010e00180110302077c0d54009830206aa001c0710016007c00180110012010c03f8061003e000c223872e80870044005800906d600743d6800906d6007422287ab003e010c034839501ae012420c83cb1511012617b836b003a01243cd404380ba007a004c01f0006002403f82b50086013c030c0030e3a021428d83d107b21b2c36088d7111622ac13781a71832) (ReplayFast.packedGroup 1 0x280030002027400f80070012002c00c87990a321afc23e86551e4d002e000809d000e00243e5800f010d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287719 : (runProg 6 (evenMask 217) (s2287719,get4 s2287719 0) p2287719).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3964 := (m.pairC 13 0 28 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h26 h27 h28 h30 h44 h50 h52 h58 h59 h64 h66 h73 h92 h94 h113 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u90 := (R u26 Z1288 26)
  have u37 := Z1871
  have u101 := Z1872
  have u49 := (R u113 Z2488 113)
  have u114 := (R u50 Z2541 50)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u113 Z2932 113) 121)
  have u123 := (R u121 (R u113 Z2936 113) 121)
  have u125 := (R u121 (R u113 Z2939 113) 121)
  have u105 := (R u121 (R u113 Z2942 113) 121)
  have u89 := (R u121 (R u113 Z2943 113) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s2287719 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4109,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u57 Z1253 57),Z2382,Z3593⟩,⟨(R u1 Z395 1),(R (R Z1657 u92 92) u128 128),Z2683,Z3764⟩,⟨(R u71 Z736 71),(R u101 Z1940 101),(R Z2906 u128 128),Z3922⟩,⟨Z970,(R Z2218 u105 105),Z3331,(R Z4006 u22 22)⟩⟩,⟨⟨⟨Z141,Z4127,Z141,Z141⟩,(R Z1469 u30 30),Z2418,Z3645⟩,⟨Z493,Z1765,(R u101 Z2742 101),Z3823⟩,⟨(R Z779 u14 14),Z2029,(R (R (R Z3099 u122 122) u123 123) u128 128),Z3949⟩,⟨(R Z1021 u92 92),Z2262,Z3390,(R Z4041 u27 27)⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4145,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u94 (R Z1547 u90 90) 94),Z2462,Z3690⟩,⟨(R (R Z569 u28 28) u44 44),(R (R Z1844 u44 44) u52 52),Z2806,Z3859⟩,⟨(R u1 Z817 1),(R u57 Z2070 57),Z3166,(R Z3968 u14 14)⟩,⟨(R u71 Z1171 71),(R u37 Z2290 37),Z3443,Z4060⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4167,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1591,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3742⟩,⟨(R (R Z621 u5 5) u14 14),(R u101 Z1895 101),Z2847,Z3881⟩,⟨(R (R (R Z915 u66 66) u90 90) u114 114),(R Z2165 u105 105),Z3257,Z3987⟩,⟨Z1212,Z2356,Z3515,Z4078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4113,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2389,Z3612⟩,⟨(R u1 Z405 1),Z1712,Z2693,Z3780⟩,⟨(R u71 Z746 71),(R u37 (R u7 Z1971 7) 37),(R Z2910 u128 128),Z3932⟩,⟨(R (R Z992 u28 28) u52 52),Z2250,Z3339,(R Z4010 u22 22)⟩⟩,⟨⟨⟨Z157,Z4131,Z157,Z157⟩,Z1473,Z2430,Z3653⟩,⟨(R (R Z514 u3 3) u27 27),(R Z1791 u3 3),(R u50 Z2758 50),Z3827⟩,⟨Z790,Z2035,(R (R (R Z3103 u92 92) u123 123) u128 128),Z3953⟩,⟨Z1064,Z2266,Z3420,(R Z4046 u27 27)⟩⟩,⟨⟨⟨Z287,Z4150,Z287,Z287⟩,Z1557,(R Z2482 u128 128),Z3707⟩,⟨Z574,Z1858,Z2813,Z3863⟩,⟨(R u65 Z849 65),Z2086,(R (R Z3183 u30 30) u58 58),(R Z3972 u14 14)⟩,⟨Z1182,(R (R Z2325 u105 105) u125 125),Z3469,Z4064⟩⟩,⟨⟨(R u7 Z343 7),Z1597,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3749⟩,⟨(R u94 Z695 94),Z1905,Z2859,Z3885⟩,⟨(R (R Z938 u3 3) u27 27),(R Z2169 u122 122),(R (R Z3262 u123 123) u128 128),Z3991⟩,⟨Z1219,Z2362,Z3547,Z4087⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4117,(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1388 u89 89) u92 92),Z2401,Z3616⟩,⟨(R u26 Z450 26),Z1727,Z2700,Z3786⟩,⟨Z758,(R u101 (R u71 Z1997 71) 101),(R u57 Z2928 57),(R Z3939 u14 14)⟩,⟨Z999,Z2254,Z3357,(R Z4015 u22 22)⟩⟩,⟨⟨⟨Z161,Z4136,Z161,Z161⟩,(R u94 Z1530 94),Z2437,Z3660⟩,⟨Z529,(R Z1817 u97 97),(R u50 Z2770 50),Z3832⟩,⟨Z799,Z2052,(R u57 Z3111 57),Z3958⟩,⟨(R u7 Z1135 7),Z2270,Z3430,Z4050⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4159,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1569,(R Z2486 u128 128),Z3713⟩,⟨Z581,Z1868,Z2829,Z3873⟩,⟨(R u26 Z866 26),Z2126,Z3225,(R Z3977 u14 14)⟩,⟨Z1199,Z2335,Z3501,Z4069⟩⟩,⟨⟨(R u71 Z366 71),Z1606,(R (R Z2620 u49 49) u59 59),Z3756⟩,⟨(R u7 Z710 7),(R u37 Z1910 37),(R (R Z2880 u52 52) u64 64),Z3900⟩,⟨Z948,(R (R Z2191 u44 44) u59 59),Z3319,Z3996⟩,⟨Z1224,Z2368,Z3563,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4123,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R (R Z1392 u92 92) u123 123),Z2409,Z3620⟩,⟨(R Z462 u14 14),Z1734,(R Z2722 u49 49),Z3792⟩,⟨Z775,Z2022,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64),Z3944⟩,⟨(R Z1017 u92 92),Z2258,Z3384,(R Z4036 u27 27)⟩⟩,⟨⟨⟨Z184,Z4140,Z184,Z184⟩,(R u94 Z1540 94),(R Z2457 u44 44),Z3666⟩,⟨Z546,(R (R Z1839 u44 44) u52 52),Z2793,Z3840⟩,⟨Z808,Z2056,(R u57 Z3118 57),(R (R Z3963 u14 14) u27 27)⟩,⟨(R u7 Z1146 7),(R u37 Z2278 37),Z3436,Z4055⟩⟩,⟨⟨⟨(R u71 Z321 71),Z4163,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1584,(R u121 (R u113 Z2532 113) 121),Z3719⟩,⟨(R Z596 u92 92),(R u37 Z1885 37),Z2837,Z3877⟩,⟨(R u50 (R u26 Z879 26) 50),(R (R Z2141 u44 44) u58 58),(R (R Z3233 u59 59) u64 64),(R Z3982 u27 27)⟩,⟨(R Z1203 u22 22),Z2346,Z3508,Z4074⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z2679,Z3760⟩,⟨(R u7 Z720 7),(R u101 Z1934 101),(R (R Z2885 u52 52) u64 64),Z3910⟩,⟨Z958,Z2203,Z3324,(R Z4001 u22 22)⟩,⟨Z1228,Z2372,Z3569,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4110,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u57 Z1254 57),Z2383,Z3596⟩,⟨(R u1 Z396 1),(R u37 (R u1 Z1666 1) 37),Z2690,Z3775⟩,⟨(R u71 Z739 71),Z1957,(R Z2907 u128 128),Z3924⟩,⟨Z971,(R (R Z2219 u105 105) u123 123),Z3333,(R Z4007 u22 22)⟩⟩,⟨⟨⟨Z152,Z4128,Z152,Z152⟩,(R Z1470 u30 30),Z2420,Z3647⟩,⟨Z497,Z1773,Z2753,Z3824⟩,⟨(R Z780 u14 14),Z2030,(R (R (R (R Z3100 u92 92) u122 122) u123 123) u128 128),Z3950⟩,⟨(R Z1022 u92 92),Z2263,Z3395,(R Z4042 u27 27)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4146,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1553,Z2466,Z3691⟩,⟨(R (R Z570 u28 28) u44 44),Z1848,Z2807,Z3860⟩,⟨(R u1 Z819 1),(R u57 Z2074 57),(R (R Z3179 u58 58) u64 64),(R Z3969 u14 14)⟩,⟨(R u71 Z1172 71),(R u37 Z2291 37),Z3445,Z4061⟩⟩,⟨⟨(R u7 Z340 7),Z1592,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3743⟩,⟨Z629,(R u101 Z1896 101),Z2850,Z3882⟩,⟨Z917,(R (R Z2166 u105 105) u122 122),(R (R (R Z3258 u123 123) u125 125) u128 128),Z3988⟩,⟨Z1213,Z2358,Z3519,Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4114,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,(R (R (R u26 Z1312 26) u28 28) u58 58),Z2392,Z3613⟩,⟨Z440,Z1723,(R Z2694 u114 114),Z3782⟩,⟨(R u71 Z748 71),(R u37 (R u7 Z1973 7) 37),(R Z2911 u128 128),Z3934⟩,⟨(R (R Z994 u28 28) u52 52),Z2251,Z3351,(R Z4012 u22 22)⟩⟩,⟨⟨⟨Z158,Z4132,Z158,Z158⟩,(R (R Z1499 u89 89) u125 125),Z2432,Z3654⟩,⟨(R (R Z519 u3 3) u27 27),Z1799,(R u50 Z2764 50),Z3828⟩,⟨Z791,Z2048,(R (R (R Z3104 u92 92) u122 122) u128 128),Z3955⟩,⟨Z1125,Z2267,Z3424,(R Z4047 u27 27)⟩⟩,⟨⟨⟨Z288,Z4151,Z288,Z288⟩,Z1562,Z2483,Z3708⟩,⟨Z576,Z1865,Z2815,Z3864⟩,⟨(R u113 (R u65 Z853 65) 113),Z2117,(R (R (R Z3184 u30 30) u58 58) u64 64),(R Z3973 u14 14)⟩,⟨Z1187,Z2329,Z3471,Z4065⟩⟩,⟨⟨(R u7 Z344 7),Z1598,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3752⟩,⟨(R u94 Z697 94),(R u37 Z1906 37),Z2862,Z3886⟩,⟨(R (R Z943 u3 3) u27 27),Z2170,(R (R Z3263 u123 123) u125 125),Z3992⟩,⟨Z1220,Z2365,Z3548,Z4089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4118,(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R (R Z1389 u89 89) u92 92) u123 123),Z2404,Z3617⟩,⟨(R u26 Z454 26),(R u50 Z1728 50),(R u37 Z2703 37),Z3787⟩,⟨Z764,(R u101 (R u71 Z1999 71) 101),(R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59),Z3940⟩,⟨Z1002,Z2255,Z3375,(R Z4016 u22 22)⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4137,(R Z162 u3 3),(R Z162 u3 3)⟩,(R u94 Z1534 94),Z2439,Z3661⟩,⟨Z538,Z1818,Z2781,Z3833⟩,⟨Z801,Z2053,(R u57 Z3112 57),Z3959⟩,⟨(R u7 Z1137 7),Z2271,Z3432,Z4051⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4160,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1574 u27 27),(R Z2487 u128 128),Z3715⟩,⟨(R Z593 u92 92),Z1869,Z2830,Z3874⟩,⟨(R u50 Z868 50),Z2135,Z3227,(R Z3978 u14 14)⟩,⟨Z1200,Z2340,Z3503,Z4070⟩⟩,⟨⟨(R u71 Z367 71),Z1614,Z2627,Z3757⟩,⟨(R u7 Z713 7),(R u37 Z1911 37),(R (R Z2881 u52 52) u64 64),(R Z3902 u22 22)⟩,⟨Z950,(R (R Z2193 u44 44) u59 59),Z3321,Z3997⟩,⟨Z1225,Z2369,Z3564,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4124,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R Z1393 u89 89) u123 123),Z2411,Z3632⟩,⟨Z479,Z1749,(R u101 Z2729 101),Z3801⟩,⟨Z776,Z2025,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),Z3945⟩,⟨(R Z1018 u92 92),Z2259,Z3385,(R Z4038 u27 27)⟩⟩,⟨⟨⟨Z185,Z4142,Z185,Z185⟩,(R u94 Z1541 94),(R (R Z2458 u44 44) u64 64),Z3668⟩,⟨Z548,(R Z1840 u44 44),Z2794,Z3841⟩,⟨Z809,Z2057,(R u57 Z3123 57),(R Z3964 u14 14)⟩,⟨(R u7 Z1148 7),(R u37 Z2281 37),Z3437,Z4056⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4164,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1585,(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3721⟩,⟨(R Z597 u92 92),(R u37 (R Z1888 u5 5) 37),Z2839,Z3878⟩,⟨(R u50 Z880 50),(R Z2142 u58 58),(R (R Z3234 u59 59) u64 64),Z3983⟩,⟨(R Z1205 u22 22),(R Z2351 u14 14),Z3509,Z4075⟩⟩,⟨⟨Z386,(R (R Z1631 u28 28) u64 64),Z2680,Z3761⟩,⟨(R u7 Z722 7),(R u101 Z1936 101),Z2888,Z3916⟩,⟨Z961,Z2205,Z3325,(R Z4002 u22 22)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2373,Z3570,Z4105⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4111,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u26 Z1296 26),Z2385,Z3609⟩,⟨(R u1 Z398 1),(R u37 (R u1 Z1672 1) 37),Z2691,Z3776⟩,⟨(R u71 Z740 71),Z1958,Z2908,Z3926⟩,⟨Z973,(R (R Z2220 u105 105) u123 123),Z3335,(R Z4008 u22 22)⟩⟩,⟨⟨⟨Z155,Z4129,Z155,Z155⟩,(R Z1471 u30 30),Z2424,Z3651⟩,⟨Z500,(R Z1787 u3 3),(R u50 Z2754 50),Z3825⟩,⟨Z785,Z2031,(R (R (R (R Z3101 u92 92) u122 122) u123 123) u128 128),Z3951⟩,⟨Z1041,Z2264,Z3412,(R Z4043 u27 27)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4148,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1555,Z2468,Z3696⟩,⟨(R (R Z571 u28 28) u44 44),Z1850,Z2808,Z3861⟩,⟨(R u65 Z840 65),(R u57 Z2076 57),(R (R (R Z3180 u30 30) u58 58) u64 64),(R Z3970 u14 14)⟩,⟨(R u71 Z1174 71),(R u101 Z2304 101),Z3446,Z4062⟩⟩,⟨⟨(R u7 Z341 7),Z1594,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3745⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 Z1901 101),Z2855,Z3883⟩,⟨Z921,(R (R Z2167 u105 105) u122 122),(R (R (R Z3259 u123 123) u125 125) u128 128),Z3989⟩,⟨Z1215,Z2359,Z3524,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4115,(R u1 Z37 1),(R u1 Z37 1)⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2394,Z3614⟩,⟨(R u26 Z443 26),(R u50 Z1724 50),(R Z2696 u114 114),Z3783⟩,⟨(R u71 Z749 71),(R u37 (R u7 Z1974 7) 37),(R u57 Z2924 57),Z3936⟩,⟨(R (R Z995 u28 28) u52 52),Z2252,Z3352,(R Z4013 u22 22)⟩⟩,⟨⟨⟨Z159,Z4133,Z159,Z159⟩,(R u94 Z1528 94),Z2434,Z3656⟩,⟨Z525,(R Z1813 u97 97),(R u50 Z2765 50),Z3829⟩,⟨Z795,Z2049,(R u57 Z3106 57),Z3956⟩,⟨Z1129,Z2268,Z3425,(R Z4048 u27 27)⟩⟩,⟨⟨⟨Z293,Z4152,Z293,Z293⟩,Z1563,(R Z2484 u128 128),Z3710⟩,⟨Z577,Z1866,Z2817,Z3866⟩,⟨(R u113 (R u65 Z856 65) 113),Z2122,(R (R (R Z3205 u122 122) u125 125) u128 128),(R Z3975 u14 14)⟩,⟨Z1189,Z2330,Z3472,Z4067⟩⟩,⟨⟨Z360,Z1600,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3753⟩,⟨Z700,(R u37 Z1907 37),Z2863,Z3896⟩,⟨Z944,Z2183,Z3317,Z3994⟩,⟨Z1221,Z2366,Z3550,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4119,(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R (R Z1390 u89 89) u92 92) u123 123),Z2406,Z3618⟩,⟨(R u26 Z456 26),(R u50 Z1729 50),(R u37 Z2710 37),Z3789⟩,⟨Z765,(R u101 (R u71 Z2000 71) 101),Z3052,(R Z3941 u22 22)⟩,⟨Z1006,Z2256,Z3380,(R Z4034 u27 27)⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4138,(R Z163 u3 3),(R Z163 u3 3)⟩,(R u94 Z1535 94),Z2444,Z3663⟩,⟨(R Z540 u73 73),Z1819,Z2783,Z3835⟩,⟨Z802,Z2054,(R u57 Z3116 57),(R Z3960 u14 14)⟩,⟨(R u7 Z1139 7),Z2273,Z3433,Z4053⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z4161,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R Z1579 u27 27),(R u121 (R u113 Z2525 113) 121),Z3716⟩,⟨Z594,Z1870,Z2832,Z3875⟩,⟨(R u50 (R u26 Z873 26) 50),(R (R Z2138 u44 44) u58 58),Z3231,(R Z3979 u14 14)⟩,⟨Z1201,Z2341,Z3505,Z4071⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z1627 u28 28) u30 30),(R Z2645 u123 123),Z3758⟩,⟨(R u7 Z714 7),(R u37 Z1913 37),(R Z2883 u64 64),(R Z3906 u27 27)⟩,⟨Z952,(R (R Z2194 u44 44) u59 59),Z3322,Z3998⟩,⟨Z1226,Z2370,Z3566,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4125,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1447,Z2414,Z3635⟩,⟨(R (R (R Z490 u66 66) u73 73) u90 90),(R (R (R Z1761 u66 66) u97 97) u114 114),(R u113 (R u101 Z2732 101) 113),Z3820⟩,⟨Z777,Z2026,(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59),Z3946⟩,⟨Z1019,Z2260,Z3386,(R Z4039 u27 27)⟩⟩,⟨⟨⟨Z186,Z4143,Z186,Z186⟩,(R u94 Z1542 94),(R (R Z2460 u44 44) u64 64),Z3670⟩,⟨Z551,(R (R Z1842 u44 44) u52 52),Z2795,Z3854⟩,⟨Z811,Z2060,(R u57 Z3124 57),(R Z3965 u14 14)⟩,⟨(R u7 Z1149 7),(R u37 Z2284 37),Z3439,Z4057⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),Z4165,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1586,(R u50 Z2560 50),Z3722⟩,⟨(R Z598 u92 92),(R u101 Z1889 101),Z2841,Z3879⟩,⟨(R u50 (R u26 Z884 26) 50),(R (R Z2143 u44 44) u58 58),(R (R Z3236 u59 59) u64 64),Z3984⟩,⟨(R Z1206 u22 22),(R Z2353 u14 14),Z3510,Z4076⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z1632 u28 28) u30 30) u64 64),Z2681,Z3762⟩,⟨(R u7 Z723 7),(R u101 Z1937 101),Z2892,Z3919⟩,⟨Z964,Z2214,Z3327,(R Z4003 u22 22)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2374,Z3589,Z4106⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4112,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2388,Z3610⟩,⟨(R u1 Z401 1),(R u37 (R u1 Z1677 1) 37),Z2692,Z3778⟩,⟨(R u71 Z742 71),(R u37 (R u7 Z1962 7) 37),(R Z2909 u128 128),Z3930⟩,⟨Z982,(R (R Z2222 u105 105) u123 123),Z3337,(R Z4009 u22 22)⟩⟩,⟨⟨⟨Z156,Z4130,Z156,Z156⟩,(R Z1472 u30 30),Z2427,Z3652⟩,⟨Z506,(R Z1788 u3 3),Z2755,Z3826⟩,⟨Z788,Z2034,(R (R (R Z3102 u92 92) u122 122) u123 123),Z3952⟩,⟨(R (R Z1046 u5 5) u22 22),Z2265,Z3415,(R Z4045 u27 27)⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u14 14) u22 22),Z4149,(R (R (R Z272 u5 5) u14 14) u22 22),(R (R (R Z272 u5 5) u14 14) u22 22)⟩,Z1556,Z2479,Z3701⟩,⟨(R (R Z572 u28 28) u44 44),Z1851,Z2811,Z3862⟩,⟨(R u113 (R u65 Z847 65) 113),(R u57 Z2080 57),(R (R (R Z3181 u30 30) u58 58) u64 64),(R Z3971 u14 14)⟩,⟨(R u71 Z1175 71),(R u101 Z2317 101),Z3449,Z4063⟩⟩,⟨⟨(R u7 Z342 7),Z1595,Z2594,Z3746⟩,⟨(R (R Z651 u69 69) u73 73),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2858,Z3884⟩,⟨Z924,(R (R Z2168 u105 105) u122 122),(R (R (R Z3260 u123 123) u125 125) u128 128),Z3990⟩,⟨Z1217,Z2361,Z3545,Z4085⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4116,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1384,Z2395,Z3615⟩,⟨Z444,(R u50 Z1726 50),(R Z2697 u114 114),Z3784⟩,⟨(R u71 Z751 71),(R u101 (R u71 Z1988 71) 101),(R u57 Z2925 57),Z3938⟩,⟨(R (R Z996 u28 28) u52 52),Z2253,Z3353,(R Z4014 u22 22)⟩⟩,⟨⟨⟨Z160,Z4135,Z160,Z160⟩,(R u94 Z1529 94),Z2435,Z3658⟩,⟨Z526,(R Z1814 u97 97),Z2767,Z3830⟩,⟨Z797,Z2051,(R u57 Z3110 57),Z3957⟩,⟨(R u7 Z1132 7),Z2269,Z3427,(R Z4049 u27 27)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4158,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1568,(R Z2485 u128 128),Z3712⟩,⟨Z579,Z1867,Z2824,Z3868⟩,⟨Z864,Z2124,Z3211,(R Z3976 u14 14)⟩,⟨Z1191,Z2332,Z3500,Z4068⟩⟩,⟨⟨(R u71 Z365 71),Z1603,(R (R Z2619 u52 52) u59 59),Z3754⟩,⟨(R u7 Z707 7),(R u37 Z1908 37),Z2869,(R Z3898 u14 14)⟩,⟨Z945,Z2188,Z3318,Z3995⟩,⟨Z1223,Z2367,Z3551,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4122,(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R (R Z1391 u89 89) u92 92) u123 123),Z2408,Z3619⟩,⟨(R u26 Z460 26),(R u50 Z1732 50),(R u37 Z2716 37),Z3791⟩,⟨Z768,Z2011,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z3943 u27 27)⟩,⟨Z1009,Z2257,Z3382,(R Z4035 u27 27)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4139,(R Z164 u3 3),(R Z164 u3 3)⟩,(R u94 Z1536 94),(R (R Z2456 u44 44) u64 64),Z3665⟩,⟨(R Z541 u73 73),Z1822,Z2788,Z3837⟩,⟨Z803,Z2055,(R u57 Z3117 57),(R (R Z3961 u14 14) u22 22)⟩,⟨(R u7 Z1145 7),Z2276,Z3434,Z4054⟩⟩,⟨⟨⟨(R u71 Z320 71),Z4162,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1580,(R u121 (R u113 Z2529 113) 121),Z3718⟩,⟨(R Z595 u92 92),(R u37 Z1883 37),Z2834,Z3876⟩,⟨(R u26 Z878 26),(R (R Z2140 u44 44) u58 58),(R (R Z3232 u59 59) u64 64),(R Z3980 u22 22)⟩,⟨Z1202,Z2343,Z3506,Z4072⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z1628 u28 28) u30 30) u64 64),Z2678,Z3759⟩,⟨(R u7 Z716 7),(R u101 Z1932 101),(R (R Z2884 u52 52) u64 64),Z3908⟩,⟨Z954,(R (R Z2195 u44 44) u59 59),Z3323,(R (R Z4000 u22 22) u27 27)⟩,⟨Z1227,Z2371,Z3568,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4126,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1468 u30 30),Z2415,Z3644⟩,⟨(R (R (R Z491 u66 66) u73 73) u90 90),(R (R (R Z1763 u66 66) u97 97) u114 114),(R u113 (R u101 Z2738 101) 113),Z3821⟩,⟨Z778,Z2028,(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64),Z3948⟩,⟨(R Z1020 u92 92),Z2261,Z3388,(R Z4040 u27 27)⟩⟩,⟨⟨⟨Z187,Z4144,Z187,Z187⟩,(R u94 Z1546 94),(R (R Z2461 u44 44) u64 64),Z3689⟩,⟨(R Z567 u28 28),(R (R Z1843 u44 44) u52 52),Z2799,Z3858⟩,⟨(R u1 Z814 1),(R u57 Z2067 57),Z3158,(R Z3966 u14 14)⟩,⟨(R u71 Z1163 71),(R u37 Z2285 37),Z3441,Z4058⟩⟩,⟨⟨⟨Z334,Z4166,Z334,Z334⟩,Z1590,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3724⟩,⟨Z599,(R u101 Z1891 101),Z2843,Z3880⟩,⟨Z891,(R (R Z2164 u105 105) u122 122),(R Z3237 u59 59),Z3985⟩,⟨Z1209,(R Z2354 u14 14),Z3512,Z4077⟩⟩,⟨⟨(R u1 Z392 1),(R u94 Z1634 94),Z2682,Z3763⟩,⟨(R u7 Z725 7),(R u101 Z1939 101),Z2904,Z3920⟩,⟨Z966,(R (R Z2217 u105 105) u123 123),Z3328,(R Z4005 u22 22)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2375,Z3591,Z4107⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287719 ok2287719)
