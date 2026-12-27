import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1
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
private def s2479494 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 117660629778496) (lf 155653) (lf 155653)) (lf 125905692565667) (lf 7315529805) (lf 909359)) (node (lf 112161729937549) (lf 7449468971) (lf 117112149942421) (lf 139105067180253)) (node (lf 1237015) (lf 549473243359494186) (lf 8389369933) (lf 3211559)) (node (lf 2214846491) (lf 811075) (lf 59930162520101) (lf 15301927012))) (node (node (node (lf 1409359877) (lf 15033983072) (lf 1409359877) (lf 1409359877)) (lf 15637733541) (lf 647239) (lf 7382630448)) (node (lf 2214731785) (lf 3288719405) (lf 122610110881943) (lf 9445881521099734106302)) (node (lf 118209782161559) (lf 35738356244527) (lf 69825498701855) (lf 3211591)) (node (lf 14966579351) (lf 117111747322053) (lf 1062977070777794724) (lf 123155503644696))) (node (node (node (lf 7231862348606289805445) (lf 14228774996) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 32438613270563) (lf 123709085556937) (lf 1859795)) (node (lf 7674638256168252833928) (lf 417811) (lf 1008925627905638600) (lf 3227907)) (node (lf 119307280507029) (lf 96114251522628260181950494) (lf 1843297) (lf 3342687)) (node (lf 53330676293657) (lf 927851487757353094) (lf 16040943843) (lf 139649520484396))) (node (node (node (lf 84122371432581) (lf 123159664394326) (lf 84122371432581) (lf 84122371432581)) (lf 26941055131685) (lf 14430134419) (lf 8255135803)) (node (lf 46730922074131) (lf 34088551858198) (lf 1810525) (lf 3211535)) (node (lf 6107389979) (lf 4362584112) (lf 9445746397716005191888) (lf 1597447)) (node (lf 6644129827) (lf 8560262142083443753096) (lf 7315497005) (lf 13087752250)))) (node (node (node (node (lf 9518817198302440767492) (lf 139650862661696) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 125905692565637) (lf 7315628109) (lf 8523735087)) (node (lf 9961593105864873607174) (lf 11879702699) (lf 121510330671253) (lf 17249050845)) (node (lf 47830836387863) (lf 12819325099) (lf 123709890928845) (lf 3244331)) (node (lf 6375596059) (lf 1859779) (lf 55531914428452) (lf 17046757502))) (node (node (node (lf 2483200005) (lf 16913031292) (lf 2483200005) (lf 2483200005)) (lf 11879620745) (lf 1695943) (lf 1007667)) (node (lf 5436088337) (lf 3288702993) (lf 9076770979996205891734) (lf 9408965512754617893054)) (node (lf 6715326495144419672198) (lf 35738356211743) (lf 105785658228184424664121374) (lf 3195211)) (node (lf 4362346527) (lf 125907571875973) (lf 6577242150) (lf 100067101294636))) (node (node (node (lf 319495) (lf 15034081376) (lf 319495) (lf 319495)) (lf 102815948431523) (lf 1008921229322190992) (lf 17114783959)) (node (lf 3422724115) (lf 12282388643) (lf 6241869907) (lf 3293443)) (node (lf 119307817394325) (lf 106115691372703) (lf 53332622934048) (lf 3219847)) (node (lf 123708011454623) (lf 44535120437257) (lf 1941613) (lf 13087719478))) (node (node (node (lf 110511187370117) (lf 125359358771296) (lf 110511187370117) (lf 110511187370117)) (lf 216197523944275980) (lf 46734814781461) (lf 16980598971)) (node (lf 204821) (lf 100617327796375) (lf 68725718605909) (lf 3162391)) (node (lf 120409073868947) (lf 12953575601) (lf 9445746397715736690848) (lf 13422878792)) (node (lf 11476983971) (lf 1679555) (lf 139104127639781) (lf 116560715481146)))) (node (node (node (node (lf 1597573) (lf 1695811) (lf 1597573) (lf 1597573)) (lf 3691372583) (lf 14832738501) (lf 139654017433774)) (node (lf 1302663) (lf 11745452199) (lf 990909030104334484) (lf 69826438225983)) (node (lf 84022336846697872777953286) (lf 16980074669) (lf 1008927827197329612) (lf 3244337)) (node (lf 10805829787) (lf 55531042054213) (lf 125909316706469) (lf 105563317338136))) (node (node (node (lf 11074084997) (lf 13893173320) (lf 11074084997) (lf 11074084997)) (lf 96768164659336) (lf 53331750395977) (lf 67076786634802)) (node (lf 10805715085) (lf 12953460911) (lf 119311441764553) (lf 141304224555201)) (node (lf 13745439023113) (lf 34638576148527) (lf 140202833862871) (lf 3211601)) (node (lf 53330676293663) (lf 125908377182341) (lf 1925227) (lf 13087637548))) (node (node (node (lf 1368199) (lf 16913129596) (lf 1368199) (lf 1368199)) (lf 129204361715875) (lf 5704933395) (lf 8523849851)) (node (lf 10134659219) (lf 409636) (lf 6376087579) (lf 3211529)) (node (lf 7969714099905612644488) (lf 105015911309487) (lf 123710025212113) (lf 11543830572)) (node (lf 123708011454609) (lf 43985364615176) (lf 68726792478821) (lf 116560447045686))) (node (node (node (lf 13490069641) (lf 139653278580836) (lf 13490069641) (lf 13490069641)) (lf 8707655931444491223180) (lf 46734747664404) (lf 16846250171)) (node (lf 172037) (lf 855784546461073558) (lf 68725987057749) (lf 3326231)) (node (lf 2214813717) (lf 12953460897) (lf 7181475939) (lf 1695879)) (node (lf 3020202019) (lf 1925327) (lf 139104127590573) (lf 138550948364346)))) (node (node (node (node (lf 1597587) (lf 14228676692) (lf 1597587) (lf 1597587)) (lf 12282355879) (lf 14832738445) (lf 7315529777)) (node (lf 1695919) (lf 16040583343) (lf 51682885648454) (lf 69826371108926)) (node (lf 100615582834835) (lf 16912957612) (lf 69825498701915) (lf 3350935)) (node (lf 10671579287) (lf 55531042021381) (lf 1062977070778040516) (lf 10201194520))) (node (node (node (lf 13221601413) (lf 125357748158536) (lf 13221601413) (lf 13221601413)) (lf 127555161342088) (lf 53331750363153) (lf 2023603)) (node (lf 14026940553) (lf 1466419) (lf 123709622493385) (lf 141304157438144)) (node (lf 17593863946248) (lf 69823216705567) (lf 140202699579551) (lf 3211615)) (node (lf 6509830161) (lf 8412670172895966150788) (lf 7181459499) (lf 117659287601196))) (node (node (node (lf 40133852274697) (lf 123159530176596) (lf 40133852274697) (lf 40133852274697)) (lf 1053944579064430763) (lf 14430150867) (lf 8523833451)) (node (lf 14161240211) (lf 294932) (lf 14967070931) (lf 3178765)) (node (lf 972865490711117960) (lf 140200551833759) (lf 141302345490593) (lf 12483354682)) (node (lf 2617548835) (lf 7969930299079227113608) (lf 7315693645) (lf 138550679928886))) (node (node (lf 9887797121270329483268) (lf 4228259887) (lf 119311307530437) (lf 8389607516)) (node (lf 117108257235091) (lf 1107989974220062870) (lf 8389402717) (lf 3178789)) (node (lf 17593931038732) (lf 1597507) (lf 15772459235) (lf 14362402902)) (node (lf 6778298373) (lf 1053962173398220994) (lf 1957999) (lf 109964048269376))))) (node (node (node (node (node (lf 286725) (lf 123158187999296) (lf 286725) (lf 286725)) (lf 11611185285) (lf 5436448781) (lf 8523735087)) (node (lf 112161729912964) (lf 4228243495) (lf 121510599237829) (lf 16980599021)) (node (lf 30238247673875) (lf 549473243359494170) (lf 123709890978005) (lf 3227943)) (node (lf 2214846487) (lf 1614019) (lf 59930162274341) (lf 16912449543))) (node (node (node (lf 2483101701) (lf 15301640259) (lf 2483101701) (lf 2483101701)) (lf 11879637129) (lf 778319) (lf 7248412720)) (node (lf 3288473609) (lf 4362477615) (lf 9076798002144061571270) (lf 9445881521099733975230)) (node (lf 100615985488019) (lf 35738356244511) (lf 69825364451415) (lf 3227975)) (node (lf 14966841503) (lf 125907840344261) (lf 7449665575) (lf 125354526933016))) (node (node (node (lf 1105927) (lf 14362001487) (lf 1105927) (lf 1105927)) (lf 58827831877675) (lf 123709085524113) (lf 1859763)) (node (lf 1204243) (lf 3959873587) (lf 1008925627905540248) (lf 3252619)) (node (lf 88520954929289) (lf 106115691405495) (lf 53332690051105) (lf 3285391)) (node (lf 53330676293649) (lf 963883583311200390) (lf 16846282987) (lf 102266795671606))) (node (node (node (lf 9731907717) (lf 125358687682646) (lf 9731907717) (lf 9731907717)) (lf 59926403964965) (lf 8043744303020015894674) (lf 17114833147)) (node (lf 172051) (lf 30239925518358) (lf 53332555817045) (lf 3244303)) (node (lf 10404369013426501148690) (lf 4362584096) (lf 8302034753247350751392) (lf 1105987)) (node (lf 11208532131) (lf 647245) (lf 68726792429645) (lf 109963645616186)))) (node (node (node (node (lf 1106053) (lf 13422362691) (lf 1106053) (lf 1106053)) (lf 1026915284114751620) (lf 14027432133) (lf 140203773485231)) (node (lf 1187975) (lf 11879702695) (lf 990910679573217476) (lf 16980484317)) (node (lf 47832447000599) (lf 9224227823600260169882) (lf 139103322218709) (lf 3309867)) (node (lf 4228112407) (lf 1613893) (lf 59380406452260) (lf 94568200896536))) (node (node (node (lf 4630683653) (lf 17046683715) (lf 4630683653) (lf 4630683653)) (lf 15637815461) (lf 1827023) (lf 811091)) (node (lf 5436219409) (lf 4362477585) (lf 9076798002144061472918) (lf 141304359002337)) (node (lf 7895918115861830975622) (lf 69823350956087) (lf 105785658223678075989245982) (lf 3244363)) (node (lf 6509830175) (lf 125908377247941) (lf 7382548518) (lf 102266124582956))) (node (node (node (lf 581639) (lf 15301640271) (lf 581639) (lf 581639)) (lf 129204227498147) (lf 1728595) (lf 17114783927)) (node (lf 5570207763) (lf 12282388627) (lf 6241869851) (lf 3326211)) (node (lf 119307280490633) (lf 140200686117047) (lf 436900847076114464) (lf 10200743943)) (node (lf 106113677861009) (lf 43985364631620) (lf 7315742821) (lf 109963377180726))) (node (node (node (lf 13490004101) (lf 138553498501216) (lf 13490004101) (lf 13490004101)) (lf 11611234469) (lf 51132995510293) (lf 17114816747)) (node (lf 5704458261) (lf 105015642742935) (lf 6241869909) (lf 3211543)) (node (lf 102265185853586) (lf 12953575585) (lf 9445746396616225063072) (lf 647175)) (node (lf 15235080355) (lf 1794253) (lf 130307900350637) (lf 117660227125306)))) (node (node (node (node (lf 1204359) (lf 1597519) (lf 1204359) (lf 1204359)) (lf 10846928735012479320070) (lf 15906480325) (lf 7449976913)) (node (lf 1433735) (lf 12819226795) (lf 990910679573102740) (lf 69827176546398)) (node (lf 84023517438318590189256710) (lf 16980123821) (lf 1135030266232520908) (lf 3326257)) (node (lf 10805829783) (lf 46734143692805) (lf 130307766132933) (lf 10201096216))) (node (node (node (lf 13221568645) (lf 116561655005256) (lf 13221568645) (lf 13221568645)) (lf 127555161342116) (lf 5436448841) (lf 2056439)) (node (lf 11879456909) (lf 12953460909) (lf 119311441764505) (lf 141304291885280)) (node (lf 144128933447761928) (lf 34638576148511) (lf 123710025162911) (lf 3277139)) (node (lf 4362346521) (lf 8412670172896167502018) (lf 7449976939) (lf 109962706092076))) (node (node (node (lf 1630343) (lf 17046683727) (lf 1630343) (lf 1630343)) (lf 129205167022243) (lf 6107619411) (lf 8389615723)) (node (lf 10403094675) (lf 409620) (lf 4501428942933745877018) (lf 3227913)) (node (lf 972865490711134356) (lf 105015911309471) (lf 141302345490653) (lf 12214255623)) (node (lf 1008894837821472912) (lf 128107132035269) (lf 59930565189677) (lf 117659958689846))) (node (node (node (lf 13490135177) (lf 139654889193596) (lf 13490135177) (lf 13490135177)) (lf 1433647) (lf 414377900465750036) (lf 16846119099)) (node (lf 5704425477) (lf 1107989974220161190) (lf 6510321749) (lf 3195163)) (node (lf 6241345557) (lf 17248559281) (lf 6778806307) (lf 14227767303)) (node (lf 6778298403) (lf 1794243) (lf 130307497500845) (lf 139650460008506)))) (node (node (node (node (lf 1597603) (lf 14362001475) (lf 1597603) (lf 1597603)) (lf 819750800901554310) (lf 15906480269) (lf 7382859856)) (node (lf 927837191354318982) (lf 8781505959783715651750) (lf 51682885648406) (lf 141304358756543)) (node (lf 118207768879251) (lf 16913006764) (lf 53332690034719) (lf 3178821)) (node (lf 12819095707) (lf 97926090784102505085681668) (lf 1062977070778040484) (lf 13892780056))) (node (node (node (lf 11074183301) (lf 138551887888456) (lf 11074183301) (lf 11074183301)) (lf 127555161325704) (lf 5436416017) (lf 2056419)) (node (lf 11879587985) (lf 450611) (lf 123709622493337) (lf 3162371)) (node (lf 17593863929864) (lf 69823216672815) (lf 8265145767599913156766) (lf 3244383)) (node (lf 6510092321) (lf 1630279) (lf 4501501009324950700074) (lf 123156845821996))) (node (node (node (lf 9739988966106397196292) (lf 125358553464916) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 1053944578930204834) (lf 14698586323) (lf 8523833435)) (node (lf 7748434236364146507923) (lf 1499191) (lf 14967070875) (lf 3195149)) (node (lf 1269787) (lf 9371810785588751483038) (lf 141302345474257) (lf 12885426183)) (node (lf 2885984291) (lf 8560226109437932765320) (lf 7315693613) (lf 139650191573046))) (node (node (lf 95117487743109) (lf 7449485359) (lf 119311307530389) (lf 68727664902236)) (node (lf 117108257235077) (lf 9076653868811560468630) (lf 68725718556749) (lf 3195173)) (node (lf 50579682574356) (lf 565315) (lf 15369789603) (lf 15033171975)) (node (lf 10773348923200854310916) (lf 1679437) (lf 909419) (lf 12885549120))))) (node (node (node (node (node (lf 548869) (lf 125357211287616) (lf 548869) (lf 548869)) (lf 15369347237) (lf 6241755205) (lf 8523735147)) (node (lf 253969) (lf 7449468967) (lf 121510599237781) (lf 16980599005)) (node (lf 47830433718291) (lf 549473243359428634) (lf 139103322218715) (lf 3309863)) (node (lf 4228128799) (lf 1630403) (lf 59380406698052) (lf 16912539772))) (node (node (node (lf 4630585349) (lf 15302418532) (lf 4630585349) (lf 4630585349)) (lf 15637815463) (lf 909391) (lf 1007715)) (node (lf 5435957257) (lf 35737416605713) (lf 8191327264458147414166) (lf 9445881521099197104318)) (node (lf 118209782145171) (lf 69823350956091) (lf 69825364418591) (lf 3342663)) (node (lf 1318945) (lf 125908377215173) (lf 7382777926) (lf 138548666662936))) (node (node (node (lf 73735) (lf 14362992726) (lf 73735) (lf 73735)) (lf 10994736874783114616866) (lf 1008921229322191048) (lf 1728691)) (node (lf 1543675923) (lf 3959840803) (lf 1794139) (lf 3260675)) (node (lf 119307817394327) (lf 140200686117051) (lf 53332689952801) (lf 3252619)) (node (lf 106113677910169) (lf 1646665) (lf 16040943787) (lf 105565330604086))) (node (node (node (lf 110510650499205) (lf 138552827412566) (lf 110510650499205) (lf 110510650499205)) (lf 26941055082509) (lf 1744981) (lf 16980599019)) (node (lf 5704425491) (lf 105015642841255) (lf 68725987057755) (lf 3260687)) (node (lf 102815008776339) (lf 35738289045536) (lf 9445746397716005191840) (lf 1597575)) (node (lf 11476967587) (lf 12175328519692063703106) (lf 68726792429613) (lf 12482895930)))) (node (node (node (node (lf 1204357) (lf 13423370312) (lf 1204357) (lf 1204357)) (lf 1368103) (lf 14832771277) (lf 139654017663182)) (node (lf 1302673) (lf 12819243183) (lf 990910679573217428) (lf 1153060609606910172)) (node (lf 47832446984211) (lf 12953542829) (lf 139103322218701) (lf 3326251)) (node (lf 6375596055) (lf 46734412161093) (lf 130307766132963) (lf 100065759117336))) (node (node (node (lf 4630814725) (lf 17047249022) (lf 4630814725) (lf 4630814725)) (lf 15637717129) (lf 1958095) (lf 811059)) (node (lf 2951695242168969035784) (lf 11215908654132681342992) (lf 9076798001593970114710) (lf 141304359002305)) (node (lf 7896026205551422750854) (lf 69823350956079) (lf 123710025195735) (lf 3260747)) (node (lf 35736342749209) (lf 117111747289221) (lf 15638241481) (lf 105564659515436))) (node (node (node (lf 1122439) (lf 15302516836) (lf 1122439) (lf 1122439)) (lf 129205167038635) (lf 5839167571) (lf 16577650871)) (node (lf 3422740499) (lf 12550824099) (lf 6376087635) (lf 3350935)) (node (lf 119307817394313) (lf 140200686117039) (lf 53332622835744) (lf 10201653272)) (node (lf 123705863905425) (lf 40136872591368) (lf 8389501035) (lf 12214460470))) (node (node (node (lf 10268844169) (lf 139653010145376) (lf 10268844169) (lf 10268844169)) (lf 130304007577741) (lf 50583239802948) (lf 17114816731)) (node (lf 1677893637) (lf 135802505322647) (lf 8389369947) (lf 3227927)) (node (lf 119857371898002) (lf 17248559295) (lf 1859683) (lf 1695751)) (node (lf 8338730055520019054755) (lf 1925325) (lf 139104127639725) (lf 123157785346106)))) (node (node (node (node (lf 1335431) (lf 1695939) (lf 1335431) (lf 1335431)) (lf 11745419427) (lf 13758931085) (lf 7449976881)) (node (lf 1433759) (lf 16040452267) (lf 1761367) (lf 69827176546366)) (node (lf 84023517546408279781031942) (lf 12886425772) (lf 1826911) (lf 3277119)) (node (lf 12819112095) (lf 55530236715013) (lf 130307766132901) (lf 13087473688))) (node (node (node (lf 10000375941) (lf 117661166649416) (lf 10000375941) (lf 10000375941)) (lf 1044931881714614408) (lf 6510223437) (lf 2023651)) (node (lf 10805715081) (lf 11879686289) (lf 123709622509721) (lf 141304291885248)) (node (lf 17593863946260) (lf 69823216705591) (lf 140202833862815) (lf 3342675)) (node (lf 6509830169) (lf 7822338331541218279556) (lf 7315742819) (lf 13892943916))) (node (node (node (lf 1122313) (lf 17047347326) (lf 1122313) (lf 1122313)) (lf 837765199746654370) (lf 5839151123) (lf 8389615707)) (node (lf 14161191059) (lf 3355738132) (lf 14967087323) (lf 3293449)) (node (lf 972861642219094152) (lf 140200551866551) (lf 141302345490649) (lf 12214919222)) (node (lf 1008911880453079184) (lf 128107668971721) (lf 68726792478765) (lf 123157516910646))) (node (node (lf 7379382255801213173892) (lf 3288719403) (lf 50583239688212) (lf 2072701)) (node (lf 696341) (lf 1107989974220161174) (lf 68725987057741) (lf 3244315)) (node (lf 2214764557) (lf 141300197630113) (lf 876643) (lf 14228185172)) (node (lf 3020201989) (lf 1925315) (lf 139104127393965) (lf 12885450816)))) (node (node (node (node (lf 873787397950718084) (lf 14362894422) (lf 873787397950718084) (lf 873787397950718084)) (lf 11879637157) (lf 1695823) (lf 7382859824)) (node (lf 1187857) (lf 1450033) (lf 47834259308566) (lf 140204578693311)) (node (lf 100615985504407) (lf 1564735) (lf 69825498701911) (lf 3227973)) (node (lf 14966579355) (lf 97926681079912863791333380) (lf 1044961022799544484) (lf 116558433779736))) (node (node (node (lf 13221666949) (lf 139651399532616) (lf 13221666949) (lf 13221666949)) (lf 1400875) (lf 6510223377) (lf 2056403)) (node (lf 14027071633) (lf 483379) (lf 119311307448473) (lf 3187075)) (node (lf 88520954929301) (lf 69823216672799) (lf 9371954918371161129118) (lf 3277151)) (node (lf 35736342700049) (lf 5839069255) (lf 16040960235) (lf 125355869110316))) (node (node (node (lf 9740205138888510980100) (lf 138552693194836) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1053944579064422562) (lf 14295916691) (lf 8523833403)) (node (lf 1220629) (lf 34638307581975) (lf 14698569883) (lf 3244301)) (node (lf 3959676955) (lf 1581121) (lf 141302345474209) (lf 12886007872)) (node (lf 3422855203) (lf 8560262138234951729288) (lf 8389501005) (lf 105565599039546))) (node (node (lf 112711552868493) (lf 3154468903) (lf 121510330785989) (lf 8389492828)) (node (lf 83572884127876) (lf 1531963) (lf 6241820749) (lf 3227941)) (node (lf 50579682574348) (lf 581699) (lf 15772442787) (lf 15033491552)) (node (lf 11611185315) (lf 5436448837) (lf 8523735147) (lf 13893107776))))) (node (node (node (node (node (lf 548899) (lf 138551351017536) (lf 548899) (lf 548899)) (lf 15369281669) (lf 7315497029) (lf 69826438324271)) (node (lf 385041) (lf 7449600047) (lf 119311307415701) (lf 17249050861)) (node (lf 30238650343447) (lf 549471593488007194) (lf 139103053766869) (lf 3326247)) (node (lf 6375612447) (lf 1728707) (lf 59380406698020) (lf 17046683655))) (node (node (node (lf 1409392645) (lf 16912449603) (lf 1409392645) (lf 1409392645)) (lf 15637733513) (lf 1712335) (lf 1007699)) (node (lf 3288604689) (lf 4362477613) (lf 9076798002144061571222) (lf 9445881518900173848766)) (node (lf 118209782210711) (lf 35738356211759) (lf 105784551419033653416149022) (lf 3162443)) (node (lf 2214846489) (lf 117111478853765) (lf 7382777894) (lf 139648178307096))) (node (node (node (lf 188423) (lf 15033172047) (lf 188423) (lf 188423)) (lf 96218878664867) (lf 941365585509941392) (lf 1126035161941164210)) (node (lf 1812111379) (lf 12550856883) (lf 6376104027) (lf 3285391)) (node (lf 119307280507017) (lf 106115691372719) (lf 53332622934096) (lf 3187075)) (node (lf 123705863954585) (lf 44535120453701) (lf 9224444023324234498218) (lf 12214362166))) (node (node (node (lf 10268778629) (lf 139652339056726) (lf 10268778629) (lf 10268778629)) (lf 59926672416805) (lf 51132995624981) (lf 16980599003)) (node (lf 5704425491) (lf 105015642841239) (lf 6510321755) (lf 3326223)) (node (lf 120407194820755) (lf 4362469408) (lf 9445746397716005126304) (lf 13422362631)) (node (lf 12013838499) (lf 1695949) (lf 68726792233005) (lf 13893058618)))) (node (node (node (node (lf 1335429) (lf 647235) (lf 1335429) (lf 1335429)) (lf 3691307043) (lf 15906513101) (lf 131407344681134)) (node (lf 1433745) (lf 16040468655) (lf 972894631594852500) (lf 2089087)) (node (lf 47832447049751) (lf 16980123835) (lf 139103053717709) (lf 3178801)) (node (lf 6375858207) (lf 55530505183301) (lf 130307497681093) (lf 102264782405656))) (node (node (node (lf 10000343173) (lf 13422420040) (lf 10000343173) (lf 10000343173)) (lf 15637815433) (lf 1712209) (lf 679987)) (node (lf 9731940489) (lf 11879702701) (lf 123709622509781) (lf 141304358772929)) (node (lf 1253401) (lf 69823350956063) (lf 140202833862875) (lf 3342667)) (node (lf 53328528793625) (lf 125907840311429) (lf 15638233288) (lf 11543273516))) (node (node (node (lf 1237127) (lf 16912449615) (lf 1237127) (lf 1237127)) (lf 102816082649251) (lf 6107603027) (lf 2056315)) (node (lf 5570224147) (lf 12550824083) (lf 8255168603) (lf 3178761)) (node (lf 720660063086346376) (lf 140200686117023) (lf 53332488618016) (lf 11543085063)) (node (lf 123708011454617) (lf 43985364631560) (lf 7315742765) (lf 13893025846))) (node (node (node (lf 110511187435657) (lf 138553766936676) (lf 110511187435657) (lf 110511187435657)) (lf 11611185293) (lf 50583239802900) (lf 17114816699)) (node (lf 5704458261) (lf 135801968320663) (lf 53332555767885) (lf 3277079)) (node (lf 119859250970779) (lf 141300197744817) (lf 827491) (lf 1105999)) (node (lf 1351717) (lf 1794255) (lf 139104127590605) (lf 125356808634426)))) (node (node (node (node (lf 1335443) (lf 14227767363) (lf 1335443) (lf 1335443)) (lf 12282290339) (lf 15906611405) (lf 7449747505)) (node (lf 1695903) (lf 12819226791) (lf 52232641372183) (lf 69827176415294)) (node (lf 87421443301523) (lf 16913006778) (lf 53332690034775) (lf 3326271)) (node (lf 14966595743) (lf 55531042086981) (lf 130307497435301) (lf 109961363914776))) (node (node (node (lf 11074117765) (lf 123158724870216) (lf 11074117765) (lf 11074117765)) (lf 127554490237064) (lf 6510223433) (lf 2023635)) (node (lf 11879456905) (lf 12953460881) (lf 119311441666201) (lf 141304291655872)) (node (lf 13745371906056) (lf 69823216705583) (lf 140202699612375) (lf 3162463)) (node (lf 4362346513) (lf 8412634141899923931268) (lf 7449960491) (lf 116559775957036))) (node (node (node (lf 40133852209157) (lf 117661971955796) (lf 40133852209157) (lf 40133852209157)) (lf 1053937981860438178) (lf 102157552558725185994768402) (lf 8389615675)) (node (lf 10403111059) (lf 3355738132) (lf 14832853147) (lf 3326217)) (node (lf 972865490711134344) (lf 140200551833775) (lf 141302345490641) (lf 12482723847)) (node (lf 1335331) (lf 8560262142083443769540) (lf 8389501029) (lf 125356540198966))) (node (node (lf 3020038157) (lf 3288719399) (lf 121510599237843) (lf 8389607532)) (node (lf 5704425477) (lf 1107986125593821334) (lf 6510321741) (lf 3277083)) (node (lf 6241394709) (lf 1153027620231053472) (lf 811043) (lf 14362001415)) (node (lf 6778363941) (lf 1925339) (lf 1067481769849749676) (lf 13087801408)))) (node (node (node (node (lf 1089541) (lf 15033172035) (lf 1089541) (lf 1089541)) (lf 11208532105) (lf 663631) (lf 60480387940400)) (node (lf 3288473613) (lf 35737416622125) (lf 51682885550102) (lf 9445881521099734106334)) (node (lf 118208171548823) (lf 35738356244535) (lf 53332690001951) (lf 3342661)) (node (lf 12819095703) (lf 97926681115943859833552900) (lf 1062975421309026468) (lf 117657945423896))) (node (node (node (lf 13221798021) (lf 14227767375) (lf 13221798021) (lf 13221798021)) (lf 32438747504683) (lf 101553310987325458780586000) (lf 2056371)) (node (lf 14027202705) (lf 417827) (lf 123709622395033) (lf 3195139)) (node (lf 84122774184073) (lf 96111964126363120197550110) (lf 9371950412022486253726) (lf 3318163)) (node (lf 53328528744465) (lf 98530627489893313900199942) (lf 15906726059) (lf 138550008840236))) (node (node (node (lf 9740205143286557491204) (lf 139652204838996) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1417261) (lf 14698602707) (lf 8255266875)) (node (lf 1677893651) (lf 34088551858214) (lf 9224371956933029675162) (lf 3162383)) (node (lf 3959644179) (lf 35738356162593) (lf 141302345441489) (lf 548871)) (node (lf 6644080675) (lf 8560262142083443769480) (lf 8389500973) (lf 12482797626))) (node (node (lf 112159850864772) (lf 4228243499) (lf 121510330785941) (lf 17249050875)) (node (lf 116558232961156) (lf 279255615845777434) (lf 8389369941) (lf 3309861)) (node (lf 50579682525196) (lf 680003) (lf 1876069) (lf 15301640199)) (node (lf 15369281699) (lf 6241787981) (lf 1040495) (lf 116561118134336))))))
set_option maxRecDepth 524288 in
private def p2479494 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8ea1dcc383077111a631584690b1128c62e485a0945f1384509491585ea0bcc08e8914945b0b4c15d878c945708641794a29807603fa513c07302b128961a483470135288e31e869e91cb0adc47245c38c961a94351842d0b86183a510c35706b2026a50fc12102ad287606e888c8d4f01b406046a58d4e18cc3524a1b81ea26c250cc44d0939285e21b862292c301ac4b04a158bbe19f2509c6510cf128463ac809a941f03bc4e94a0d926e0b4a505c1010a2a129a504c5c504ad281e103859a940b114c28b84989407194434b4a018e8e1aec004471d8e8a1c724ffc10109391b4e3a286d293fb0ef41e5445f895212ac22f853c8833106403f49fb81ea274e4e982d293f3195c4fbc4f90cf11cbe39783e493eb0aec4f9c0ef05a527c615d82e293df18dc24548eb8a0e137a14bc2f705ea0a5c47549ed86c60c7c3f949eb89c226b24f4c0ef0275279e2eb867c93cb18cc17949e38aea15dc44349e189e211ba4efc62708dd277608381031129276e1c889a693b310dc1e849d78b92167a4eac2d513a718bc23749d182160b824e7c3bd0b51272e24b83ce8e1f0ab43878088938b06d42a7491d8cfe25fa445c66310aa1994416898310be222c48e86690fe618f44e5497f8cc625fc4e287a68dc31b8404449cd854e26ca4bfc66310aa1994416898310be222c48e86690fe618f44bf887113970eac4bdc97b092125fe331897f10120c4c3e0866913261fca4e3c3bd137b15bc2d2497f8cc6199433487f3105a215448e89bd1306217c445897e936f1cb4248497f857a1cb43c4882d0c7e18f43198491075a0d8c18e831f0fb60bcc17a89b712fd26f633186690fe625ec331898310be271c3d38665105a215448e888b034a26f443681bb101218f4248838b075621c418987c111b307dc46c49c987160f324e3c663138b19a44e1c7f313830af44dfc0e905a526f631e84bb0ad6102c24549bb8236036a4dcc1b3130926de10682170fb60b0c18f82de936b083416f4289851209624d9c1bb06cd26c6226846e935f10542cf49ad886e153a395c72b07c926ae0d983629353113423649a78ade16124d2c1210951268e07781c10269266e07a899a934315bc2ed8586933f0c7c1b1499d872223724cdc4f313330e4423a4997871611d24cac10105e9264e0fb8890932318ec2d6859a931f07bc16a498d824a0bda4c5c0ef08e1262607a889c930f048417a498381ea260a4c2c2a706cd260e3318669113a1fca4c0c143046125fe08c801c92fb085c179497b857a1cb606e82d28d8f0f94363872c92f30a440f4825c92ef0ea42ce49758c4a161a4b9c959040e08dc2cd859d082600cc1da48ad838e22b24b8c12105ed25be2ef888492db12041da495b8a0e256a4b5c0ef05b1135e26b816c92d3072c15b837692cf02241a089658dca1d0c38a49638bae19da4b0c207046d257e0cb80bb013525761d5848a92b7116c2484959840e0ec42ce4957834a0d8a4aac32b06c1254e2bc859892a303ec247472780d20e9c1ee46bd8d7a1c9c1f2494f8bfe147434c494d8ade161a4a5c7490d7d25263288676833b067426d853c928f113424d4945879a02941e5494385a618bc23849418ade169a49fc65d060124f6314869692770cd417049398c0a1a4a49bc6290cf124d62ff861a92670ae416b47298e520f92498c64b05e924be355892d8a621924351492b8cd219bc43948f5897a23d2494c6f107ca1b36366872e924f0af416b49258a3a1a5a491c35505e9248610c835105e1247e320848c923b199433383f892370d341a7809a923308e40f1823a922f0d0c17a49158432026a489c1ff046d24462f8859a921f104c208868c91eb12fc25b88f510b12436331868c921719bc18549098ca2179433b490789fe241632b86789207189c33c49018c6a166a47fc3a50b3923f610b82c905ed23ee10b823091f30d2c32586a091ef00741c1838507b923d646e886091e70aec16a48e9843223a41a388f18c720be2477c21705920bc2476c28d11d7065404d48e9868e0bc2473c2b1043208e2472c2b10135238e11d823903c6082a470c45b0919237e0e78150919f19042bd88cf091d2376226847091b713fc33e46f38e921bca46cc5db0b15235e2b78588846b08142d6823491ab12f407c815491a713cc23a481990320072468c7751082026a467c0f90039233622e80da8fc31f843ac801c91971aac40148c9900a073c43446e98e8e1ba2463c19d02d9231619a8696918718042fd88c181120f9437087490e5122fe32084790b3922f622c84a8917713cc45cc1bb0a9122de3348646916b06cc1b348b388b2129a458c459094522be07c845d091922b60e6809a9157113427f846e9153022402e86df0e8e1b3a373c0890d9a1b9a453c4f90a9122960f782d09147083411848a183ee0b4244fc38b08e1227615e82d2913707041b14899863e225e0dd8362912b002404486bf0e921b82449c2bd05761f8c1aa87ca8d870024360c6c30d81224615e82d0911f0aec168488d85760b4a445c5070a1e0fe2444c34b06aa0c52443c00907ca1b043a2872a8d97002436686ca910b195c33b488381ea0b4a387c6df0e8e1c3a1fac3f500392206085849c90ff084430085a690fb043c28f8329093618bc170487b886a13dc2a7487989ce145c2a44877874a122a43ac2a706c1) (q (ReplayFast.packedGroup 6 0xcc43644b2189fe284a58fc45108e12c760c1818d0a910606191836303020c0a58dc62b0b5115ce39585730d852c6619a86948c0f181c34a4b178f0e20ac4604b15837a0d9a589c5fd0d2924c61a589309623107c2118546961f0dfc1bd846c961b037444f4b0b8bf61692584c57b0b3d2c1e0da8134960b0ccc170458b9586162c2ec8728960717642e585830e5e1b2c22880e108e12c06428801b002200643d84aff8a2a1a5a406c84110192bf610685a695f707041b34af9867a0cec3704af7835e2bd60c5813495e706e42a74af1857a0c0a577c047008a04e2576c6ad0d6221b2465c8cb10112bae20f84250c412ba61ff83fd08e92b9e1c383890c8d2b9620f84230a992b8e237840508e12b8601686bf0e01134e227816109d62b6c2694adf95b6149a56ec37f06f611c256dc44f098e11ba56cc51d02292b5e226845115ab252c08a4ad3830a061c34b4ad1884a108c3494acf86fe0e043184abd8cba148455e4acd8cba0cdc565c6030d29162e561858b072e1ca2564c5d90e552b1e1928aac958b17fc3494ac38b9615c42c34ac1889e138c2374abf8bfa172c30e4abd86721a5a406c01110192aee30e831d0bf21a8254ec7fd15392ae60238045026d2ade196832f0d912ad632e832512492ace2de860e956303ac279846e955f19744924aad8cba29c2147c28f0c1d2aae1c88588955310e42188aa0954f13cc0dd854e954b15bc2d44a9180222a42551c42f0c452a8628c852111812a560088a94953f11442374a9d803600640088748953710d44604a998a2a0eec2524a978b6e1c2e004870b04892a5600c801b0e7d2a4e2e486229523006c00c87e0901b006c4064a8f8e7a149a11fc23f11292a361538622951716742cd841307692a2631e848c950f21a40f98a85903e211c3bd8894949b0a8c2e688c09477083451d82e291d7116c29788ea93770ad41578a4c92db0b1c12481fd042e07b431a82f705e604741a8809b00da0ad4118490b81f2046408b814f124201b404d48eb8ce6137a416c3c1094920a62bc8646904b0b1c1aa890a904303e44dd481d857e0b043614819882e104c24840c180c6030208bc2cf08ba045c0b280da902b19f433b84ed0a02194c395481385760b820b4c16907e5203600c87748fef0e0c24847c994021b0c37c872b0bc607ea00ec77d00391ec63c287b08f2b1d343ca47618eaa1d823a4c75d0e911dd63ba88188e8f1de43a347458f021d123a1c7890e851cfe3a8873e8e6f1da439b47718cce23aa3b2c03d12d90fe63b883f88e671dbc399471980861c621c2c05307090de63b18378878710a41e143c188520f0239ac7710e690efe210837d077d0fe63b283f88037006c1fc401180220fe200cc01907f10076410801c8f6320a400e47958f2a00723b0c7c900391d263fb801c8e8f207400e4745904a00723a1c82d00391cfe3d8801c8e6f203400e4735902a0072399c81300391c663b0801c87e70fcc00e4385870a00721bcc37900390e1e1c3801c87d30fa400e4383870600721c4c38900391c5e38c87168e271c6438947078e321c1a378c7190de11b5e38c86d680131cfc00446d58e7e1b52362c7430d891c0e3a287028dfb1d1437e46ed8e8a1bb2391c7450e451ca63a487288d7f1d2435f46db8e921b6a044c74701111b8e3a3873688af1cd422b46df8e66115a044c6df01111b26371808880131b2400446c58d8a00224eec04713b925ce008897293c70e044f148cf8712233a454c045115123ae22d88ea92db0e0c4b64727897a1c9a490c2c7124124ee161893a842701241094111808e044222bc37f08ad0e761bd839c8a57108c29545278846149a294c4230a510e7e1bd839e87370dec1cd405d808a017202fc04500bd016e022805a877f012c1df443f883e10fa08ac0470229044e023811294f70d5453d495f8856257a1dac383076901d60268074888f109c2234449884e1122222c427088904ae027812a825b013c0964129809e04a2307c42d0c1d086e028821a8a7b10ac29e4463870e118a1d9c38307650ede1c183b68c1b10b43064611885a184229fc42b0a7d14ee215853a87870e141e143c1870a0f02504c29514110676215819c94e710ac2138a729507110c04d4a818bfe250253fc34b0d5e0dda372c6e5011129f6089894b8012252c3754a7b8c9619bc354496592ca0cfa53cc6350b3d29de077889c8d7f1afc0044a7580c608c2539c563109129c62ff869494df14543544a6d8cae0c0a535c2bb05bd29a62a086b291db02ec4764a6789e219e2532c57b03d9298e09282f494c303bc52fc4ff1419297644e87dc8d7700240fd86bb0e8e1be252ac4ff14a91c36080820d05c51b3612581ec8d83002436086f487cb09141f286cd0e19296e033815694b3145425141278c9a049c17a4a578c7e1a8a2e1c5c30d46086431f82f294ab03d45064a53803e1b0a528c12109492936508809b058e2932508c7e71421293e320863d0b8d19ee328867a949b013c02882f0949703bc4ea4a4981ea2232523c06d029d29161a286a49487149429188c088d311a42364a418a8e0f1c24c4a3f83de223a51ec5ad0b4126a621584270ad112ae1c589a8894b129431b84aa8df71d2437d4a3b8202054a51cc6bd0e3525964b280888dcb1d0c3724a378a3a280a51ac7ed0fe614743f54a338406) (ReplayFast.packedGroup 6 0x1cac1e0817f0fd62fc6090864d096622f25f7c0090fba2fac3f882bb17db22b416846c18d82058a5f5ca410fda13e43ab87df0fca19f433c89370caa17442f282d117d328340f981f901c61f225f3c4f9172f03a45064a418eae1f7c3f28a410fe22f940f981f9172e0b4c07186c3102a178c2e8872b175713b45d54b978c5224dc40e8b9697cb0b6416880e301e218a415f89370d862e5e33b84ed0a022e5a5a8c1f70bca0b44541c6290ced29065418a410f1d2a0e00487dd0d620c4c3d581f705a20b6431680dd01ea161c3f485c90976142c544868c948300243ee80e905b222b60fb86dd86261eaa28bc4e70a32151a0bfc51714810216500871b0735002604287e902661fb407a8009078a15bc3ab87df0fca0b6416981f303f20ae415d82c1103a2d443e186bf0da227ec27084ff0fe205fc3c781b302760d9c051805c82ff0c743f387590eae1f9425f8af7156e1fcc32586ab122a023c0e68a82826713cc4fd408582fe07dc3d581f903e607bc00483c50ade1d5c3ef87e50dba1fb45a888ad0f1e03a40d982d306ce0b0440e8be30d7e1bd4368808500ba2e640c5813296a32f941b048ad80e612e43f38759063a2f9c3e18b5104620abc4dd88ad16512d463f387590432085c4568b5102b12f9e3ab87df0fca0aec194832705a6038c36186c915ef06dc5b646dd82fe07e40f981ef001215bc3ab87df0fca06ec1b1836715ee1b743c74be181f61f8236ec07303760d9c14e836304f21d5c3ef87e505561b74118820d0b4e17fc30b8967031e153236ec1bb06ce0d8c13c82bb16821b743644af784f206ec0748af70276028c5cc4bdd8146259a594c11d02ad064e0ac819302a905fe00483c50ade1d5c3ef82d105b20afc16080f114021c6c23285890b0e101c1cd4009965200243f1856f0eae1f7c16882d90b120afc16080dd01ea03a4078838b071e1b0c3f4878f0eae1f7c3f2817f0fda06ec1b18b2f09ce2d36561872a965f09e42a785490156063c3644b29801215bc4d987ed05a20b642c480dd01ea03a41c587e90f1e05fe25d849309c2142c49b87f080131f8c2b7875903e607e41e08be10fd200244d987ed0eae1f7c3f2836706c206a40d981b70f1e12ec0bf87c3165e1fac1de85a50b520a1c10987030d9105fe15d817f0dbb0b4c07186c282ff0d9c1b081a9036e0c9c364400997c21fa40fc81f30ade1d5c3ef87e502fe037407180e900121afc3c787050dba02ac05183d1079e0e2c1de87eb17ba12cc24746dd8ade2f8c5f087e903f207cc3ab87df0fca1b840d48be5065e063c19487f316de084c3f685a916522d320bfcbe303f207cc0fb82d305760b0440e80090d7e1b7437a87050426169c5f3838f010a1b8403c81a90bf605e40bf84cb0e55021604281b7013e05e40bf84cb02c52f9e30a8584894719242514be586c606a40db8be30d921b0c40e8bd897c709ec13b85a697c303d45efc39112852f7622584590fd203d41c8847097b701cc11d4bd583e607e440e8bd497b3038c1694bd783e61b0a5eac2d317a7038c35f4bd1814602943114bcf804a0e7a5cfcb9f0ced2f3608683bd0d86077c2d44bcb814a02842a64bc9963612625e3c2bb137d2f1631685a6978707641684bc18ca6175433b4bbf8e5607643614bbd834a0dda5ddc5d71291240e278890313c1293615585dd14992ee61de849e976f1ce42944bb589ca13d43944b9d85a62e7433c4bb385c616a408083bb09512ec608583bd093a18bc1714baf8c6e123a5d6c4e51757195433c4ba989ea2e9e2ee867c974b19e433b840909ca1caa5d1c1c306cd2e8628f851711812e7e3128584973b0374270848c97370b6416880ed10392e6637086c90d7e207406f82d294af064c0cb8a56972f17443954b95817a0f625c9c0dd02b12e460f782d8971f148c5624b8d865a0cbc4604b898b9a2e225c5c2a3149a23045c4c6530ced180e3018b878bfa23025c2c02f007608da5c1c43716ed2e0621b8934914f06d44534b7f841a16aa5bec6010c412dee062811096f3040450c4b77877a0f3a34dc121134a1294322869b05e926f62ff89bc938f17fc4e34b7581ba12325b9c51d0a3e259a52bca5705e904a6068812896e329c431285a488bf1294254845f0c8a068c0934b6f886e15325b6c2ab06cd2d9632c8b6496d7113424c4365865a0a8c1b24ac98b962b225b4c45909152d9e2ff8a710d3219645504b658cb623025b1c29d04612d8631585a496bf03ec247803302a92d76283848c96b7196c3494b59874e254254dc43d15352d5e31a86330b32166c487803f07692d562ed87aa96a707dc16c4b5181f603e43f04b4f876200ec2d04b4d877a1faa5a3c7e70a0e2d1a100c20104120fd25a5c7e70bd217bc5484b498c8a12325a3c50f15212d1625e848e804f13440be817b004e01e25a1c16d06152d061948b3f83620d8a148c0dd034a05620f4c29103d12cf60fc82d483d307a412b4b3b85760cac17046138c260f2a48bc2c7122d2ce61df87230e55282e09a8a0b0a912cde0c98128966b1234599c03d076d2a0e2b2856b0a6a2a0a598c45308aa221a597c64d024222f2596c25303d92cae16482cb07050416084810511292c9e1d28b270b392ca632484bb0a6222c2593c641091d2c9628e8692871b11d4560838d1181230e311861d087a10d44614b238666))) (q (ReplayFast.packedGroup 6 0x10741558a4d0dc2132437d86310aee07ea64bc1770fce0af432b818110221db420e830306c2132c5264c9582ee1f9c5e9c65712c5086e0bb87e7158e21520bbc17710aa2f4c197832d10aa086c4a44c6b9876211210dc8550bba173410d865110221db420e8ac506ce19e42638a4c843721541ae88110eda10740d2821b1092070c46084e514252f4e0bb885515d7194453842359776213210dc8550cea109c21586b5145e159a0bbc42d085629ec3e78177054e1ed415182ab053a0aec408876d083a223c446802919260ca463586e10d921924422821b05c607645e9421b80521f3c408876d01320b74062810b15d61afc3cd883103ae07cc039821b046a2132649c02910221db420e8363102629ac06281831923076444a417786c20d9c1938329111a06dc5c488110eda10743738bab02ee2e9c3974c8f8bba140433e43e787e20fbc1f38a91085610b45e683450d5132362ef8676991710ac216831d066a318c42a4c75885210ac63a4c8983721532643c51d128d32160da8548953f2a7c16c4c83885610b4331864b0d5132063138ac498ff040424f4c6b88560f9c2168c6a98fb046417b4c7b8c9a261a63cc0ab118109d615e8abd11222274192865d060600a41b08363018e09d25d1c2a5174531c6214842b095e31c2636c29d18d931de0e186e698eb04842564c5d85863172639c42b085a31ca4d4c1cf135131ce1a586a498e319344584c6f85760cac16f4c6d863a0d82635c31d063e2f343544c69874a0f5a522c42b085a2912633c7b514822132632c34518c71ab43524bf98d5a2fe20cfc19f06a2026a52cc9bd158a0eec52c494b92962dea62fc5eb18bd318615d89d098bf17cc00d4c5d866a0b7a54fc0f110391f960778b3d0fca0b52070c0e1153d316e225846e98b30af418382d104c619da456c3911159315e12086c298ab1a5c143869298a7192429d4c35833e0bcc0f6829306b5309e5378b6e97ef2dbc5f9c51514f5242e009890a96630df45984a5786fe295a4b6c01512d90d663258358965b15f45964bcd8cde19ac3368a9097170aac5c54ba1883e2fca575c04717990e365fb838c91872bac4614b2f95ca2cba5c7c37b184d2aa62118aa896e7108c5b94603884a180a54dc41f15352ce62118ba0820b011c0824a438846290a269c66109a52a862118aa09663108c59c41238026048a042c37b01092c5e32d8b8e95af0dfc5984a57808e2b5a4b9c853162d0a5e60f829692c325844b9435986b2295a53ac2b514e930b631c8c34982716b46094c0f8b5a303a60dc64b1835269632689a4965b0b3459648eb8a0623aa410c461104123c632688f095db193461648cb95da232a54ac7b515292a463f38a90822f03e408b43c380a60f0a1e0c053078131461b083670642070c3644c3f90aa004461f4b0b889e114436587250e5e0efc5854c4f8c6a2a2a626c6610c6104b60c9812c98970e942474c49837626b2623c10b160d27b60dd89ec988b0ef4621c437079531062ef8c1c97630234036812d02ad0e561ca81f90b1101d65d8820d00e930fe42a801b00321d0a5f9c61917e530f6205844683330c2c0cc8b4298770ef45b0cb6109392fd615b8bf498730d0c16382f294eb080c53a4b398a3a146459c49618b5a258261bc5ad0b31254e1d285ad12a5227e2b6862b113e16723f2c1f30fc930d632282e90959049e5128127013501d605b8075046d0d46163821906a20bca57ecafd05e5018e15b8063047530ce2ff8a229863003c0178b8504760a2e145821a95ff2bfc2564c2f8ca21a52616c461024a12b2555c56f155530ae21c854c985315bc4e74c27871e0e544434c258a3a24943138498833f0bdc0cf82f2984700f41da4c218ca21a4a2ddc66f06aa1a82121c5fb048616ea604c3ed181129062ed8a4096c707bc5b14411891e123420883b6983f013c02882f6983b13e433e4c1b84320d5c1794c198c4a16a2519c2b500c628ca4bec2c912f9305e3208490982b1174068849096372c6c24e4c1380d60ea41ed4c1183e21b0a5f7c5df1291035e06b8bee95970cb45654c0f80d63036103823a981717244a44c0987ee144230fc5f90c3d301e40082a70f7130163ff82a70f6d300e18e894e98030b24165874897ff0cd45564bfd8bae25325fdc5210d2d048e1658a250246026a5fcc42d08561a7a091c12305e92fde1bf837b08e52fd6038823a97e72a6c30b85ba84eb070c1af830103b609d444a4bef833204aa5f6c0ed00ae04ea5f5c2c9070902de11980b7046d2d3607a80e90f39263632889f691e30b2c4c642f191e20bc2511c3bd0a3a16943128692935f10a4215842d0c92288c256441b883626ba581c6530ba219da520c1f7129922b6238862b0b091f962c18b03089e11c23acc2bb11411b7e27385190a911b7639586df0cb218c22b9c4370a8d15c62b8857282ff18f4248400997d61fc400487dd17da29043f6817f09ee139c3ab87df0fca1b7416c80f1103a2d3236ecbeb0fe2002445687dc8d8317fc2d3417f94821fb43ab87df02fe1e3c07481b5137e0b6409a817b0a920afc16081f9163a134436042f9856e0ac4512809b023a0be20bfc0090fba2fac3f8817f0db9174e08c88d482ff29043f68bef0f8627ec3f487590eae1f7c3f281f7129a235c16882d9080e174c31782bf058203c404286c3078a) (q (ReplayFast.packedGroup 6 0x31a6036815698cf072c0e2809a922f048448b4c65863a0d8a488c2051221318e00c879498bf054c0ac811f00da026a624cbd70d911576193855c97f3004400c801b0e891a7631f863d05ea1a742534beb983e1db43594913842e244a5b6c08f03a92d5e41483aa80c301840ac4b3380de026a58cc06714b605543cd803b04612a660808a98962b17a42cf4af38cd620a2557c50f13a129ce1aa82c705f5291610c809a944b143c2838c3e94430b2c5f549d18032004400d801c87570ec41d583f91397006400d83829377143c2f7890c935f15ec3234923858e248a4d4c42d130f034407e496d874e124a48dc66f058e191a48ac04f00a20bc2485c18b027121461c58850920f09e45cc48ed820223961068895863a0bc2440c5c9121921562878a9c90a31384249484d8706122a424c51516dd2116320847d0b3d2106440852a884f153c263852a833f11642134097812e067a418c09711c9204604b8c5e85f3025c17c4123812e048a093c097024d117e04b845e8023025c0084019812e00623fec09712151f9e04b89ba8f9f025c4b6401b812e006a3dac09714491e6e04b88ec8edb025c5104735812e246a359c09712290a5e04b82968137025c04d455d85460d82255c3ad092510b6245803d091910ae245848d121e2cca214c0b9017e08e2213c4b110ed1076080891687ff0e9424941dd8a920ffc2a6414d864a0d8a050c2c705ed026632e8b18812f025c3fe80a110a2077404c87e7029a142c42481bb083a0d9a0a6c1dd029a02643f380970ffa028442883110f6a0a9c1b381a5037606cc2138a72883b0a9c20e4427897a1e6a0a6c0990fce025c3fe81dd10620534050885106221ed41538367136606940d9884914e612ec3cd414d81422144270850b0299107618887b4829b31244244099883a0c7404b87fd0142214404c8325029a1f3a20ec1dd012e1ff4050885106c606940d981bb0f36212425d850b14e5077604b87fd0142214442081dd10ea1ed418889890fcd07760508851063a077442a8c8314921f3a0eec0a110a220443b6841d064a0cb419787e706221ed415380f506ce0b4c16c81b703ba0b040fa889487e327cc4b5862f03ba11c40168b9907df0aac58a43e78c9a0b1c4c3423583862db20a6cc8310a904a60ed82fe8133025c3fe889d11220c7c1b082ab0546324a04bc0a110a210ac2168129063a053442a8c6506961f9c3e782c3102629ac080820d012e220c420409786961f3c18e80a110a210b42158c650fce0b0c3318bf90c9221144e8879b0c6e18e431a83ef0132025c1f8823506262234447825902de03740f781ed01b61cd21bac43d15e508d603380fb06d6053a0a6c129063a05343e78343155a1f9a10dc0f508dd04a611a837510aa04a4050885104361934422842706261ac41f38c66884f17fc424851d164a189431385a70936083408082f087cf18d405088511352073c64b84bf09760ddc270868b16ae210411584ab0b3d0dd60508851085610b4631421b8f9e05360508851084e1f9c6458aac8253028442883e702521f3c0508851085210ac21682c3191605343cd89d105c2211408084ad0c7a1aa45568854829b028442881290f9e322c10d88130202223406e80f506ea210402a8073029a20c40a984bb096621245c18844829b01cc4188055020210a421581a5039e053442484a5086e2dbc4e5884486eb02844288c8b058610ac216814f02aa073c424888d05a203d40f78841046212cc1ba88450d4a2abc42a421b8252086a213c0a1061e214210dc20d0f9e0284428821b07cf0c3c3f3421b814221441618c8b05bd04a60508851190621542ff8129041a169c2d58625158a086c11ac79b0142214418789c10fcd086e05088511906215410d88450a3a0ef442488310d6212fc4d4421b885210ac0908c2d05e904a60508851190621542ff897d0852109c61c82f105e61f9c080864505961cd4094884d182620c44e0879b18ea31aa094c0a110a2290418987b4814304a442480a10ffa13e44fc87e70cfa177c18687b48253086c420812910aa02843fe86af046a1e6c25d89a8846b04a442a80a10ffa29143f38c730f9e0b0c215842d0d4a0c744e882e1108a04044d7421b8252215405087fd043604a442a80a10ffa1924422844d120e1f9c52286af109203d44f0421b920e0f9a094c21b01421ff43478675192a1acc09481cf0a8212ec64e41298252086e5908840825308d43478675192a1acc2148097085632646348831193e157410d884508b231c42528129091931a621484270b5a31a264fc68f0cea32543598c990a8232765178a7299331a3c33a8c950d6612bc25c8845043620c264acb211929325e213842b039e159a64ac841192a211422c865119321f3c15d8b9d192a21142578c96993332544228c71192f26344244c95843620c42ff8651084e10ac5928849097228bc2b0421b8bfe19441de8c3b0b5629c4080820d05ba0c7417887ce82ef19dc2ee830306c2060433c84cb1715028664a884d043605dc3f382bd0cae0d7433a842b085a19dc2e485dd0b9a177c3da82050302227416886790052325c18e831f06421f3c32586a90c7626442cf8831071632641b380a10d721a92050c8110eda107464e88c1015202841e84c9d89d2131c264884118e2211464dc3bd093132662ef88110eda) (ReplayFast.packedGroup 6 0xbd4624c31d112d309602780510122024c48a80a106b5308628e8bb9877a22e663f88b8944313cc2a3445f8242117a42ac50710a913760c5849a88c7137423148b7864a1fa20eec1dd10f22302034c64d0242117c5b6815500d20f020f5c669058e193409084590142307c57381eb116d01a60348a2096db1934090815502a602d414b4abd857e28e6203808491cb02ac2a648c38c8a28844d2409f813e202443688e510ce2af442f84bd107a252c42f84bd107a0ef45028101028e127c24e8b610a3e18bc31585a9041a229441e83bd10a620ac3c38231046e0a742d784371186310c2fd857f16ee101c51c8bce92970ef4415878705b604bc0dd8bd906c60c74178820d0b5218b4315857705a6126424e80f10a3e252a5b1c455018a127257fc1d90b512af604f86f4949b16b45208870946b07f411882af056a026a47aca410f812396259885f0deb04cc436454394862b120c8c19516da0d6a0bccc330e6d053610c8230813f0644401877b103e211c0a68101024221842a184bd10b2251c291852501ea2f6444e82d305b223d431482bf005a2b2c3618a850dea32640b18367013e05e22a1c861106e0ef42ff8b60829b1dec40f884705b60534430854301ba239425e88f510b211342378ae317b213ac16982d90c5218b415f802d1596288e36186bf0e561c0430282130b4d24a647787cf063a21d43dd48e58a86052c430877b103e0b6c41b84c1077a03ec07c88b9003a0e4c1c6821716c60d822a1c8610ef6207c4238543097a01cc42c814f089a069407a89fb06c623d416982d915c613ac18e802d0c5a2074178872b041a18142d3454390c21dec40f884705b620dc1de8bd91172148c292838d07260d8c1b081a5036e053c02a83cf079a0ff401689e30b522f8c0ec8a8487270c743488b7f05e10e365ec82d905a203c4314862d057e2b2c2d4821b8d7e1c04109414d8efa1dec423864d096612dc42c83c1106e053406e889d0fda24841f3835301360c7404e8aff08de11c4571839317b213ac1b1836105a6278c0d48be3057e2a120a6c64d11fa324c00e8067029e06940a687ed18ca0f9a0c8c191071a145428e88010c9a048425984b70ffe0f04256844b04350e360c8838d0202048440085430ffe12f45dc87f88a87251c400438d83220e3440085430ffe12f43fc83bd11731264313862b0d2e23942d44543993e20021c6c4b30ffe1d6c3fd84b70ff2150c18e83e70fba197455e83370d26181427980f518560e322a1c4b70782193457f821b89e6086a21cc1f50d8506460998191117210e40808121170e108c28c85210a3a21943bb881b0ca219dc5098543149a0d9a45cc4b7097a215c42e851d0ca22b1221cc191026632d42608439019b0b6c0978929170e011c49082db025e31246538b7b1552033437688b901ba0b4c314862f164a2b4424c8605077a2e9441d48b9984a0c7447789151172019c0a781a515ca15341b380ab156d24a65118ca7192a2dec4a48a130ca23084066840909ca2b443028928832304cc0c88101024204640a38a35097a215c601c51d1793320424d4a35946a2e1c211851d0eee06ec5ec89b3053a0d8c3488a53156e0a9418887b894a7206c3bb8a9f03de08c410682170b4e1d1c2bb8a52970f329c5548ca30936127c313845308421a5c3498acb03760cbc30283670a9a077463c4aa9906a06ec6158b7b06c60cb41d64a35944628d4211851d0eee206c13a4a2394461a5c19287e317721faa511c6270cba126c3f541918266064425b84bd10ae20fc3b98817127314740dd86df06ce0d8c2a681dd16f60cb40558b651272230249ecc0311dd064609981910873147428c8423196a1ddc40d883503762f641b1831d065a1a44178820d0b4e18b42ba82d3155203c42a784f713c506460998cb50982329c0c8889716f606ec36f8325065a2b942a681dd0fc61fac3ab8439170e288a0c8c9211892064406e80fb127a0c7447782f10e6e1d1c10683bd179124f649e82d29893329c00987fd022e069404d8ae5013a07741b1832f065a0eb46518cb6875b0774572877716ca1b9c36f86930c0a1cba0c8c2c705b604bc6538c25063a0cbc19688ef122a0bd431b88b9003e019c0a781a515ca15242a681dd09c212441c583b1075a31246518cb903aa065c0c8877106ce004405585b10dca1b9c39786ef08a6033424d4cb9813a32de5b28ac498931ddc41a886308722f6462488d691731fdc27088b8984b32b4490804d00ce01b404d835311de1cdc6128746996b12cc0dd814d06c632ce3f4831d07cd30961de8c2499630ef41e647f7870e1fda649c2cb1925291648a8a4505e132be2ff869895ff112c3138afe995b255c0a74cab931a2172654c2870b55329e1be837f1036147424c4ca58dde0442651c0470096127a650c13310ad2cce0268b32956b2ad43f74c9f89e6286a64ec0090fdd30ae0dc8c2a993306a40db86c897b30b045ec4b7b865e2cfa066cb7b022203341694c97808e012c50c8776953f2a7c1684c9590ca2ad43f84999913a1f82234c39108d22662649c461024a036c0ce8aec99171b4c02d4c83879a251402d4c7192d231c43514b5f824212cc5f88b5f070931d62878c6298e700f42ce4c638022006c631495187622542638c539013531ae0338073082114de33685370d5108261d882090b3d)))) (q (q (ReplayFast.packedGroup 6 0x233a4abc0cf101201a43ed8957063e1fcc193832910da0aec429882b0f0e0b4c5ec80f1111e133418887c092af225c43644cd83e2255a053c36106c629ac0538277192110460d48264880717fc5b840cf819e200c03487d505760cac447881318de0d841b182d3018a076413b81a9014e03c4542419190d2043e2bc8b14821b29243ea40cf8806064420180cf1002147451080690f8a1d6c3fa87fb0822043c2668335067a0cec3ee810d0ff22934225848f091a0e9427088050a8e15240548264949b01a43e282bb05a201cc24c83bb155229f2410c45b16b9133620180cf100201a43e284578a3a29ac49286990c4e168c24c441180d228743e2410f944212f420187f9021b100c03487c5019e200428e82bb0eb61fd43fd82d305a200a40868335067a0cec3ee8c2b17b21b8435f81f106221eb2086c0290a3a29ac409869903b2043408782850d7e30ac37040cf80d2100c3e282bb0e5a100c51084b308b201a43e28465091e1234283850f153a1994208807316b20e940aa8193100a046c0b680cf0e920c7419a87dd04a60b34185441194421164259848d0a1e100c2838a9d0cca01a427087c5092a0aec3ae875b0fea04bc1698bd901e20b4452681ef066a1f74597882108221d242f4857904a62cb42e382150c21033e24a875b0fea223c0fc81f303ee1eb418887dd0cba0aec2b7863110261a5c06784cd0d96115a410c4b3059e046c5af8820965f1164259895114fb201418881f70f592936535881303b22c7453e440380d2100c526898d0fb11bde3e98c330f951b6659a8b688807293403481bb06c60d9c0508311054e1ea2132c6e10d922f5454f417b8a9e2cbc0558a9f0dca022437b86d902c605ec0be80f10806099403c4a8d8bb610dc5464b87834a2dba553c06702a928865108133154d2d7e0ce882c963f039c1694aaf81ce2c7a553c7ff149b0cac44b4a23840607f43b04a2180d204cc3e849578d7e2e8c370494b903a07c416840d581f2035249ec51d0ae523964138651159d23561d485a08c0b17fc302411f823e129237ac507155d0f7e0d88c76807300e41db40cd814e2392050c32b064a1f0a04fc411007e123a034c0a11012027c37a886d03762354039806907860d9c14e80cd01ba03e407d82d90e8607bc47d40cd80e61e240aa8159032604640ea80bd07be0f6452683a70f8203343a1406980e619340908bf100d223f445b48d5837620f41e08bf110ce0ef41b1831d11aa037407c80fb05a61d0c31789ff11dd23560dd8363077a2f644d9882b0f0e252c080849d089618bc315848d05a60b442d484e101e207643618b2e909b2ed437046f58142217c05086f48c0b169c3128ac488bf10dc5534393886e2882148c21712fa15ec61a830903d9033610b8a34814302841c9886b1006027c4a48b2110b20a4403980cd02420f0c55485d710d10a463bd881f108e20dc1e0829117e221821c9c0a110061dec40f8847013e0b6c22f8859109a21841e18291106e01cc5548869158e29043f6838d86221eea066c07302aa235406e80fb019a0072148cbd905b60ef45dc838d0a460a4402a83cd079e0ff401689e30b4a16a43028bbe85232ee41de8393020212745b0862f0d220b4c148836287270e4c494c95702ad2136326812100d2116447e80f916bd117e5ec80f513f60b4c16c84fd09d618a4316862f057e2b2c238802d1445033644e89290fd9028605080cd0323263440340cd8142027c22f8191127a14744268073019a04045c3484d927a14740c8884d0202126c317862705a62c9406e8159034a0d9c30b854c909b05540ab80dd01f603e40d282d3112e0ae418e8549122a0bd447784e10c6e213249ec98d10c9117e04f864d024201a422f88fd078201cc0c888b791aa03ec1c24191826632aa050c191013e0284400851d17721fe463f8637193e1ffc5ac88b700e6235449e874898ff14745dc87f9193e1ffc45b807311fa055446a80d581f61d22050c09f0c9a01a422f83c10c9a048404f807302ae0284106845f0776035449ccaa5100906460c8864d1272064432688430eee206c0dd82750fd60d9c63cc311180d30960398aa9874a16b41ee4a0794821ee245cc04d02a922de0808bc8875b281c1da859883d70ef4419419183d60644612856f194e0eb428e88b9194622da1d6cca710861ddc5bd8275037626cc3f5836317c60b1c18e82f30d66083404e85a70d220eb249cc51d1172328c65388b7884224e20c8c121013e22dc0398157014208340f5845f07762a92050c0a103220bc2529ca410f6d22de0f58c25013e0f0422f8a531552225c192800883d7309404f88b703d60f0c632884b0efe208c49c886298cb01cc2d6891307be0f741d488f7165604640ab80bd052d07ae039809f024201a447e80d503d62ad6099885a83d7048422c88d516bd0356039812102ae309455a81910f36035460788d503d52ad6039812102ae0bd4178864511860864253895f181d03562d680730242055c163866907ce0a5c3cd80bd181e08ec1f080ff0b22035432348b7984a027c1e0845f14a62aa455a88b71552319432282cb0592225c4a883250fc12aa61638c6494a7210c3bb881b136606ec5ec829d04ea1fac1b18aa9058e0c7434886b305ea0274036811914a62ada45bcca118ca0b1c44b8133116d319628e8b870202) (q (ReplayFast.packedGroup 6 0x27fc17b4bb585922ed256cc5ed15b10a4e14982550d421a9404a8c528d2f22443ee442381d20b6219cc64b0845062619c830303121a5a60bc3db085e1882133c2670c412e462838c74809717ec025433797560d841b181a917150c2660b859e85270c24149825485030cdc18082810d292bee06e8b90914f1a4c34c827916c9210610b8a348c4f070427c8a1315f609e457789f9175619f433c88a70a9e2b9420086270ca6063c05588c10dca259c1be873d108133764b787b0825b04b40aa48b9809e22e266dc04d00ce1fda2acc6a90ab21a8266cc6790cae1eac3f785e50cf9335e46b87ee99ab16443234cd1831a204a665c1cd18ce01a2485c185121532a61ae86b897370a0c654498b931607d45cd437f86fa0dfc24e4cbf8c9619bc65f88249993095c4124cb9863a21d25eec63f0d510b3e27c89ac81a70b3c0694a638596298a5ebc1db0d852e961018cca96d703a462349f586fa0dec621880a93471cac32a8ba49317207416980df1295260e0ec86ba89df07e45eb44e38c9608641ab82fa858b13bc271846b05892046408859e925f18a44b1484f8f3602d411c43f183660fc22e0c88d0fa9160e27789a28a530aec15e87c287e30fc41b144dd831a14a2211c35505e50fc6077836507e2214c3c382d3057606cc2c143f183660fc44fa85c10b0610842118b6a87e306cc1f888430eee27d42c143f187e227d45778ae50b050fc626e82db063a0d941f88983125e211c3bd858381de0d944c544dd863a0d941f88983125e27d43ea43f181de29841f8889d19910fc666882db07e203bc22684dd03662984427878306ca0b4c45a82bd04f2160a1f8c2db14c2213c3c180ef06ca0fc443581c113170b4c1b382bd04f22bd42c1cbdd13d10fc653088650c960b6c413884f0f0603bc18e85310d520b4c2fc862f057e0b044c58ae312d62bd401683f10d7e280413c8cb90dd61c6c2c18115073a04dc1e4862099a722343ec4cd194c227d43ec4ccf8fda0c7c3ea4a6f8c4215342fc8a6e999b171414a860e98630fe400c8c30999701ec1384cc98cc619bc3f84cc7965a1d0a2e0c495192d13760c784dc81b317142e0882501b2246a57ac18515e933162c488869987138433c48c789b6231a660c5f914f52e9e27d8ba6997f28243504cbd8c9625f265dc5c503d132e6143861c974f179c33e4b2f89f62e9a2c4c655165d0b162b8858884830b14120893e996f08540f64cb5929632ae07b81f505b1252e4a586c2992b0d9464a885b102e1dcc41f8410994b03d416c4ca18026002c3ca4c9586ca216c40b8773107e0cb41978af704c9324e2e48c3698df18f4332866718dd32460f886cb0bab179c2ea872e8ce319c4414444f89d2113c237404b8aea1692022c04b008a0f3a5dac1ed04922ed224cc4c708a6126201cc039076e104c13848cf874a16b447f88cf164d25b607d896c99030ec407d849298ff17fc2d24c77807e0e0a638c6c5194919ce31e86710ce631be1d5848a80c303ec0304c5986221e3a61ac04b009216a2231c86502421e921b2c6c103660d8c36080eb15ba06cc5778365065e0fc4169862915a1036606c84629863004400d8ae6899b07d42664b0b889a2c2a148c1ff0521307e32b8c58812f0b1c04b42438b9e090a5f5c64b17d5245e326891682f709e40bd41dd95ca0772148c2c905212f563248c70976b0b2461a4571870215c258cc00b1631025e60f80968487197c1214b59840e30c234dc64d0d3528d600a8a348d3b192c34e4b15897a2d6248dc64b1235291e0e58a4694e7193458a46f58a161bd229bc6490a6d248e3258a72882b192c4914039882a00e2360c6c117692da6036823092e30b0416946c196d21b0457b80f505a60cac19287c30ea61f1c3e68ab7153e20740fa83110f511b06192831d12e22bdc07a82d30c522b4415f832d06562adc381821301ea0b4c31686c0887f18743108401087d2efe0db836696d32c8457089ab109e209c3c1832d065e0fc607783f095c32c845704b3b96760d8c4468b69111d2b865708bb58bfe1a54314888295c31e944138783063a0c9419587f10fb20f9c43285ff065a0cac07a844d05a60b6431682bf0582169c1098ae108e129363288a4c92e31d2c64b83e70ead06f63268970835b06b40de441186c20d8c15582a308212e8e381821296f717bc54a4b718e82149a5b4c183014d13f6036815888db13f41cb846c96bf12d45284b5d86fa0e042d24b35889a326a597c4e90cf12c7e5dc83bd0d2216aa069c0d3061506f60de86e0819b1a3c1ae846501992c562308125094d29f614185a6819b03343ff880309e629f256cc5f5153929f60348a0f0f21295e1068a80949b1a541b08615129128c644687d087371c741cd49a3872e11d24abc2c1163d033603480cd0f42211c40f877b10b203bc16982d90c5e262c016881d03660d8c1b3813b01462ada066c06912ae268c5bd81330f3a20fc0e0889b06ce0cb406680e905a604ec15f81398146008c5cc40cd8656070416882d917360afc16080ed156e1afc05180cd0dd62b6409c4a2183e6295a4d1c37f06f6205c4c5879292af011c3b989a30e95033e0f78a3080d3033c40480690fb621b44ab887309f221b415d885310561e1c1698b41111e241433c80a70caa0c9c0dd8bd902f60d9a053c0291026031405348cf81f6) (ReplayFast.packedGroup 6 0x2c1fc83ed00fe01443a882bb05a603a43a6804d009e037402980930122292446884bb02a206941b3829d05a207bc2e285bd04e2113a1fcc053033a014415d87510016004c00a82d301ba1dbc021876316761d0c04580930122292446880e90e9a12ec026804f02a206941b1831d02f623ac33783f90a12124c24683ab0c8a18dc3c0830b0ab2179450483110f091d463ae805300a20aec16980dd01260244045804d009e03d407488d10e9a12ec46f419d80a200540058013033a29243ba44d7814e204c266c18306c506760058013002a1f8402882bb00a6013400a800b009e004c4e0874d05a612ec06e8151034a073c4cf874882f70244009819c80a70054009800b00a61dd4524805080a7014415d82d305a200a406e84cd0f0a05ec02984d709661de425e8769002a002c009801d009a1d8c3b78043009e2f64189875103e21b2c0a781a510f221ec1de804b0e5d133602882bb05a2014c26b84b30ef212f43b480150016004c00e84f90cf2189426685b983b2273a266c05105760b44169802917562f6427c867d099a19e432987630ede010c3e444cd8ec61dbc0218c9082f7014402984d709661de400a800b002600743a4887d099a1e1402187630ede014415d82d305a233ac43e80a7037626cc43c84f902f51336048808b0126010c3b1876f00a20aec16982d119d62844053832706221d445ec84cc82f72f640bd44d780a20aec57044a980560f321f2c0dd188d02964fc87e080a7029400a83e51942002c009801d00a6013c2548779094a145464244a9802a0f9465080510016004c5b5801c835f03b459e419d82da135c47040a5802a002c009801d07ca3284052877901d206ba052c0150016004c00e80a509e61dd2052c053009e129428a80510126024404588bd0c921e2429e819d014a0fdc5088c2b0c6618e40288093002a0c74195875d06160c3412b41af988e0142083c107035e04d2227c9850ea10f9602882bb05a6037445c41e1877a2512028c75503c2013c02882f1063a24a43258aad0f1107863aa80150016004c1f281e10e860d2c48a41e1925219741f282bd03c21d542278051009e0bc41b6804f00a20bc417b863f00a6013400a800b137e1d345f887790952053c0ab84850d1a0c4c1b482390462165410544a9863a00540058013039e249400e444f92520af400a80130016220c3ba43e5802a004c0058a670e910786494878514ce1d74501875500a2013c178831d06961e243bc804d002a002c027801316be31b40a7815701ba28dc3be84bb0eea1134227846f09f60af432b87630ede12a4180828103c216e4493867704c60f92636c0150016004c0e78cee96bf0af4570c015137e3282533c0510eaa013c494804d112207bc1188c6d05e1280e49487850cae1d5402980150016004c657877514061d241f8874d15c21d0c533877d0a622d7a501c75500a6014402782f705e2191418e834b095a1e2428a8a02995f1d5402980150016013c00988bd17e212bc6508be7003924a63aa804f00a2024404580931422248c657831d068624a2677ca37003924a63c480150026002c3a4892900d233c2494c01519de24a4678c9ab194124a6026804f097624a2677c0150016004c676c3650ee932be48a87549857192465787889607088c178490792ae241a2f2cb031756223444780f101c617940f98501110d12ae07d84aa88732f6464c8439153d031e15e889d11220c9432e8875018d309603981210dc623a46334c0d8c96198c1a586ad0d45031632e80c495870b4432e80c6927b120c2448158918b13c44f348a78d9223144604517886e145c49e851d09ee153461581ab0c06229c310451f837626cc11a8b6f0546147c1324a838bae307250fc39f005600b416b42cf83760b3a426c32306422134482435f85460d7c4d68b6f09ca063c46048fb83fe23ea0a2cc67028a23a24e2c4bd1849250e07b8943005a0b62483c94b0e1523162778ac28dc712dc50f4607897a233a1fec5df15060b4a1e4c06718190e7622c84b309190cee15e830681d70b4c15f82d9038204d409d836306ce062c0518023120d029632e88c4811313cc075813b026a234c56089df0a9227141e480a5020e00941fe839d0e361b8c04486bd0a560cec30349c589e62712408c45b09022042313c627112d2da6164821716d22faa675c31f1682029a670c7350c160a6a662c48b1612043c22d8ce097d3223c0f881f50d7e0d841b3855d030a1b82408c64108ba20441c34177857a195c0bb4139836603a44d582d306ce0cbc19682bf05b204e409d4b3b86562cea5d3c5d70b0925c606f8970952f255c662446788ce18c246ac4c90c61179633e85e50cf2194c5d58be8916f01cc259864d02422fc447e88b702a91c2e5e08ba70b121caa2dbc5ad11a912a615e865d0c61018e103806285bf118408d84a8847f1974181893f02ba057c11f411385c60b7c0c58112818f0a04014893f06061a542db81db018e1c2a062c28100520cd449d8c5d127e1a5406281d9152d33a600d82150c16094414d4ce78aba323c6728329066d33965c48bab191e23045c58bbe966f04f40688b3699c714a416849cb874e0e844e54959919e16b4612895903fe0e12670c5ef18a5337e2de8c5295b32b643d64c758c5a0b4a629c3f90036004400c8383070e122a4ffc6450896))) (q (q (ReplayFast.packedGroup 6 0x1eec09e838b02960eac11f414b827a1eec0c8814b0fa906461c581910cca090423e848304d20f0c4308579138a254441b82938996191c325889e84830e2c11fc8d910d1064613481910b9217a44d3886883232184332868d11961ed441b8a410321052e33287bb100608fc0a5868d061e232c5ff87ec82971eec11f8241100604f415d87bb047e052c241848907161dec40f82d301e2038c45082d110d207bc0f885790b361b0c3448837057619943dd877b108e0c3c3f68bff10da0a4c08082e105c62c8c154843b0c42168c4a2429392d20fb40a981550b8a0dc4113860b19d20a4c3ae414b8906122418e82e102020dac0a9413d900604f40a5419192a621a209ec7bb0dea135c09e81910fa90b9e2f48952847f17a411f42418dea254c11fc75910d104f609e8485028a08fc23d808b023a2c0c0a7423f890a11dc37a877b103e211c18e834b0686093443687ed013a291c15e82ed02320b9c323857d003a007c120823e827b11dc37a848f01f203ec00e857d0592191c09e8347049a0bb42e28c68827b23bc08e813d011611ee344837688ef191431b847708fe11ec0ac806d0957093404d447b8c6e19142e281cb068e026a0a5c8030f76052c4e881910faa0524320845d08f612f439a889488f7052422e8637088a11ec24980fb003a12ac09e88fc88f71164222883708ba18dc23d81450956218403388b88957020c00e8769049a25f20a4c48b092212f40a480f901f605042228083003a23bc3b4824c83230aec44788a103de06420a5c8030f76052c320845d08b217041f484ab01f6019c25e8837117a1f5444781ef03ee010420d8868917b21840a288b9829e047429d8c0d113f1ed443645c18b8222565208868815f085c4be82f9068e093448c85c5015e02e4353484f8b8a055a0a5c7bb0916124425e814101f2052c07d83e90b8221a42d781f711c6223c04587d5069223ba2e0c5ef03fe2c2226bc63d0cca19a437a897b0fd90e360668803062621aa134c8b707822fc20bac64b0b7504a62b781b704ca0c845f18360819b02644358269019a06a40db83670fda0a9c1c640cd86ba033418887bb054e05d41b3806903661e82066caf70fda0af444e8ac71122033401480e309ae25fc094864b063a0c843508a8504ff17e40ec81df0b4d09a61ae86b702ea1eec57b868906221fb415e889d1122270406e802901c607bc3d0839d10c206dc0948321150e2a1430381d903be273c41b4129836e00a457b836106c60a8c0b88129150906de19181a906c505d652082a710ea21a41b3817503de07d40f881850ef6207c42381b3036e1e84303827f04d2227419080e3150909fe153888d01c62fa2134c7ed106e0c74347877b108e1f544b383e70c0210544308101187505d60c2877b103e211c16c82d1057e0b0407881b702ea1afc370827f04d104361538abb10e903361ae806901d21e8204cc86b10b202640868803019a21b4427889505a6170415e864b0fda0d4455985ba912b200c42c80cd10da243427089fb10b1213e07a8858821b043442c80ef10d61fde1698789857a1e22086c09910b221ac3d0810d01160ac442787d50692047417888950fee21b244ac66311f2183c5598c091219213e5248858821b2164086830f0fda0af442c80f5109e0ddc18e834b155a21b2427c5c511d208640a1898f04611e6e1268376899b17a4486409990d61334401885901321e8453b8788813321ac2668803119617fc3cd87d501321e22418c31d105b0404409479b899a200c43588cb10b21e6c43087b5106e01cc3fb836f047216b44348a4106261eea1b7c36f0116204608e82f08fef1e6c43087b5106e17fc1068a810b4e21a42d680f50f9318b416b81ef113d1ed62ff83bd16fe004a3cdc917001604843f683c10cba2ab4562831d0a2a31ec61682f08f130c3c3f644cd899a21aa26bc77b103e211c3ea8ccf09ad1e1608e8090899b2164066877b108e13343dd8781854e0d9c43a818501ea29240db889d05a6259c3bec62d0ef3180453e44cd90b203d444e83110fd9029e26680a68edf33345598ba48edb0b341278cb68ed30adc353476390260404523400b801630920a2c00b0289181e00586068ec3002c408475d801633823aac00b19951d4600589ca8e9b002c63b473580162562399c00b109d1c6600588ce8d67002c63245e580161fda2e2c00b18cd15660058c5e8a43002c5ea42f980160be2093c00b024d132e0058b2a8403002c100444f80162b9a0b4c00b02d10e0e00583828713002c1c443f380160fca1fcc00b11ed0fd600583f4870f002c1c343e980160fa21bcc00b1059093600587b4833b002c3cd417b80161db20a8c00b0e69026e00586b28127002c4af40918016026a045c00b106101fe447888d102a07d4071894a80a7195c33b8905183e132c2ea4051808e2b52027c52115a61522026c0e9160d010e005835d002a1e54347806907d20fcc1fa804319d900561ae80148087150425d86f518a50056074899900161d24074838707121ccc38c837902721d0c48d888d0ec1004e1de85ff1876040444a840280171d441ae819d00a20aec02980930122022c02687630ede010c00a800b009e004c1698b3b14920374074874311a21d3433784bb02a206941b1831d02f60fe403f85590c7218dc185848d049a142c18d407f8116) (ReplayFast.packedGroup 6 0x158c340823d06011a06319863f09550c0607a87d0847b24ec19a8c5d02020c0c180820d02b608f40f680db07d1186607a87e88293186431d888b0cce1994334864f0c662a742f7859f13220ebc3fc814914e20c743da897d1002298c1f446198b82222c3348365158e1fa20a4c7dd02921f12305c50f0921010e54e80190036004402145c18c32182c3328667075618f431d85990d02124406e85c08c33199433383ab0c76186434185988c33199433383ab0c761864341859e8c33081c0ff82210d0a04bc30c46858cca19a43428b4713822e42342c6650cce0eac31e8afb0921186633286670756222c33486330c7a18fc34284910c3203f43c780d117fe0bdc3c646198cca199c1d5888b0c7a31bc2488485096603e461987468c1718ec33286670756182c2cf81ef0cd216b444887e28c17199433383ab0c7a17bc34080190036004463784910e6e12f407e45c18cce19a444e8b4a89530084254454588860f62268c78b07e21eb2079c151037206ac2a285bb0dce1b243a0852b099e2b04268830701e6039462b45bb8c020a8431045a382a21cec39c87230e520efc02544f189e233622cdc44303a200722c3c1cf02a5136626a84d9091515ae22c86d88ad3154c05e85508acf13945284089836a02221b5c5d706d50a0632e8280831319740c4421b8092086a2b2c355197d158e0e587688ac3023c3aa4541897a25b2260c5410981074e2a081d283ab15040ea45138a82144a288c5410a21130e2a084c28abf150435b455b8a821ae2224c541089111162a084448a7b150429e453b8a8214ea00ec5690039155e2b1801c8aab159c00e45538aca00722a8c561003914d62b5801c839b073400e41d183a200720e3c1c7003907260e4801c8a5b14b400e45058a0a0072281c5030039073e0e7801c895f12bc00e44b5896a007225fc4bf003914ce2ad801c8a63157c00e444388860072297c55100391436299801c8a17155c00e45098a6a007227ec52f00391396298801c89af154c00e44c58a12007225dc50d00391106220801c8973155400e448589760072212c50b00391086355801c883f1abc00e43e38d6200721afc4b90039054640783e30ed6108420f835f0ade15dc212882f07960f3c0128151073e1c6c5ec8a0088ff11644db4425884a20fc0a8c151003a13cc588442586be15bc425856d084a107c1d28c930c35064625e819082a30d7c2b785770c5a109420f81510ff61884153880f0ed60b44169802903f61be40718a0082a30d7c3168151137e1e6223bc88d05a200a40fd415188fe1f340e7847710a61abc1af856f109618b40a880950a6a0d3c3528377051e2acc33586a3125a210c452841f14f224041c585ad13fa20ba0a8c485106211dc429835f0c5a12140a8872d148d1216045837688ff073c23b885314fe0d2c32586af0b8614d4045447786be1894568435f884210942d241c183820d9c1af867d086318642a7435f846a139427a81c115ca2bbc1b3889b01d6268c1af8b8b01da1b4c02e890a871b153c2a480ab16710dc621884f50a9d05de4b8804d138203a40da82d302760b644468629057e008c0bb80510a3a24945e58c5512c905de57a8bfa821b0ad415780908133171410c898111d101a62b7804b154a169439582851745007604c801d0fda195c086825f108e207c33b85d70bba173433c8bab0e561bf432b8891113a03c40b9838d03f5007600e8803061a043200ec35d06e21e84034809902ee0bf40868675108e207c3bd86b919ce1f5416383550c9610543e78351030204745f585bb003a1f9c3b740a78576223c16980a705c1060608c841482ef02643f68657108e207c3bd82bd02ee06041908ce484e325e4138439b859631f21c6c1db06750dc604c81b301d21dec40f8847026a28341b38363175614040c58b8a86d719dc31285850b0e19f46478815005a13fc1cd42938b5a25da0f0c1cb09f9052619a8a70821b1eec086886d17de0262086c1e102921f543dd829306d604340058802821b0d7404c86750d7204321b5c29302921f5432581e10f7602641e1836b16a21acc434436b8132211c40f877b097a21644a18906852707840a487d50f760dac41b809906e2200c2ef8293110a0ef43f6891710c10dc604c867519510dae0a487d503c21eec086c0990bbe192c33b864f0cae1fb41638355021a2fac4b488028527026433b88850c4a1fb414985a885db0ef460c4293841a08fe163833883c31e8404c87bb108e207c3bd85df131620520c8c3a500e61c644e281ff040e0f0c1fc845901f2123a0a4c7bb0132177c423881f0ef601fa09ec3a5164e22fc24840cd8c82167a04cc86b013203341c6813d0a0e199c3dd880302921a3418788cb0fda0af432e82d301ba03a407880e31042256c3d08acd03122244259838b097a07c4430883703c22a120a4c803047e05240c887d484831cb4410419190060fdc3dd83eb0bee064411f8241106e141c262877b103e211c16881f503e2223406e895b073a0e2c43083bd00960f2c5b18433110d09065e387a082930fac1fb85f70322116c283866702920b4c06e882112b6130c1d8858f0c9a132c3234149906e052413483b10b1e0a4c430423f8f12200a0c8c3a512b603743fb413d819a21ac09e87a101d21fdc401413d871a0334435813d0131052e14e8376827b)) (q (ReplayFast.packedGroup 6 0x1aa428a8903072620ea052c59d058e148405285af14d20c4c47b8a8111d5029616382c90a420b2c0528907062616bc47b84bd1502216a483c85d01f61ec22cec4bf0b5d029605280fb131a217a290c41f0d5a16bc00584bd09561fa44fc885c895703744818c9f10c90be646d82c9058e0b2c31f86390c86022c17c81c5069204741128b29029e12ac476859d0a4123b601e84ca8a430acc29080fb0e7e29043a2452181fe00f4158808b05660a74476885b0a42107c35684f110dd23b652087b711da148629086a30d420f0c28485f9182e1302476c41f0d5a23143df44ab8116071446d811d029e037431c82f9044a0acc32184ab003e00f42ce88ed11ef23d443848ed8c720be410682b3053a2a0416387ef0f7a19743bf88230bfe0ae416b81f10c3a17842e7826302be0cea475c00b097e327c43144ab8c720be4112820d056e0b241658643099612ac2ce88df8bfe25043a248db8c72236c11182f891b701b4126809906ee0b2c1648067058e1f8446d8743083e1ab44fc87b091b70b2c03982c900ce1cdc036824d0782191431c87b50e8e048417884ad041a145430248d1924e1fca467c69512ea19745aa48c190de1fbc4b787bc917f08c404c806d0f3502e62498c3d0172056245ecaf5060104f62d6813c8613081c1d88308880f101c20083ca91732f040fa876a916f28ec454c1cd114f071c04848a58c6e085c1de89fe8e3322dc1e189c4880b1c640fc81f308090e1e22e8386913f224441881f10d861cac152c2a5053e1a0a30cc67d0c32138427c86c3090a075c24688af19020e1a202c5d70809226e08089f0912b1b0c3aa488b890a10944574887897e289a1e3c3c70a8d21b615885c490d712f443b4293840e0a4a22bc4570a3a2f2416e860490d301cc25e815890c32a6c644485986562932363c6c7151d1cf6363873c90970a8c5be483791460b8a3ccc9c1061e1fca38ac7870b73175c5fe81f303f2101633b86290c4a194c32a82d30b0a19f446d80e3080a1ca404244a980e620f2235c82b05b6193443383bd05a218b415f82d9107e16a414284a90435070e2d688fe83630d0443985b905b620ac3c38867078611ac2da836706c21e9c0e181b1138a20f41de85b30f322e6c18045b9868221cc415826903821e9a235c2db1056219c1e185b50f4e271441e83bd0b6616e433c846b188516e61de86290c4a0b441698be3139e00a45b181d9043516ce32985b30ced16d641581c1971207022d9c5b50b6620fa1a0c2db0b721fcc18887c1054e21d41b38185034a0d044d9883703fe081c3a180e90ffa1e9a1a0c82b0f0e0b4c16c862d057e0b040fa86c50e2a1de41a04837884a037407487a70c0e20f4134848510ce056424983bd00aa27222dcc82b0f0e0af444e884b0f8208144488029138206dc57b80e30f4e20dc13486070642219c41e86ab0d7e077c2dc484b854e0d9c1b08891064207c441587870871049e326824d1456049a3c4c3bd0ade0e442d2861313b51af637181210ac20a5a264c7bb101112ae42584aa88d720ac3c3840510a613242358789057e0b4a264c4050afe20ac42f839f04d21c6c43383c30d7a271426384c9193620f2429c02d00560b62385c70b12ae32d2426c4250d19212e16482cb0e85211e2ff8b61080623b42d548439586227241fc3bd0b490c7e18f80a684ff1fa415e8773102e0b4c563889110be00a4417885d0cc6038c0db883715ee09fa41bc02906c20d8c15181710eaa2f5c17f427f8ee6205c18e831f06421f44355864b0d7e09fc350482f8fd21dcc40b882f11091f363e683608aa317fc562861b0a2a10bc2a8416189761a320afc15f02c21daa418c323167d20be2ee81b70ede0c8419b481f910a1fa240ac1c903a20242406c4fd1019203e32484e50d45032e2778581058218c406582d29007085c53247fb839a0a5a3fbc4db0a791fb622d850310ed1f9e2628503187d1f9607a88d28fab1c7434247cd86ce06142ef861d050e1dba096c39d115e04b20bbc1ef112105460a8817680d3054403440a782a2029a1b5c15106d504a60a881288f0305443c0413982a204e228bc1510a2d1eee0a88ce68873054421c408982a20222029c15100a51e860a888a680ff054403f451f82a2147a3ccc151109903ae0a880ea8f13054454b470b82a21c2a3bdc15115911dbe0a88ce4866f054419b42c582a20b122eac1510ba91dae0a8888688230544208476982a22e320d6c151035909960a882648ebb05445b2457182a215c21efc15107bd1d660a8896484eb054413a475582a2326239ac15116151cbe0a887e48e1f0544387472b82a2314236ec1510db91ca60a88b8e8e3305445f246f982a22d9a37ac15117311b9e0a88ad6820b054408246e582a22c8a370c151156d1b660a88af88d930544460458b82a2162a35ec1510d791b1e0a886c68d73054439446b782a21cba358c1510dcd1abe0a886e48d570544370468582a21caa341c1510d9118660a8881488e305444f143af82a22772180c15112cd08f60a888a8829305240f785c10cd20b4415e861905b105262e086670cca052440686690cce19944c48a90829318ec2f7859f07161704334814905a618bc15e84710fd105262e0866902920af430c41498c7617bc2cf83af0816106c0a485c1111619a406e864f0c7a18fc31d8619169a) (ReplayFast.packedGroup 6 0xe44198223044a1cdc113c2070b5d089605280388447046407c80f2822f23a442740f391d217140a740a583fe16ba04cc039043e01b412682f0807312a410680a501e600e463d831d09b900e60798117013211ec111814f01ba12a410b820d0072089c20c85ff10ae137418e8377044a0db43e485a6883303e407d874681e7045c04c847b0446053c06e8157044e219c3c3882b001609a448b84b5107a217c3f98437120613cc15e88730626151c2a780f30f81045e11180390132029411384a908f6053c0ab84190956121408b831d041a134c26e885e89a7026423d84190956088c01c80a5044e12a40a78157090a045c126809d06860c7406e820d09ba20f43f983bd089a206464d804b0b56134c571818d0c0225ca26ec5ff14e218942d34117841a0ddc17a822509ba045c41c87b510e1045e614811689bb18d431d42238952026401c806d04461e6a255c073097e055a23dc4a9043200e423d44a9807222fc1b4c08b06d2204223dc11d05d625a4048417982f21d0a20cc099044e00e423d88bf06ee083410b824d05d601b4523841902ad11ee04c822701160da408e88ef05e208341118b29029e106612384bd0831091e1c984dc813321b404c4127824e0dda113c039014a2fac1a58968824f2ca40454039814a00e412382190b8a049c1e18463042e11ec11384a910cd049e0908c69024d12a606e8931083e1ab434d811910ca1d1c48180fb10ad089e23d8039048e086423180dd0b8a085c0528227095204642558737107a03ec20f86ad1066240c41d44ab8072091c10c8463014a171423d8227095204fc08e809105de046424a83c3042e083435985d5083e1ab4255846500c2241c5418744895712ac2c645d5892a0f0c3f28742895324c42548156844f11ec01c82470432118c2e28217041a02941e28819020224c40ab8a5b00da089c3a1824d013603e442f8c4f0f1221c223dc247041a11ec44281011032091c10c88850072118c177811908f6085c10688db01f6175246dc49507861cdc35988de8bab00e4123821908c6221409f811d0b8a0244177811908f612541e1868f042e083446d88330eea1acc2ea48db820203740978947190e26c428a83e309c2155c22188ab11b522163478039048e086423185c5042e0834052815714b601cc0368227049a026c442873701f2313c08b48858f6a11ee347847b0072091c10c84630b8a085c10680a5093e055c594811902420bbc04883c3106a1d1c35987e581f6175601e83d9090e110a24fc07300da049c41a447b8d1e00e4123821908c6171410b820d014a0f1423d815714b601b4113824d024e026c3a3863501f22a2c1b6447b878a00e4123821908c6037410b820d025e046408e8121027e022c3a3823b01f600f442b85af14be17fc46d85a70d0e15b42cf44638b8a07843c28152848f00e4052812f06de08cc0de809904620154039806700da2fac126809b05e218d408c811d027e0244231847b0e8e1db40f687eb048e25bc3dc447b85b602940de836f046608c4039806700da2fac126809b0c6a0bc40808119013204fc08e8091025e00e402a846308f61ed439b876d03da1f8c123896f0f6511ee1398867105620f43a183bd03ae1db40f687f3048e195c3e08b1b0cf2127c1098885098e1c1c2ea446388c6219c41e887317060f8a231c1010c6e23dc23183e308f61a1c2d7848d14f2215c1c587e491ef23dc41d8c0307c523de2908c2107c51ce64338aad0fd518ee6398c4e883303ec0b3c3c117e2059a1b9c4f3132d0db620c8866807302941b9836d18f600e403984bd097e2f6c2d68231041a121c356858d0c76218c46288648c77327c2c6c85b15062172243c48710ce137664f885e890f0e4c20cca8110c50e4e28e8604807302941b68c7b00721194260841f07c60bb441e8b2110750bb663d852116421624433882b166a0ef45978b890d72286439c84dc80730dcc1768039028e16bc11d42f998523084438403985da02941b68c7b05f200e4260825d87c60e4a01cc0a512620db44778c7b090a00e407d816781f2121a01cc48506da0bc410680a505ea18dc49888ef11d231ec1b98145029e291c02a8067090e00e423d84910716276408bc839150220f201cc091022e0c640b38491076e00e41f6825c82cf02440b3841907da09c217cc36d014a0be2243c7470e6e30843a1416781b6059c28942ed86da0dcc05282ed047601b40a3809b12020be6343839285db02941b68c7b028a163417682f505e20e4c53c822707c6053c24384c085db1634052836d18f60dcc0a28119023a051c0a0823111f6083410c82ef0c7620cc2608857083e0bb417c885e8c771214476893d0b3e135423d863b0af229a430786a889ab135429d48ed8612179246dc10108c620ec40cc3bd139e18ac24e458d814a0db463d83730b921a1c2c68393023a051c0a08231041a08641778ab311b6121453488ed0c7a193c335866d103219dc58048ed8c8e1aa422d853a91b72174419885705da19da1c9cc7b12620bc4534820d090a217c42e883310ae194417ccb1f14e1029632186390c7e0b2c16382c911b60be4118823b0132083410c82e905ca0ddc0ab814f11da02942d6859f0b922acc3438393120e19dc32b8be10fd10e4e3438393096a107c06e8a5f0a4321cc41d87b510c90e4e34380dd14d2))))) (q (q (q (ReplayFast.packedGroup 6 0x300c24240838bfe020a04cc00b0ff20d944198269106a17fc4058767158e1f8c3e787b3010721d4153832d065e18841b3861d080202a42e7875d0a8500fe0fb8b53114223644a680c9157900e632586a914f619ac4bc403784d204844198031882a26243f1400b801601cc04c8101024204fc01c8229028601b412683770062079c0fe81ff043e05e40488c1b045a02bc31b8147013e00dc0f2829b0bf207bc01f849f1556218a01fcb61077a089201bc85710b6217c0f187b6806300e40058229013201b4126813f028e048408c8101043e05e4048803100e61d343a383f50e6e0ef45b085f914320a6c3ba826b04b62ebc61c400b8072020c0bc80370016048432681bd11e20f04079811705e223f432284ad007612d41a583f30a7900de0418179011600fc01c8037022e040408c8141014a051406e803b07e61d1c2268c8713c21d0c3d886ad09a50516052803f028200dc08b8119007205141038c9f0e8d051601b8159034a00e408b8119014a1d3401f81410786020c0bc808b047216bc1ec842f09e6153a052c141006e0f0c0418179011600fc2328039001e07940f381ff028a029423181e1068e306c14d860d07da0ee422483d8814b00e401f8037022e04640524145807207fc0418179011616bc11c4141807200dc0e78159022e046401f80a588ca28a201bc08302f2022c11c803f0072050401b82cb02320e6c47480f305e224c431a863301ba0c741a18611028a12fc2d782050b2a09542e380a50a4222ac39c40a587c602920a2c083028200dc08c817911d202440068145011608e401f8465007213042d683d5041609bc3534141807207fc0fe8145010605e40458239007e07bc2d784bf02820c741a5834309521ce44a788f482830bc44be83770202192c534836f190e059a01bc145010605e40458239007e119401c81ef0282081c01d820301e6040401b824d0b3a0ddc260816d02ce23ac6438a0682db29a43258c3909e2230452087be82cf1ab418780f511a100de103803707aa16ba0a0c747028a020c0bc808b047200fc01c81670202050450c83bd0e6e16b4443820b0e8a231418987b082cf0bc418e834b06861d0c55687e08107059c01c8219010604841e1821702321d340808221041a0f74231803b0e8e206439b41678072087410c85c501060bac1bb8121023a024410b811905de0ba401f816d083e0f8c0b3416d88ca00e410e8217043202442e28377041a05b40b3867f089e081c243416d8072087410c85c506ee085c356817f0a7605b40e58319040629543d841cb861a209465d8a7a82ff0fdc33683f30c1e1aa410188c719920c620b3c377007229a425f853105da1cdc01bc0370181020e07980dd0106083418e84dd06860d2c01c81ef11a1029634684bb0a0a0062041c0f3014a24c404140a5807200ec06e821703de0b2c16389270fc1020e17a8635007203cc10c85c5043a0ddc01d80dd044200fc0f7808309560f8c176883b09fe2752041c4f314d20c4c34388e3132e166201fc08311ce17140e580a5007e1dd4165811902ae24c41b682f100720874106893118f60ddc42b82470956097201fc083014a239c2e28039040e00ec01b80f308c60474090808b012208e406082eb12d214c401f84c0814b072c47385c5007209a411180a50e9a059c103803b006e080c079847b0202047404580910472030410682eb05de25a41b4844507d60fb4206853b0c1e05fc354436986d20dbe503886286d32064112c7b3107220f40f1c90911ed072e01c81e306d224620bcc3491021059e0e58485014a088c134803907ea1d1c0b382b7043a0a3c340836f11f205e20b3c0a503961214473803903de08e41068225011a047407980dd02ce24cc5f54225844609a43a383f307ea1cdc29d8819020203cc0b3834b0c9624c43078bdc83970294111826911ce171408b8b290202022c48c82390e6e1d1c093c20d1031029613483c30446239c2e284bd0e4e2ca41fc808b1231020e01c822b0442029400585ad078600fc11284bd0ba6020c1ec842f022e040409381cb07420f4c3a38c030e850f4e01c81ef03fa0f4c18e834307d212a42ed87c10bfe233a254c871155a1fba1f4c94d126a21c21e9c96912fa29a434489ee8743093422483e9081a27bc4be412780160f0c25e83d90ba6073c2218441049a049c29989ef12fa0fd41f98c5283970d2c32582f112fa04741fa83f307d2134c62986ad0a25020e2e984bd0b5a002c01c822104560e2c3a684cb07a60e840f281fd0952020c1a58cbc8107174c005803903de020c0e585c50d020934474829b0bf218341fb819911ae21c443187ef0a7f19745924083897a00e40f7886901ba020c2b1824d024e29a4187892719ad12a60e78b29127a14d42ab8083083e14fc2b183f7049a0244306829a844b02942d6885b007207bc4a68bfd0bb6217418987b6807f0f0c01f803b0406089425e854108f607841ec840d08910896529885a814b00e411082250952089c01c80a50ee912a6165811905e224c41b6c31d0686217c55687e8844b0f0401c822104562fc411184a906da08941f987430696192c2d782f11872081408e87e10e7e134c3568cdc89a7192c1a585c306ee14ec0e7436d8952088c1e08bf106da00e426980a50e8d134e01c8221002512a6113803888f7073c242815886db) (q (ReplayFast.packedGroup 6 0x12f425f842f017e10a442b823b041a07bc2d385a90c020efc39087250b161ac41ef851b0a9902d605a87eb010200fc03983c30b5a05dc11d829d01e60ea426580c117d60ad43dc40f387b616842178a92818300fc3258073001620042d689130752132c3a3811919720bd205ac03f0c96002c40082c706aa06045f5897d07861d1c01a80af981e02fc6094081807e002c01a8800807f002c4008867015e00fc2428ac7131a26cc3f58c7910c900fe4338ac70fd602bc040811901f21ff40aa80b5007d02064338ac70fd602bc040811d01821d1c20c806702b206942b0836701220a7410c835104621d345d740c1958e1fac057881b0eee002c3e787b90182301c1b340c183ae069406080dd05a60b6431482c103ea2b2c44a40c182b2030403680908183085c1648351049e18d431b81ed03fe31aa040c0c111de0c741b181a502ae054c03680dd113a02043f540c18e8e106455340af86ca215a052c133102e1dcc42f82751966225a01ac03107821a3c3258039006a09a409088fd082a02944d981bb02660a743f487751122019c44b81ef04620c7463d88491859029625a8566806b1a3c01c8031014a0af401a87eb015e1052052c68f00720294325803105a6037407a885705a207bc07989b30376225c060829d063a193c3128231041a169c2fc8c2681e70294242819301e5030634780390062045c5f582c90e8e18fc321817b05a6037407a885705a207bc06087eb01c603c4052881b0eee192c4d9889f053a1ee4118823b006e0ba4048814f032e1aa455982090b5d045e16980dd01ea215c16881ef01821fac07180f1014a206c3bb809d011a03cc44f8129037627dc3dc886310ca21042f8874713d60c22060c7770d1e0b6c17e82c7082a2fac08e809d01e626cc0dd889704f20c040c78b6e806b029440d87770c960ae431682bd103a2fac3f58355067225f410687470b4e19bc1aa87770c9617e43548175006a18043aa40358a2a0d9c14e8b6f039a12e42858159006a0302079c0a5090a0322052c06700da02943a340c9801605640d281cd06ce024401b8c06815f0b6c08080b3015e007c07887470592085c19c889d0fd502ce1de837f093a18bc22a82d301e203ca057c2db105602cc43383bd17b202bc3a180c902021274079862f01e20b4a064c21703ae2f641de882b0f0e04bc16d88ef11fa0c74235836306c207bc0d4829d046201541e6885318e203ca057cbd9077a20ac16d801f00ce03240798101029e0374169862d057e02ba079cb1b16c2127414280f281932f641de882b05b606941b38363063a09e4064810116361274079c21b0c5e2f0a064c56105e2291410681c705f204cc0d8885e816709a4090864d10be23f407a81330e860b4c25a82b90ff6296a057c83f139e027e142821a81032484029c353012100e601882cb023200e45f58053010200fc3f9889d112220ac3c381190596030c00582db01ea03c442f8269119a219c04c820d03b20bc410d819b04e60d6a04cc9cf185215dc35d403f859600fa040c82b0f0e030c0404053859600e45f5878701320b2c01c8beb0232014c3f9803f924200fc04880db06a618dc17a4053859600e45f5882b0f0e030c4c9889d112221c401481f10d96014c439834100f703d442f403982320b2c018806d0072027c325818105ea01ec18e80dd05a618b415f82bd186a1f7c3d5836306c20a7c21c409f8f821e1c2b0814f013303e43c0885e807301b408c80c304be00e43c3882b0ac2053c040c0dd01f2217c65282d312862f7c15f86ba8073097c03680c3030201ec06e80f9007222742bf87570fbe1fa416c82d3057e250c35d407b82320b2c325808105e900e606e889d193900c6018800b0ff20464165803901f201ec41e864b17d60bd40368081863a32b203dc2cb01f20464466815b00161fe4347807b0fc61ff42b0803e80f719741928af0807f059449080908073002c3fc883302320b2c1b2883d0c960bd444988828063026441e80af007e01ec01887370592085c5b48beb046e0ce415a85af0fc61ecc532828907da0ed44b7810f107500c601f88330132002c3fc876700621e043d9403180f6026441e80af006200de157814c806300fc419800b0102026441e8031006e040408e8835128e0244086851514ea0bac01c8ba50be22acc53d83168073333401c408180f600fc4198099107a02bc2d7883904760324086811d006101ee0f7807b0e6e081c101808080f707bc04f403f813220f40578465007e01ea057c06700da1cdc052c2c917d500fe0f7803f0e6e027e0ff81fd010320e44d087b2807f1d9c00f8207040620e401f87b280f7026441e800b0ff2202c3b380810432085c39b80fb00f62fac0488643058e0ba40c987e3029e12140d28359046a04a44c2855b10721ecc2f8820880f703ec04f83b1008201ec05887b302b20a9c4d98484813f16bc41c8a330191020604c883d0c9608c411b85af01021cdc164897d14ca2fac19c819d056a0a241f685bf15e62c243b2847902b1020611b85af0462026441e80fb076201040598beb0c86167c20d826d0101026600587f90d1e17fc1b2883304d220d404c873700ce03ec56387e3013e158405280970c6a02bc10382031072032652087b2815f08c411b829d0b5e18741d889d6814b083410c8393114d027e0a781590202) (ReplayFast.packedGroup 6 0x16a453187b301a70ef43dc40bd8c96004c1a5897d00161e2c20a830f0f7e2f9c20f880f01ae159205bc0b70cde02c605887aa816f1edc00980b701621eac18787bf00162f9c3c540b18162004a05bc013083e02dc3de89bb0632192c009834b083e1a8c284864b06960d4404580bc816f1ebc3a780b7080a1efa05bc013061e1eac058c00b015327043c54017841a2502009c01305b61eb43c580170f7a02a43d780e903662f644d582d305b204d409d8af506ce0afc0fc805101460412054c2a31169014e2d285a9050a084a00bc01700261e2c3d687af0e9e04e200bc01309a21edc3c58315058e1eb43e0864b06aa19bc00b8053040e005422e891b15e6164405881e904ae0a54491809514f605d40928c1509aa135a029c315002613443db87c1002e19bc1aa864b0f160b1c0298af3015202c40f482571246040409287b9016e0a545f940b7893618bc4df40b1801a0c2c069816916ae2a54305831a81530c543e0866f002613443db891b0ada192c1638af3002e0d543c582db0f5e1cfc00f809f14f605d40548257118e0c2a054c09509c604ac29b84e5094200442ad850f0859027e2fc860f0b4e09cc04bc97104360afc5e14053862a004c26887b70f82005c16386410896117422c81c30e7e1ee43d983b10b3e0ef464d8515093a29ec08084e31565005e00b857b03fe085c596891b0eda248c22c812b0342183c53d40138026083401a8495013e1ef41e1812f0f5a014c3e086c10bfe18143db85ab092e271405840538026085c1068035092a0c5404f87bd07860b1c0c08beb082a1cfc08080af0161004e18a809f0f7a00d416383390f82014c2d680130f65014e04f87bd062a025c31a89610152014c08e811901221cfc0ff876c80a7248402982f08153027c3de8315012e18d44b082c706721f0409787ad00da1584489873f0d821ff43db40978736025c03680b71226081c39f409f813e1ecc039857f0f5a0b6c3a781450f8232542328a57150217fc0a381ef03e608c414e836706c21884054832d17461b820a3c2d111ae253415f82c110a628e20a2c035092a0f0c2b7809f0f6601cc18a82c70c9606041aa833917d610544be820d02021cfc03087b7128e145466085a6813f00d416d87af028a18b415f82c1072a30a404f883e828b00d416d87af05a60b4401481f30ade30a41de883f16c6027a0a1c32104c905064e087aa824310c44d941178af6070a079c5e916f5036e1de8499093a326c35c8109176d0326005878a818312142c340bd883e02f205fc3e109620f0a05ec81506ed02ee21689870919018625e83a7172a0182013c4e7004e152205ac091166607342a2815707762de2058c035103200c2052c7070d6d024e5718adb00831ae45db403d85fe18a41824035807e00d418e8897007900fe01a803f0c9a048425a8041118606f410c807d052e024425581a30782294203ec06d039a055a020c03f096a00d4326812114b62c640e682e5052d00d601f864d024231ec3228035096a230c2538a5b0a1a07345224035807e0484178820d18f600f4020856f0b520eec6168515117600fc63d8645008204842b782f1041a00f4134857f0b520eec4d284b7192a00d442f4041808200fc1348c7b0c8612dc46182931569010601e803f04d200d4052403d801600fc020864d024223f403e874901f61ffc04984b509e600f43fc83c1016212b428a8572816312d402080dd0161024e005803f0c9a048447e807d0e9200f402080fb0ffe019c06e815701262c640ca821901220f040e689a5016313cc62d409398f619141e089a4807b010401e803b00ce048400586e3096e024c4028c0f0b5a16dc0ce80bb07c229142078449038d024e03386e3008200f425b81210ade02c463d82f10c8a083404989a48163019c58c8195041a086404880bd07b2024e1dd85a880fb00fc005864d02420b2c478846114c6083403e80730dc612dc35e8297033a0b7c34e80bd077624e42d6823b19aa0f8203ec00b007e010407c87ff11e2083432684610596037409087f90782269425684b50a2a13cc4818807133620140a486470ada16a41e388d28083193409088fd001601043a482cb14c62db425b83c101690106005875b0c9a048400f8067029e055425a84b709661fe43ff8041011e025410c8297148a0ae4146823103de081c402839108d20b5c55782c48083002c090807d058e1914033815509661ffc07a84b7096a053c32683c1095a065c0498091016202fc02082f0817f019c1728733044e08c203ec00b0242019c0aa84b30ffe03d425b84b5029e19340de8c7b052e06742b080b1082a010603e820706e6010203ec7dd057a201416a81ef03ee01043d6807d076502d65b684b50242118406d8aed0336136c3fb841502dd00fe01f80b510c615bc05f838b0bb6161203ec3ed082601f413840bf816a218c3dc856f007e0e2c05f8311174e219205fc7eb016a218c005880110361ddc040c12905562efc094403f816a0dbc05f80b50016200404085af00e60f0c01f84bf07b2110c5f582b905a60b4406e81ef0326032205fc081016a16bc0058801016a218c11a83c510361ddc094836b0fd60c444324081810200fc03980bf17d6191416582c90e8e2c5442b83c307ba04cc25f40bf816a218c0058801013a01cc1e2881b0eee0f0c2b783dd07b6))) (q (q (ReplayFast.packedGroup 6 0x192c163897d0302113c07d88ec816b10dc05a41319482004a08bc63d0cca199c3a8849081db07fc08b40df8bfe14fa069c5ff077e1c9439180d3126a187405584350d620cf437c40d38b9e17845988b5b0d09032e2f0861a81930fec54e40b18876188a03cc72f01de22b2013c73b036a0aec43d802716de139c0a2852a806717fc538862908060b8454c86988027004c03c87b6804f06d44d64013804e1eb401980130f520aec44680dd01d21e2c16884bd03de01cc0c981550116040441b403380661efc3d980cb0f82004c3d482bb004e1eb43d7874f111a0374064841f01a602c43c580df0716124c23f84c281a71ecc01387ad01961f04064841f086e00cc3df80130f522e243d7874f09c219e433e89ad0a8e189432a85dd030e21fc35c81b90d55032601987bf00261ea43d98b8905760b44446802901961f0423280270f5a1ebc07684e10cf2241433e864f0caa1eac2eb85dd0d6e1a141a286d70e3a0e7c064812f02d2203c0698c828193004c06487a881db004c3d480ed0f65037e44680df05760b44014816313b204c44c182e280671ecc06587c100261ea401387ad0d5a198c44680e90f1600cc270842502d3004c3d4888d01c603c415d82d1004e1ebc3a78437135a151c0dc81ab0a2a05a432487b90132076410882650d7505a6351869f063a17e4535862104221c3a065c0130f520aec16880130f52223406587bf05761ebc3a780c50f56009c18787ac8197004c3d482bb01961ef44a4888d0b920b4450981ef09c205941d287b3016203a43c54165819a26da065c0130f520aec3d7874f0ca225242e885e305a2284c065858111aa1a120b1c5d7173d056e4548556804f009c3df80130f521ebc3a787ba824b1164257848c81e70d7c3f64027804e01e60098a490f51009e3db816500261ea43d7874f014e03cc0b4878b00261ea415d815b0e9e0cac19483270f8210840dd82d306ce2f6407882ab0d560b4443d86db0de607bc03c802702c6181c0be87b309c204920b4c013178e1ea20b2c74f0f5e004c0b487a881e7004c3d487af0e9e05a40ad87ab0cd203cc42681bb0d1a13844d687b30a0e143c4a98a9481e7004c3d487af0e9e05943d98bc702ce1e2c3de80330a0e03ca0b2c0130f521ebc3a7816501e605a63de816788222bdc2ae832904c9059600987a907d60fdc283845b0bee21ac064415b80261ea43d7874f063d0536416814e828b15c436e412580261ea4076c0b101932f1c3c540bd8af60b3432340b9857626da05ac38b13f902c601987bf016202d43de85d712c619f43128ba70716124c27c8484816f02e429a40b5816a1ee405b838b002602c41de8c43079a121402a812c816f00cc3df8b89016202d43dc87af0e9e124c24884850c82112c21b80b70b3e172433e8a170c3613d413d8c9b16ee2f4459c40b7802628fc3d4403380261ea401987bd016e02c44ad849101e602ee3208a3f0b3d02de01987bd029202d43dc80130f5202c405d87c108ae121441080f3016e1a3205dc0b1017600cc3de838b016a1ee422d80f3121a311421040bb871602d43dc848d188a1212019c0b500261ea401987c1017a1eb4356890d0b92223406e80bb0716269a05dc49312b612442428637086e02ea05ec0330f8202d43dc812f0ade03241c580bc8193032444085848193004c3d4855d0e9e108421b887d046a0f44341888f03f2322a05ec0b1016a1ee43d7874f0926147c24240bb8cc61724343861b0bf21a7c35081a30a7500ce2bf83c5016a1ee400987a908ae00cc05bc3e30f5a0cac00987a90f5e1d3c0534033890a02c454484930856004c240890f076e00cc09640b580261ea450e839c8163004c50e87a88153031444840878ca61954342406f8b5a01cc255870d046d005e22684bf011e01bc05a8b0d02b1004e0098017010e0b4c15e87ab061e29543df40878026005c07780c8802f02dc00b87c100260c741a187ab057a1ebc3a78842802f02dc3e080170f7e021c3de85d70ca2004c1ae874f15d617fc562818f0179021e05b87c10026005c3df86510f6e0d7416d87af0e9e02ec05886370c9a2bac2ff8ac50f72063c5928523015202f42ee85cd0d6e1ae438b8731067e021c14182790b560ef421f40bd8c3a186c13c80ab0e1d02a63df87b7057a2e7424280a881771efc15c864505960b24163873f0f560ec448284e1136d02c63e080bd0bfe0bcc1068c0b0b56169c2b6864708b21ee41de87b3074a30da00bc7b7016e1f0405e80130f5e1d3c00b80ed03de0494058864108b6116407987b90b3e0e9428b87b281631f0405e80bb028a0b1c05841458c8e15b42ff8afc82830b244d74125884a0f8c346830f01e61eac4e0845b057a1e2c169848516e902ee009864d0bfe1ee405d865d164a10941f1868d0b9227042a884850f1502ee05d801281db004c44880bb861e1eaa00bc7b7016e1f0400987bd001603b431b864d0bfe15bc3dc8017107e0bc43d9810117921474212835f017503b6009800b0f161ef406b82c70281035e52b82f2817b18cc31f801300161e2c17985ff041a03a463a85a6816f1edc009834b0c9602dc05e863f0cc6035c5e640bd8026002c3c580bd0281035e3df8657057a004c4be800b0f161ebc3a782f30cee083416985c90bae037407680df0f7a224448281ef0d7613840ef88ed027a) (ReplayFast.packedGroup 6 0x1f6c00588090e2a21c432b803f0f0e20f433c84e101ce19dc42f85c9090a123401c88a511d90a5601f8495097e0f0c3594159915205640a9806d0f090a3607a8ac084ef10cc31042238446187413b827914d50a261f1884c850f177c0c342858842213213ec2a70f99004e12a801281ef264c0be40179652005c0484041831a0102073c4e909f60af416980e701ee11c4233427b83be15c435d4275830e1fca12fc0350fa5006e3a5875300161d6a008c01b0021092e2be824b0b8d07362f784bb121905ee1618b1d1609039622880e508dd00561cc817a8023006400880150f29004e0e6801280b3097c02c417782ee004a01bc03700250826104801284e7097c602410d821a004a138c761002509be4208012842b0854009426d976a004a135ca23002509a651a801284bb2444009425b8f9e004a125c24b002509662f6801284af17ac00942498492004a12ac2b30025094612f8258849f17cc009424d8bea004a123c25f0631090e2f880128407080c00941fd83fa004a043c5e71296021a11dc06708f508e625a8552845b0a6430742158afa1b3200ec01d0aa6103422341ed8afa085412881ec844f02540e28558844b08c411980730b5d088e142828714d508860c78cd0832316b40c8421f81f22ebc16f421d806a1f12105c6591625079613185e102be0c1a0abc15701a205620d1c4270a990656325818881a715bc2ff89bd10fe05941df80d30e4a1c8c389877b0c36187421e82ac815302a4169418983ca1e4410581e50f220c3c3c78313002606244c987a2831307943c8830f0f1e0af4189801301621d2c3c98149032a0b2c22e864710522e440c489b70f4e163c356868c832b07943c8830f0f1e0af4189801301621d2c3c981890f4e0b4416986ad069607bc06e89bb12fa1e540ca83b112b6318a0c4c2bd03120a0444882d30bfe068401481f101c605943b585e1034507960f2878f016206ec1b382a702fd084639582a30d05079615e80b10e961e4c0dd836706c60b4c18e8279064603c40718891113e02c40dd81a90f4e198c3a587930556099435886bb0aee07642d385f90c2e17ec35485150a96139c27b86b6816302c421083e30f4e03360d48790816308440f280cd0d1a0c3c0a4897f0f1e0c4c3d180130bb602c2066c21103ca1d2c3c9830f06261e3c00982bd02621e8c2f785e918c6224416981ef03ea07c406e8b4d01c6049409e895b0d7e1e7c066879682630c4c09840b1857a1d2c3c982810312264c44882d30f4607bc0fa81f101ba2d34071813d0d7e1e5c35582a9016108460f2842504172d34187889d0f1d07960f284e1084a27ec3ce41e583ca1e440d4897f0f4e1a3426685ed041507963c881a912fe1e9c3a5879303ca1a342e4821118c613f410e80130be20c443d180810f1d050e0db8142843b0a9c4c28875034a0c742aa86a5085e187a108c5ef0bea082e09887a2840b2a340fb814683cb141425d8c62835307943d281a904030cb452641a98f261d2c0f287a50352079c1b141a983ca1e943a5879303521dba0f4c35f10ed07960f2874b0f2621d44c2832d08721d540f88a9e83cf0cbc3b741e5958e316400941e3866229ac13e803c839b16b41028bda83970f3c5e783ca8387006c0088019070906f610280128363177c30e41a39536186a0d0c5750485065608786ad076206520cdc2c3066a24fa0cbc57f095e116452c8ac50c9a27bc28a81250ad60de42058b370aad06561f683f70a2213320c3c30d002505fe188801282fb0c4c009417b8ade0e441cb873482f3270464e4177861a0c4c3f8416f86f61f541cf416d88a618c42678c9a808721343328667008625fa0b4c4af116105160a2854e82cb14645ad4145898e153205dc70300a502e61418212816b014c64186d50e0901d603a80bb02ca02e4344814504be0c4410287dd057a21542bc87f9084a13843fa875b0b3e0e2c241888f14ba02d421b80c50796151c40483bb0a2a128a05ac7f9016a200205cc16501761fe405c888d07160374074848d0f220e742428c451001059603a81490fea1d6c2bf864108ba0594346805904be0c4410487dd0e920af45ec82d303ae03c435d888e82cb117405d807510aa1a244228201028902ee03a83a5017601d41d280b912a6215203ac68b0bd217bc54e845b00ea0e940cf80f310d6256c40083e50f2101d634585e90bde2a7422d8165143a17a42f78a9d08b617c400985c909220ec42c988e10ff205a42578485100201d43c8416988b612441c587f50eb610dc15d888f05a62f640f881f501d21afc1e886d117a2016a0b2cafb0b2e12420a2c1490d1a13843fc884d00261fd43ad888f03e207d444680e3086e26b436185bb013f06ac0dc868280b31fd43ad80130d121a1c0988805013e1fe402c82bb111a037407480e301e21e441ce82d1100207bc0f881650d7e03361de838b0da2320a04fc3a5013e12f43c8842303de28f204fc3a507fe21dc57d80cc80b30c543e282c70cfe1fd400987f900b2116432686470ce215b41e08bf10f2203a41698629084607d404f85ff021329c42d38283012d027e009842303ea0c543e287f51012232c0da809f17ed01663fc83150d0e19fc34487f50eb6004c40087b51012232c444864b086e05143c880e9036a108c0268bed027629bc0f8810900b20a8437a41459012)) (q (ReplayFast.packedGroup 6 0x2032059c09300720d740598421105e21720f3c1e71482216a0f3c85b102e1dcc202885d15ee04a411d40938ee6205c09c81a90446194433a88170ee619dc04982010fa209040f383608483088c2ee85cd0ca2205c3b982ab0c2a1a4c52180348447205c3b9835d048209cc13081a90446020e041803484c3090412ec35d04e622d2120cac70fd208f60bf885c847705fc3f4422392aa1f42002c007000a1d7c11183ef036603a44d58367130a0b6457a827903f61bec35542398cae0af45674223925e26fa104c4e50071081632b87ee83ab27e43f741bf913605520dbc63f13c9066e1ae877f10460c3c3f781510f46002c3eb819b111e09841318622831b276421b803d073e060e2f0862282bb116c2428503091902fe05f83da82a721342f785e90185041e262895c820b15dc57f40f78a5a08e2073cc951009033e14e8bbc818710942428c52816709fc3ff40a594822012049c36510b22172043c4590962312a03dc00b0fb101e603681571761017641d8c3310c901060c18812807300e415d804105a5009e15d82d5036a04ec011804d02062dac08381f300de13bc35f86c50e76009c36881a3087a0172037c10705760b540d780790e5e07cc111806f075e08f409b406f837e2f444f44041808203a43d3404181ee219c067887101ce217c04980a5016621cc020803905760b4444681ef01ba01bc0a98a3b107a040403d808708960ef424e408780720aec5ce848d0cae1f9c59687f280f7024c439803905760b4403d86b5019e21c405280b3111a03740a9810113e20764073885f008208ec014882b0f0e0e1c3a18b9d01861aec043861881ef033c43880e710be024c05280b310e6010401c82bb08b22544168888d173a07bc06e8657024a054c51d87f30fce046c66340e78126295443940cf81261c54439407b812621cc0208039057602cc05280e700e60b4c06e80cf10be03dc404807b09c202da07bc03910561e1c3dd40a5812621cc02084850149039e059803905762e4c16940b3812621cc020803910561e1c0e784c88127024c4388039057620ac3c380b302ce2022059c8a102f9024e02080390576024c2f485ef187e02cc2428240812702cc0738093008200e415d8485111632043a181ff161209041d540e78292024c020868d119600e415d882b0f0e15e40598485111632043a181ff05a60c7c06e87f30eda22dc59640b3819e217a049c04100721094524885e808302cc4388039057620ac3c380cf10be024c5ec888d05a203c40f781f10c0e1b0c35f883d086e01043f9803d0c4617842e786850cc2079201ec2a10552098437286ab02ba00f2020c093008221cc18789cd1011024e01c8041012621ca067ca49007102ce020887300720aec4508093812620240bf89ec812701040be88728083010440484f900f719f448285df04e9010601c8bad046a15745a08b89175225ca01cc04100f600e44398041012620243ed882b0f0e02cc3d38035019e20f44fb81bb1366225c27c865306e209e41c640cf8fb602cc3d3803910e61c6407340b38126202401c88730b6a0102049c03910e601043ed800b17ce1e9a02bc17f02f100e601c87a7008220ac3c380e913821fcc18780eb101100e601c80410fb6015c438871900f704cc42f405780721f6c0058809008220ac3c3813310be015c3f9820502fd015e25e8897136609e4039889d036e03741328869032602740ea4039807221c402b830f01ee1fca02bc03910e220f402088090fb620ac3c38a8d02fe05e428f80350f4d00e603d88090166052402b80410fb6157c04987a700720a443a1820701f60ec4087895b144a30fc2f7868c816720f402087db0c6a1934433807b1012024c3d380390fb6010402b878717b202cc4d988970202062c18e811111de1bb43a182a504860822049c82b0f0e03a4075407b8fb6002c18789c30f4d015e42f8133008301ec3d380570082024c06787991011033e0a483f110be21344dc8242812701ec3d380410f0e232c1f780e9138226ac45a8af504f20c0203dc04100ae1f6c097803f00f6217c2128719090a222c41e8c81077a1d0c0eb88a503fe3314246838b01ba0f3416c82d3004618b405a407b8fb6015c005880900821e1c03d883d0b5a0a5431a878104b901ee3ed803f089a20ac1de8c9b1432012c0c680f50125015e43880410fb6290402b87a7020a1fcc44e889101ba07bc03d800b084a12144458159091a247c10c80370c6e09b466d405790e2015c0674105948205fc0204017897e01cc00b40cf80820b4452082bd02fe1fca02bc87103f207cc415878712e21afc375804101d21e6440481b307de26ac1b3813515ea09e40828114808301043d38873019e2e244b8883d10561e1c0748bab191e0b4c50686850c5e1bb440e8bed00ae069c09b80db0229033e02087a710e61c5443885ad01d22984169885f0c520e9433b80cf05b1010643980e700821f6c4398719014b295442f404180821f6c01f8873105620f41698a0d0c5218b415f867708120ef42d9805309320292073c71510e101063ed8873007e0a5c41e80dd01ce1fcc41583bd0b660a6c42f8b3514322cbc2c48040853700fc242815912420a6608080b2852f1f6c01f849510e612fc03980f50e2a0f0c42f8aa910e1039e3ed8873057a1c5443880e70e32220c42f40e790e6) (ReplayFast.packedGroup 6 0x228c089419b84ea216a08bc27510b60c3c3f782bd04ca2fe4287868d123a05f416980dd01d2045c54487a31072121421b819a84eb0c3c4c487ee84cb199c18787ef057a1a34283888310b5096e2ff81b0845f06cc0f282f48453087c179406d847a073c036813f06ee022c158822f045208fc1208ab30c1e2404128c1cd04b907de0f381b30491063623e83b109962d5a08fc4b5047e047a04fc76b02be1984181405d847e022a02dc1e7047a0dda010c83b086e008402e81f7028e201c002845f046a06ec4d988970f4a1534151818f04a1008641d87d905760084403800508be08d40dd855d05a62d043d280dd04a100863ec82bb1076209c3c18bc70f4a027c3f88a4911220b4c5ec80dd004209944c981f10d96280436186bf0e3e1b3c12d818d0372016a132c2bb05a6008406e8bd91492209c3c18275035606e40b881e304ca1a0c35d86ed0aee083c13f4275857610dc4138783028a21ec14081f309de1dac3bd8274850310dc0a2878310f611c43d2882704b61aec38d820f0dd209fe4e7811284a3209c3c182650d621c7c12d409f9076027c5208186813f09443ec82bb086e209c3c18187111a16ec01080f501c60b440f886cb0d861c7c04f825b90ba10dc4d6887b09c2072c1ce83bd10c9094650e87d883ef037402e8147100e001403381bb113a1e9407d80f9130a1fc412d87b0828f002c3d289c1009a10743f8405d8366193402e400f801e2e1414583c881af217452487d8818f001440340c5911a038c078888f03e2012436184e706ea1a0a03dc86f0106201c3c180c5018e0b440a3896b057601ec3d240c7900e07dc06382bd02ed031e16980dd01ea217406380e90f49031e41d8807104e1e0c00580730fb211ec22b80d2818b21bc0418807104e1e0c06387d90576223445082d1018a05da063c86f0ade0e540418807104e0b6c00587a5018e219406b87f1057a0a0404b8a8081af19341a182c701ad031e2b78c29107e182404b4083992a020c3c1882710de00143d280c70fe2085c3ec8035092a09442b783c304d22ee4348883e84d31e0c232883b028e12f403981ef03ee174c01b825b120e1ec40c98061012109463c188270821031e4138783018d020e128817f14821dfc41182170fae0d740028083019909461288ac7001109463bf8823018e1fba10bc32b014d06762448c2280070fc40014169841207040b44141836609fa09fc23b04460242008c011153904760d981e704b9035657d82db043a03ec06a8c01042e04fc015811d0ff20bdc3da81b2827f04fc0ce87f8827f04fc06a821701f6300457d80dd03660bcc0f2821f0fba25bc403891d02822d4c402414182822994240810f04a1067606a80ed014904fe16d87b50439047608e813f04dd00ae10b84bd00e609a4118811d165206741784021805600844ec4285827208b213fc1e5049109ee1ee83d700e2112213ac5fb0c3509861018748845b0984116825c84e71a3c2af426d8d1e14f2131c68f0c2100e6354803884c31a7c01c425d8d4600e2124c6a1007109063528038847f142401c423d883e00e211dc34f0071088e1a68038843f0d5c01c42018a7200e20f5c3450071079e1a5803883cb0d5401c41df8d5a00e20e6c66b0071070632480388367192c01c41ad8cde00e20d4c4b1116506562e781e483030aec23b4155870209ea0a8c00502a1054e31b89fe80cb05240a9406180ca0182086c4b3043d03663268a628147000c3ff408182fe02040044005935606cc4e080050146261406c882715de04340aa836705462bbc1f7868f178e0c020aac0e915e903661f88003025e17040574005800a03a455c80d8827313f401c410d827200e2051c0a310461dfc06c40a383660d9c0d980e913560b4c13c862d057a0aec09d8af51572028c132830101d70df463f40d9978e06cc074836707de04e44d582d305460af445e40b3849e095c00840af816602bc1218056815f05fc05740b3835200e40ca878d0f261d2c0bf831f0f1d02be0578285007227043ef8757027102be07482d3057a1f7c3ab80ea8127108401c404981e2038c3b54047808e01244f8875280cf04cc001401f8aee169a001c773102e007c3e88003063e1fa2001c773102e000c00f87d113662d04446888f01c603c40338c110549019e11e801f039a1f4200fc01f0f3a02cc4e087e8803f02cc3f4800303ce205c3b98035092a024c32182b905960b243ba801f040e019c14982d31066130406e83bd02aa064c5b182e9113e0434118409383ce000c04980390c962fac6248035092a0f0c179897d05ea08340808119015d02ce04980390c96079c163835501661e740c0809b07ce00d41e1823f082a25f41068101015f1dd440c80af106502ce001881704ba05fc0e0885c807f2f9c3ce4003816608043e880d910ba079c40b877304fa000c0de82c70492200a001c0d910ba2e243b9881704fa024c01c82010fa2192c05981e7191e2eac19b86850d721c0c54f803f003e000c078877501720b4c0c086290c5a1e7433b85a70ef206b430a8366807f1bf42bf88170ee620740fd82d303b2077c5a685a9007e0a540f5420181b221740e6c8170ee61eea06cc093007202cc0f388170ee60d7406c817f0fa209cc0bac55d111a0d9c447802903e2038c44a40d986aa192c3378421039a05d440786a301b2)))) (q (q (ReplayFast.packedGroup 6 0x54051808d0fea1d6c400821d0382116425982bb0ade21fc5d9820f00a21f74448888d03f20374071839d091e13bc42a838b0e1216c42c282450bb21dec0af812880a305fc08c4015811a01f400a87f50eb603bc03784f3193e01344698a4b01c22c741cc81f300a101be077806e802b01f40468791002a327c10e412d82aa00dc1018c00802b1fd43ad84f301ea11bc23a801511e504a6330833a82330464002811900fa023409881430f4a209c3c181390fb200d424a823502520f0c09682690fe1050e03e8067023104b621b884b077a06ec4138783082204b411a8b730a9904b615e823505a60b445b1812c826301f4541808c825b20c42778210823301f40468a83100d045e0d98188802b07cc00a407d823201f402ec1310119016e11e811d00ba016a03ec119047a01f40f3812b00b6022c11f8241022e047203ec08d148201f408c812d047a09540c38377039e058a03ec119025a04fc0f5831d0fb2050c03e816382f21e9203ec4b5105a01f20a1c7d910ca318404d807914922172096c119011a050c0964141847a05041bb414396a2061a0a0c29d011608fc12085f9036101e60e8848500f104b65e98008823305ac0a08119123a024c42685c9025a050c4dc80b08287109424282a7130a06945518534825b247405780c3923a024c426824d04b205fc061411982d6001404681190f4a1d2c2dc411982d604b40a08485011a11940b187d90366209c3c1841115ee0c744be81430fe20d44163822f02b20464483416382821214046816312c6279c1c5862909c21cb4249412d82d6023409681398f06209c0b3412d82821214046816313ce287442840c3818604e4096877082830234520817102d6028c1f880b1012624740468175036600d424a844d192e255c4a18a1b08da03d465284eb113a2b740f9876b001216c41a8860f028105d60518171149203d444e817f0f8505c60b9817081cf039c0464173948202320b8c08d02d6028c1f8817101ce026a0b8c171006a039c3c4883b00e6005c65281ef006d05c60738783104e059c3ec40179152005c01a416b811a29040b54155836605520b5c16b100e024c48e8171109a05fc56c81390ee204b40bc8790825b1094242888b025905c60b58807014605c402b879082e305ac4038a490f8a087450d84e10366024c48e868d15b20964142416b811a1d6c2dc4155843208a2090cbab0091039e27f89e6813702c43d2408d81ce026c046886f18820234437809b030e0752073c08d10de026c27c8805016f06ec0908c1c8137023443781550ca202dc04d8c8d030d026e04d80b7001605c205bc0e7016e0552073c16b0136201400287a302aa039c039819a82d7026c0aa808d10de208c3bf816b100a002c3d180e914262f64169850109da0af415f87ef05b222e40c3416b8136055441c80050f461ed401a409b8fae05ac3eb808d10de055404d82bb030e1fbc19a8905111a05cc5364155811a05540ba8805047a071e095805b04aa022c123823f035a0472095c1e7047a002c0d981c9102a086447482f3036e0b2c08e8209025505d60ba808d10de208c3bf827c82eb05d40aa80050f4601cc046886f14aa216c0cdc5d3097e066c01580370e8a03ec0ac419b83fa080c3a2417582aa05d4402800b0f4603a40cd808d07fa21ba0cdc15502ea201400587a302f7061c0bc417582aa06cc046886f000a1e8c52a885b090a05d4046886f107200143d1803505b6208c3bf8c8f066e0c7414c82f482eb023443782b90c8a0b1c1028b9c82ab1f5c0aa816b811a21bc411877f00ff177c03f415582aa201412a888d100a08f406e80e901ea1e8c42d88c9090a0ddc0f0813e82ab023443788230efe1eea093c1b3058e079411782f30202049a08bc1cd051d02de0468bef10dd026e046886f10b22012046c117016e20144e68675016e2014041809b0fae06cc04687ef057a045c1538093123a00143d188230efe0d9c44e81a501ba21d4448831d06420c8c0fa81f1049217e444386210c3a20e4219843b0b9e065433086c8813702343f780b7100a208c3bf831e811b19d405b88050106024c48e80050f4605543eb81b3058e07940a0809b04ba08bc0468ccd027204645a14155816e201408b82a710461dfc0ba4117816e201400287a310461dfc08b81bb02fe1fbc15e88990fae00d44488bd906ce0b4c15582a301e220c443c887b0d76055436481db0cbe0cec5d081730a9d045e33a80b7100a020c48e80050f46024c08b885b084a1214445884d02fe09641268bf908b604e426f812d8aa6071c0b5411781ea05fc08b40b790461dfc05b81df07c605f40a887a300161f5c15d845710c604cc42d84590966089c16840b7816e1e8c18789c10fdd045e44e87ee816f02dc08b85c900160c3c29487ef02fa1a2c0bd885b00161f5c411877f05a62f6406e80f105a207c435f86c3007a066c03984bd0259066e50b883882f70c3c0058529110502de08b830f0d161fbc05b89c10f4502de00581cf0fae223406e80f5110e216c24280b682e305e43d140f78a0a073c07b4117861e1fbc15e8117137e1e8a08bc19b061e1fbc08b86650d1a13840be82890b62002c3eb82bd10461dfc44e8bd901e205ec448837503e21afc36186ab0dca078c04f817110f5089e44681ef005207c406e80e30d7e31ac11386eb0116) (q (ReplayFast.packedGroup 6 0xaec168867d03de172403e4037806e018c326814680c71e944138783092a1f64031808910b9018e09684e1096211643d280e9036a02040524037806e00fe01f8b4d120500de01b84b1010e04b400d801701a203f4077806b00c6105c22480be81a30364539834903ce1364136403782ae021c258812d003613e400b898d0206070407e80d1035213642898a15006d02960e08a0a806f067c00b80a5006d0436076801704aa067c086823302322fd41c482190c6a048a055c0ed003604f424880ab070d055e099803f807e2172046c149011a058207fc15701fd074605880e9178e072e44e80a9861e1f0a003c37d000e0dec0548c830daa1bfa0e4c5df103e25bc3ef87570e1506fe44d814e80830884199804116dd00de01b807c836305240d840e5814a039458041bd8f8e0aec47241b1811a034c61841af81a6314a007c0750f890026007800880db01b4004418d831a0022083c107001101960328008816702cc0044087810e00220cfc1bd0011066e17380088027004c00441978486002200ac0150395064e0f480088323312c00440bd817a0022076c0ed001105be00a816e80eb01d4004414982920022079c0f30011060600a86ba827b04f4004417b90d600220bcc293001105d60c8800882e700540c0417184e200220b6c015143d022600a808882d70ffc0044167998a0022031c0630011058e1d6800882bf320400441558ce600220a1caa90011043e087800882732544004413187560022096c19f001104a64a98008823323fc004410d981e0022081cb59001103be5a7800881cf29e400440e584ae0022069c5e9001102ee0ff80088157081c00440a9802a07ea052c24f001102362f780088107167c004407d8b42002203dc579001100de1d1800880370e9400440178b5a002200ac57f0013005c004837d002a26f40464017802a02940414009803600dc00480a300c2006c0048773014600dc00b8015011a05cc22b8a810bfe034c12a820d041e05945c082250b9617640f7804911e5002601b8017002a002416d807b00fa04a43ee80df043901f600b8015131a02aa03dc009001600da004c0090eb61f1405d8807025201f43ee4009806e005c00a808d02e6002412a8a81137a08341dd822503de09ac46b80f908ba0e2c5a2810d0ded002603d808d008e01f4094800880fb005415d8173015101ee00b8015131a01ea01bc017002a00dc03e80e5011a005c00a80e703121934187879f01be0022073c30f02f1039600a8017131a020201bc017002a01f40b9817d002e005401b898d0f4900de00b8015011a06d45f380e90f061f6415d82d5026a1b7c0d7810310f600da055c0150106201a02ec2390fbd013e18787e280570c3c3f54027897a12cc41a401b802e023400d802b05b603bc2798ab111a601345258399163a288200dc015011a005c2798375161e03942328c95051a03d42c1846f13be18ac027802b05b6006c013402b811a005c00a84f301ea277c027846f0c56160c1468375161e039402380278c061e843bc8694802f0054013802b002e029442e401780ba005a013c0e7004e026c00b817302f5009e08c8027002e05cc0554119802e05cc27f80ab801629240be87d8802f00ac051811901ea223400b4037811a07cc00a84ef0d7e1dac3bd85fd04162afc30d80ab0db1005e00a808d005632543fa80a302e61f1410e899d11ba1fe41cc8073002e00dc0f782d5010a2a0208cc015005632540518173019a038652a8057900e270402b40858c520afc1608a710506086a02bc17f0fb900ae00a808d010a015c5dd801501c205cc0418807084a222c2a0874903fa04a43ee802b17fe1f1202bc015011a2eec07080150106201c02b80cc810b04b4070808d010a00540b98083100e10940bf87dd0232005404187f9011a271c01a40e1811a0214070412d802a02340968bbb010504b605d80e1100e026c02bc17300ad04a60b9817e8233005432e808d17fe065c4de87cb077a1f4a070c01502e605f403d40a58ca2029205dc085011902964b1808c810b2eec00a40818f06209c0a887a480fb1fd43ad8151019901a635c86d8804f279c0464015826201a404688270f06005403e8081004e0292040c0690f4a02140f7808100d201f400a800b0fb205cc12a80bb0041026604c8112817701cc25e8231041a223406e81be810b01a400a800b111e1f62040c01500d2217404087a500fa00540468085014b1f64048c1b3028d02164138783004d020607a800b19a501be2798b4d13a501a60b9817d0029018600587d080ab1e5c5e387ca80a3070448e81df056e022c09f8050802b0154052801480ab00544e6807c80a3080412e4015802a046403e808d00a206ec1b3836305460aac0bf8009064622440f9856f186a0204341837d0175014600a807d023202340dd817f133e002200ac11900ae0052013c0e9004d005600a80a3023201f4046879100a212541e1806f0f8a06cc06a817f0fba0af402a87f9097a01cc0c985d3025a024413780610e9101563e2808d0ade1fd41e2843702da31141de89cf16ee0e3c2d7820d00aa01a411b839b03ae0982037c56f0fea1d6c15d887f02fe1f744488bd903f207cc277871100de16140708085086a13dc3118375055903862b7816d107e17ec394406f8b9617642c0877b0dce3132028c7910232) (ReplayFast.packedGroup 6 0x1a1438e86d30dda1bf40b680330f960ef461d8c830002044201ec015002600fc00485ff01362f1c020830f13821f8c3da803c8083002441d87b50fb100fe5f78009002a004c0be85ff007e026c41d83bd1876100c2d5810102160c7410682f10fb100fe00a80090bfe2d743288ac50a462e2464786850dfa00cc01e8009030e1ed43cb89c10fc500f63c687cb01d231d441f403382e6083c00f401580260054019825f17fe1fac0c38bef061e2192019c033001600f45f7803f00c21f6407a81ca807f2ffc52487e9061e217201ecbef00120f045f8803f007a1f6201fc3e301ee019201ec4b508b204e40e782bb111a0b4406e81ef0ab20574092848f018204c4212811b048e01ec3b687b0806705f4019803b80161f645ff81768067002c0be8032804f19442ff8c2f158a2eac5c48c8f004d00ce32885ff0d2629c4509818f09da14040de852717121cf200ac01300661ddc01d801510ca0c3c01f403b830e00fa019c5ff002600cc5f7809b01d20b4c44686290c5a29c42d3877916ba0b640fa8096806705f4019803d0ca219e427f879d138200ea019c17d006600f63d289c102ed00ce00980090782194422c84af0bfe1a4c33c851509c212944d48124804f063c36340158bbe194412d8a71158a19ec15082a9031e131c3588b708027005400580150026009c08b81b50366079c07482d3026a0ae44ca4027802a002400580211882061c4fc8be70f1d0056009802700b605f41878049086e16ec00489f5008e14a409982d317b20b4406e80f103e21b0c35f8a010e3600f43e181a1002a0c7409f809f013a21ec0d58682802b10dc0ef8033002a1f4a01ec17d026600244fa8437061e017c0278041034200f4028405f863a1d8c09f404f886e077c01987eb002b0ef40278014809314a4004880b0ece1f2c3f182d301e2038c0d08ce303e21b0c35f803d00be188c2f081950cc2012202fc6c3086a10f4372809e80a316ec028405b804e016c3c689c10151016e0be800900aa10dc2dd89f5008e2f64446888f01d203c40f886c30d7e0c3c3c78041034200f4028c1830189013e21b840710f6033c311403383be05240e0805104ba0ddc28a8b86804f00240138047005727d421b802109f22ea45c48bad13ee0dd42a7862503561b245f18b7c804f002441d8c41001227e40c387e2802704cc00940198bfe059421b8b81008a016a009c0190016004c00c830f0bfe2d740138c21086e011401f864d02a20622013c009009e27043cb401980260064004802710661dcc40b87d1005605f2013c0090bfe05f401387cb0f8e1d4c21b816500c5009e2ff812f0576115c44680f101c6011c5ae82d1005607c401388350d7e00cc36886d900be10f41548077037202b2031cb8100b718842dd85e10b9e0aa455086c903562dba015c5ff02ca10dc5c086210b7617842e782a900d21be200cc013008e00244fa801902a21e3200cc5ff001205f402a888f086e099c5c040138012263401040098032002c00c8013039e12fc015800880270064005801900b6004c187813300e6005c3e887e9111a037444881ef17b608dc045820d038a06fa02dc1750033004c00c814900b600bc00980190162016c009817d005603a42ff806300de2d741f18149078a02045388ac5010e0c744d8884709c2125c34681350b9206940a5861c80df2ba4065406381d2018a02dc01300320742015c01307c602340a480f306be10940d7828880330064009805b0056045c3c68a490f3900ae00c801300b6077c0a480e9036a00ac08e85150a9213cc031c30f113a1fa2015c01901d204cc51840198026016c00c81170f1a0aec16980dd03362e4405540198026016c0ef81490032079c0fb819b051e183c1bb808f012a074a00cc019002627045b580a88033004c00c80e90055016e038805b06ba018c16d806f0a3a037c56286250cb2196c5e48c35194e253c0c5877910c21d62037c06f10ad00ae44e802a810318a44f9407180c6004c326818901d22ae42ff8b5d02a1018e02d85ff16ba011c5a681511459016e0098019061e329c01f851d1946037c0a8878e807f1e7c4e087ea8033066c00b801b025a12c4283850f038609ea009c01300e205d4009c0630f4a004c040801910ba27043f881ad14921f64017c12b00b500660408013007e0f0c00c802e8103018c3d2808101062172043ca71158a2bd456d85a315bd020e03189c10bfe209c0bb8cab149227cc0428bc48103018c3d28013003603cc2ff80e9104e005c040888d05a60b64314862d03ea0422040c0e5033e01f2031c06300e205d403140718016004c0e784bf0013005c0398887001203fa031c06314aa01ae3ce80e905a618a415e8677050e1fa201dc1870fd100be009823d06be03cc00d819313de05ac320863d08ba03f4017803b0a8a0f64041813f0882337c124406380c60f0c0098081006e006600984c5047a0d7c079801b002e03b40a183d700e201ac297813f070e09040c880fd003216f4094408180261944661803786be064c0b5864108ba00da031c013007e28bc096403f86be116408380f3047a05a410481c10b36070c09f8250806f05e407e4013806e004c005817501ad004e01b84f9142a004a01bc037007e1e9443288270f062dac3ec8151012100fe01f801709f2018c50a810c80c7006c27c8be70f1a))) (q (q (ReplayFast.packedGroup 6 0x34003888d00220b4c316817f018614a42ff883f0069001e001800501ba227450e80070fe21f640ba801b0021001e001800501ba0b640f782d30c5a18a450e80fb001a12141fe8a0d0cee05c4270817b09160e2c0088007006a0ef4309883e800f000c005800501ba283427082d903de03ec1fe817102f6287407c82d300220034242848b07062eac6478b890c5a30d415f889d15ee1f1c3e18685066e055405e87030ef21da40e08213139e097a002c00500060034212815d090a124c09880650126123431b8b490362222c0af85e50292002c05d81ed02b2098c527824b04a60a9c0508360800b000c006815d090a05d40038011001e13140028b010fb200d40ac83bd04321ed40a981cd0366063424740058006001400684e102ea00441e08465171228bc50689370cf22eac0788c8f02d20b44312816f04be273c1de81d90169003e0018175002200340ae8485115e057c0928493091a2d242f2825f071604c422580bb077a0f2c64d81ed085e14540ad4007800605d41e0800b001a0b6c2ae888f008e22340148007104e20ec10b80a702d20ca443283bd020a2d8c35f8af70d55001e00180050016223c446802903de0b6c0238175001e138450a87bb000e202a007c00300160b6c02382bb001a057424288af02be124c5a485e5026207b44548a3b165a085402e827c8017000c000800b002e000c000800d090a1094445815f0e9202ec0b3815d169204c40f68159001d002e0018001002e0004001800d02ba1214403800b0eb61fd45c48c8f17561a1437686fd153e00643e2821d02b20ef410c801502a606cc10f848d091e06dc0c64019800a0aec03f888d02e603c4071820f0131003600c81bb130a00640068003000205d40dd836705560d8c13c8197029227d443d801d002210dc4d68b6f008a0514270818f0d921a3435885750bf609cc3a0883f034500760028bd903760d9c155836304f20b6c15d888f16822234023802903021abc10781050dde007c4f881130bf6125c0ee400d800600340ba80208033000c000800b0fea008c00c80250f8a087400e81ef024e1a5a012c001001a01d4403402380020034403819f00ea00760018001001610dc006880708ca1f1410e80d5077a2ddc6228a0500960e2c012816f12b6043c064401b806a1ed40934017943a03543e2400d801a13e405b4011800600c43e5400d8002000c33a875b001605d4015400b8002000c0ba87f8800b04bc001c00100220014051800300ce295404d40058016005c00880050135002e0058011000a003200bc00b139a0042006c7930e9609f2005c0010016006c00b800d012602340cb8042802f006c008800b003a1e4c3a587bb17562e2464786850e062a7c00b83c10f2e05a43cf83bd020a048463a8052802f004407980b3002d007600280108037004400e800d029202ba00bc19f0036005a00ec01109f2189c1678797003619f42e4819f002f005c03e400d801a1e92008c001004e1e4400580e900460ff440381491196023400e80a3141e1384346888d01a600443e240098366002200ec0010016232c0468149003a003c069801183660024008402380021e4401180e10145008e0008027001600bc0118806805f052446581971099008e000879101d2009c3ad87f5111a0b4c15f82c1141a0b645c48bab191e13840c086b7006e008c42986f10ff204ec09b8cb1034e0452013c0010f22002c01380011882201c0a481b510f61d6c3fa80e913822234026897105a60b643ee87c502020ae431682bf03ea06cc0f282fb041a169c2fc85fb00721dac28a84e71909009e0008be700ad0076000814900b22132005c001019a002c4dc80010bfe1fd407482d3111a18b42d382d903ea0212005c001019a001400080cd13821f7400580a314aa0072005c001019a27043ee800b003b05fc006400b8002033407485ff0fea2f9c5cb84e1004e0b4c01b862d107e002a009c2d30bfe18a431682bf14e2169c3bc821a801b0004063400b800200143fc400987ee0a12000c02f0016004c000802f006608f4006813f0476022c0f5852904460c7403681cf001200743ec803b00f2220c030401d85a207bc4da8230801b01b40e7823d00120f044b4837701160ac411f811f048200742fc8ccd051e2acc242807b07da0fdc0e6825d0c72058c11580e7076a308c006814f02020664294800905a603d442b8c3b106500ee0468149078205a410481c1096a15642b4822d05be28a40ce810e8067004c017800100120f0401e803b03d604fc01981c8807b01b40e7823d00120f0452a825506ee0c7409f803d0066018201ec88d01ba053201dc1cf028100ce0b48078805f00040098033007a00bc01d81491256091a01ec0130066026c07489c1111a1f0c18787d88067004c000823d0cea071c019403b83ce08f412a812b06ed00ce004801300020f040238a55191e2e24035816900aa00cc3c9878d0f3e223444783bd020a0482019cbc701d21f1c3e982d3141a18bc06d40158f6a009a000c013002a00f4000800b0bfe073c0048b5d00660f8c187803b077a2c5c61d8c7f0806012c2d58577063a0b7405c83770e020a7413b86b880771f2c5ff87e2806717fc41d87d9077a30ec20182dd0b55000600a803d17de05f401d8a55001619442ff812f00122b14291852516ba061c5c48c8f0a52) (ReplayFast.packedGroup 3 0x4400182a710ea0d9c0c28009001a001c57b889d05a61e0c3be830080072f64004800d000e004c1698783104e1f6415f8003030200b40074005800a019a001c0350005001e524800680273294003401186ca001a007c8dd000d002e2398006801303d40034001800e0004007800b02921fd40098a1b00221384049868d011a034c5248a9d00121f12009c0070002000c524821c8023001c07a895712862924009400f8266001a006ca55000d002e003800114aa201a003c0050002028a002c00b000a037416c8af705a618b461a888d113a001c153887503ea0d9c3bc81850eaa0c04075881c800f000c0ba800501ba)) (q (ReplayFast.packedGroup 1 0x1c44e82d30c5a30d43bc83008007000c00080050022024c0468149032e05fc34684e10a0a0024009889d05a607bc548862f021e0e2c00540038002) (ReplayFast.packedGroup 0 0x2004400182a715ee0d841b381850012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479494 : (runProg 6 (evenMask 217) (s2479494,get4 s2479494 0) p2479494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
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
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3905 := (m.pairC 2 0 26 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3911 := (m.pairC 2 0 32 0 (by decide))
  have Z3912 := (m.pairC 2 0 32 1 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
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
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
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
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h14 h26 h28 h30 h44 h51 h56 h58 h59 h60 h64 h84 h90 h92 h94 h122
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u115 := (R u51 Z2594 51)
  have u52 := (R u60 (R u56 (R u51 Z2652 51) 56) 60)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) 60) u64 64)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u150 := (R Z3528 u207 207)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479494 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4071,(R u1 Z5 1),(R u1 Z5 1)⟩,Z897,(R u37 Z1908 37),(R u56 (R u51 Z2813 51) 56)⟩,⟨(R (R Z297 u69 69) u78 78),(R u7 Z1145 7),Z2152,Z3192⟩,⟨Z493,(R (R Z1469 u30 30) u157 157),(R u14 Z2349 14),Z3500⟩,⟨(R u7 Z707 7),(R u37 (R u1 Z1678 1) 37),Z2548,Z3928⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4090,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1000 84),(R u37 (R u7 Z1971 7) 37),(R (R (R u56 (R Z2884 u52 52) 56) u64 64) u184 184)⟩,⟨(R u7 Z339 7),(R u56 Z1186 56),Z2203,Z3259⟩,⟨Z529,Z1555,Z2392,Z3644⟩,⟨(R u71 Z749 71),Z1749,(R Z2593 u122 122),Z3953⟩⟩,⟨⟨⟨Z87,Z4115,Z87,Z87⟩,Z1028,Z2048,(R u121 Z2942 121)⟩,⟨Z386,(R u57 (R u26 Z1245 26) 57),(R Z2270 u124 124),Z3321⟩,⟨Z576,Z1579,Z2435,Z3757⟩,⟨Z777,(R Z1814 u115 115),(R u101 Z2738 101),Z4016⟩⟩,⟨⟨⟨Z178,Z4140,Z178,Z178⟩,Z1077,(R u121 Z2106 121),(R u57 Z3124 57)⟩,⟨Z444,(R (R (R Z1364 u28 28) u59 59) u155 155),Z2329,Z3384⟩,⟨(R u14 Z609 14),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2482,Z3912⟩,⟨(R u1 Z830 1),Z1870,(R u56 Z2769 56),Z4052⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4078,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z909,(R u37 Z1913 37),(R u51 Z2824 51)⟩,⟨(R u7 (R Z317 u5 5) 7),(R u71 Z1158 71),Z2161,(R u94 Z3200 94)⟩,⟨Z500,(R u94 Z1475 94),Z2366,Z3521⟩,⟨(R u7 Z720 7),(R u101 (R u65 Z1704 65) 101),(R (R (R Z2565 u52 52) u58 58) u178 178),Z3938⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4100,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z1008 84),(R u101 (R u71 Z1997 71) 101),(R u57 Z2925 57)⟩,⟨(R u7 Z343 7),(R u56 Z1198 56),Z2220,Z3263⟩,⟨Z540,Z1559,Z2406,Z3663⟩,⟨(R u14 Z761 14),Z1754,(R (R (R (R u51 Z2618 51) u52 52) u59 59) u179 179),Z4000⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4119,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1054,(R Z2061 u120 120),(R u121 Z3037 121)⟩,⟨(R u1 Z395 1),(R u121 Z1276 121),(R u37 Z2281 37),Z3325⟩,⟨Z585,Z1585,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3868⟩,⟨Z794,Z1831,Z2753,Z4037⟩⟩,⟨⟨⟨Z182,Z4147,Z182,Z182⟩,(R (R Z1097 u30 30) u150 150),Z2126,(R u121 Z3138 121)⟩,⟨(R u26 (R u14 Z452 14) 26),Z1381,Z2335,Z3422⟩,⟨Z644,(R u94 Z1634 94),Z2486,Z3916⟩,⟨(R u65 Z849 65),(R u101 Z1890 101),Z2784,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4082,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u51 Z935 51),(R u101 Z1936 101),(R (R Z2857 u115 115) u120 120)⟩,⟨(R u71 Z327 71),(R u71 Z1167 71),(R Z2168 u122 122),Z3231⟩,⟨Z514,(R u94 Z1535 94),(R Z2377 u78 78),Z3547⟩,⟨(R u71 Z733 71),Z1726,Z2577,Z3945⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4104,(R u65 Z64 65),(R u65 Z64 65)⟩,(R (R u84 Z1017 84) u92 92),Z2022,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨(R u71 Z362 71),(R u84 Z1213 84),Z2251,Z3306⟩,⟨Z548,Z1564,Z2414,Z3690⟩,⟨Z768,Z1758,Z2700,Z4004⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4129,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1062,(R u57 Z2074 57),(R u57 Z3106 57)⟩,⟨(R u65 Z415 65),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R u37 Z2291 37),Z3352⟩,⟨Z594,Z1590,Z2463,Z3902⟩,⟨Z804,(R (R (R Z1844 u44 44) u52 52) u164 164),Z2758,Z4041⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4157,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1125,(R (R (R Z2141 u44 44) u58 58) u170 170),(R u121 Z3149 121)⟩,⟨(R u26 (R u14 Z457 14) 26),(R Z1388 u92 92),Z2341,Z3430⟩,⟨(R u14 Z653 14),(R u94 Z1646 94),(R u57 Z2493 57),Z3920⟩,⟨(R u26 Z869 26),(R u101 Z1896 101),Z2797,Z4063⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4086,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u84 Z948 84),(R u101 Z1940 101),(R u56 Z2875 56)⟩,⟨(R u71 Z332 71),(R u71 Z1175 71),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z522,(R u94 (R (R Z1551 u78 78) u90 90) 94),Z2385,Z3613⟩,⟨(R u71 Z742 71),Z1732,(R Z2588 u122 122),Z3949⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4108,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R u84 Z1021 84) u92 92),Z2029,(R u121 Z2938 121)⟩,⟨(R u71 Z367 71),Z1235,Z2260,(R (R Z3316 u120 120) u124 124)⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1569,Z2427,Z3752⟩,⟨(R u14 Z773 14),Z1763,(R u37 Z2719 37),Z4009⟩⟩,⟨⟨⟨Z159,Z4133,Z159,Z159⟩,(R Z1073 u69 69),(R u121 Z2093 121),(R u57 Z3116 57)⟩,⟨(R u65 Z431 65),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R u101 Z2313 101),Z3372⟩,⟨(R Z598 u92 92),Z1598,Z2471,Z3908⟩,⟨(R u1 Z814 1),Z1866,(R u56 Z2765 56),Z4048⟩⟩,⟨⟨(R Z270 u5 5),(R u7 Z1137 7),Z2145,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z470,(R Z1392 u92 92),(R u14 Z2345 14),Z3488⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1659,(R u121 Z2519 121),Z3924⟩,⟨(R u26 Z884 26),(R u101 (R Z1904 u69 69) 101),Z2806,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4072,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u84 Z902 84),(R u37 Z1909 37),(R u56 Z2815 56)⟩,⟨(R (R Z298 u69 69) u78 78),(R u7 Z1146 7),Z2154,(R u94 Z3193 94)⟩,⟨Z496,(R (R Z1470 u30 30) u157 157),Z2356,Z3501⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1692 65) 101),Z2560,Z3935⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4091,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u84 Z1002 84),(R u37 (R u7 Z1973 7) 37),(R (R (R u56 (R Z2885 u52 52) 56) u64 64) u184 184)⟩,⟨(R u7 Z340 7),(R u56 Z1191 56),Z2217,Z3260⟩,⟨Z531,Z1556,Z2394,Z3645⟩,⟨(R u71 Z751 71),Z1750,(R u51 Z2613 51),Z3954⟩⟩,⟨⟨⟨Z88,Z4116,Z88,Z88⟩,Z1032,Z2055,(R u121 Z2943 121)⟩,⟨Z387,(R u57 Z1248 57),(R Z2274 u124 124),Z3322⟩,⟨Z577,Z1580,Z2439,Z3823⟩,⟨Z778,(R Z1817 u115 115),(R u101 Z2740 101),Z4034⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4141,(R u84 Z179 84),(R u84 Z179 84)⟩,Z1083,Z2112,(R u121 Z3132 121)⟩,⟨(R u26 (R u14 Z446 14) 26),(R (R (R Z1365 u28 28) u59 59) u155 155),Z2330,Z3385⟩,⟨(R Z625 u5 5),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2483,Z3913⟩,⟨(R u65 Z840 65),(R u37 Z1873 37),Z2770,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4079,(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z915 u90 90),(R u101 Z1932 101),Z2847⟩,⟨(R u71 Z319 71),(R u71 Z1161 71),(R Z2164 u122 122),(R u94 Z3204 94)⟩,⟨Z503,Z1499,Z2367,Z3524⟩,⟨(R u7 Z722 7),Z1712,(R (R (R Z2567 u52 52) u58 58) u178 178),Z3941⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4101,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1009 84),(R u101 (R u71 Z1999 71) 101),(R u57 Z2926 57)⟩,⟨(R u7 Z344 7),(R u56 Z1202 56),Z2221,Z3293⟩,⟨Z541,Z1560,Z2408,Z3665⟩,⟨(R u14 Z762 14),Z1755,(R (R (R (R u51 Z2619 51) u52 52) u59 59) u179 179),Z4001⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4120,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1056,Z2064,(R u121 Z3038 121)⟩,⟨(R u1 Z396 1),(R u121 Z1277 121),(R u37 Z2285 37),Z3327⟩,⟨Z587,Z1586,(R (R Z2459 u64 64) u176 176),Z3895⟩,⟨Z801,(R (R (R Z1839 u44 44) u52 52) u164 164),(R u56 Z2754 56),Z4038⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4151,(R u84 Z183 84),(R u84 Z183 84)⟩,(R u94 Z1107 94),Z2135,(R u121 Z3142 121)⟩,⟨(R u14 Z453 14),Z1384,(R u14 Z2336 14),Z3424⟩,⟨(R (R Z646 u69 69) u78 78),(R u94 Z1635 94),Z2487,Z3917⟩,⟨(R u65 Z853 65),(R u101 Z1891 101),Z2786,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4083,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z938 u20 20),(R u101 Z1937 101),(R u56 Z2862 56)⟩,⟨(R u71 Z328 71),(R u71 Z1169 71),(R Z2169 u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z515,(R u94 Z1541 94),(R Z2379 u78 78),Z3551⟩,⟨(R u71 Z736 71),Z1727,Z2579,Z3946⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4105,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R u84 Z1018 84) u92 92),(R u56 Z2023 56),(R u121 Z2935 121)⟩,⟨(R u71 Z363 71),(R u84 Z1219 84),Z2253,(R (R Z3311 u120 120) u124 124)⟩,⟨(R (R Z567 u28 28) u140 140),Z1565,Z2415,Z3703⟩,⟨(R u14 Z770 14),Z1759,(R u37 Z2703 37),Z4005⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4130,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1067,(R u57 Z2076 57),(R u57 Z3110 57)⟩,⟨(R u65 Z418 65),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R Z2299 u173 173),Z3353⟩,⟨(R Z595 u92 92),Z1591,Z2464,Z3905⟩,⟨(R Z806 u78 78),Z1856,Z2760,Z4042⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4167,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1129,(R (R Z2142 u58 58) u170 170),(R u121 Z3150 121)⟩,⟨(R u14 Z458 14),(R Z1389 u92 92),(R u14 Z2342 14),Z3443⟩,⟨(R u14 Z659 14),(R u94 Z1647 94),(R u57 Z2497 57),Z3921⟩,⟨(R u26 Z873 26),(R u101 Z1898 101),Z2798,Z4064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4087,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z969 u115 115),(R u101 Z1941 101),(R (R (R u56 (R Z2880 u52 52) 56) u64 64) u184 184)⟩,⟨(R u71 (R Z333 u69 69) 71),Z1177,(R (R (R Z2193 u44 44) u59 59) u171 171),Z3247⟩,⟨Z523,(R u94 (R (R Z1552 u78 78) u90 90) 94),Z2386,Z3632⟩,⟨(R u71 Z745 71),Z1734,(R Z2589 u122 122),Z3950⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4112,(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R u84 Z1022 84) u92 92),(R u56 Z2030 56),(R u121 Z2939 121)⟩,⟨(R u71 Z368 71),(R u57 (R u26 Z1239 26) 57),Z2262,Z3317⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1571,Z2430,Z3753⟩,⟨(R u14 Z774 14),Z1765,(R Z2722 u181 181),Z4010⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4134,(R Z162 u20 20),(R Z162 u20 20)⟩,(R Z1074 u69 69),(R u121 Z2096 121),(R u57 Z3117 57)⟩,⟨Z436,Z1341,(R u101 Z2317 101),Z3373⟩,⟨Z599,Z1603,Z2475,Z3909⟩,⟨(R u1 Z817 1),Z1867,(R u56 Z2766 56),Z4049⟩⟩,⟨⟨Z285,(R u7 Z1139 7),Z2147,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z481,Z1393,Z2346,Z3489⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),(R u37 (R u1 Z1666 1) 37),(R u121 Z2523 121),Z3925⟩,⟨(R Z887 u20 20),Z1905,(R u56 (R u51 Z2807 51) 56),Z4068⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4073,(R u1 Z7 1),(R u1 Z7 1)⟩,(R u84 Z903 84),(R u37 Z1910 37),(R u51 Z2817 51)⟩,⟨(R u7 Z304 7),(R u7 Z1148 7),Z2156,(R u94 Z3194 94)⟩,⟨Z497,(R (R Z1471 u30 30) u157 157),Z2358,Z3505⟩,⟨(R u7 Z713 7),(R u101 (R u65 Z1698 65) 101),(R (R (R Z2562 u52 52) u58 58) u178 178),Z3936⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1003 84),(R u37 (R u7 Z1974 7) 37),(R u57 Z2923 57)⟩,⟨(R u7 Z341 7),Z1196,Z2218,Z3261⟩,⟨Z535,Z1557,Z2401,Z3651⟩,⟨Z758,Z1752,(R (R (R (R u51 Z2615 51) u52 52) u59 59) u179 179),Z3958⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4117,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1046 u5 5),(R Z2058 u120 120),(R u121 Z2944 121)⟩,⟨(R u1 Z389 1),(R u57 Z1253 57),Z2276,Z3323⟩,⟨Z579,Z1583,Z2444,Z3854⟩,⟨Z790,Z1818,(R u101 Z2742 101),Z4035⟩⟩,⟨⟨⟨Z180,Z4145,Z180,Z180⟩,Z1088,Z2117,(R u121 Z3136 121)⟩,⟨(R u14 Z447 14),Z1378,Z2332,Z3386⟩,⟨Z637,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2484,Z3914⟩,⟨(R u65 Z843 65),(R u37 (R Z1888 u5 5) 37),Z2771,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4080,(R u65 Z21 65),(R u65 Z21 65)⟩,Z917,(R u101 Z1933 101),(R (R Z2853 u115 115) u120 120)⟩,⟨(R u71 Z320 71),(R u71 Z1163 71),(R Z2166 u122 122),(R Z3205 u122 122)⟩,⟨Z509,(R u94 Z1528 94),Z2369,Z3525⟩,⟨(R u7 Z723 7),Z1723,Z2568,Z3943⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4102,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1012 84),(R u101 (R u71 Z2000 71) 101),(R u57 Z2927 57)⟩,⟨(R Z360 u136 136),(R Z1203 u20 20),Z2222,Z3294⟩,⟨Z545,Z1562,Z2409,Z3666⟩,⟨Z764,Z1756,(R u84 Z2689 84),Z4002⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4121,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1058,(R u57 Z2067 57),(R u121 Z3041 121)⟩,⟨(R u1 Z401 1),(R u121 Z1279 121),(R u37 Z2287 37),Z3328⟩,⟨Z590,Z1588,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3896⟩,⟨Z802,(R (R (R Z1842 u44 44) u52 52) u164 164),(R u56 Z2755 56),Z4039⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4152,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1118,(R (R (R Z2138 u44 44) u58 58) u170 170),(R u121 Z3143 121)⟩,⟨(R u26 Z454 26),Z1386,(R u14 Z2339 14),Z3425⟩,⟨(R (R Z647 u69 69) u78 78),(R u94 Z1636 94),Z2488,Z3918⟩,⟨Z859,(R u101 Z1892 101),Z2788,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4084,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z944 84),(R u101 Z1938 101),(R u56 Z2863 56)⟩,⟨(R u71 Z330 71),(R u71 Z1171 71),Z2170,(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z519,(R u94 (R (R Z1547 u78 78) u90 90) 94),Z2382,Z3610⟩,⟨(R u71 Z739 71),Z1728,Z2580,Z3947⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4106,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u84 Z1019 84),(R u56 Z2025 56),(R u121 Z2936 121)⟩,⟨(R u71 Z365 71),(R u84 Z1220 84),Z2256,(R (R Z3312 u120 120) u124 124)⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),Z1566,Z2418,Z3706⟩,⟨(R u14 Z771 14),Z1760,(R u37 Z2706 37),Z4007⟩⟩,⟨⟨⟨Z141,Z4131,Z141,Z141⟩,(R Z1070 u69 69),(R u57 Z2080 57),(R u57 Z3111 57)⟩,⟨(R u65 Z422 65),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R u101 Z2304 101),Z3357⟩,⟨(R Z596 u92 92),Z1592,Z2467,Z3906⟩,⟨(R Z808 u78 78),Z1861,Z2762,Z4043⟩⟩,⟨⟨Z189,(R u7 Z1132 7),(R (R (R Z2143 u44 44) u58 58) u170 170),Z3158⟩,⟨(R u26 (R u14 Z459 14) 26),(R Z1390 u92 92),Z2343,Z3445⟩,⟨(R u14 Z663 14),Z1652,(R u57 (R u51 Z2499 51) 57),Z3922⟩,⟨(R u26 Z881 26),(R u101 Z1899 101),Z2799,Z4065⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4088,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z997 84),Z1958,(R (R (R u56 (R Z2881 u52 52) 56) u64 64) u184 184)⟩,⟨Z334,Z1182,(R (R (R Z2194 u44 44) u59 59) u171 171),Z3253⟩,⟨Z525,Z1553,Z2388,Z3635⟩,⟨(R u71 Z746 71),Z1735,(R Z2591 u122 122),Z3951⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4113,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1023,(R u56 Z2031 56),(R u121 Z2940 121)⟩,⟨(R u71 Z369 71),(R u57 (R u26 Z1242 26) 57),Z2264,Z3318⟩,⟨Z573,Z1572,Z2432,Z3754⟩,⟨Z775,(R u51 Z1773 51),(R u101 Z2729 101),Z4011⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4138,(R Z164 u20 20),(R Z164 u20 20)⟩,(R Z1075 u69 69),(R u121 Z2100 121),(R u57 Z3118 57)⟩,⟨Z440,Z1358,(R u101 Z2320 101),Z3375⟩,⟨(R u14 Z602 14),Z1606,Z2477,Z3910⟩,⟨(R u1 Z819 1),Z1868,(R u56 Z2767 56),Z4050⟩⟩,⟨⟨Z289,(R u7 Z1141 7),Z2148,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R (R Z487 u78 78) u90 90),Z1447,(R u14 Z2347 14),Z3491⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),(R u37 (R u1 Z1672 1) 37),(R u121 Z2532 121),Z3926⟩,⟨(R u84 Z891 84),(R u37 Z1906 37),(R u56 Z2808 56),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4077,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u84 Z906 84),(R u37 Z1911 37),Z2821⟩,⟨(R u7 Z305 7),(R u7 Z1149 7),Z2158,(R u94 Z3199 94)⟩,⟨Z499,(R (R Z1472 u30 30) u157 157),Z2361,Z3506⟩,⟨(R u7 Z714 7),(R u101 (R u65 Z1703 65) 101),(R (R (R Z2563 u52 52) u58 58) u178 178),Z3937⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4099,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u84 Z1006 84),(R u101 (R u71 Z1988 71) 101),(R u57 Z2924 57)⟩,⟨(R u7 Z342 7),(R u56 Z1197 56),Z2219,Z3262⟩,⟨Z538,Z1558,Z2404,Z3661⟩,⟨(R u14 Z759 14),Z1753,(R (R (R (R u51 Z2616 51) u52 52) u59 59) u179 179),Z3959⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4118,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1050,(R Z2060 u120 120),(R (R u121 Z2945 121) u122 122)⟩,⟨(R u1 Z392 1),(R u121 Z1274 121),(R u37 Z2278 37),Z3324⟩,⟨Z581,Z1584,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3866⟩,⟨Z791,Z1819,Z2748,Z4036⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4146,(R u84 Z181 84),(R u84 Z181 84)⟩,Z1089,Z2124,(R u121 Z3137 121)⟩,⟨(R u26 Z450 26),Z1379,(R u14 Z2333 14),Z3390⟩,⟨Z638,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2485,Z3915⟩,⟨(R u65 Z845 65),(R u101 Z1889 101),Z2773,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4081,(R u65 Z22 65),(R u65 Z22 65)⟩,(R u51 Z932 51),(R u101 Z1934 101),(R (R Z2855 u115 115) u120 120)⟩,⟨(R u71 Z321 71),(R u71 Z1165 71),(R Z2167 u122 122),Z3211⟩,⟨Z512,(R u94 Z1530 94),Z2372,Z3545⟩,⟨(R u7 Z725 7),Z1724,Z2573,Z3944⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4103,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1015 84),Z2011,(R u57 Z2928 57)⟩,⟨(R u71 Z361 71),(R u84 Z1209 84),Z2250,Z3300⟩,⟨Z546,Z1563,Z2411,Z3670⟩,⟨Z765,Z1757,(R (R (R Z2694 u115 115) u120 120) u124 124),Z4003⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4128,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1060,(R u57 Z2070 57),Z3105⟩,⟨(R u1 Z402 1),(R u121 Z1280 121),(R u37 Z2290 37),Z3351⟩,⟨(R Z593 u92 92),Z1589,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3901⟩,⟨Z803,(R (R (R Z1843 u44 44) u52 52) u164 164),(R u56 Z2757 56),Z4040⟩⟩,⟨⟨⟨Z185,Z4156,Z185,Z185⟩,(R u94 Z1119 94),(R (R (R Z2140 u44 44) u58 58) u170 170),(R u121 Z3144 121)⟩,⟨(R u26 Z456 26),Z1387,Z2340,Z3427⟩,⟨(R (R Z649 u69 69) u78 78),Z1641,(R u57 (R u51 Z2490 51) 57),Z3919⟩,⟨Z864,(R u101 Z1895 101),Z2796,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4085,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z945 84),(R u101 Z1939 101),(R u56 Z2869 56)⟩,⟨(R u71 Z331 71),(R u71 Z1172 71),Z2188,(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z520,(R u94 (R (R Z1549 u78 78) u90 90) 94),Z2383,Z3612⟩,⟨(R u71 Z740 71),Z1729,Z2586,Z3948⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4107,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R u84 Z1020 84) u92 92),(R u56 Z2028 56),(R u121 Z2937 121)⟩,⟨(R u71 Z366 71),(R u84 Z1225 84),Z2258,(R (R Z3315 u120 120) u124 124)⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z1568,Z2420,Z3750⟩,⟨(R u14 Z772 14),Z1761,(R u37 Z2716 37),Z4008⟩⟩,⟨⟨⟨Z156,Z4132,Z156,Z156⟩,(R Z1072 u69 69),Z2086,(R u57 Z3112 57)⟩,⟨(R u65 Z424 65),(R (R (R (R u26 Z1313 26) u30 30) u58 58) u154 154),(R u101 Z2311 101),Z3359⟩,⟨(R Z597 u92 92),Z1597,Z2469,Z3907⟩,⟨Z811,Z1865,(R u56 Z2764 56),Z4044⟩⟩,⟨⟨(R u14 Z261 14),(R u7 Z1135 7),Z2144,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u26 Z460 26),(R Z1391 u92 92),(R u14 Z2344 14),Z3446⟩,⟨(R u14 Z665 14),(R Z1657 u92 92),(R u57 (R u51 Z2503 51) 57),Z3923⟩,⟨(R u26 Z882 26),(R u101 Z1901 101),(R Z2802 u120 120),Z4066⟩⟩⟩,⟨⟨⟨⟨Z35,Z4089,Z35,Z35⟩,(R u84 Z999 84),(R u37 (R u7 Z1962 7) 37),(R (R (R u56 Z2883 56) u64 64) u184 184)⟩,⟨(R u7 Z337 7),Z1184,(R (R (R Z2195 u44 44) u59 59) u171 171),Z3258⟩,⟨Z526,Z1554,Z2389,Z3641⟩,⟨(R u71 Z748 71),Z1737,(R Z2592 u122 122),Z3952⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4114,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1025,Z2033,(R u121 Z2941 121)⟩,⟨(R u71 Z370 71),(R u57 (R u26 Z1244 26) 57),Z2267,Z3319⟩,⟨Z574,Z1574,Z2434,Z3756⟩,⟨Z776,Z1787,(R u101 Z2736 101),Z4015⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4139,(R Z165 u20 20),(R Z165 u20 20)⟩,Z1076,(R u121 Z2102 121),(R u57 Z3123 57)⟩,⟨(R u26 Z443 26),(R (R (R Z1363 u28 28) u59 59) u155 155),Z2325,Z3382⟩,⟨(R u14 Z605 14),Z1614,Z2478,Z3911⟩,⟨(R u1 Z821 1),Z1869,(R u56 Z2768 56),Z4051⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u7 Z1143 7),Z2150,(R u94 Z3188 94)⟩,⟨(R (R Z491 u78 78) u90 90),(R (R Z1468 u30 30) u157 157),(R u14 Z2348 14),Z3495⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),(R u37 (R u1 Z1677 1) 37),Z2541,Z3927⟩,⟨(R u84 Z894 84),(R u37 Z1907 37),(R u56 (R u51 Z2811 51) 56),Z4070⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479494 ok2479494)
