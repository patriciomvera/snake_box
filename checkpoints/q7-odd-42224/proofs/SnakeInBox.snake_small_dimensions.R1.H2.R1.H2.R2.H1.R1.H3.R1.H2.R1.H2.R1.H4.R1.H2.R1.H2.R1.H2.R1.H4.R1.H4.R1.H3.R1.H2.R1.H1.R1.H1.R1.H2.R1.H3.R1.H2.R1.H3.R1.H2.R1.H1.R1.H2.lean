import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s2470677 : Store4 := (node (node (node (node (node (lf 286725) (lf 128104447402149) (lf 1761367) (lf 16980599003)) (node (lf 2214731785) (lf 3691405347) (lf 140202833862815) (lf 3211543)) (node (lf 396334361072533512) (lf 17114341567) (lf 9076870067985174806694) (lf 105563317338136)) (node (lf 123705863905425) (lf 1679555) (lf 16040730801) (lf 17047249022))) (node (node (lf 4630683653) (lf 15772000427) (lf 1777753) (lf 1153060609606910140)) (node (lf 5570207763) (lf 531458844581576726) (lf 1153045214564909264) (lf 3350935)) (node (lf 10671579283) (lf 4362584096) (lf 1925227) (lf 11274936360)) (node (lf 1351717) (lf 7315628109) (lf 811091) (lf 15436734566))) (node (node (lf 22541666164741) (lf 12819243183) (lf 1794139) (lf 9445881521099734106302)) (node (lf 10268876933) (lf 101717107875993) (lf 8634112179769926238370) (lf 3277139)) (node (lf 6375858207) (lf 9445602264933595480224) (lf 139104127639781) (lf 15302230116)) (node (lf 1026915284114751620) (lf 1827023) (lf 1859795) (lf 139653278580836))) (node (node (lf 1207006482650996740) (lf 11879702697) (lf 1826911) (lf 3187075)) (node (lf 100615985504407) (lf 139101174472877) (lf 61029808365639) (lf 1409159)) (node (lf 53328528793625) (lf 1630279) (lf 13503516619794991923246) (lf 12885491776)) (node (lf 100617059360931) (lf 6107586579) (lf 7986798647) (lf 100617059360931)))) (node (node (node (lf 1335429) (lf 128104447385737) (lf 4353854988144777773126) (lf 2089211)) (node (lf 5436219409) (lf 12282388627) (lf 1843297) (lf 3244315)) (node (lf 119307817394327) (lf 140200686117039) (lf 57731273498665) (lf 13892780056)) (node (lf 1008894837821472912) (lf 1925327) (lf 1153052362330144976) (lf 15033172040))) (node (node (lf 13221568645) (lf 6936768500368374268044) (lf 5973401673) (lf 69827243663423)) (node (lf 10403111059) (lf 105015642841255) (lf 9445746397715736690848) (lf 3211591)) (node (lf 119857371898002) (lf 106115691421873) (lf 8255299691) (lf 125355600674856)) (node (lf 6778331173) (lf 14027432077) (lf 2023669) (lf 17047347326))) (node (node (lf 40133852274697) (lf 12819226791) (lf 16846151899) (lf 9408965512754617893054)) (node (lf 47830433718291) (lf 101717040758936) (lf 486445941139456068) (lf 3342687)) (node (lf 12819112095) (lf 1630403) (lf 15906676941) (lf 105565330604086)) (node (lf 30239724216359) (lf 53331750395921) (lf 16980549861) (lf 30239724216359))) (node (node (lf 253969) (lf 11879686313) (lf 53332690001951) (lf 3260675)) (node (lf 118209782145171) (lf 35738356211743) (lf 4353927054535982596134) (lf 1105992)) (node (lf 6509830169) (lf 963883583311200390) (lf 17114718439) (lf 123158187999296)) (node (lf 8486285992611741450374) (lf 1728659) (lf 17114783927) (lf 8486285992611741450374)))) (node (node (node (lf 1335443) (lf 8560081976655523119240) (lf 122610110881991) (lf 68727664902236)) (node (lf 10805715081) (lf 409620) (lf 436900846807679008) (lf 3309863)) (node (lf 119309428007049) (lf 17114325175) (lf 7047258185) (lf 126454038577176)) (node (lf 6644080675) (lf 1053962173398220994) (lf 1153052362061512880) (lf 17046683720))) (node (node (lf 11074183301) (lf 8707709976289488437388) (lf 53332287234073) (lf 572024230804963390)) (node (lf 1220629) (lf 7010591510958326464662) (lf 7181492323) (lf 3162443)) (node (lf 2214846487) (lf 106115557171377) (lf 9224444023324234498218) (lf 12215222326)) (node (lf 125905424130211) (lf 1062963875027648652) (lf 2007219) (lf 138552827412566))) (node (node (lf 9740205152083120300036) (lf 35737416622121) (lf 1126021967331868826) (lf 17249067201)) (node (lf 47832446984211) (lf 1126004373065187498) (lf 9003074085041039229124) (lf 3244399)) (node (lf 14966579355) (lf 55530505183301) (lf 15906480301) (lf 13893025846)) (node (lf 10846928735012546469922) (lf 15101206733) (lf 1040503) (lf 10846928735012546469922))) (node (node (lf 1433745) (lf 106114751733905) (lf 105784551419033653416149022) (lf 3227913)) (node (lf 7896026205551422750854) (lf 69823216672815) (lf 135805726957799) (lf 15033491552)) (node (lf 35736342700049) (lf 40136939708425) (lf 140203773452463) (lf 139650862661696)) (node (lf 22542605918217) (lf 14161584277) (lf 2056315) (lf 22542605918217)))) (node (node (node (lf 1089541) (lf 96218878664867) (lf 9076798002144061571222) (lf 8389492828)) (node (lf 14027071633) (lf 34638307680279) (lf 123710025179297) (lf 3309873)) (node (lf 7969822186296669536392) (lf 140200551833759) (lf 128108608659625) (lf 100066832859176)) (node (lf 12013854883) (lf 7315529805) (lf 974899) (lf 15034081376))) (node (node (lf 1237127) (lf 4228243495) (lf 14564384921) (lf 141304358756543)) (node (lf 204821) (lf 9076653869361651826838) (lf 15369789603) (lf 3342667)) (node (lf 4228112411) (lf 141300197695649) (lf 1639370194860933196) (lf 1409103)) (node (lf 125905424130181) (lf 778319) (lf 2023603) (lf 138553498501216))) (node (node (lf 684626317392527492) (lf 97318524526761) (lf 68725987057741) (lf 141304224555201)) (node (lf 10256777044239291965458) (lf 1126004372394033306) (lf 9003074083391570215076) (lf 3187075)) (node (lf 1318945) (lf 15369609413) (lf 139104127393965) (lf 126456051843126)) (node (lf 100616656707747) (lf 1008921229322190992) (lf 8523800679) (lf 100616656707747))) (node (node (lf 1695903) (lf 1466419) (lf 140202833862875) (lf 3244303)) (node (lf 48930482233367) (lf 11732696719070564040734) (lf 9076870068535266394278) (lf 17046757502)) (node (lf 106113677910169) (lf 3837319128084159954952) (lf 16040960209) (lf 15033983072)) (node (lf 468396903785332744) (lf 134154915823764) (lf 8523833451) (lf 468396903785332744))))) (node (node (node (node (lf 141839281831940) (lf 97318121824393) (lf 52232641470487) (lf 2072827)) (node (lf 3288473609) (lf 3691405331) (lf 140202699612375) (lf 3227927)) (node (lf 84122774184073) (lf 106115691372719) (lf 1908841) (lf 13087473688)) (node (lf 123708011454617) (lf 1794253) (lf 17248919785) (lf 647240))) (node (node (lf 4630814725) (lf 11745452195) (lf 53332287348809) (lf 1139548161054703804)) (node (lf 3422740499) (lf 531454995955236886) (lf 1013431976446263456) (lf 3178821)) (node (lf 120407194820755) (lf 35738289045536) (lf 7449976939) (lf 13892911144)) (node (lf 2751766563) (lf 7315496973) (lf 811059) (lf 16912449615))) (node (node (lf 40133852209157) (lf 11745452199) (lf 6376104027) (lf 9445881521099733975230)) (node (lf 83572884127876) (lf 106115288604825) (lf 1876069) (lf 3244383)) (node (lf 3468267126628559306774) (lf 9445602264933327044768) (lf 130307900350637) (lf 15436447846)) (node (lf 1368103) (lf 1958095) (lf 1859763) (lf 138553901154406))) (node (node (lf 95117487743109) (lf 12953460911) (lf 53332690034775) (lf 3195139)) (node (lf 118208171548823) (lf 138551351550124) (lf 61029808365607) (lf 12214919222)) (node (lf 53330676293663) (lf 56630687899719) (lf 13503584176538449985582) (lf 12885549120)) (node (lf 127005875298467) (lf 1522266157846519826) (lf 7986667575) (lf 127005875298467)))) (node (node (node (lf 1597573) (lf 128105521160329) (lf 4353854988144777773078) (lf 2056427)) (node (lf 9731940489) (lf 1466531) (lf 53332690051105) (lf 3277083)) (node (lf 101715094462601) (lf 140200686117023) (lf 7047274569) (lf 117657945423896)) (node (lf 1008911880453079184) (lf 1794243) (lf 1153052362330144944) (lf 15301640264))) (node (node (lf 10000375941) (lf 8707709976289488486564) (lf 48934106505241) (lf 69826438225983)) (node (lf 12013756563) (lf 105015642742935) (lf 1153045214162190496) (lf 3227975)) (node (lf 6241394709) (lf 141300197744829) (lf 16846266603) (lf 126455112319016)) (node (lf 6778298373) (lf 15906480325) (lf 2056437) (lf 123159664394326))) (node (node (lf 40134926016521) (lf 16040452263) (lf 14967070875) (lf 17249067261)) (node (lf 30238650343447) (lf 105565532782744) (lf 486445941139456036) (lf 3244397)) (node (lf 14966595743) (lf 1728707) (lf 15906676909) (lf 13087719478)) (node (lf 56628003282983) (lf 53331750363153) (lf 2072821) (lf 56628003282983))) (node (node (lf 1216014783430770704) (lf 106114751766673) (lf 69825498701855) (lf 3326211)) (node (lf 118209782210711) (lf 69823350956087) (lf 4353900032388126785574) (lf 1105999)) (node (lf 4362346513) (lf 1035941177349128326) (lf 16040911023) (lf 125357211287616)) (node (lf 8486322024707295297670) (lf 14698602707) (lf 16577781975) (lf 8486322024707295297670)))) (node (node (node (lf 1597587) (lf 8560118005452542083208) (lf 122609976533143) (lf 8389607532)) (node (lf 11879456905) (lf 3355738132) (lf 436899747296051232) (lf 3326247)) (node (lf 6789122479188201341064) (lf 17114325167) (lf 7047258153) (lf 138548666662936)) (node (lf 11208532131) (lf 1679437) (lf 1153051262549885104) (lf 14362001487))) (node (node (lf 13221666949) (lf 3288719399) (lf 6510288921) (lf 572024230268092478)) (node (lf 1677893651) (lf 9076653869361651925158) (lf 6913024035) (lf 3195211)) (node (lf 4228128799) (lf 106115557171361) (lf 1941613) (lf 12886310976)) (node (lf 125905692565667) (lf 1695823) (lf 2056439) (lf 139652339056726))) (node (node (lf 92918464454789) (lf 35737416572945) (lf 68725987057755) (lf 141304358772929)) (node (lf 47832447049751) (lf 1126004373065187482) (lf 9003074085041039229092) (lf 3285391)) (node (lf 12819095703) (lf 55530236715013) (lf 139104127590605) (lf 117659958689846)) (node (lf 10847144907794660253730) (lf 123709085556881) (lf 974951) (lf 10847144907794660253730))) (node (node (lf 1302663) (lf 12953460905) (lf 105785658228184424664121374) (lf 3178765)) (node (lf 1253401) (lf 69823216672799) (lf 127008828350631) (lf 15301927012)) (node (lf 53328528744465) (lf 3837319128084159971396) (lf 9372022478413690945710) (lf 1597512)) (node (lf 26940786663433) (lf 14564237461) (lf 8523849851) (lf 26940786663433)))) (node (node (node (lf 1409359877) (lf 11745468587) (lf 9076770979996205891734) (lf 1153060609606975724)) (node (lf 14027202705) (lf 34638307581975) (lf 141302345490641) (lf 3211583)) (node (lf 7969822190145161576584) (lf 1581121) (lf 15638257833) (lf 105564391079976)) (node (lf 15235080355) (lf 5436448781) (lf 1007715) (lf 15301640271))) (node (node (lf 1368199) (lf 7449468967) (lf 123709622509721) (lf 140204578693311)) (node (lf 1677893637) (lf 9076653868811560468630) (lf 15772475619) (lf 3178833)) (node (lf 6375596059) (lf 7121298999747529801888) (lf 15906726117) (lf 1695916)) (node (lf 125905692565637) (lf 909391) (lf 2056419) (lf 139653010145376))) (node (node (lf 756683911430455428) (lf 106114751783085) (lf 6510321741) (lf 17248821441)) (node (lf 87421443301523) (lf 12953559213) (lf 9003074085041038983332) (lf 3219847)) (node (lf 4362346527) (lf 13758931077) (lf 1957999) (lf 138550679928886)) (node (lf 100617059377319) (lf 1728595) (lf 8523800663) (lf 100617059377319))) (node (node (lf 1695919) (lf 450611) (lf 123710025195679) (lf 3260687)) (node (lf 396334361072549908) (lf 12953575607) (lf 8781695141208057757862) (lf 92369177608216)) (node (lf 123705863954585) (lf 647245) (lf 17248936169) (lf 15302418532)) (node (lf 468400752277372936) (lf 1098997070428668052) (lf 8523833435) (lf 468400752277372936))))) (node (node (node (node (lf 1106053) (lf 101716168335497) (lf 47834326425623) (lf 17114816747)) (node (lf 5435957257) (lf 1499315) (lf 8265145767599913156766) (lf 3277079)) (node (lf 101715094462613) (lf 106115691372703) (lf 7047274597) (lf 10201137176)) (node (lf 123708011454609) (lf 1925325) (lf 15906709713) (lf 1695816))) (node (node (lf 10000343173) (lf 15772016811) (lf 6510288983) (lf 1153060609204256956)) (node (lf 10134659219) (lf 531458844581478422) (lf 1153045214564909216) (lf 3195205)) (node (lf 14698143899) (lf 4362469408) (lf 7315742819) (lf 117659019165736)) (node (lf 6778298403) (lf 14027432133) (lf 679987) (lf 16913129596))) (node (node (lf 40134925950981) (lf 12819226795) (lf 6241869907) (lf 9445881521099197104318)) (node (lf 1237015) (lf 105565532897448) (lf 59930162520101) (lf 3277151)) (node (lf 10805829787) (lf 9445602263833815416992) (lf 139104127639725) (lf 16912842876)) (node (lf 30239321546787) (lf 1712209) (lf 1728691) (lf 139653412798566))) (node (node (lf 112711552868493) (lf 106114751766697) (lf 69825498701915) (lf 3227907)) (node (lf 118209782161559) (lf 1564735) (lf 61029808136231) (lf 12886007872)) (node (lf 2214797329) (lf 1468220762757857351) (lf 16040943847) (lf 13893107776)) (node (lf 127005875364007) (lf 1761491) (lf 17114783975) (lf 127005875364007)))) (node (node (node (lf 1204359) (lf 6789194545579406164104) (lf 4353827965996922093590) (lf 2056411)) (node (lf 10805715085) (lf 1466515) (lf 436900847076180048) (lf 3178789)) (node (lf 119307280507017) (lf 12819292335) (lf 7047274537) (lf 123155503644696)) (node (lf 1335331) (lf 1925315) (lf 1071986469257216176) (lf 15435874376))) (node (node (lf 11074117765) (lf 8707655931444491223180) (lf 5973401625) (lf 572024230805094494)) (node (lf 14161240211) (lf 135802505322647) (lf 1859683) (lf 3260743)) (node (lf 50579682574356) (lf 141300197744817) (lf 16846282987) (lf 138549740404776)) (node (lf 10773348921001831055364) (lf 13758931085) (lf 2007267) (lf 125358687682646))) (node (node (lf 40134926082057) (lf 16040583343) (lf 14698569883) (lf 141304359002305)) (node (lf 47830836387863) (lf 16845873323) (lf 468429893160960036) (lf 3309933)) (node (lf 10671579287) (lf 1859779) (lf 16980484301) (lf 12214403126)) (node (lf 56628540153895) (lf 12396576851988690042896) (lf 2007269) (lf 56628540153895))) (node (node (lf 1187975) (lf 12953460909) (lf 69825364451415) (lf 3350935)) (node (lf 6715326495144419672198) (lf 69823350956079) (lf 4353927054535982366758) (lf 1695879)) (node (lf 6509830161) (lf 8486466157489704943750) (lf 17114718383) (lf 126456722931776)) (node (lf 1384489) (lf 14430134419) (lf 16577781943) (lf 1384489)))) (node (node (node (lf 1597603) (lf 8560118009301034123400) (lf 9076798002144061571270) (lf 8389607516)) (node (lf 14026940553) (lf 294932) (lf 123710025179345) (lf 3178801)) (node (lf 7969714099905612644488) (lf 17114325151) (lf 7047028777) (lf 139648178307096)) (node (lf 11476967587) (lf 5436448837) (lf 1007735) (lf 14362992726))) (node (node (lf 13221798021) (lf 4228259887) (lf 5973286937) (lf 572022031244836926)) (node (lf 172051) (lf 9076653869361651925142) (lf 15504023779) (lf 3244363)) (node (lf 6375612447) (lf 141300197728433) (lf 68726792478821) (lf 1597612)) (node (lf 95119098552453) (lf 663631) (lf 2023651) (lf 125359358771296))) (node (node (lf 92919001325701) (lf 1369121227842846736) (lf 6510321755) (lf 17249050849)) (node (lf 10256632915856673923090) (lf 1126004373065121946) (lf 8707908163813707907236) (lf 3342703)) (node (lf 14966579351) (lf 1459208065542299652) (lf 139104127590573) (lf 123157516910646)) (node (lf 10847144912193109418018) (lf 14027432081) (lf 974935) (lf 10847144912193109418018))) (node (node (lf 1433735) (lf 11879653521) (lf 105785658223678075989245982) (lf 3162383)) (node (lf 18143619768341) (lf 11732417495893667069982) (lf 131407143297191) (lf 15436144742)) (node (lf 53330676293657) (lf 3837319124235667931144) (lf 16040960233) (lf 1597519)) (node (lf 26940786647049) (lf 134154915823812) (lf 8389615723) (lf 26940786647049)))) (node (node (node (lf 2483101701) (lf 11611234467) (lf 9076798002144061472918) (lf 9445872513900345131196)) (node (lf 7674638256168252833928) (lf 279253416822489110) (lf 123710025113761) (lf 3244351)) (node (lf 7969822190145161560200) (lf 35738356162593) (lf 15638241449) (lf 13087604776)) (node (lf 15235113123) (lf 6241755205) (lf 1007699) (lf 15302516836))) (node (node (lf 1630343) (lf 7449600047) (lf 15101272217) (lf 140203773386943)) (node (lf 172037) (lf 106115288719529) (lf 15504007331) (lf 3211601)) (node (lf 4228112407) (lf 9445602264933595545776) (lf 16980484331) (lf 14362706006)) (node (lf 774711505958748292) (lf 1712335) (lf 2056403) (lf 126459138850916))) (node (node (lf 756688309476966532) (lf 11879702701) (lf 8389402717) (lf 1157564759124213952)) (node (lf 100615582834835) (lf 16980123837) (lf 1892455) (lf 10201653272)) (node (lf 6509830175) (lf 15369543813) (lf 69826438324327) (lf 139650191573046)) (node (lf 127005338443943) (lf 6107619411) (lf 8523800631) (lf 127005338443943))) (node (node (lf 927837191354318982) (lf 417827) (lf 140202833862871) (lf 3293455)) (node (lf 396330512580509704) (lf 12953575599) (lf 9076843046387410583718) (lf 11543969816)) (node (lf 123708011454623) (lf 745549) (lf 16040927441) (lf 15436636262)) (node (lf 468400752277356552) (lf 134154513055892) (lf 17114833147) (lf 468400752277356552))))) (node (node (node (node (lf 1204357) (lf 128104984289445) (lf 52232641372183) (lf 17114816731)) (node (lf 3288604689) (lf 12282388643) (lf 9371954918371161129118) (lf 3326231)) (node (lf 88520954929289) (lf 140200686117047) (lf 57731273498697) (lf 10201194520)) (node (lf 864779649745617040) (lf 1794255) (lf 17248886993) (lf 14362001480))) (node (node (lf 11074084997) (lf 1053937981860438178) (lf 53332287348761) (lf 2089087)) (node (lf 10403094675) (lf 135802505339063) (lf 1153045214564843680) (lf 3342661)) (node (lf 14698111123) (lf 106115691421881) (lf 7449960547) (lf 123156577386536)) (node (lf 2751766533) (lf 15906513101) (lf 549504032302579762) (lf 17046683727))) (node (node (lf 22541666230281) (lf 16040452267) (lf 14967070931) (lf 9445881518900173848766)) (node (lf 30238247673875) (lf 105565532897432) (lf 59930162274341) (lf 3318163)) (node (lf 10805829783) (lf 1614019) (lf 16980484325) (lf 17047060606)) (node (lf 56627600613411) (lf 53331750395977) (lf 9224480056518695862450) (lf 139654889193596))) (node (node (lf 112159850864772) (lf 97318390276241) (lf 69825498701911) (lf 3252619)) (node (lf 100615985488019) (lf 35738356211759) (lf 4353927054535982596166) (lf 1597575)) (node (lf 4362346521) (lf 1468229558850879559) (lf 17114718443) (lf 117660629778496)) (node (lf 6715398561535624495238) (lf 1794259) (lf 17114783959) (lf 6715398561535624495238)))) (node (node (node (lf 1335431) (lf 8560118009301034123428) (lf 4353854988144777674774) (lf 2072701)) (node (lf 14026940557) (lf 409636) (lf 436900847076180000) (lf 3211559)) (node (lf 119307280490633) (lf 12819292319) (lf 57731273269289) (lf 125354526933016)) (node (lf 2617548835) (lf 1925339) (lf 1153052362329948336) (lf 16912449608))) (node (node (lf 13221601413) (lf 8707709976289488486540) (lf 6510288969) (lf 572024230805094462)) (node (lf 7748434236364146507923) (lf 135801968320663) (lf 6913040483) (lf 3342663)) (node (lf 50579682574348) (lf 141300197744801) (lf 16040943787) (lf 139649252048936)) (node (lf 95119098552483) (lf 15906480269) (lf 2007251) (lf 126458199326806))) (node (node (lf 9740061028098951421956) (lf 1450033) (lf 16846119067) (lf 17249067233)) (node (lf 47832447000599) (lf 855787295240175770) (lf 486445941139210276) (lf 3211631)) (node (lf 12819095707) (lf 1613893) (lf 16980484269) (lf 12214460470)) (node (lf 56628540137507) (lf 12396644407632502292496) (lf 2023543) (lf 56628540137507))) (node (node (lf 1302673) (lf 11879686289) (lf 69825364418591) (lf 3178761)) (node (lf 7895918115861830975622) (lf 69823350956063) (lf 4353927053985891008550) (lf 14362402902)) (node (lf 6510092321) (lf 44535120453701) (lf 140203773485287) (lf 138551351017536)) (node (lf 26940786663461) (lf 14698569875) (lf 16577650871) (lf 26940786663461)))) (node (node (node (lf 873787397950718084) (lf 8560118009301034107016) (lf 8191327264458147414166) (lf 68727664902236)) (node (lf 11879587985) (lf 1499191) (lf 141302345490649) (lf 3244337)) (node (lf 7969822190145161576596) (lf 140200551833775) (lf 15638257893) (lf 11544100904)) (node (lf 11476983971) (lf 6241787981) (lf 974947) (lf 15033172047))) (node (node (lf 1122439) (lf 7449485359) (lf 15101272279) (lf 141304358985967)) (node (lf 1677893637) (lf 9076626847213796245654) (lf 15772459235) (lf 3293515)) (node (lf 2080595991) (lf 106115288670369) (lf 68726792429645) (lf 1409096)) (node (lf 125905692598437) (lf 647239) (lf 2023635) (lf 126458870415456))) (node (node (lf 92919001391241) (lf 1369129474381430800) (lf 8389369947) (lf 17249050817)) (node (lf 10256777031044749778962) (lf 1126003272882405530) (lf 9003056068993060733092) (lf 3252619)) (node (lf 14966841503) (lf 1459221259950268420) (lf 130307497500845) (lf 125356540198966)) (node (lf 96218610196643) (lf 15101206673) (lf 974903) (lf 96218610196643))) (node (node (lf 1433759) (lf 12953460881) (lf 123710025195735) (lf 3211535)) (node (lf 13745439023113) (lf 11732696719620923834398) (lf 9076870068535266394310) (lf 16912539772)) (node (lf 53330676293649) (lf 3837319128084159971336) (lf 17248936173) (lf 14362894422)) (node (lf 468400752277372964) (lf 118761350267028) (lf 8389615707) (lf 468400752277372964)))) (node (node (node (lf 2483200005) (lf 129204227498147) (lf 9076798001593970114710) (lf 1153060609606975676)) (node (lf 1543675923) (lf 531458844581576742) (lf 141302345490593) (lf 3277119)) (node (lf 1270064574955216914) (lf 4362584112) (lf 128108541542568) (lf 11274879016)) (node (lf 8338730055520019054755) (lf 7315497029) (lf 1007667) (lf 15435874383))) (node (node (lf 1122313) (lf 11879702695) (lf 123159866687640) (lf 9445881521099734106334)) (node (lf 10268876947) (lf 106115288719513) (lf 15772442787) (lf 3244369)) (node (lf 6375596055) (lf 9445602264933595545760) (lf 15906726061) (lf 15033794656)) (node (lf 1026913085091496068) (lf 1695943) (lf 2056371) (lf 138553766936676))) (node (node (lf 1155085) (lf 106114751783081) (lf 8389369933) (lf 3162371)) (node (lf 118207768879251) (lf 16980091053) (lf 61029942616103) (lf 11275395112)) (node (lf 35736342749209) (lf 1026932878448541828) (lf 69826438291503) (lf 13087801408)) (node (lf 127005875314855) (lf 5839151123) (lf 7986798679) (lf 127005875314855))) (node (node (lf 1187857) (lf 417811) (lf 123710025162911) (lf 3326223)) (node (lf 396334361072549896) (lf 12953575583) (lf 9076870068535266164902) (lf 100065759117336)) (node (lf 106113677861009) (lf 1486246157188972620) (lf 16040927409) (lf 16913031292)) (node (lf 92919941079177) (lf 134154915709076) (lf 16980599019) (lf 92919941079177))))))
set_option maxRecDepth 524288 in
private def p2470677 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x260e23e84a48cf719ec03548958006225434049818bd225fe304864892fb09fc13e81a70cc91a7e34f82f492f716d42d484d88cc7198c0014979839a07e24bbc4610c91090604b824092eb12e40cf49738b7613e24b8c5a3099525be07482b48cbf000c0d6865f0db21a3227ac4f5057525b6265896b8b460a4a4b4c481094e160426d425d84de097403e4967843a0b42367c21f033d1ace1bf85610d661b6c36749658bde03ac15a4963803219924b0c0e5082d257e03e895d850a00e401d82b092b70a144acc60b04420b424abc5670c81255637d81a90e1d066e2a584d48333066c0cc85c692a704a4169495185920d124a7c0c5118d25362a581b709a9107649287a8882f105c2db841c8d3f1a7c035467b8da619ea4a5c29b08190b5610d82cf85aa16fc16748df8ba2237a4a4c1a90e81251e13d87fc928b17542eb8752928715442c7494185b60d0249fc2e5068124f616d8301068124ee1618344927309ec3fc4937834223ea49ac21f0a6121ae15a82b301c221aa499c1db0565234e2e888d292630314205492f860a0c0c03e492d8602136a495c5bd0c7d203640685150a161caa406c80d0e3d20fe138883e8c8f0c5c18c807c8c8b015c04e44db8c8e16cc32244d589b616b426a492991120a3a493c8fb0ea924962f98614924712d4484492184e60d0a48fc889052124763f18114923703142308418923314bc1134917843a067a48ac3dd08c61022489c5f30c61244636c865f0005243e2cf8290921b0564249490b818a1032338c6d70ce124262f2856909ed210e15e8842920f106c20e83eb090d24161fe83f707ca10fa481c45d0c291ae635c837e920309ec1514205856a081415d484587960dda1ffc2b7056a092442243f787ee16bc1ff48ff8b660aca47ec4b109661f9247dc27b051d23e606580c70ccd23de0d487e691eb033c2f182a091e70d8c27548f184d6096c03e48ef8ab6163a46bc43111ad19de33b806a91db12bc27348eb8fc60ff2474c0df015d239e0ef82b291cb05bc19248e38a2e134a470c0e9056d237e2eb875c8d6b1ad41bf48dd82ce0c8246dc0e50835236607282b491af05a446ac04d0201234e2e987c491a3039416082b4919f146426948cd82b20c92083c1070419232e0ec82b291930d6426c48c7809a10d407e48c58b9216ec30d480f82f6203a461c0e5056d1ff62f087fc9183146410748bf8996166c30948bd839a143c0fc48bb850a0bec16948b982fe09c4161834285f301ac17c869f8cf61b4c34f48b7812e01f245ac35907e922ce1f383fc916317340dc835d09ad22be0718418915b159425d84f6915711dc1f584149153038403e48a78cb6060c25548a582b20c82451c27b05410986130807c91430bac19046118be6184244fc0b10fd5227629d84b709a1226e06083fa90b717f442d489984ee098c03e46b187ae12a2330c6610d620dfa44bc4af0995225636d8662912717cc30948718c42187c29e854d10e1224629185270991223e0a8844b090d18d61ba808506e518ce31a85950c6522362cc859f0c6118962b682610b21188631085ab0c49222e2ae862c9113167c30a488584362212412c64d1049221e25c84d2910b0c3416848838bd20ad23fac3130fe9220623e85e70c8521fe041832490fb172c43dc3e507f121e630186090f8d212e17e884a90cf119c3184149828a0b4c16b814910cd21de18882b490eb076c18682b090e717041fc48718c020e42437c2150326085a436c2fb056921ae0ed807c90d309a40db821690cf091403e48658362084a431c4b509a121862a384d290bf0eac30d485d8bfa186a42dc5690c811ab636986ac90b3182416c44f589ea192242bc2b510ab16cc169485383b20a1c15b4851860e17a4320484f8bae213613d829e875f08a411583af00cd212e17f807c9087076c4218303109316e415c484783b20a1c1584241848221160a4807c90870c0c158484184be076c10a483f84be01f241ec3e707f120ee2e5861e9073060c08a48378bce106241ac26904e61cca419c47b08a120c62578505099920be1f480ae905b1dac0c187b490571c7c28e878a90530544094482780d60dfc33b86db0d6520962fe861c90470bac18f482187ca106a02fc05f0461207e1f485c6903b053405480ec9037059c1924819829e114240bc1cd09d12056216878690270f9420a45798af2129a408c0bf07d20fe2407c18100f92036286878c8fbf0c1c3ef480b84e605e41a1405180d6014433a86d90cdd20262f084e90b460a8a403c095042119fe357866d80d619b433f480588ba123a401c1a1051d20060cb81ea8fff05f40c2807c8ffb073414f47df85860c2c139807d00ae1f7a3e9c5e10fa51fee2a584d28ff306a414747f782ea0c823fac31500f91fce0b783208fe30fbc2e347ef8a3a09d410b80950b25199e001806b0cc61b6c33b46658006199c33247ed87d6107a3f5c27b05211fa606282a08fcf09ec14947e580060dfc33286d70d691f8e05882908fc314cc30947df842a085c0c981ea8fbb093c18f47db87ae09d42c8466b800619b433547d980d6095433a86d90d291f5e16f861c8fab146c0ef8214871b0e3400b47d3839a13a42d1829e8fa3034c23482e90f9f102c2d282a08f9b1154231848e8f971094219870a8f931f243d584290f111f26212842f0f0d) (ReplayFast.packedGroup 6 0x14d435a44cf8352133a531c1a1052929860d08a5f81620a5252ec34f07f925f614a897d0521296e0128031042529660b4880494af070c2764a55813e0352529c0e511b6105c2e286390569294634180d4949f11844094a4d81620fe2525c46708d20be2524c2870bda078c15d4907882e106c48385c502ae2592523c36309d929062fc8a40948b0d4c3bd4a4387ca0fd2520c5fb104d28fe0628416947b093c1064a3b8b42139a51cc0cf084e23d42d2840a946f02e446b49b7835226da51ac36309cd28ce33586a69463180430f4a2f8b8a0fe2516c60313c1218628e8860945704a416c4a2985d2289e0b18320944b0a8c14f8003027a1a1406b4a238162056408e4a218cc61aa41b24a1f83560a4a4b3c28b12cd28762ee8a1c84c309d41304a1d84f60bac150486d850a21b233fc4e909ce072c33f836494370fd450cc3f9142f00cc1af48a987a212aa05bc041016e04020f2c2bf125e0acc15a81e51151250e1ee83df0fc90f561438289068d032606680c90ccd0a0614082830cc509be13783d5128528562f3843d142711f440949578c16193c18885e912ad28462d685c107f5283e0e681fa941b176c233862c9417092c0f34a09826204fc2474a07846e1aca502c5a109d5280e2b386050c7d280614d81fa93ff0944176831e93fb08f441349fb8346198a4f4c67700d6198c34c825713d127e603586cd8d32095a1bfc53906fe1b324fbc087020127d61298171064927ce3da864f0f8106460c885a691070c1c44149f1809a0dda4f7c0f703f125a61a08969113127b60b8866893d712e426c49e983fa063c0fd49e782d203ea4f2c7a5002a002c009871c93c702e414849e18b92151c30d49df8a9a269a4eec04702ca04024edc5470e8127660ba832493af0bcc178867692db06a44b649d582c2274e09e80fa93a306a414a49cf83ee00740fd49cd809a07e24e5c64b0caa1eea4e4c34b069a171a4e3c3b5077212424e2c6570c961dc206cc89501b1270e09981350c6127061dd83b90c5926fe391800b002a004c35b49bd8bfe150431149bb8386031415d49a78eca269a4dcc2ed05de19a24dbc4af0a12132a330c3cd0cc21aea4dac0b1018a03f24d6c751002a002c00986da90cf0f2c1e389ac8cfb176c43343678cd219f41b349b38bc2073428489b1895e13aa4d7c2e10a9e18824d6c46508d6209a4d5c04702e604024d4c73b0a9a269600589a4934f0054009800b0db1269600980150d55268e2308642934316ac2de83f8933f1e5c333499d87ae193c255499b87ae193c2c949998d42199a439c5ad10e5265e25586390945262e1f3847913152656142821d035e07640cf85b5056e0acc070830d00fa015c133820c932302fc06e80db022621d402b807c84b70bec16d82bf13260cec12d88f101c226424c9c26505860cea075c5ef025203ac0a8841893230a1415882b50b6617b4168821d03d1256614689590025263e3cc84330e1121c64388798931b005c21987028f971f2c3d5842d0e19262e306845091d31eec21287b290e310943ca48598e9a10d437f4855886a1e4240ac855102a1c1242ac429086a1c2a419c8330e1a10d43c44833886610bc3824801882e10642f5836a8fbf173425b85c68f030a1418888588eff0a34145838a8efb02fc474477b84fa09fc33247798c120b42029c05301391dde1f3860d024a20ca3bac5b910a91dce2e684d881b70a341f480db024202ba3afc6190c26115c22f85f50d6913fe08e8113087203c227dc4fb0b6a13fa093c12707151d2e1a383fc8d1b00bc03341ad9222199434686b50a6e06b239ac3090fbd01e60398078802f1bc400b471d8dee1c72381c6dd0e051b6e37186da8db31b9436c46d78dde1b5a369c6f50da51b1e37986c68d831be436046b78dbe1ada355c6e10d551a9637486a48ddb18044c543918dda0e42350c6eb0d410d2601e83488dcf00ec400436d877e0db21b4c3bf06d10dae1df836a86cf0edc1b34365876e0d921c8c6e70721005600a83908017002c1c8401380260e4200bc779002d1c763bf80168e071c0c00b46db8e96005a36cc75f002d1b5e3bb80168da71df400b46c78ef6005a360c781002d1ade38e80168d571cd400b46a58ee6005a350c775002d0e2e1c5801686930d2400b434b8696005a1c0c381002d0d1e1a38016869b0d3400b46938d421a4a343c6a10d0d0dfe363837e80d71b1c03540038da6000a341c6d70d0519f636b86aa8cc71b6c33146798db61a9233ac6d90ce90f8e36083e286ff1adc1bf406b8cfa01aa33ac67500d519a633c806a800719a4001486b858221aa3e8c5e30fa11ace1dd86b282930d1c438407980f2052242bc28510ad202e161880a93170f9c22848978a0a225a442c285110921d6142887490d314744344841857a21022b1c3bb0ac50f361da83cc8ac30eec2b04475877211d2238c3b908e111ce1dc8472879f0ed41e7498186222602459c5cb1165016e01b805a80b300dc02c43d9877a0f62077c03901dd03c601c80f081db00e40764801848620020f4c03b03d1079e01d81e683d700ec0f544878782121a1afc34706bd13061a684c0890b0f04242436d86920db21b4c34906d115ce1e1857286d70d241b5405d806e017248cc2471231223e1e0888e903b00e440e4989860e19441a14987895e13a24c2c5950c29)) (q (ReplayFast.packedGroup 6 0x152c39d48978e76152c3ce83870a9e2ce4391853316d62dd43d08b6f0ea2141425783b3112e184c0d281ab0bee17d43f584c90c320e7455f86b4925b19444964b7787820f0c2f989810f512dae39d83870a9e2ce4391853316d62ddc30985f10be62bbc3d44b79860e136a5bbc3c316f2070c1e0875116ee21325bfc79516fb17bc4094b6b8e462dac5bcc5d30bae2de25b5c1c30e76152c3ce83870a9e2ce42998b6b07660f041e1864f0f32184c30c8ad70b3e17dc22c828f05221ae40d281ab130219ac3a88b7b813e0a8a5bcc7a103be1d424bfc2e512fd2dde44982e509b61ea2577c5e915dd2dd628d8b2c925b0f041e1892c96e70a0c06382a296e30f041e1898116d52dbe1e183c113022d3c3d44b6d88ba1e625b5c8930f512da61758a9096cf2c344d8807c96bf093c5af42a583521ef214ec2a50b320a72082c5ed03c6292408282b296cb168c2cb829e9237246c3184b63922219ba44ac89514a92d862eb8a6e96bf0b9418f483b8c0620ea47bc8f70eb123260d9855711912d762f9867c96b7150c2ab8014908b012c4224b598a1e07341b185e308521ff427584ed0b4218ac2044b57864a0c8414a828f04a626e45aac0bd0ef50756331868f03a91de6180877896a7180c30f4b518b7e2bd21d3c591074e162a5a7c53311252d36328856709b52d2e318823d0c592d2602380fe968f14ec2694229843608a25a2c1a903592d0e3e082eb0ead2d060d381a30cc92cfe15f82b4967b22343fe4b3b84f617840e682a29673154429f89e4966f088429f85650a612cd63018aba9667153c3a34b318586015c0894b2f808e2a2a4c8c00d13212656007899495d70f945754b2d877e0f0c27d4ac1938e2b024b4c65b12d1219e1dc8866961f176c5874a4b8772292a231c3b908c51f3e2f187ce9473178c51c49d5886627524c8c2c1132128ee2ef8a3a932b0b044ca43ff960e0ffa424c51910912bae2e58aea95eb194457a4b038bd22c0a550c5e71541236e2f788da91c712d447148618b9221823bec3ed0ef926a62a789a880f301bc03c48e18bde238258cc5ef16312aa62a38aa8937b17244de49db8a9e276a4d7c657135d269639d89a481b702fc06d48258c162092346c3ad0d190db601e836c86d700f41b54b238f52002c5914b2b832e07a2542c04700822a12294c5a709d214a42b14b2984360b42593cac301e12c96048805a884f033c21389e687470e8c09749fb85220a3c05e89fa95070734541435386a606ac2664b238f52005400986c0947728ec2064b218b6a16a42694b1f85f62c7614282b2963717bc5764369807a0da24b2c92f12ca01f24d8c28503b60c3415945078a0e26c258cc3ed01d2107a58bc3cb02ee124a58ac3cb092123ce28384af11e52c4e56b8a7296230f2c1bc435186a20d4c3f24b0f88ce19f42ce8408961b0adc0a982b2961717cc3164b098c120c443204a3d834228f2583c03900760ada582caed0f012c0e0ed83170565009e107802704292c060da821691970a1c4654a05940a1032576c0a915d92bfe2ec82ed0abe18ba57ec1b9042d2bee35d83cc95f30a1c14486d895ef0bec19e4af586122bce2b6864093af17744eb867715e311ac3184aef87860f0431f41498b92151c0a4861d0b76136256dc17515b52bb60a680ee808702ec021810095d710dc1fc4ae988f2181c3214ae7850e078c15b4ae580b6046a571c223033d0b361668230804b045c012811a84270a1c1a441bf800e00440df4093841e024c1094ae18be6240a470c28911c1212625a81b903620d2427e42b190920ac256fc3630bb6119c273859b0c592b761f284370b96286a45bc145116d2b6e026843102012096301860d13c915562aa882492570efc1e083c30bce24ac20f47ed87161b5c1a480390bce1fb21f7c3ef014e114256cc1a904fe02cc1494ad78bea14d4309445588aa119424743e38d6a0f8c2fc85a695ab050417a42b9858609c412f892f00fa038415c4ad381ca17bc21c882095a3247c0d281ab016a06b2567c45d159b02e448f4a7588ae29d2532c295051e02d405e859f04fa2224332861308ae117c53241e58bda07924b5c3f507f20d3c058896b09990d5648886a306a92b2e55a84ca959305042484ac78582038408d4ac585821f52561c11d028e0462560c2350926123c04481410cd12afe05a8664957b0b9c3344abb8b96186a55cc77b15652ade11b823309d1216e32585e510b52ad62d187f8955706940d5877b15552ace05a829095630a3c557c5a3099909560d48254955b06943324aab852202d43314aa98a2e12d42e484d0954f15343114aa58aca12ec27c4aa3895a1dca491c51712452a8623e864f0c7d2a7e2b485e50c7e055c3204a9d810a02042484a9b940a102254cc27b13c52a5e0c7828e952b0b9c17487d895271ad40c78664952309ec47a4a8f834a0a3a546c363081d2a2e0b980fe951307240e28666950f29341484a838bc2033c215836315052a16140867695070a8c540c5a50819280650080fe94ff0bac2ee884c94df09ec537831e94fb148c3f24a7b896a12e40f54a798b6e0fea53bc45314eb17dc30a4a738c2a184c1d08a7188a61ad2537c29f03de0a3a536c25302ee0c92231c46908c6209a535c0b9052929a614a828f01761dea533c6770cd2198c3bd80b3052125c64b8828e94cb) (q (ReplayFast.packedGroup 6 0x217c3604b798972171a5bbc3590aae13524dac821136a0fea5bac569154121de1428876938717344e14b7186d2248c3d74b6f814a030a5b6c7f90f692dae2cc87f90f7d2d9e1f28b5f8c122d525aec0150d492d6e05883fc96b306a453549df8a7a277a5aac2850b8d21f6058887c966f1fe43d64b2f807200f420d4b1b8ada01f2577c5990ff12afe09e80fe950b02c44384a1785ca0c824fcc23514cd263e0d0898e93d3070c17282b093af064c0f349d58ad213e2440c2e51101270e2cc8a869293252438b4995851a005a4c8c493088611d24c7c53309a5261656083208ff706dc25a87fa92ff1654481400380062d9a41fc003107d25a60018b5a916f000c45b42b980060ae20a4c003029125960018964920f000c48341e580060792130c00304c1257e00189688017000c00540138006004a4acc00312b124be001899091e3000c478492d8006265200ac0030029096e001825a9257000c497424180060902323c0030c8d1fd600187f490d7000c43548d98006257a12ec00304b90ffe00183fe9133000c44c480f8006203a3ffc0030ffd212e001884a8e6b000c39a407d800601f240fc3d5103d23461ad83f690e30d3c1fb485f87ea00cc1fc482387ea0fe442f8a168f53025404d82148f4b11242e347a18976182c59b479d818a21b23ccc9db0a961d123cac48f072e12423c2c54f0c451d960628751850a0ada02fc05f025d1cee16f86228e4717bc14288d08e130b7430f466780b20832294c36308110f0e0c7866687830acc58d82b0877f06a456543bd96aa0a5203dc0c5081d000e1df83c3077a01ec001858d07821cec3cc8709049e09b44ec8764878301ec1de83c3000616342c4865b0eca0efc384824f10350efe1e183bd00f6000c2c4858d077e196c21e8765049e0ef41e0832502b2128a20ec1a903f90efe39d800300f60ef41e1858d0b120efc20e8751049e09b413487650cba1c8c18f8529127223ec3ce81a1164114a61e083c312fd11c606e82b6883b0f041e1873b04da260432e43bf80060efa1f1c59b09d10efe1e183bd00f6162432b87650caa16343cc824f11c90a762f788d88007000c3d2873b05be000c14e87a487670bac3f9429d8c060a721c3c5a5051d0a7603d85cb0c4501a604488268007000c034829d070e0ecc1df80bd05290efe0d581a70f3a147439143b387c61ea444983a109120efc148877b14ea1b0c2f983b308390efe1f187a91126208c3a8848914ea0e842f983b3077e0a3c3bd86c3083b1ad429185290c5e18b41778470877f0e841df83b301721c2456987950a520dfc05a81a50fc90a760018b6d00d32614281841d0f320f041e1891f0c32185449288890be216742fb85f516ee1ea41478751145201a417282e70c9217942f387a10f2a21c414e829b081a0d8c3c24069803e0ecc42688a300d2063c04f81ac883b0f8c20e482387660f8c3d485f305d6208c318862f112624941908523046e0e8422189c3010e209a1c3c5d1070e193c3d445298a06149429185350f3a145c3c28a350f410f8e03d83bd07820f0c327858f16be136a14ec3b30c2a22242cd859d054613ac29484070daa123c0bb866c80d328a41df83b306420c7c3fe817704a21e8441389230a6e1e72001c50300f60ef41e1876500061c8c28e851b04e61e743d087850b1e194432d86570f521e643d285f3095e01a41a983b316261dec14840698be6249422984af0ba60ecc1a98b1315ae184c3bd828f0b4e069405081ac80071d9403d83bd0786000c577879880071d9403d83bd0786000c49587a48007122403487510bae1d94281892d0f5217cc4ea8abf0e12263c14e80cf00d21d442eb884d157e1c2403487510a06175c244898f00062de40fc40038a061d9449687a90be60a7414c82f1018e032c1d989d713d205cc0238a010112124c229845903462d0400187e507c6149444949e9818e032c28183b316f227a24ebc3b3003e273c4d589f8853b0ecc151829d165e0bc417989d7150a0a040fc801f01f92afe0348751157e1e542eb83bf078209ec15180c50872105a55fc765125a1ea413d8abf0f422d643c24405880a13aa55fc5170f3a0ecc4db49d580d21d441d981cd0f42145c3ce89b78352299244bc439102501a63b28297112e1c245b78b6b0f3226dc3ca85d516e21ea42338abf0cae1e945bb8b5d1696275405984670a062dd4034804702e60bd4248869d01122d040fe4b7596ea058406680ff16f301343c24b7587661a7a4eac3b31356275434f4b7187820f0c3288b78936f140c3b288970e122dac3cc85ef16de1d9403d83bf07660ef41e083c307ca107c0628785009a2dc43d28b77118e2cbc07f8161016602ec4db858f0ca21ea42e889e91696122c4924b7180f60ef41e1892b8cae24aa5b7c3bf078210842168b7e96d70ef403d83c315df196c4954897877a0f0444b865b0306129a44bc897157f0ef403d83c3125726dc2c748978f32194432b87a915c21e921c4c2bf0bde0394436407b957e01ea1c3c3bf07820f0c2e785d10ba6175c2ea87a90f421d443ca84db15de24ac2dd82ab0a0101ee1c38389135214cc44b807b0f3a1e942818b2d835222fa4dbc26d0e7501ee44b8abf0f3a07b429983bf070e01ec39d854f16722dac3d489b70f42242459684bd16e2079a5b5c3870e76153c5a78b38957f) (ReplayFast.packedGroup 6 0x15c03e830f108e1a9436b8363161d2b9e1b183748e970d2c3a54adf92ba2e5c1584aa9914a044a3ebc6030fad294614282d10566090e1218b2a944f2b843b7498582de117447288df12aa26124d4ca51137103561b78421052e03cc4d487630ee21c6c3b4876d0a1a10e43b384670ec20d8c56f8a55081e10242af859d07be19f409e867b0d0a03524fec5c90a8e188a4d4ca2706de10844d487a70e5e1f140b788df12aa0c94190825304a210e433487b30f2211a409e8a8c832f065c55449a988720dbc21089a90e561c84392816f08ce203438f8a5515be160c19087cd0f2a15744fe49a988720a5c330842108ce0c8c17780f302de23944e3825314b50c8e233867d161e18cc2fc85fb02de0c8a330c79302de237c472832112aa26a2191c3b706461e54330825106c61aca559c5a90b661e12330c3230f2a12441298660832f0aec0cb82d095530aec168824303d11d961268ba68b331d9c23381df0bda16642ce8765081522460b784cb86420b9458e436f89960dba2ccc46703be17b433e862d05ca156c15985c3174d132e2f681df05820a143a88b070b310dbe2f68421052e03cc26587630ee21c6c3b48ae111be1dbc4aa84390b961d9c3b084670a2a295452d815d08aa1e5424886b5050a180c2fc8a0d0cfa04f4205840f07b60dbc2e38891096a1daa52dc8df12aa27ec5a5866894ab05b458a49fb91be167c2ce829113f6102c3408a548997132c513c7bb13ff1e5c39389c393fe237c4aa897f064a0c844d4c253137125fe0ad816b0cd125565a083bc91bf09fc559458385de289a051ca5501aa028c1484367876e0d9a265c297099610842c187a70e5e1e443e3816f100a1174472832102822c5c12882f88b07160c457cae10e59160e570816f0f462d5c0d081a90f7e17343cc88e28997132c16f87470b061c5a1dec3bd051d160e2e588ae899717b43018b330c0610e42e583690c3e188c29985830aee153c2a384f7095a22bc4a487290e3e144426548af8e7205bc5ab81a1035225244ed88e29047114c22c85230b2d19c629e89a88c7717b4573461d8c0618722cccb0d021a1f522cbcb4b0d6618b22cac4bd176113d62e985d709ea1d645c087111742155e1b58ad289eb175c5c085cf11be155c2ca84f5128a1bfc38c86e3087611f42b4851b0c9e2dd44b987db09b616f412488af00f915c62e5882289eb173c46f859509ea15c40ef897289eb16542ab88df0baa2e042e786fb0e4a039423e843b09e916562eb859512aa1d544bf875a8b2b16540ef857111be173c2b4851b09f613e42dd85c30622192420982ba8b2b15c44aa85570e5a1c9c2ab872117021bec2cb85950b321c7c217863b0e5214445698361051e0d4c3098b13098e19c44c7c3750c6a013a31dc55711be2e0431d86fa8ae3237c1888b810baa1c2c2ab87250582237c2e78bcb12ba03842b880570fa925564aa8b810bae1bfc4a2859910fb10e443e463b8b9e18ea4aac8df0622216c46f463b887218ea3f6c00b002a2eea2abc7ed0aae25543f685570bae2e044e184b5131e1fb24aac43903da2e044aa49c388721bfa3f6c5d50b322aa459b455795de296c2eb85990aae1fb45c9455794b62bbc4e18556903f181430380148fdb173c46f855708fa039427ac837082e17142de831109e9155e2ea8599166e17544a288df0b9e12d41b48b8503421cf43f686050c0e155a3f6c5cd096a207c2ab847907ce226c2e3828705121fb22abcb87171e155c3b9481f8b9a12d45d285430076078c3b9835d103e1b5a577caef16ce16645b6859512062daa5b3cb8916cd2e4e3fc87569713166443e4b718b960fe25b3cb8915df270c5544a49878a0dca31dc3e51136173425a80e515a6106410985c70c762f245248bc29137173444d4aa991be17542e98b7094b707b45c08a5b12ab25545c24a5b9702175438589c387ca270a4c7cb6711bf17442ea87b317021c5446f85cf14b6263c3974a5b81ca1be416081df0a36296c5e6498f8ba2263c57787c0931f174428b84b50baa1ecc46f85cf131e151c2e48aa911c606cc3a3498f8ba2263c3e34aa9896a1be42a38aa90b92180c47180350d820f545c94bcd91c20adc14386c097970b040ef82b091370d7444d4bc98b9a0fe25e3c607090619225e2c35d03761dca5e1c0bf06912f060bf817900f92efe30384830c7d2ef60ee807c9777004c3814bb9822e0474071805700f92ede5568668976b002c00980150d8d1f5613087d48ae3077c1608baf00fa170c2b88ba68137026c2c54bb38c0e2e1a5d8c1e309f92ebe583864710d521960ec8864975b1f7c5c34bab88c2136a52dc0550582077c15882b7004e296c1208112975301540128119048200c41064a078a46281a4b9c5690a3625ca5d3c3690a012a8628d856909f525ce4b98aa0974b15bc25d85009747200c1064ba18ba617543d7498f8b9a16542cc828f131e184a013c5c303be13f40138212973f18143ef4b9d8b96192c42e854f0e852e6e325861e90fb21f41484b9986220a1415d4b9783b601f25cacb8709ad2cce2e58b330c452e4e1f685c6972318345c342138512084a5b3c5cf0b9a2d9a5c7c00b0026005436b4b8d878a163a5c5c5150a261e2a5c4c5d50b322cda5c3c35d06b20e440098015068d2e162cc828e9707004c00a800b0da52e062cc89e296ff)))) (q (q (ReplayFast.packedGroup 6 0x40c1fc487b895e13a40e1824f041a06844b542af90ce041404b85ef0f9217bc0f6829701e60abc3cf87af0f1a119c52a816f10c2237c2c189a906410abe43d85ef0b6e16e42da82c10f5a226c0b788e50642093c172895d1626015c58e80dd01c20abc36b807d03622b8a58ec2c1108e2b7c06d86d6962716dc44d85ef05822c4c06e82af0dae06c41064b13858204644238a5b817e1b5a483c0370231219e08282c1120e025c1b5819710cd28261ed83f890cf219c16081ed050a119c3e48861018a2822433c2c10f0e1ebc3c987c90a1623940b788df049e0c84376828505ca18ac43582b500fe015c06e88671371285e1608a5a920f00e401d875088cb142c1b1832380f6119217ac3db0811065e0728906820b27fc08281970e361db45138763012e0a5c07983230ece119c212873313f61dac0d4895505ea0a3a4fdc2df0c0627f217ac9fb0d3a16944468b4b05ea1a0e09e840a8647172c14285ed07ca2acc3b084b50a2a1dac0d4896a820b0c8c0cb872b0d06030405f86b702de0a1c50b81048d070c8c0cb8b1d0e4a119c58986830e592c4e1918b1d0e4a10942338721012e0a5c07985cb02de12442c18321064a0224176867b07f21a141ed8b12963b0c8c0cb872b115e025c0b7832105ca13ca191c19702de025c1918b1d084a271c4e14b1d82de0c841728b1709e61e4c4e144f38bda0a1407282bb10420f942798ab2962f1e7c4e14b158b962c3e16f86030f092ad655a84cc832f065c4ffc9ff0ed1255646f89549617025c52dc5ef01ca0dac4834a09856a0b943f9487b82de271c34c44558bde039408c811701220ffa0cbc0f3032e1c6c43d80c1017e1b6451380b10ec60a5c22a82870bde0f9455984b913a21daa43dc197144e065c38d8763012e0a5c07985cb10f611563b3842508ce237c4aa869d13f62d2c33e8a0d05ea15740ae845514b527ee21284670b3a17e42fd89fb08161ad422d8a0895ff0e7c1aa4ab988ba247a559c6030b96171a0cbc1970e42137404b86990e4a039457f469982de119c21283250b060c8424887950f9a1a62330c0890921065e0cb80e50f9203143308467081e102c1db859d07ba0f7c506855d12aa05bc52dc7950d69065e0cb832382de0c84192825315c21e8c5ab89b9034e2ae44aa4197812e0a5c0798b0b14b61f2416f84dd0cc20c8c559819686470b941914a5b8e7a1fcc39c8467084a05bc1778a5b04a60c92585c4dd15ff17bc1b5882095df16a452bc5b707f1236e1298668832f180c16f8285032d0dbe1e284928427171410988da81ab168c1474097812e1dc43dd836f01aa10e43d987c508421e4444a84210f8a1e441b1850b05820314070810d081a16942d084eb0386200c37c8261041922561b1850b05820a5c079816f11be0c8417282b1038613ac2d185a109660a44204840d017a11a444a4a3d87be027c2064267831e13aa087c1af041a0964133807c812f025c3b4836f0f6e0354160810f018a0394070810d0f56108437887890a160d8c20685a50b4213ac0e182611745043e3db843914ae043c3d58421058207b414b87890a160d8c06080bf08ca005c4f4896303b228f418f4a578f5610843cb82c103da0a5c3c4850b06c6237c232846d08de258c4f48321063e05640b58113007e0ddc1ba8395004623f42758ab7031e267a4f4c2e50c56295c158496391be0a5414780bd0b3e168c13e8aff09d62366331868f03a1222e0e188f2812f025c445846708721d9a445c09706de1db4210888b018a03943b38a8d0ec1222e04b836f0eda0354160842108721d9c3b0850b06c61196204859d0b4218c44f484ea812f03540f6836f0842025c23280c501ca2184233882395c21ec2341c5f3124a2c2c411889288cb025c06a836f084210e423280a383da21840518ae10f85028e1608875052e03cc58785830dda028c341888b01620a442cf85a5141a2704204855d06c629cc3c7488b850a0b0457782e5108e257415a85a90e9601540898159138e124419280891371025e06a82c106de025c06280e501ba038408681ed0842180c43083b908ce1ebc3c3850b02de237c472824f06420b943158867137201fc46c873d05be2212433c3bd034208340e181d909d21b5c259896290c321843cf878d02de0c942c1832114aa0bb43ec48618dda102c207859d07ba0edc318862d15fe05bc177855d064a12443ca80688ddb1e1c0b78a550dd91a6617680891482222c413409781aa0dbc04b846588ce11941dc82c1084210e43d787870a1605bc46f832105ca0bb431582b1038613a42d184b10522219c05e849308b623f204bc0d505820dbc21080970f3e1e34142816f14aa0c942c1832113720b9417683bd056a01ac0d085b50d32218412a87bc812f035421c8421058221d458780970162030458a82e5108e0ac435286d703860d8c2858a9a962b22341484b0f801a24bc06d815900fa01fc376c32105de0bb43ca89c7148219b422a862d0aba1ae204bc2850b960b0414b80f315de0b9417782ed108e257415a85b70e96006402a811302b2271c248879507fa0d3c1ae835b006a2c3c04b818b02960514376832500160224290867b0cda1ae434283dd1627028c205409783da01fc04b8675042e19bc35d8503009e2b9c1e64b0f8f0e1eb41e588df176e20c2577c2c115520b0443a803700aa) (q (ReplayFast.packedGroup 6 0x289e1ae8a2682d7094c0b54a2781820fda2cac4b50a2e238c2688595144700d41a34a1d87ce2e1c1fb80c10696232400a4a198b7a285e305860d170e0fd2271c04509c5282e147834f155d28261fc83f707ce2e1a4ffc45f0c2927f628585050f1527b629b84c893931ec407287128de317b40ef82ba8277002c00a89c8826f04ec09b888d054117862f086f080070a1400145098bc214224dec5e9137923262e688c88aab17242aa4061846a01820e4c4f503910f261dd83c890f70b0443d44238bbe108a0adc5db02b527a60028ba880072c1c00146958bde294a284c5090d2926f61608bae804f16e401349738bce25ca480c4f5120123ce2ef88f2937717f45cd47fb8a2e1fea4d4c5e916bd261e0bf8b30919312e4464455585c21552451c4f51145208e2f7882292d7179c5e349638bce2efa4a9c5e9173121de2f488768b2b17b42ca479989861e6248dc54f167113ce1d684f29217015c10648fd8e0e270a476c27f052105ae0b58324918b287419087eb118a23ea474c9bb01fd230e2f788c291cf004c0058b5c82bf057c4f648db809a07ea462c1310785229602b811c9143172432a851d0a8e2314268489581060dda448c2e305a1222e05382d890fb0e3c305895290f72574435805703020472426c5ed11cd20962a5859290470fb4074841883fb013428a81fc848f091c2b94785847213a2345c55b0b1919ce54e80fe8c5306a41bf4403838600fc108412f810600745334097825e1dc404b875d08061f1c3dd867308ba18a22c1c5bd0c1a182c2c146738f7610bc3c846298f4e247c51488fb0c2a17dc1e182e702de237c03083248787007c451809f0785138e0258a88899709ec5434403825e180c2e584cb0e8d0f0e18f8321109a021c11983c2877b0c944aa88da82b717cc175815b1146100c489415b84f60bac2d38a7f09c618ba097c12f0ed2025c3aa827b05d623ec4518a7f063e0c84148809f031e08cc0ad8087017a267a097c12f077a289a265c2df0f090ef609783bd012e227c3a443bd8ec204bc04b8749077a1d9c212846704f61d8c148828f09960bcc1788a55025a1dac41186288997007c233884d114618cc0c780d101a608ec3318a550ced0ef604b812f0e920ece13d887c825f025c09783b310490e6e50c8a42825f0ecc265412d8cee19a455583bc80c3124c044867b0cea1a2c339811f025a04bc05e839b00c1132e04b85cb0c06132c16f873090f312b42d3486780aa0462430c50511d91b560c781d286470eec1dc863284b306dc590422984b208a2082c10506451ace05f86988847108c28783631535072648d88a2820b072451381c9012e1d2408288230daa180c2e583e70d65208e16f87328dab227c5b846b393be188a16bc2d110460b5a2b0c4bd05162aca1e4c5610d661b541e4866c904b2b843ad4823829e04a23f8c71d104a27943b2c28d0fe11bc60e6850d09da20241b08a3e8d2b07344c3410593fe10e4210809703921d8c3a4871b0ece1d842338a55020a198617982f108b72554334410588ce29543e7867d111a18cc08280d3053e08ec22d8a408393025c0b781c911421c620e4c09703921d3c4e141058c622cf44468633091a17e42fd829f078e0412314c5cb13fa26f42de86010b072e1c1fe44f3805e0d7a265c7850e610c8e3b480970eaa1c9c0e4c2eb14dd065e27e84f70326282a087c0870cc104160e486b28147169c31484e8812f028c08282c10ee21eec0b780970bda077c192824f06420b945e588cb05660374360827900aa2e8a04bc0a30ee2025c08287bb0f8a05bc160879106d610bc56987b306c60c841728197021e16c42d485cd0566222c3e04197858202c405f80c105221b042d2890b108d043e2178363112a0314504840c820b028c3978771012e04143dd816f021e23a4192874706422554560845d0f8e172c2a782df10f2188a087c16f0bda03941f28791083210bc2308321100a0b9427987c6820b028c39780a30ee21eec3e2850d0f4e1e441b5842f15a61ecc1b1884502de0c94190895504a219a4234813d081d028e08280970146160c37881970646077c2f6876905821d4406e80e10996056408e80c1021e005a191c1df0bda1bc4160805500ae1a5406e80e1002e01f419188ca8d2b17b431d82b70512005a2c1c0a3020a025c34a85828ddb02fc06080168b071da408282c103da025c3db87970f120dac2c18ad30f551a5650b87c88b330b7c30f458391be0a5c285836308ca258c2368583007e0dd41bb8395004623f427384eb0aba2a4a2c1c46506c6142c2c180c5081a28ec2d2862b0522288c190458393d20abe452811a84ab0d8c3c4410f821e1cfa051c1050582025c2cc8105055e095408285830146109441140a383da208c23380a3018a21822c1c5830209095608282c1012e09542ccc6e50d2a065c3b384250b311a5608282c10eda160c34a87668d33030436c469588ce109423287608b070b04585425584aa0abc0824323897a1d92157c1df0bda0b04448419783be17b416080e5032e23845e5885317520d2212ac5cb055e0414376842508ce0c8c3cf816f0922160c192832101120bb44dc8675077a1a5412a432388ce1094160850506460edc34c46ed855e219c2f785b7020a025c3d7816f0a0a0c841728325095e0b043e486ed0c5613a40e182b110f6) (ReplayFast.packedGroup 6 0xbbc395851d00c21db4217836f0f8617262a385c90c390dbe030876d0dea2b8422e8acf0f8a1c44161836e8aaf01843b686570ca21f0c57087c485df01843b6879f0b9a10bc4aa82ef051e06843a1826d02921f0c570845d1206186453a87c50bea1ad449e839912190526170814885df01843b6859f12061f0c2a3861c80c30c6c24484f50f3e018431380970c6e04bc38840618f3e1f1417780610e22112605c890a80c323943f9823502de0bbc03084490e562554560874308ba1f0c2e582df137511263048759050a0b942f4848909ea26f42ab82c100fe01bc3d788771196292c062880508161f0c1ed85cb0c962784224864292170a4413e829502ea03ec0808321064a04f4041801d13f1018603084f50f3e2312030c7c5173a28a447287f30f3e1f0c0b782ef08ba237c53a80609017070c4ba47358c96217209ac0cb01f6274c09a87ce8c4b05945a4436f84e61cd4328880b11720d0c03e815906de1892469c345067e0c1441f45c1867a0cfc13187fe87e30f9c1f885c080d301a43f9488785820a1c0ec890b137915de2f3853f0aa22e0c241896b0aee190a440c54b0b9a289c40886d30366221a2ffc5ff0a7a2aea31bc8d30f6e025c44042cd8c061f0c30487c50b7a16ac3cf82a5059a2dd43de8a0b0c6e0ff40588a8094172dd43de878d0a22282c2de85ab16b60a5231bc38516ea1ef4152872b069e0eac1d2835b0f1a14443a18ab104d206842c9858d14a618dc12342cd96ea1ef4152872b0be2140c30985330e8609a45c0834f075a0d6c55881a1059a294a5c0c5f10c2a2dd43de86130a6a0e4c2de85ab0f3e0ff40588291052a09f413f81ab08ae1f925bac2a50e561824597851d0f8a16ac2dd8b4f09a12d96303860517052c6e306860b17050a961528b1b052a02c42c14b1b854a17c430985330b5616ec0d08b2f09b129763658538854b1ef428982a50b7a16ac51c8a5d05292c2e4b489ea8b8317342e083e916360d2a177c42f0f190bb63de879f054a2992097c16701722374148832505de0bb413e8295025e0402534c79f122b02e40b388dd05de0bb443f832513862c2c080487f886a1e32096c0b902ce04b443f81008cef2ab453444238a2a17540e683630846104448a84ed08d2168c25984b116ca0a8c11e80d10ced2dc60d1827d051d160e2e6858295a302cc47648cf888a169a455c4b5119d211630c86150bea29d456843eb89ea0fac20a88ab0906025a013c51b004e2132413c3ed01be106a33bc845104e19dc1e38663008a0dda572c345067a05fc425494380b624ac4a1811a93db0094572494381c222641a143dd8b4e0d4c1ef83dd12860d444f640d785460a7c09e80d696db20a41674b6b82520b3a5b3c391002a002c009834706960fd236ac1f10da92cce2b48b08951701245454af38172109a266caff0999236e28788da82a31fd4579864302a20b4a597c60b1721110e2f985d1122618bc221831e9657119c2074b298e1a2b84593c7130b962c3c37e48c585d6231255fc5e916652a6e309861507422a6c1bf42fd8b5616c417e8b288c3b0b7430e41498cae0522548c4590d6927562f289d494cf10dc5214367881610240698366904b1474412407b8bd219042df807b057501a60ba843308ba276411a8a750c32185452c8493138e0e642fa814100d1268e28d890893072c9c08c49078072241a24fc649093e19024a2c3fd173e2ecc2e3488188661c423fbc14701dd1306303845088931214224838f09811f2e0c08bc1012d10462ea83630a1613aa099c133157d05c639881710822193c3e5441187ca179c0b887390c9e1cfc0ba8433064a1fdc4c182e5152a0314087860908c220dc20f85e708222cac1b541718e6205c444087cb81e61f2c39c873d0e7e033c0ba8982910305c42f380f31066220207cc32101f2228a440c73f0e721fdc4ec82e5152a043c30489a2833b00440ce882905b105c644089450e721cc439e827b019e10b414880bb15220a8c47d82e705d2063c5338171130703fc192832101062a52440c88102b2260a440c881064125ce21b847d07ca20dc2f38b2f1426260c250814706d60f5c5de897295db15242c948818c1222023c0c87715da255c1138780922f17142e0891696bf17141f3813a91170a34445496f851225ba4c1c437130529760588a5c89ab06dc2a5851d10d21fbc26a835d00b12d760628461081d2abe5c38aae9543077c5504b578362083a5a3c483170d2cf635a85f714e5284e21b8a12955b06ac5564b1b92d21362579c07d0fea2bca323c5e90c8e2c6a59cc7eb0ea923d62f188f4966f19a454987d896670c441594b318fd61d6a260c4c10b8d04ee1c8801302752cae2b48648963b050434149d38266274a58dc64f0c8619042408b1a9053112c4144b138a6e18620ebc9c10be61e8a0cfc1d7033d2c2e04187d893b714cc4ed851312d928fe3008a3e95f71a2c3164ab5801a00143814a3983522ad2503c46714711e563ca8afb0921110e44989250742110c5034b0787ae128a3efc60b0fbd2b8e33a86bb079d2abe2a484d0955718342e34a9b8a4612c427348f5819e23d2549ca69168202cc4be4a81834a06ac148889315ae29d413f81ac91eb2a0447a4a898b6e286a53fc44314df0f742044a55896e2d1a529c4f306be0eac116473b8c061cea51fc65513c1))) (q (ReplayFast.packedGroup 6 0x18452c86f680c302a437185ef0dde16cc2db85a900c2003c002800d002e109437586d907f20496058890a815303cc37185ef087d018616e86570c3d017609280610f6e0174054876d03061bd432d88a707ae05c410580b101821fac3ac82bf1285082e27a81710e56017403087b701521db40c1865b101a049425284610f1a229c1eb83f7069e28e43de85cd144e24341fc805b0f5e0f6c08a8429126105c602e80610f6e02a43b681830cb6049445383d70dea0b0c139884b0685049602e8061087a1eda054c64d0f86049417280a90eb20c440b840a98152049418d864d05c6017403087b70dea10f41058b170f8a1fd403087b700ba06044ce41258636193405482e3024a1d643cf820b11f6237c5a08b6102d60ba455e420b8e56017403087b7087a082c3de851d1101082e32687c30f3e04b656b8a750fd623ec05e80b5108a069422f87e4824b0c6c32680a905c61f0c02e80610f6e1e7c142820b0e5624b446f843d025a29d422f81250f7a299456b81be841701843db820b0c9e2c5c3e2420b8c9a1f0c15282ed00ba01843db86f50b9a2c5c3e285e9087a0a14323895715d20604454813a825b19343e1805d00c21edc48f892501621f142f4887a8157182432086430156246416882cf051a20a2055c011051620a416940a98e8619343e1805d00c21edc37a80ab01520b9421e81710fea06041e98996815319343e1805d00c21edc37a843d059a259c092812d0da602fc06d828d05a20b4c10d80a905da203c03e811500ae1caa096c0c111a1049602e80610f6e10f42e68a2710221b4a055c05d00c21edc37a8b1b015604b416a843d06621f1410582eb0eb20a14442895b05a6203c5c18125160e01f2198c0610c9e1eda16ac2e500c21edc327820b8c9a05c43e1412d815619343e1812d05ca18e40b8412d815601843db849716361bd4096844b088e0b4c2d8885f0efd02ae02e80610f6e10f4055820b06620dbc16a433180ba01843db843d06620dbe0c084aa841702ac03087b70c9a1f0c37a83d704160b5603087b70dea04b43bb844b05aa01f2096cb8312b208845b640ab9636017403087b7087a04b4252896700ba01843db843d0dea203c10d82d1059e16c42e280ab10be1b4a096c0610f6e017421e812d066319343e186f504170b943fa817188861f12096c1810d6101961f3857080bb017432687c280bb05c402e82cb03da1c4403087b70f3e01943de812d0c9e1f1405c8a81052904b63cf871100ba1db403287bd013a1ebc03087b702e20b2c4b989150f89027605c84f5085a206c14888dd046a169458e812c80cb1c4405c805d0eda05c416382cb121e22da02ec63700c21edc02e81710dea1ffc19982bd0e5619343e182a5110a1d0a02ec17100ba0af431b405d80ca1ebc38880610f6e196c3c6843500ba1f14395880d0c9a01343e185f3124a184c04e8461094e0f141bb84070172231a04ec3a100ba1f142f984f50c5a148c22b859680cb1c4403087b70cb61e3421a836b02e210dc1f284ab078a0dbc3ac82bd0bde1cac406841b009a031407e8a8506f1017618080610f6e196c38886f500ba05643ff81850ada136c05c847d0f5e10b407d80cf0c12191c3ac405d80c21edc32d805d00ca11e404e8b830a7e1d0a04ec5510e8501962bc84da80bb05c403087b70dea257c198865b09aa155c240805d16ca2e0c2b388510c82163c3ac85a90b6e1254265405d80c21edc32d81710dea0f442c9858f0ada01f402e80650e8501761d8809d06b6082c02e455780c21edc32d8b4d094e0f445c144d58e2201843db8ae90bd22a643ac417182e21cac26a876d0e2202e40b38295064a07d443f810089ab01843db87110dea196c05c87eb0eb21d0c17d82db0b8105c603087b70aae1db40f6871111ee1ef453487c50c9e25cc26a8171050a0c442f48b0311961e0247bc71111ee167c4f148f78c9a1f0c388879f11ee248605c85350a6e2b44148829504fa06ac3f28457123d23de32686130f8522de38880610f6e1bd45ba851d14d21f1432382750fc2266a326c64d00c219543db464d8b962d4c16f87428aef0b745a945578e2202e4148855704f61d6417d892104f61d6438880610f6e1bd40ac87ff108626c406285ef0f5e10b407d455780c2196c3db452f8bd217f4183864d0c850bfe170860304b622145e042ef88ba1862084cbc10212210a0dfcaad0d6905461a2833f04d6212a03cc5cb0e7501863cf80610eda0bbc2ab872b035201e432b8a650f8501e6030876d00f20b6c3a1407980c21db437a807904ee0bfc0df87c502a2294a17fc0610eda1bd444c82ff04c60bbc2ab872b067e22dc5e081470e22215c05c88f680f301e43e281bf95c206fc2e587c2837f2b845a987c280f3155c17784c300c21db42448301067a294c18083410c121bd42d885a902a21de4169807915ea1904321808d0a5e112c4148485002206fc11385770461294e3048a530c3e1f0a529c5570e560bbc030876d159e1c4415f89390eb1054630485b10b520542525c2c315c9155e2ab87c300c21db44d787428aaf155c030876d04e61bd4567871105861d0c16d8ae494170bec1a149f9857a09cc32889890bd222e45e08b51137926ee16e8af692d7015457e493d83b22d5a486c3e508720fe2177c7bd05de1e3231bc75906df2a6438842ef8aae) (q (ReplayFast.packedGroup 6 0x18fc12e84950b1d02760028ad10aae1d2c2e686c70cee2b5c3508a91000a04942ab874b0b9a1b1c2d486c10d420d2400b8a13013a1b5a2abc0f3018504d656b8ad11112185430c828f026a17dc0d28b448aab00143a5418b8636062a092c31b024a062e2e58556824b1a8438e81250b9a1b1c4908892824b001438e86a1068e062c36b8a670e96049400b418b800a0d341a3834911262da429986db0e9602c414a81a10ee61a9436389d10d6e15540c54561887a2d9a2abc0050db2155c26e834b069a1a8409786c113521fac36d4557800a02c43a5418b85a60a9c0ef818a8aab144427a836311e612bc1a984e70abe237427a862b081216941ef8a8f11b101ee5d5807a89bb00141a3834b0842172c1fa424789ba091a02ecb3300b915164d1805c8a3f22ac02e4027804e017228dc9d500b91466550805c8a2f2b1402e4501915a017227ec6f100b913ee2ca805c89f3213402e44f78ac20172278c4dd14a1065e0cb805c89bf18ec02e44d58ff60172265c7d500b912f6431805c8487137412144bb8f42017225ac84900b9127e552805c8917238c02e441790b601721e9ca9f00b90e46491805c83cb079402e436f89ba20321b6c90900b907760ee805c83c7078c02e436b8ad6017219cc56f00b90cce2b2805c866312f402e41df83be0172176c5e500b90b562f5805c85a7146c02e42cd8a320172157c4dd0a3d0a9e2f6805c8473137437341e989ba07a20f5c4dd03d5089e280805c841713ec02e418f89f201720c5c4fd00b9047e27b805c80db15a402e406189e2017201ec4bb00b900ee25a805c807313741b6403789ba15ca007c4dd06d5003628b805c800b01b403085d704f600ec01b86eb001e001401c800d0522231405880b90d821b74304843d022a056419082e5023e00f452b849e807b001401e806100da003400785d70dd623142b386c0807b00ec030827b00da0014006800f052202c42eb86eb118a1b0405c86dd087a00dc01c811502b20c84172811f007a062c4c582970636241c16281ed0c120fdc1fc8b870b8a16dc37982d9093e04b448c82df0ded062e3048a2f05a5047e030829700da0c6c13d8291016202e436e803b087a241c16281ed0dd6172c2e686f7025a1bca040c341067e0994164406d80c200ec13d829100da1b92039c5b1145d01b60588037007202e436e843d1071017e0988320807b01cc00680808077018413d8291016200ec37b86e1000a01b41c188b313f60d7a01dc06104f60a3c0d0811f00be062c21c86ef0dd2003c002800d002e00ec22e86150b361aac01e81a3031e069436f84110de60b0c13288c10de900f6030820b04f60a3c148801f14ea237c22e86190c2a17d40078005001a2b84360803d0dd606b42118939044e1bd208fc18b00c2175c04b800f001a0014105805f08721bbc37480170dd6047c36f84230dea018401e8939044f248c379411f801e00140068017041601842eb805f031610e437786d90fa209ec37486eb05220a3c1e181a111ca07b4030803b006e1bac1278a9504220f2c041850306ee146c08f418b80c209ec00789e3156905c6026897880eb05cc339405f80ea082c007805f156a00140068017007a00e40b886ef082e11840b4848e82e3003c02f8ab5000a003400b8af300c104d605d8a1e823f0d8c02e4081907a04a203ac0610bae003c02f8ab500ea001400680170dde082c05c808080eb00f401c80750b5216bc20d4075807a00e420b846100c201cc4108a430bd6179c1a7805d0df2121c447838f00ea244c44686310c661bdc14f859b02e2137c299854709921bca03ac5b30b72018403a800f05ca0bac372877505b20b6c113408180c2175c0078005001a033c09a80fd01f60204245840b0f9e16941ef82a304721f9c00e818f133102a62d483f880bf003c002800d002e01842eb805f0df2025c01b803915c21bdc2e582dd015202c4483811506722d4a054c7eb00c101b603c85450151017e030827b052200dc01c80b1022a05644838061041609ec15386ef001e0014006801700e601b4375828f0342062c46f87cd05860ccc19b86df1272255437986ab0d12155437b880508ba1d7c234811f0a66017a153c061007a00e4153420b80c200f4007800500720034210820b002e263421286ef054f20842d482a5913e2432105c00f04162ad421a86e8841701842eb803d0dd6003c002800d04161b6446286c1142a1bbc21486e88417018413d8421006e00e40c1891c82e3180c31180610dd6003c002800d05ba231436c40a98ab20e42030c6e300c200e401d800f001a001414282bb05f61b64172820b007200ec4a986f9001e0034002828505760bec36c87510dd60b0405440618dc600e401d895300c20b9417d82a70b9e003c00680050db205c404b820a82e3003c0b8820b91ba2ad20b8c037007210f415740618dc617bc37785ed00ba173c2d985a9007200ec4a986f912ba01840b8820b057a1b7c05c82a50dee196438442a58a1a1bac492897d052229d422f85a30d6a157451a86e8841717bc3778171007200ec4a986f9001e003400286d9085a1bac097417192ba00e401d89530df21bac0078005001a1b7415f82c10db202a64e186de80c31b8c4ae85cf007200ec4a980610dba0afc04b40618dc617bc37780390076254c37c800f000a003400b8467084a) (ReplayFast.packedGroup 6 0x66e0628a4d01f905961f28565104211842f3813f8c5a1eea082c3e50b9a25ec4da40df8ba61e24017872701aa1c34026873f025a152c41984ed11b60ddc2ad824f17190356007807b0f560f94096873f15a610e43aa889b00fe005c06684b90366152c2e689eb0bce03544098567168d035646481b30b9a27ac4b1881f126a2e1a066c73f0366152c2e689eb005e1c9c3dd8105128e0b942cb821d165e0b6c168407f88720f9441380df017e16e42f3882f111e159203dc12d09861cfc2ef878906c6033403d81a1037606cc00b807f01aa104203fc02f0e4e14343118797038607343aa80dd12a61eec2f98a75153501ee200802f0e4e14343c483630f920e5403d834f06e618d409f407b82ca00bc3938395039a1d540e180cd0bbe04b4200850d0f120d8c3e4873f0a96066c3b9897b00f612b42dd85c309ce156c2c7807f04620e1c0178727039a1d540e180cd0bbe10043c483630f9214a42068461018a18fc15d82b70f760c9c082413f805e1c9c0e687550396070c066812d0802177c286878906c61f2439f854b0c461e5c1e2813f0ab6162403d858e827f177c1b184e714761684294813f15c619b41be8399072e1b24308847280f71cfc136825d0afe025c18c807a82cb0e54017872703e205921cac0cd0bbe04b4200802f0e4e14343c483630f921cfc2a5841109da12b42d0855b0ee614a41a7846106e60f142c7826d04ba025c18a84da82cb177c0968401005e1c9c286878906c61f2439f854b09860ddc1ba8395069e008c3b98357095a1a8c20881c7122209fc51e8290819b04b4200802f0e4e14343c483630f921cfc2a584c30f2e1c3421f804d06ee0dd41ca834f019a0684011877306ae284433c80b10d7a04040b283ce819b0f1402683630a1a07f40fc824f046602242c78ae30ab6033451d412d825a1ed21b8c8bd06e226ca197c0110012030a0bfc1a910e220c2096c02f02171c9c3118797136d023e2d48a7880ff023c03f41078af2076c083884280ff0ea41ec402f8e7e00bc3b4826505b601fc0d7821d05161de411587bb169e188a03fc02f0ed21cfc16d807f02160bec14282bd025a05fc0c4807d0aae16cc442417f828e051442b412d805e1da439f82db057a099417d833d02fe023438680b9025a19443dd412d8c461cfc017876904ca224c2998a630461042e3aa807f005e1da439f82db04ca042c2e781790af205fc197821b059e1cfc10d802f0ed20b6c17e827b04ca1fac14780b1034208a41d7868d000e04a422683fc80ff00bc3b4873f05b6099403f899306761c3415e868880ff00bc3b482e505f60e343aa810b0dda01fa085c64d0ea901fe13d84f5005e1da43f48986805f042c39f812d0a9614740db819b09ea0c6c372870d012e09a4017801100fe044411c81eb045a01c4346411185821b9a03fc5cd09a900be39f812d036e14740cd854b0dca1c341348797022221a4160875500be0b9c17487eb005e08741ae8016805f1cfc116802f0d1a005c05a80bd00fe06344cf41118e7e015402b8017043a1a34116410b8e7e04b40db851d0a962c840cd834f09ea0c6c372870d012e09a4107851b042200fc02a81110216003c374841b104e245c1a546e98f12142c3d587c915cd017e13d84f511f60a4402f82a0825b1b9438687b50dd20b0409687548dd313d418d86e50e1a025c3c4812d0eaa0a141888abf053a13e40e188f30f5504b631181ed0f2e04b2373c0dd10ed11c614484708dcb059c05c87970dca03cc0f68325064208d409e87d9010620cc08046e581e620cc07d46e3882a136c007806c8dc305fc45246df899212b42578544847f08fc4eb41e582fe079236ec0e510ed158e11e85628db709ec2e687e312191b4e2e6848a869b12e41a6451b801a00ec28d46c785da01b432046b781c227b22a3c54709151ac6036863e8d1302e459c4577857a15da33bc2bd0cae15de13989ba8a7b195c2e5857686070b4c32b82730a7a0ccc2c542b980ae046a045c2c303b2232c15c83030ac221bc2bc808b012a1912339c5790235193613d89e30e19191e19882a7050e171a31dc0b1116518e60078ad28c6f17a458446238f722c5439f461f8ac20d0a2e2c3070b8917b615f8988865b0b0c196856f0bd703841584597851626522b4c2a7163d13e616084f88787038403e405f80be0f0a111c1510b2e05e42b4419f8516088c0cf42d78022087416b45e587ca0b542e34005800a234a17fc00505fd0426002810882a300140a845cf800a292a2e2c00513f10fc600283f08b8300143e545af800a288a2cbc00515c916560028a1c89f7001427d4579800a2f022b9c0051771132e00284ca8adf001441f42b9800a0ae22b5c00512c90f5600283d483cb00140f24261800a0982093c005024d15a600288f0868f00141a3434d800a0d321c5c00507150d2e002834a8acb0014400425b800a096a2b0c0051255090600282408aaf0014435425d800a0972229c00511310e36002884a80fb001403e43818a660bba0c5c5cb14cd04d605c89e6824b001404e870306360e041c5838d0c4e174404b85cb0ac1027604e818b0e39027604e86a1123e02c409a86c70b9a155204ec09d086a1a9204ec00509ea0d1c1a481250d82155c3a583f70b5216ac355809d0bee114c30980170a66284c32786d70d4a29fc1b1806d07a6))))) (q (q (q (ReplayFast.packedGroup 6 0x11ec00b42d588f2005a15bc47d002d095e1e8801684ab193c00b4247892e005a111c65b002d07ce21e801683e3195400b41ef8ca6005a0ebc659002d066e28981a9033500be3258655005d066e30d85331595062e00b86590b9105961398340827f17340db851e808b059400b80450e4204fc169818b0f4e01b432787db03360da41b6820b0b7607741e9807c8337193c4b9418b827e01143908165002e062c210843508521c1c3c9819b0cb6060c45481d7060607bc56e41d789ea075a0cdc4f503ae1d8c1f2813f05aa172c408885f09ee04920c5c0450e42059400b813f07720edc27a81d703e21d8c0cd874f13820c8c2ce82e508121e4c142872309fa03a40c58aeb0066030a0f8c4f503ae26bc39c41ef914228fc5c34165808a1c8427a8489085e0594313802f04e6075c19189c70cae0b940ac82dd068105963d3842f008a1c840b2813f00da0ee41db84f50b4a09ec204874f0f26077c28c89810826254a0b2c42f04a901161db83b50a2a059438381f306ee0dcc02284f5069e0dec1dc83b704461e9c1238017087a07c420485a507be0a3c0d481a303dd091e27a83b9076e091c3c984090b4a09561dc83b5091a06fc4e3424787720ed412387a308ba1232123c4390b96290a111c3b9076a13d40eb8223002e270424689c70b3e06fa111c5cb07720edc21e818b0f260bd41fa41f389ea0ed41db81650e0e04fc210842f0852005c3c982d507ca07c43d381d70b96204442f84f70d4107c609f879307ca0b5423e8565018a03943a788a305ca11f432786e282cb14540b241ef94660d5a0dfc12b052104fe1dc83b7076a13d409f85a30b4212bc0df80170f06142c0af842f0f260dcc1a7879b0b9a0f9447541bf827e06fc3d385a1077213d4007878302be1e4c2f38a12837f13d409f859b138104fe27a813f0a161e0a0cdc2eb0645059621a89f082bf10a4294413f876e0eec2734131938e2b0422c8a70825b124c247808908c5025e1e38459092500be017809702171dbc2e58105961e1cca06fcad1086613d409a80b902d20a4408082950fd6167c13e801d01be0364233867d153a2d2c34f40df93a62bc204bc017012e05d421989c70891025e27a809716521c52066c1bf06fd00be27a8097002e2b3c5708714802f00bc00b810b0f6901ee16d8222802f01ec39f85cd002e152c24581bb0b2d01ee39f85cd002e152c00684bd165e1cfc2e680170a96122c0d9800d097a16bc1f481a10076171c1538926802f005c3d5802f0e4e14342e9879700f61da4066895512fe09440e5831f047a0954276407b805e1c9c06f81a90c4601ec32887bb0be60c6c28685d30f2e25543af89250d3a1b2c1d085390a461494274862d0c5e072c0e68ad481bf188c3cb80df14ca1ed206fc73f05b60a3c14a827b016202e42c187550e1a22142bc825a819b005c3d5807b0c4600bc393873f0c1e1e5c3b4865d064a0c841298251019a037c0d081ef03521ed42a587890dd210441a78aa281bf189c00b87ab0ba61e5c14788fb05f2169409e81410f92102a066c50d0ba607d40f9828f052a167c2d1827d04fe222400d861309d2117c22b8a7c802f1e5c01787270f12003c00b8ad30e1a013409680cd0396037a066c02f0e4e1e24007801715a61c34026850d03f204b414b8401034e068c05c88c7020204c456880d880ff021c34b815f04ad005e3c48623005e1c9c28685d30eaa0734082884f04f60a8c09e80170e1a20cc026817111b6031c0d381a3046a24444cf86a301120de41ab839f073a186200bc5d30eaa00bc39381cd04f60a8c06281050f6a003c1f2843900fe226c41080170bce0332082c02f0e4e1d543c481a901ab0dc4418407b805e1c9c03d87ab01aa07343aa8105025b003c5698832820b00bc39380d5039a1d5403d87ab020a1e24007804d15a61c32082c12d00f600bc39380d50396073408287ab0eaa17bc1f285cd001e2b4c410819b0e1904163d5802f0e4e1e5c21c870d01bf02e44aa89dd020203f4098866881ab00bc393812d00f614343d5873f0a961e5c06a842108721e24386804d11b607e40d080df0bce17bc4bd87bb0eaa0d3c1bc80890cc2213a06fc02f0e4e01ec3d580d50f1210e4386804d025a14342e9842111b6093c3cb80df020a13a455b855b02ca02c408080870262116a082c02f0e4e01ec3d580d50f1210e4386804d025a1434311842103f2068446d873f0a9612b42d1859b09661dcc1a7837901120a4404f801f12221aec1e78399072e185a06fc07b0f560f940178727025a143406f8361020a107c23080d50f1210e4386804d0ba610840fc81a111b6093c2e6873f0a9603f405881650ab613a440484ad0b361d543b9835d07aa251409f41658f1200bc393870d009a173439f854b02c90416017872700f61eac06a878908721c34026812d0a1a174c21088db049e173439f854b018a03f4058810509d2156c0b2c58f078a0de41a78904820b01ec3d580d50f1200bc39384390e1a0134096850d0ba6108406280fd016207e40d088db049e0f942e6873f0a9612b42d1877305460d3c1ae875506f20f5407483c5128a171c00b858f0a5a091c01b824b12e903560178727025a01ec28680df06c2174c3d583e50b9a1cfc2a5878901aa1c34419804d11b607e412781a1020a0d3c1bc83c50b1e156c274859b02ca) (q (ReplayFast.packedGroup 6 0x15e40ec81c3050a0b041ce80c51106009405f86c0873b10a41b1850b0ba62812195c5690ba6018c19681db06ae070c160839d0656031407081030ade085c28183cf06c610a450243cf865a076c195806306ae03740ec83c981821a92195c063065a076c1ab857903b20b04012832b017e1a92195c2c1073a0cac2b4439d80c60cb40ed83570af2076414282c1073a046c0128057093e296a1cec063065a076c1ab81d901ba03941b3c0c10dad0d5e2bc82c107b20f0c08b432d850a0b04196820d00ae15842ab82b10206018c57743358656195c3c7432b8bba088a14fc0c101b5018e031810905f60a7a06dc00f15a60f22031c28505820cac14e83350ad2042421080f306ce036c06e80e1021a083410b81c303b60764329807d0bda195c2c38645073a018c1ab83cf0e6e23cc2ee87c0879f2b843d940db850a0b04441832b108e0a742b481f301b603041e4c0bf0739036e0f9832b05820a14441884710860a742b481090226261c02a839d01b601f21cec6d70d4a1774360436786560cd414282c10a3a083c49e821712d6076c02b807d0aae16d42d484d701b60d1a1abc0c50ba627243c7836308221684206435181821c72019c03307a90d2e160820d020e015c30f40458c2a144422c86130a6a0114050848685e30dec1f285e70bb50a8e1cf839906e505ee0c0817b00f9033624481ab034a0332131c3e90695082e0c0807c831b173430c846308ba19940f9818d07f22044513834a819b03341a841dd8466126a0b2c22302c90416309839f06ad028e0f9881080eb0bac221400195c2034c00082eb0ede01d405182db0e8901d6069800105d61dbc03a827b0bae109423381590af212441e2828f03ba04143c7836308220a6c21b41dd84c606841b581dd0e5a06a43df87990415077613182c305a6077410740a381a60004175876f00ea09ec17280a3051e068414f872d03521efc3cc86d28147034c00082eb0ede01d417280a30e5a0a7e161829e80eb2b842eb842501a6000417882f308ce100438980cf00ea2404205840f00d6070c1ed859d06c21a44506855b09ca0f3c15180b10fce1b5407e42a387f221cc2d48226853f09cc19d420b801a16320e9c25f0af1028e0008467084a175c051416d8076134a051c1cd0a1a041405185a50532102a051c0a30545041623385a1020a1022051c405014504162cd84e11419034e00082eb009f172c08282dd0cae2d4a000ca0708ce10942eb87cf0cfa18cc44680d301a216742fd85f90ab60a7c20481c304760d84272820b0792140c246816d08ee01ac1b384970cde1a441ce8379093a013c00081d282db119c2eb84250cfa17ec31985f90f9e034c446829f0476167420484e5079205b424846538446060c1a1464f85d6017a326c253141d011645f8535051e2ac452280448ad30af40ef85688993069c05d87e686ab183c31a43518c26167c2cd85f50bee0a442648619016a0e741a883548c6b1f1c31a863b8912033629b853514ea237c06646358f8e18d40d287910a22184c2cf859b0bea17dc14884c9016a0d4231ac8bf0a221e42265c057099518a62fa86130c47149429186168ad7180c01789e0893f17bc2b089330ad5008e16981df093d008601180210529186e5148a6d08ca0944173831e8c2f142c51a4611871a0b422f1c2d509ed005e0be8323002d177621484670879176e15b84148b9f09742c745c982fa061403e45c185d603e22d3c36d002d165e01b858380e20eea2bfc5e7056e190a0a8c2db02a20cf40c2838c814313d455684c504fe169c05082908a530e84291837e832b00ec1998a55113a14ec3058531097606f40ca85ae8a3f01bc35b43b988960ee221fc223030a05f421f451b8b9a29545ca45198f8e02e401785cb13b61f5c3a3450f8d5a1b1227ec18504ee0d0227bc2ed0d61138e1a7863a895719942324045808a2cf206fc04501bd033602280cc895301144db407f808a01fa02fc04500bd129e0228b36825f011409744a5808a242a211c04508450f7602283dc8947011454d44a1808a1f9224ec04509c5126e02287d88933011431443bd808a0ef224bc0451481125602289c2891f01144bf4351808a0d42244c04514c9121e0228a72890b011454a40c9808a0322240c0450cfd11fe02289b886ff01141bf447d808a1ae223dc0450cd911e6022867a80d701140354477808a19d2239c0450d6911960228668835b01140d64463808a1d7a22dc04511f10be602282f880a30114028444f84ae0e520dec007002206f2092c9a7002600540058124888f111c3d2444d889a113c2e3439b87ca0e6a224c257072d02661d48099072d01160228782887f01f4229836b0b2110f62ec846486cf178c1b3415f8bbe057a0b8c50f02e110ee1c18aae826f177409b41078586041a21bc5db165510c62188a8a87b30b0c3704005857a00121ebc0710b810f4e28e894c805f195c01743d1891219720c4c48903110f3e244843e877712241ec43b98912121a1dbc4890909005e2548016876b128c00b43af894e005a1d4c4a5002d0e5e2508016872b12ac00b41818302005a0c2c185002d05ee0bd801682fb05f400b438788ee005a0c1c183002d0df624c801686f710dc00b43778876005a1b8c495002d0db61eb8016864f127400b432388fe005a18cc49b002d0c0e240801685eb) (ReplayFast.packedGroup 6 0x1aaa088c717024614743a040938e2e048c3a0851d02461d0438b82c1012616d445881b90222038406e807d0d5606c40cf411190ea044415841b98e2e0b040918741012616d44588285157e13d402b83d710ca24bc3554093858211c40018057012621940dc86aa83270b0415382cd03be11c400184b50125048e091873680430a3c558897104fa09fc0108afe824713d438b80250a220b0414282970326168c13e827f06a6048c15381df00062c34265412391e6048c30b419389ea1c5c0128429052e0a44147801f034206940c984af11e60d8c30b8a3d0245064e38b82c1050a1ccc15381df09f2000c17280570fba0832099c235009a094c09982f8829f0afc002857903d217b4100845280cb1804032414d960a21da0a2c2230b920d0a090c0e902370dec410410d90be2dbc1fc410987821dd2083c2bd05620d0c3fb8185000e00440e0866682070534228403d807a14c2054c44d08a102462a985410025018e1b4822680a70d3c524402b8d2611f2012c02b08720094031815905ca0c84029402580c600ac07282c10236009402b82131186076c05481de811f018c01580e505820ddc04782131186076c0ef8091015301f40ab800f12c1024602b81810235023e015837700c617bc07282c1004a27a40c082a907fd018e391802a80a700ac16085ef01ca214c00280530d3200ac05f8053858217bc0728853000a018c36c828911c225bc0ef800f00a5018e14280e50582015408984f50bde0ffc43b83d680a70b0422a837701ca0fb40578b19029e21dc1dc402b80a600143b38285062200ac27c40538f66014c0f98ae10f62172c301802f0b321cf2029c0050ece0b0402980dd017e24bc08c80910211014e27a82c100a6038405486d700c6015408e815907ae0c9403e824f03b626c410685af011d02a6496873c80a70b04029884705ca0c840ac811b00ae0482029c6d700c6219a015c2c10dba0434045802b021a041c2f480a90116174c160829101620a3c0d0810311ca10bc0b787f300a6093c17285f10b3608340e184e90ab619243208461100a0512081c107058207cc561810280a7043414880b1051e068408385e9058221dc188860901c2040c4728903049e1ec410b85cb032619042ba87348057041c2f485d3058209e42cf85a3137a0c4455f88cb03861b5c2748609062217a4160855b0c9218dc015816f04a900ae192824f032606041238319023a00ac02941939206051601787b0820707cc081410780aa015c08386d682070b0413081030dae0154106811d03b6082a091c23b11b1048643a8111861e01f2084c2890211043605f8289021a0374160810990ea042403e80af061e16dc15a410d81ba0b0402b86e70ba60f5c05f81128153174c05480050ec2037414482c1017e04343c885e9137a0ad402b82e51551043614480bf01ba20bc1608627125e0f5c084c12110ea01f2083c2871379040e143888704ea26f2054c1ed015220ac0458103019a1e3a081c5cb161e1cda054c2c101521cdc06d86a503b206bc10740db80aa2c02054c2690e6d022e00282c10a06142c28287610f16022c05480db0d4a25ac127826101c20304466811281b7142c282878b01ba0a2428180a90ba60b0405f882f02260514130821503b601f408883d68153022c160805500ae1a9414480dd015207fc15880bf105e053c186807c8153015404586a501ba0a2402b82c1017e20bc054820515be16d4091851a8153015c16080a9029e083c0ed807c8153037414482c104c2080c586814f0b6e02fc057408b8582076449e826101c20c3c158400581b6041c08180050212082404585b7021a02a2084c00501b60b040838103021a03740ff85af011e2c7a06dc109032600142b482c10c72036c01881b503a60314070856f042a070c39e839d0e6d064e00282c1032621bc2b78201860a17aa06dc273040207cc160821503860aac2b486390dae1a94160839d018a074c2e280da84030aac2b48639108215e41608201158e03142b7886f042a1a9436b81c307390806160829e8213001410082c105560ab408482070d8217a458f4207800a06bc2e2874682130ab41558569001e2b4c0848005040e1b5c0d7873c840f0ae40f98183000a081c160865304460cae2b0832986da0e5215cc56905821772156c109000a0b0401882ad000a17140da87470ad200140da800f15a60b042ee873c855b060c0f9811c8557037405f81d2821315a40078ad30f0e001410382c10b8a1e4415585a90b6e0ae40e983f9055a04240f9834315c20cd215cc031017e1a940d787368557001410082c1163d0a7e421867283a70b0442185790225041e00282c103fe015c2b082b080c702fc1b340058582041c14f81d3000a07cc08d4005800a041c03182c100ae080c30f429f800a076c031829e800b018c083800505820d2c2b783290bd50a7e07082ab117201f20e9c1070572018c2b482c103a60d2c1a181d90ac20aac14f898683a7018c0838005057215a4160856f0652038442382b104060a7c089410783a6041a15cc063050a26f418388b880c715a41428063065a076c2bc82b900720d5c0ec832b07920f3c3d942b98582039415c849e879f0b04441869501ba0d9a1e4c32b00c60cb40ed835703b20a141e7840501ba0f22202c2c111061e421e7c32b0ad2018c19681db06ae))) (q (ReplayFast.packedGroup 6 0x174c43041ff8a3a09620fbc26d1281079e111843f0b260ebc17a8452836706cc01441d9802a002c0098348836f06dc01440958b220e9c038c3bb0f5201c404a81d390de07aa0e8c3630ecd072e2e983e2839311a434141c786c610a42eb859b0b3a252c20841c18b42057a0dec26d005106e61a081ad85b600a20cec7d70051063616d82fc82eb0b0c0ba85790612097c19e418b85c200a20bac33f068a0c2c2b7416186f6204a0a7c72515a61bea0a6c37b0e15050e0128ad30e4904de11e87848137026c1dd4119822e2c9408c40638662078c1538062826717bc07d406582c20bcc032412f87d20f940784115819e2cea069c38f0ce102862f988930a6a14dc1478925014213144678472819b0f941bd83f881570c7402f4065819604dc2358142805300a439b404586721922014c029008a1bf202ec4b90516171a022c05d15321cc2014c029019a0da439e805d0e6215ac01787410a2224e438b87eb016201143a380d303e6268403281b8808b172c42e85330ce222cc1a786de80530174398874501561d0413d89390fd60a3c0d28029008a2b5c2fb801f05de02d40d6402980ba1cc42eb80cd0e7a1d14055874104f600a4288828f022a1d1c0d287eb003e02c449c871706d203cc0f9887307ee0d3c2a28363016a2d8c4c74115834a14442f9889315ae13141ee40ab8e8a03341b481330b9a02ac00683910e8e2b840f983f907ee20f42db83590a022692055c05d0e62130c066873d0052175c2858363015629d431480d585460dfa066c05d0e621b6c3a0851101aa03343a240d580ba0ecc3984029884210a439e83e5029a00a43a28a2d0c0615c2014c14d08521cf41f284350dfa10bc210805d0e62175c09787470be604cc4d083f910e60fdc2d885a90b9a1d040e482e505d61ccc0c183a9072a11841c38323074a18b44d2835f0ab6001c0048029145613fc08a82250586104c0f3871712920354113414d88521cf421a86fd00ba1cc40a683b30e890536214873d07ca10bc210805d0e6204bc3a385f302660fe42d481c905d6088c399413380ba227c398412f88521cf42178421056e179c409800f0bce0adc12a8a0300da11244b189a48223179c08d41078bea17dc239401b8036007c0fc40ff85062dea06cc453127d02ee2eb850d102d02ce28a89cc8127088c19f833d02fa114a02ec09305f60172049c0930e8e02cc3a2802f00ba02ec38b80ff057e1bf406c80b913b62aea07fc73701761c5c02e831b01fe093c22981070dfa07f44a480df0315041e39b87170a2a172c02e81790402147c0e181f3087207dc39e81a1129217742a340ff805e26ec02e40bb805e15dc02e40b381261d1c02e84f5063604440598005106a0af401387370a1602ec39e8363029a177428384c30446070c08340bb80ba0af42f780bb019326c40a240bb81920172059c11101261d1c38b80b309521d02059c5330e2e0a1409985cd098614cc09785f309ea1cdc007814d0e7a0f942f78ad30dfa10d402680b301760dfc29c84410d9603fc3ef81a1034e2d045c3877b07c221e426c40bb873e0e641bc40b38bde0f942f984f50a4a148c274862f0c5a070c0e381cb0282118415d8415018a0dec4638431017602cc255414d88520d8c31182a306fe11b453740ff80ba0e242f786fd086a01340fe81f90386071c0e582bb018a231c07f80bb0166199403f41338b9a00ec006848b09a206f427d8369165e1792097c5150e6d044604988930e8d03ee1438b7881b316cc2dd85bd0b7e2aca064c00501b102ae309859f052202c405e80b9016a063437e4093819218242f4805d060e194432184610d8e024c4d4873707b60f940af873c81270174142865110a2156c2f48af5060e1b1c32180ab0e8a13d4256819d0126053c06ccacf0df90326055874500ba194418384f50b56173436388510e82156c2578093159e1bf425480050e2d024e32886c70afe024a055c05d0ca20c1c27a85fd0a5e105c428855b0ad61d0425781b90906024e39e86170e6d0176064874101b21cdc05580c90e82173402e86fd0126145430a88890c3217d42fb828f0a660dfc0d0848b001e2b4c39e842906c60a8a055c60f01261ccc22e849505c61d1c2f4831101550176064874100ba03662b5874480bb1ccc06487410b9a024c0f680f3059613d414b80d913ea2a4c35f847f0e8e017412a843302ea276456082510266129c22c83cd159101761428abf038617a40f6805d0c6e090c286855b09d2053425683e513510366190831f1526094403f40c981261ccc28981a912e214cc25484950e8a1d1c2e587348127024c14b87330dfa04443a0812f038202e40b388df11ba0a4414a80fb0202274c192827d0356036404180c88383206c11a88dc837319c455d41b1895e141421a842d09ea20c40d581a515a2198c354868f06ca067e273819f09d504be049812f0df9067e11d81d08223024c37e8111025f10d439b411181260444399812f0df9048e56888d904fa2a5a088c7470b9a1c5c28e8111097206c44d483e70a3504462b587470bd20c443048285022209545848919112104463998745012601a437e40ab84aa02aa049c2850e2e0b04091874101260764088819f0e8e1b9c4de86ab04ea25aa0cfc73702221c5c04981db03b2070c09187410326009416085dd02f61044256892f1162) (q (ReplayFast.packedGroup 6 0x13d42e681f3144e286440887910d82099428a81bb0c8e06cc40584e880df117c1d1405b80b601bc097419b8c06066a17fc2230b9207da17ec3e504f60dec54341d783ae2aea179c37b104503660d685cd13d606ec1458b2f0c2203640b842e7815a122a171c25705590b6e0c1822a85af174c5a0801b039a251c36880410ac6149c208406b879602cc0fe823300d50796115828503c90a8630a88890c3217d424c828e848f172c12341658b06163207ac2d702d20b8c3e080f516b21cba07ac2d705ce0b5c0ac80f5035a059207ac2f30eba09ec13984f505c60b5c17282a101ea0b6a179c27304460b5c0ac82bd14150b8e17982e30ee10be617d81f685e7059c16b408583660212173c1670ee10b5e16b82e7159e1f1a173c2d710aa02e417384a50ee10b9e173872f01721fac33b875c85cf0b5c567851885bf095c57642d78f22215416b82df0ee10b5e16b87c105c702b411181bd01721fac14a875d03420bec0fb85c9035a0b8605d817085af130c1708771044606f405c82d685c31e4442a82df864a0c8405c8049846a235408089d30092126a16dc22305af1f043f582950eba06a40a882bd0e5d0b3609589be8483060c28f84530656194a10ac2410b1d074e0e98214813b005404e41f9897e07e429842bb8a3a295215cc067035d0276009800b013a1c0a11dc26307f107fe11d84d2805307fc01441f783ee00a206dc0db00510ab62e7802882a3054401442ab978a00a203dc07b00510aa616b8028827f04fc014429f87e200a214cc2ff00510a0e25d802881030204014407980f200a20c6c18d0051033e067802884eb20940144229845200a2135c599005109a61e9802884cb1654014425d8e7600a212dcb770051094e26a80288487246c014423b92d200a2118c8c9005108be4ac8028845b24b4014422b84b600a2113c25d005108864ad8028843f2214014421d90d200a210cc2190051086e110802883f3087c01441cb8a8600a20ddc21d005106d61328028835f08b401441a7845e00a20bcc559005105c6115802882b708c401441498a7e00a2095c551005104460da8028820b06bc01440ff837600a207bc26900510366135802881a30bec27840cf897e1b3a065c37b106d031e161807702f215ca05dc21b005102ae11d823d109d024e217874c8097088c230832301b218c2020c27b0096068c147401b8082006c20080aa8037024c00d8041015703cc0e685d7017612cc025c27b051e1fac0d38274803700a4020801b0bae14340e68a4700961d840c180c7128e0b940fb404b8a1a073402582e9039602aa063c22304aa1d840ad8790815709ec14882e70c2a04ac1de4093839a14342eb80930f62291c3c7409f8b961872049c209003607c459a4085961600a200dc1cd0a1a202400d84250176168c2eb804101e610bc27683650d5e1a1c049404b8a1a1f4a00dc1cd0a1a175c40480bb09da1f4c09e84b300360b9c025842301a2101c0428253063a11dc3ca4085939e07ec3328a9d08c9012e28687d3003602ec25985a3039a20242eb84ed008203cc17382eb027a073428685d7010a012c23c8685012502162eb80ab139e186c14880ff0cc9012e32680850096027c2878364813f2644248409381ae027c3f5401b812602ec25884b30b36168c0e6850d0bae010407987eb051e03fc00d8b410cc61a0406b8423090e0a3c0d080290f1e05243b040938176166c284825912061efa020c243019e01042198093039a14342eb8b73101202ec27687d3019612b425981f9046a0a7c1b2804d02e20684063879901ee2c441a7877281ef08d406580f715b601aa067c1cd0a1a033c40440418486044404984c3039a14342eb8b73101202ec27687d30b3612cc020843506ca1aa42648662808314340e681f9046a032c08283650d521abc331847b0082006c4fb4105846a032c0e6850d020a03dc035831d11a904160268087011223541bc801b0cd61a9c082406b80d61b32088c0930222024c11387b1001e0bc43e3837b07ca090c0b881a10126073428687d31012178417282eb018a0c8c1c3876f083600a43cc85b912f60b6c1ac8b8712b221f2113c78f0223180c11340938486031c14181cd0a1a175c14b87d31012142427680c5019e0d843d6809302222d0a049c243018e0a0c28487bf039a143440487d3053207b414b876b05ba0b2404942838866073428685d716e61f4c40480bb09da033c06584b303f208d414f828306c90a7e35486af0cc611ec00d89aa850714243df80290506094c4d7876a8507073440487d301ee235a0fcc8db139e288207bc0f701ea006c500823508b5031e12181cd0a1a09ec49c8b3b0522031c07b81f90176072c30a8b410962184c1d08a5c81271ff428482e501261daa121c2430a121c3a121c24309861c4c05d895514ea166c258846313fe0dfa121c509048509d607f8a24829b0534380426f83e217f455d426d86c6080a130c26f0051097e12a82b709ed05360a68b2684b3172c1034247840a2d4a121c56b0e1d05362f9890304261c4c2f985d10c2a115c44988fd0df618ec44983a10a6600a42f9870f06fe14a40ff813f048618b4007870b029a293a121c13f0c521c12109c6030425089e0f889e0842707c4105cabb0413153c0144207961e00a2102c2df005102b62a58028814f02b405383fc8407) (ReplayFast.packedGroup 6 0x1f41b6821507290b762ad81d70ecd0b6631383d0806f189c01b402b8c9200aa16bc63f00550b56321802a8573190401542b789b600aa157c303005507be0f7802a85530ce401542a1862600aa145c315005509d6185802a84df0c240154267862e00aa132c4830055097e180802a84af0c1c01542558ada00aa120c567005501b6036802a847f18f4015423d862200aa117c651005508ae325802a844f0bb4015421b8c0e00aa10bc605005508262f3802a840317a401541ff8bfa00aa0fac429087902461448090837f0e140df41f18ba218b206fc01d01bd045e2ef811683cf175431141d78bbe185a06cc1b301b1072e0d981fe836317cc31741a3886a23520cfc60d0ec900f6305803c827306cc09c419785160aa2045c08b06dd065607b82748323173450c40a1896e0282014c0ad0051061615f820082cf16dc2d483711435010627a8040820325dc015405185aa00aa024c5110f1d00760b380b900220c9446e8235052a040402489d303ea0074041805082eb172c5534165817a02d425041478b9a0e1421d41338c1200aa096c2e500bd043607b82d301b500f610d803c81f3095401540eb86fe14e42fb86cb0c2a19942228190802310d400840e9856e00aa065c0cb15c2039e13982230329032e015865102e9030e2df88fe815f088c27e409b81361622052c3e703e60fe2050c1cb0555024607483e5089a111c05783f31045011611185cd097a0d740b6803b06d60ccc2e48b8707ce079c1b6858100fa0bd41d481f306f60fcc1b48045054e0f5427d80e7089a02ba022c197059216cc0cf8144806708fc0b289d680471ec4000875a80330f9c1428aaa802f084c3c7401181221e3c00b802b01e6004442c85d7102a10cc13d80190b9a0bf200cc0a10f15005e079801110b2005c40a83e5086607c42f382b705e2032c3b0800f103a13044738605008a0b9407c4011803203cc40a83e5084200443c585cd142e04ca008c0190012004407980170842130c1af80c307ed0066048878f002e108401985cd0f16008c1fb835f003202e453a80ea804703cc2e6878b102a17bc048878f002e10cc05880a505e60584352800f0032008c473844101d7122448f81a515a22b5c22f84a0804702443c780f3102a17343c585ef00460822052c0f309ea16ac2d8881501221e3c00b83e50866108423082b7070e00ac47385f30c620b9410d888b01d60b62019c0f3102a17bc00b83e5086610841cd80cd10be0fd401986a505e60e1c473860b1759024600b80f3102a0f9421984210b960e6c066885f07ea180c048874d0bde0f540998bad09ba0e1c1f74091886603cc40a8421002e172c1cd860307ca217c066810d09ba02942b282b7070e00ac04881d70b821d82086c5cb019a03cc197401781e62054219812d05e2003c00b876107ca10840d88565021a16ac12f412d802e1d84079881507ca10840d88565086600ac12b83b5028e061c046812b07620d6c08685c10b521d340b082f3042e0d2200bc42101e6205421981f1005604b43c783e5043217cc2e8878b04ae088c00b839508a617240c280b90c261fac05085330e9a09e40d18225857a127a096c433070604b20d8c433070606c4096878e836310cc0798815056e00ac2f985d10646118421083e504321e2c2e082270256095c11281a90e3e2bec0d482d30c26131c0d84225825617cc2e8862d0ab616342818020842f03cc1c1801100120a1c0dd80c30252085c16c82e511b908662e688b4842f10844d0420989521c7a0f8c43303de03cc18086090afe20520f0c0bb0b9202020e2c4b304cd06fe0d681f705fe08bc112817d16d5068e2c9858f055e0daa0cfc2f5103104b6096802b02d607c40cf81250a9a2cd20cfc1f10bfd06560c1893a82d7082416e81f10c4104b6104826e822f0d8c50240f58bc600ae015816a80df068c0e287e713de2402015c79100de1cbc01589390f82173413d828f034203cc17388df05ad023e05880cc80df00ac3f580b104f60a3c0d0806f011e1f042e681f305762822047c08f0c69028e1258210811f01bc03cc9cb048d01be03782590f8d01be1aa860f005609ec3e0828f034201bc1e885cd0576147412980f7015a096c13a85970b1501be3e0802b0b9a09ec14781a10a3a0a5c161827312d6085c107805704a602b412d8239057100ae12c87c7005601e43b8806f0e5e1d7407a8715004a10943c8890302de23943f9845d0bea025c11a812c80f301bc3ae872f000a05aa013c2e5004d00ae07a87150056180c2e58205154e01e40698b2307ce01bc397875d045a07cc0518b7e805705ac08b875d00de1cbc04787c709ea1e442148291123e167c2d1827d0c260e841aa87c10326022c1b18629033e29fc01541178f8e045c1aa87c0822f1d74037872f01620b040f985cd022e295c4d8411782f6047408b8057078505ae07a87148273078410c897480df1d7403787c7005e20ec03782050f8d04be006819480df07b407a871500de1dc415f812f08ba088c0f98240825f01bc3b880f50e2a18542f8822b035a087c2bc406f94ea0d543e084f500de0944472831f064a08f409789290c2a06842cd85cd05ce143409b412f92aa117c0df84730b461484097406f82d625542318a7506aa1f042478465064204e403782a108e6117429485210a4a04be14280f50e2a)))) (q (q (ReplayFast.packedGroup 6 0x1efc00f8ae1008600bc3df8729045e007c22e878b085e29dc30a891f16e206f42fa816504be06b41a08159012d027e0ae847480871ca43b5802f0f7e007c0b7845d0f1610bc4818a7716e2247c24985f5078e0592013c2bd000a0bec0d6809f018e172200fc0c30f16032c00f876b000a1c3c05c801111be0a4413e829505f607b40d6865f013e0564021401f81961e2c061801f005e1efc27a801d0e1e0094160892508be115c44980f70a520dfc0d881e7004d032e00f8729092a1dac06180cb0e1e088c17d81228197007c39484950ed60b6c06140c9835a032a061c01f0eae054c18d802f0f7e17cc27a861315321c3c111882d124a29d429481f705ca06c2045c2bd03de022c092856f055e04cc0aa408b84ae07bc15e8005040205f42e481db10860acc061828902aa03a4077401f803e080406a808b0ed60af412b8273019103160da81508117035400f801d0e1e00943c58429058203140458086803f1d5c00f876b01aa09cc3f5876b03de035405880b90e1e0b0c41681f306860f64018401f93e603540f6813309ea1e2c09680f50412089c3d689fd06c623ec3f588df003e071432f40f585aa0ae423080e90ab601b43d681c103ad035639480d501ea095c0f781bd022e1c3c091c0b90f16068c0ac81f6822f0afc32940f58eae2a64387875703e6035418d882d0fd602c409140d58e5203543b540e581ca03f206ac02f0f7e1e2c5c5895508c629d4062800f02261eb421481e706c60352062c02f0f7e01b407a408784020a1411e8087056603140e1811682a7193c3b5412383de0e541d4844f13420db40b38051176a00c40ba40d3847a088204fc1b5057a0cea017c02f013e1dac2e5860f000607fc135409f8cae027c0c580d302f207545da410f84be0b5206bc55b003601b2043c201047a0ad2041c1330542048a015ca2900560c7c190808702a500ae32781dd02661fac05882e502e205dc19280890106083408782250056156c3f588fb003e007427a845d016a1854249865f0b3610bc21281cf09de035c1b242258b5216dc10487ad084a0ff41a789fd16221e2a106c06d044e00ac087c461021e10bc3c541dd92aa186a0b8c48511c9054e5b0884f03ba0c7a07ac1530eae01d411380f902660a0c15c80f505160a840b84153803a1c3c0a9844305ca0a1427c84950e51054e09980f9054e0a0c16b80f502a60abc0b8cbb504c201f2016c1a702e200b403340d78d521abc140868701ad081612b82010571080e101801d0e25080e28285d3095e04dc007842f0986000c39682e5040a23cc1b181c30406156c106875b05d20a6c20683df11f62ab423288e507962252106c2010582030c1588b5d0055081600187b104121cb4012875b05d2225c230816f033b10bc192810f093505d612082b8828b00743b3413584ee08bc1a1412584ae07bc1a1412381760b42084c005057a1c4c3ce813481cf00743b740c7850a076c08489b080af10e43d840498f1e000c3b7804900ae09ec063405780ae278c38940c78ad21d6a02bc0030ede00143ad87eb016206b406380570f61031e1f2843907b2031c03e818d07f10126001876f00921d6c13d87eb051e02c40d08a99035a1c4c02b87b107ca10e41ec80c700fa063411484f307f5015e00080e680931efc257835303da000c3b78297000a1c4c00880490f6217bc0028713057a0bec142822510da26c413880c5026a0512024c4af11e6075c2af8122800704943df801d0e26193c3ad84950e5a0094160800302ea12bc3c781f50c56075a001c01d0e260124327875b092a1cb416080250ba20c8418f8087000612bc55b878f03ea11bc24d4003854e0c7c12782c103be000c02b851682eb0b94175875b050a13e2092c31b005e172c102860302ea06740ea80d3024900d601a871a83b309e411241538402099c15c40ed802607640748209082a107c1bb82b702a6027412b80ec83a7086c10b88e6823b03a410482d6822703a4104816081e308041794055849a00dc0e98057006309d4137807c800f001c02a820d00620474089837701e10bbe07c82ee813b02744d342ef84020b5a0aac20104ae0b52081c155020509fe19e83410af20b220eac5cb1461066e109876e823f08b435940fd87ca0dec0748564806b03f43b585130352008407e876b0352144c01a8701051e013449c8b710b4609fc20e80b306a608cc0ea40fd823e07b401a82cb0e02066c3b0804d00760aac05c85cd007603f414a87eb052203140d0874904f2137c3b982a70db2098c597819f1759047e299811f015a1daa0cdc0110e01047e28983be806b07b40cd876f05de0c0416c822700da0c2c1818307001a00ec2e6811f031e051c24584d106d200cc01a8af90bc90c2e0cd876f07020c06177819b0ede03e42f987e103361dbc254830b0ed50bbe0cd876f05de12a43b58301061700ec2e681f305560b9c0d9830990221b62180c03b001a051c1808ae100d90c1e254876a860717c40cd89030edd0bbe177852b0a660c0c09589a68607066c3b7889304350bbe299819b0ede0c0c3b585490a76269c177819b0ede224c07a430383361dbc2898b2c833700bc2e58a2d03361daa180c00d01350bf63f5874885eb0d8c215837485e708f415c42f182920ab2176c255057109b62ad826d00d908562d585a90b5a090429882b9048a) (q (ReplayFast.packedGroup 6 0xa0a1c1b7000500a60148002827f04fc00141358556000a097c25b000504b60e58002825306cc001412584a6000a07dc0fb0005017602e80028247064c001411d800e14a208bc51b0005043e0b68002821b04bc001403b8076000a084c29f000500360068002820725d40014085810a000a080c007094503f60ca800281eb295400140f184d2000a077ca27000503b60c8800281d7226c00140e9970e000a071c79900050386118800281bf001c1bf40dd8ee6000a06bc21d000503561ac800281a30d7400140c589a2000a056c4d3000502a626c8002813b12e4001406d896e000a030c0ad0005014628e800280931fbc00140458b9a000a009c003054e00ec2e6800d028e02b42688369055613ec1ea8501017e0374417844d0025006600185cd003100ce00182270076173400680ad00da0b9c0a38033031d00f6001803b0556173406c803d165e098c03085c68073000c2e6821b00a20f9c0544021842e005200fc0030446003405681bd008a162a003c4c30007007c003802115c2000a00fc01f04b200840038ae10139007e02480c501aa0a641c48039057e001c010801f0bba034200fc01f028612a43d840d5818a0794024c04901aa042a024c01f009206a424480d704b21d6a06bc0e9009314f40108007115e001c010801f01ae1444570804881af001c01080d195c21e3a062c0c50b96081c062c021000e0206570808080d701ac1bc409d8042000c3b7407f8ab60ab2003c0d5000e01fc01080030ede172c00f809d04b902de1c681f680ff088c03f818303e602ce0fb832907190236305819680ff007c00384a90086001c00b80b9003e06a4149801f0a2606a42d181fd0166068c1a982330ef601fa013c2c902a1001e06a82130042000c0cd872d037a088c01381f303060b0c002844f07520d0c1ca815706da01f41248245000e019c1af83f7017e1c74082820f0b0a06ba013c02704261c4c54c875a810711840f8408181be1c4a03dc1ad04be04cc0f6822f037a035c13f82b90b72020a03bc081018a01dc10280e1056d008606a8020805709542c54021804200ac00f80e300f6144c0d4808d086605a405c80b6811b07b43898133035a24e43ad8201057e03440f2407b81c61cb4010802b00f610cc05c80eb034204cc12f81ad045e02e4079872d036a0cf41a082bd0eb6109c3d8820905aa052c1328189048602340ad40eb8fce03aa03dc02101c608bc3968713058601ea075c75b0402042205bcad912da0a4c05b8a370b4609f426640e38a7a0082070c5bf04360a741db40c584aa020615f8257040215e409a80e100f9018e00e86fe804303140104025938a07fc105402181020074040802103da00ac00f80d50e26038c3ad802500c61e3c257820303ae0c8418f823702ee058c24d4063804a1004160820100da018c0ef810d08e21c72071c0eb03da038a075c06d044e07b43c7816f11ca017c11a82e505d204cc080819c81c7017c101878e8193050424d40c7959e1dba062c22b048d027629989df0a26133c271896c80430964010408b855200f202bc04d11d202ca010c05701ce008202bc021159e00aa010c02101aa1cb2010c08101161c4c015801f09ea06a42898021085e1fe414a8ab10b4a02c41a7816f11ca1fcc12883bd0392015c1fb408b8056007c3fc845d1111020600f80c70edd00ae064802b0116038c064802b03de0314161813303de06b40f0808105a205f42dc809d03de04cc0d681e105a20b3c1468128819300ac0f780c901d6038c15b825505fd03ae01581ef01d607dc02882af03de17241938255055a0bc416640eb80a20abc0f78031047e0db413082f1137d032600f8b590191038e12f802a81c303840c281e9050e2cfa064c0c9005607bc07186ff04ae03ac0be85c904aa081415b85ab0b7a086c10b837d064e0fd43f683ab055903ae01581ef04ae07da071c02b0197097c0c181ef03e60ea40c181ef055e114c0dc40c9805607bc07486fb030607cc06483a9005607bc22782af00a226fc10b81490482085454482b88193060c0f78329006102d6099810e805f06f44a8402b8426038c00e802b01aa1c4a015c02f016a007c06a875b0056009205ac1f3003e02d407c80c90226032c007806c81931e3c13d87b104da0a4405880f9026603ac150828b00fa0db406440eb81f22bbc15c40b5816a007a072c1810b4d038e06a80790edd027602882d4805f027401780d5803e031e0718489034a06ac53a8ad70942059447640b58fd6038c47d80b5155a29d456b8472813b007c04e80d50952031a06ac01f01aa084c074875b01ca1ec4015c02b042609b43c7402b81f200aa074c939003d038e22f8b1281ab12a400f40cb81960ddc0748209023a16f410d8419048603b407182e281930ab41218051072d0276064801e813303a407e83e506f61124065809d0436040c1d48099030d032e10b8241023903260d48035019229ac38040c98352297c0f9817e818f0074021c2130e2500be109872c805704cc078401f805600bc3df8043003e2b3c064870e8057010c0f6802f0f7e007c22e84f50ed600740b7870f00560094212861509260c943f9859d011208d40e4849a80571dac00f802f0f7e00ac3ab40c382660a8417640bd82de117427a842f11be185448f84930b3e17d405e83c7051e03ac30c4043805e) (ReplayFast.packedGroup 6 0xc0a6801d00060032009c00100060534004850b058e004c0a2800101e2035c1a7803f05e9004e001814d000a0074006c01905f90016001860f058e053416c8005003a000c219874900361c6a004c003003a1d82002c00100a203f407880f7074a01c2001c003000a032c00180050012080412b81ef002500260018005001207b416481ef0019005e000800f02262052004c003000a07bc00482570402004e06182fe8013000c002800900ca1bea004c06103de014407e802902860db4018801f055e0b542dd85ab0159001600180050012004c0de822302d6060c00b82db0eb5005e0008947035a24fa009c0090006224c2998183000206f411185d303ee02dc172836d11de06c2004c0050012000c00b8043044607b405c81a3035a056417c8012801300040048401102a001428685f30ba6224c30a8a750742037c080811d03ce14940d8862d0e0a04dc4aa846f080e18942324019808a023a004c0010be6174c001800f003200242108011102a0f945be8223004e055c1c381bf0fd9002600c80050006008c004402d929e046a013c06104460b9418285610c5e0db403f4023837a0184111828505f606b40a881f705fe04e4057802f02b2063405d821f034203fc01681a7059e16cc02b8703075a029a00cc00503da000c1648223001b06f40a84009800200140f6850d0ba6000c3828787044606f4004800d01722b3422b88930522274c4ee811d0b461202006c0010bde17cc2e9800f0c6211840b040098006009a002c003000a060c0f9800c800b000400180050802205401980090e3e249444981e708ae117c06f4009837a0184001822300a203c407e81430b160db4000804501a2055402c80a3006d00160008003044601840de80090306008c392805102860014161858b00320d0a011c0010306088c10985d306ee008c39685f3035a02dc02580e4804700040de8061001e0144078802902860014161858b01b6209c1a1820f00aa0d1c02283e50a5a0662004c001037a000c111800f0012004440a86fb00a200a40a1814b008a05840aa83870fd90026000800300461e1c004872480670004109878f0e5a00262858008804700040018213001e008c28580090e5a1bec2f9892511262a6453a8719023a0dec0418b7c801300040de80610446014407880fd0286162c0a5834f078a0db41bc803f01ae084415e8239049607ac0d7800900cd008e11187050e3e02e407e87eb05220db40ec874c803301540228154800714f401180030032000412b82bf000a08bc03b40198046000c117801900c206f4019875b00f61cb2019c02308ba222414781a104be06b4170827e8033000411782c300a209cc00c809504aa15e200cc001045e0b0c02882730686025412080548007008c0018201006601141178041007628dc389845d0c2a25542f88107035a22ec05a839308960062020c061057a01440a180fd009204bc1dd4003804600cc11781bd000600ec51b807b0dfd00ee3968acf0df5000e030804500a2050c07e812f0b1602b41dd82550006201a019c78f159e1c12011c53d004600cc00082bf001e2b4c570878f0bba1ec2019c03b006500f604e8129015900ee01180050101008e29e8022806b0734020403395c21e3c3898a370e59008e040804515c21d6c1528022805f172419b82e0805702c455c401f88a600ac03e401b8002174c28684c900de073400d894716762dcc055813d08b6198c332804702e61a6c0fd81310aba0bda00cc201050a034c099813a802b16ec2e1806d0275004e111802e801b088c059400b81de01141fc898300b60462000c259001a0004113804500760a1400c81330b8e005405081350256002a006c001002600340f98227008a00ec00f8033025605245b340338076003411381f3003e011409a808b01d202a404281a104c623ec0ab89ac803f01141f3819f00ba03ac1c540138002011409280328003007c000800d00261dbc09184950e59004e0068001054e011401d801303e6224c2998135050a005407685c68027007c00082d9001a004c030806a803f00040f2800d807a003400f812b02920034099803d054e01145af803d054e011401d8b54803f00ec09a82a7008a0a14026801587ce098c07081e30252033c00a400d84b2003401a801f029900d600e800d008a007c0928034801b00f41538045007601d40a68569003200340a3810d0fd901d600e80c7159e038c01e82a7007604d406c406b854e011401d800d028e054c04d80c502520ccc2d7809101d100f601e89370dfe0684535404d8266171a01ec04502a50006000803d0eb6193c3b7403d800200f43a48893092a14cc09f8718807b24dc03582d300ea00d2000c04d02b61d6c13d8803113e000401d8045014a06b401e89e501d2037201ec03b022e01140a480a10152023438e8149051a00f2000c0010f62227c022890c81b300ec022800d028e018414180d90fe1007e0228125003d0176306805c80d701142f987e1021d019654c8718809b0c6c01d8045001a01840a98125018a068400f834f02b61d6c389878f0e5a004428a804d00ca01aa0adc045024a2b8400f40dd82560372001ca7b000502f61a68002800f001c05e4147828e000a0abc21900050286050800281b3036400141558576000a0a9c2e70005052e16f8002827304e400140ff81fe))) (q (ReplayFast.packedGroup 5 0x15ec2be83948007000c0054007801a084c0008009001e004c396836f0e3e001c38c8011029d001e0008015001a0dbc2e9871f001e193c02f81130e4a29d40034013800a003402281f300260414088823a802b00140018001002e298435980c10162005428685d3001e1d8444f874915a62be43b383630522168c27581bb0386040a00bc00d0426000400280030ede0054286800f0ec2005c3a48ad30ece0046002800106c6003402280a50ba607cc1fb83f901d20f6c0af8461002217cc2368100802f000c00a81ed052e002e1628005001a07cc0228811019a002a00ac00500061c6c00b80030e360054009c051002500560018005001a07cc022871b020a04441844013800a003402280a503e6055408b80e914210036000801b0026174c0b783250642094400c8259000a00040b7800f001a1e3c1de8a29028204f43ad8ad3151a1ec2009c045040e00040028003001e003407180450e5a1e3c028802901e2050c21780ad01aa005400987b108720faa00dc003001a042a00bc89f023e1d22006c02b002e003400cc005000200242178425001e1e1c56980350125005e006898500060004286876108ba2b8448189550c3229dc08386c3078e0a8c04b848d06c6027a006c00d000a10bc2128045121a1e1a006c00d08ba05bc3f983250926022411a80c91009004e00083630a16018402880f701e2050c1a780ad06e612b41e2868b03ad0036001871b000a000c00087610a160144022806101e2050c09780f5007a034405689a70db2170c220845d120618642fa812701be1df40e882a2801303cc002400786c6071c0804005800a001c00480790019002600180010026001c2e9800501f2005c38280990a161c2c1b1801914ea1bec0808955020e0a8c2314007800e09640064007801201a40038704803303c402980fc801b00343894013803a0022008c241042e0bba004c00300121c04002801301f2026400887610ece000400187010e362a0c3a4850d000a0b2c04340138006001400980250edd004e0018acf0e010026001800101ee050c02880610e02001402280ad001e1d8425682590ede2b3c07c811305ba162a002c003029a004c0018005029a006c00f82cb003a000c00085d90012142c00785f30e3600640a2836303ea11b40808000803317bc00c802c803f000c0a6801b000a000c00080510012142c007804500c203c4014814301ee00f41a780d1015a0d1c2568121028a0bd420184108037000c567814c800b000c0a680050027003400e804e801b000c0734005800600040a6800500220024009800d028a0d8c00d806305d623d200dc00300021d2408a871a801b) (q (ReplayFast.packedGroup 3 0x4006800f002a000c05880c1017e001c109849502260184004850d017a174c0f98045052209e42cf8295034204240548157068e0044009875b14ea002a009c005001a07cc0ab8045040200e401080fa80170004005875280231d340e982010b8d002644f8002800f003410980090002000c05885d3001e001c1b7872d0e3e0a4444f859f0e3229d40a7800b86c60402003c005000602fc058800706a208b45984007800a014400180bf018202f405880450522167c30982950a6606840564003800a003400381ed008a02940f9881101de26841fb807310e615540748003000a052400681f3008a04e409681f902f6) (ReplayFast.packedGroup 0 0xa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2470677 : (runProg 6 (evenMask 217) (s2470677,get4 s2470677 0) p2470677).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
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
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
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
  intro h3 h14 h22 h26 h28 h30 h33 h58 h60 h64 h90 h93 h100 h106 h110 h120 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
  have u56 := (R u120 Z2859 120)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2470677 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1000,Z2170,(R u121 Z3137 121)⟩,⟨(R u7 Z339 7),(R u57 Z1250 57),Z2418,Z3424⟩,⟨(R (R Z572 u28 28) u140 140),(R u93 Z1583 93),Z2646,Z3945⟩,⟨Z802,(R u101 Z1890 101),(R u120 Z2895 120),Z4102⟩⟩,⟨⟨(R u1 Z44 1),(R u93 Z1058 93),Z2223,(R Z3208 u110 110)⟩,⟨(R u1 Z396 1),(R (R Z1364 u28 28) u155 155),(R Z2482 u110 110),Z3613⟩,⟨(R u93 Z637 93),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2700,Z3988⟩,⟨Z864,(R u37 Z1913 37),(R u57 Z2926 57),Z4123⟩⟩,⟨⟨Z155,(R u71 Z1163 71),Z2276,Z3259⟩,⟨(R u106 Z481 106),Z1428,Z2537,Z3703⟩,⟨(R u7 Z725 7),Z1656,Z2784,(R Z4011 u22 22)⟩,⟨(R Z915 u90 90),(R u101 (R u71 Z1999 71) 101),(R u121 Z2942 121),Z4157⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R u120 Z1215 120),Z2382,Z3318⟩,⟨Z525,Z1541,Z2606,(R Z3902 u22 22)⟩,⟨Z765,Z1765,(R Z2829 u56 56),(R Z4067 u100 100)⟩,⟨Z954,(R u57 Z2083 57),(R u57 Z3014 57),Z954⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1012,(R Z2191 u171 171),(R u121 (R u93 Z3144 93) 121)⟩,⟨(R u7 Z344 7),(R u121 Z1277 121),Z2435,Z3445⟩,⟨Z579,Z1588,Z2651,Z3950⟩,⟨(R Z806 u78 78),(R u101 Z1896 101),(R u120 Z2906 120),(R Z4107 u100 100)⟩⟩,⟨⟨(R u65 Z65 65),Z1123,(R u60 Z2231 60),Z3226⟩,⟨(R u65 Z424 65),Z1378,Z2486,Z3644⟩,⟨(R (R Z647 u69 69) u78 78),Z1634,(R u37 Z2714 37),Z3993⟩,⟨(R u26 Z879 26),(R u101 Z1935 101),(R u121 Z2930 121),Z4131⟩⟩,⟨⟨Z159,(R u71 Z1172 71),(R u101 Z2316 101),Z3263⟩,⟨Z497,(R (R Z1444 u90 90) u124 124),(R (R Z2562 u58 58) u178 178),Z3757⟩,⟨(R u71 Z739 71),(R u101 (R u65 Z1698 65) 101),(R u120 Z2791 120),Z4035⟩,⟨Z922,Z2026,(R u121 Z2977 121),Z922⟩⟩,⟨⟨(R u7 Z304 7),(R u120 Z1221 120),Z2389,Z3323⟩,⟨Z535,Z1559,(R Z2616 u179 179),(R Z3916 u100 100)⟩,⟨(R u14 Z771 14),(R Z1813 u100 100),(R u120 Z2837 120),Z4072⟩,⟨Z966,(R u121 (R u106 Z2100 106) 121),(R u121 Z3038 121),Z966⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1019,Z2201,(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨(R u71 Z365 71),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2460 u64 64) u176 176),Z3505⟩,⟨Z592,(R u93 Z1592 93),(R u60 Z2661 60),Z3955⟩,⟨(R u1 Z821 1),(R u101 (R Z1904 u69 69) 101),(R u120 Z2910 120),(R Z4113 u100 100)⟩⟩,⟨⟨(R u65 Z69 65),Z1128,Z2241,(R (R Z3234 u64 64) u191 191)⟩,⟨Z440,Z1388,(R u57 Z2499 57),Z3661⟩,⟨(R u7 Z710 7),Z1643,Z2748,(R Z4000 u22 22)⟩,⟨Z894,(R Z1957 u110 110),(R u121 Z2934 121),Z4145⟩⟩,⟨⟨(R Z164 u3 3),Z1187,(R Z2325 u110 110),(R u120 Z3299 120)⟩,⟨Z509,(R u93 Z1495 93),Z2588,Z3821⟩,⟨(R u71 Z746 71),Z1724,(R u120 Z2795 120),Z4040⟩,⟨(R Z938 u3 3),(R u120 Z2051 120),(R u60 (R u57 Z3000 57) 60),(R Z938 u3 3)⟩⟩,⟨⟨(R u71 Z321 71),Z1225,Z2404,Z3353⟩,⟨Z545,Z1571,Z2625,Z3926⟩,⟨Z775,Z1822,Z2850,Z4078⟩,⟨Z973,(R u106 Z2152 106),Z3105,Z973⟩⟩⟩,⟨⟨⟨Z35,Z1050,Z2219,(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z369 71),Z1353,Z2468,Z3550⟩,⟨Z596,Z1598,Z2677,Z3982⟩,⟨(R u65 Z851 65),(R u37 Z1908 37),(R u57 Z2922 57),Z4119⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u7 Z1146 7),(R u106 Z2253 106),Z3247⟩,⟨(R u26 (R u14 Z452 14) 26),Z1392,(R u121 Z2523 121),Z3670⟩,⟨(R u7 Z719 7),Z1651,(R (R Z2776 u22 22) u56 56),(R Z4006 u22 22)⟩,⟨Z906,(R u37 (R u7 Z1973 7) 37),(R u121 Z2938 121),Z4151⟩⟩,⟨⟨(R Z189 u100 100),Z1209,Z2343,Z3306⟩,⟨(R Z519 u3 3),(R u93 Z1499 93),Z2592,Z3866⟩,⟨Z758,(R u106 Z1755 106),Z2799,Z4045⟩,⟨Z945,(R Z2059 u100 100),(R u57 Z3010 57),Z945⟩⟩,⟨⟨(R u71 Z331 71),Z1235,Z2411,Z3385⟩,⟨Z553,(R Z1579 u29 29),Z2642,Z3938⟩,⟨Z790,(R Z1844 u164 164),(R u120 Z2888 120),Z4090⟩,⟨(R (R Z994 u28 28) u148 148),(R (R u106 Z2166 106) u110 110),(R u57 Z3116 57),(R (R Z994 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1002,Z2183,(R u121 (R u93 Z3138 93) 121)⟩,⟨(R u7 Z340 7),(R u57 Z1251 57),Z2420,Z3425⟩,⟨Z574,Z1584,Z2647,Z3947⟩,⟨Z803,(R u101 Z1891 101),(R u120 Z2896 120),(R Z4103 u100 100)⟩⟩,⟨⟨(R u1 Z45 1),(R u93 Z1060 93),Z2228,(R Z3209 u110 110)⟩,⟨(R u1 Z401 1),(R (R Z1365 u28 28) u155 155),(R Z2483 u110 110),Z3632⟩,⟨Z638,(R (R (R Z1631 u28 28) u64 64) u160 160),(R u37 Z2703 37),Z3989⟩,⟨(R u26 Z866 26),(R u37 Z1915 37),(R u57 Z2927 57),Z4128⟩⟩,⟨⟨Z156,(R u71 Z1167 71),(R u37 Z2278 37),Z3260⟩,⟨(R (R Z487 u78 78) u90 90),Z1437,Z2541,Z3753⟩,⟨(R Z728 u143 143),Z1657,Z2786,(R Z4012 u22 22)⟩,⟨Z917,(R u101 (R u71 Z2000 71) 101),(R u121 Z2943 121),Z4160⟩⟩,⟨⟨Z285,(R u120 Z1217 120),Z2383,Z3319⟩,⟨Z526,(R (R Z1552 u78 78) u90 90),Z2607,Z3906⟩,⟨Z768,Z1773,(R Z2830 u56 56),Z4068⟩,⟨Z958,(R (R Z2086 u33 33) u42 42),(R u57 Z3015 57),Z958⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1016,(R Z2193 u171 171),(R u121 (R u93 Z3149 93) 121)⟩,⟨(R u71 Z361 71),(R u121 (R u93 Z1279 93) 121),Z2439,Z3446⟩,⟨Z580,Z1589,(R u60 Z2655 60),Z3952⟩,⟨(R Z808 u78 78),(R u101 Z1898 101),(R u120 Z2907 120),(R Z4108 u100 100)⟩⟩,⟨⟨(R u65 Z66 65),Z1124,Z2232,Z3231⟩,⟨(R u65 Z430 65),Z1384,(R Z2487 u110 110),Z3645⟩,⟨(R u14 Z665 14),Z1636,(R u101 Z2734 101),Z3994⟩,⟨(R u26 Z884 26),(R u101 Z1937 101),(R u121 Z2931 121),Z4140⟩⟩,⟨⟨Z160,(R u71 Z1174 71),(R u101 Z2317 101),(R u120 Z3292 120)⟩,⟨Z499,(R (R Z1446 u90 90) u124 124),(R (R Z2563 u58 58) u178 178),Z3813⟩,⟨(R u71 Z740 71),(R u101 (R u65 Z1703 65) 101),(R u120 Z2792 120),Z4037⟩,⟨Z924,Z2029,(R u121 (R u106 Z2978 106) 121),Z924⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1222,Z2392,Z3327⟩,⟨Z538,Z1560,(R Z2618 u179 179),Z3919⟩,⟨(R u14 Z772 14),(R Z1814 u100 100),(R u120 Z2839 120),Z4073⟩,⟨Z969,(R u121 Z2102 121),(R u121 Z3039 121),Z969⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1020,Z2214,(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z366 71),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R Z2461 u64 64) u176 176),Z3506⟩,⟨Z593,(R u93 Z1594 93),(R u60 Z2662 60),Z3958⟩,⟨(R u65 Z840 65),Z1905,(R u120 Z2911 120),Z4116⟩⟩,⟨⟨(R u65 Z70 65),(R u7 Z1135 7),(R u60 Z2242 60),(R (R Z3235 u64 64) u191 191)⟩,⟨(R u26 Z443 26),Z1389,(R u57 Z2503 57),Z3663⟩,⟨(R u7 Z713 7),Z1644,Z2753,(R Z4002 u22 22)⟩,⟨Z897,Z1958,(R u121 Z2935 121),Z4146⟩⟩,⟨⟨Z179,Z1199,Z2332,Z3300⟩,⟨Z512,(R u93 Z1496 93),Z2589,Z3823⟩,⟨(R u71 Z748 71),Z1728,Z2796,Z4042⟩,⟨(R Z940 u3 3),Z2052,(R u60 (R u57 Z3001 57) 60),(R Z940 u3 3)⟩⟩,⟨⟨(R u71 Z327 71),(R u120 Z1226 120),Z2406,Z3372⟩,⟨Z546,Z1572,Z2636,Z3928⟩,⟨Z776,(R Z1839 u164 164),Z2858,(R Z4080 u100 100)⟩,⟨Z976,(R u106 Z2158 106),(R u57 Z3106 57),Z976⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u93 Z1051 93),Z2220,(R Z3205 u110 110)⟩,⟨(R u71 Z370 71),Z1358,Z2469,Z3608⟩,⟨Z597,Z1606,(R u120 Z2680 120),Z3984⟩,⟨(R u65 Z853 65),(R u37 Z1909 37),(R u57 Z2923 57),Z4120⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u7 Z1148 7),Z2256,Z3253⟩,⟨(R u26 Z454 26),Z1393,(R u121 Z2525 121),Z3689⟩,⟨(R u7 Z720 7),Z1653,(R u120 Z2780 120),(R Z4007 u22 22)⟩,⟨Z909,(R u37 (R u7 Z1974 7) 37),(R u121 Z2939 121),Z4152⟩⟩,⟨⟨(R Z190 u100 100),Z1210,(R u14 Z2344 14),(R u120 Z3310 120)⟩,⟨Z520,(R u93 Z1528 93),Z2593,Z3868⟩,⟨(R u14 Z761 14),(R u106 Z1756 106),Z2806,Z4048⟩,⟨Z948,Z2064,(R u57 Z3011 57),Z948⟩⟩,⟨⟨(R u71 Z332 71),(R u57 (R u26 Z1239 26) 57),Z2412,Z3386⟩,⟨(R (R Z569 u28 28) u140 140),(R u93 Z1580 93),Z2643,Z3940⟩,⟨Z791,(R u37 Z1873 37),(R u120 Z2890 120),Z4092⟩,⟨(R (R Z995 u28 28) u148 148),(R u106 Z2167 106),(R u57 Z3117 57),(R (R Z995 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1004,Z2185,(R u121 Z3142 121)⟩,⟨(R u7 Z341 7),(R u121 (R u93 Z1274 93) 121),Z2430,Z3427⟩,⟨Z575,Z1585,(R u60 Z2649 60),(R Z3948 u100 100)⟩,⟨Z804,(R u101 Z1892 101),(R u120 Z2897 120),(R Z4104 u100 100)⟩⟩,⟨⟨(R u65 Z63 65),(R u93 Z1064 93),(R u60 Z2229 60),(R Z3210 u110 110)⟩,⟨(R u65 Z415 65),(R (R Z1366 u28 28) u155 155),(R Z2484 u110 110),Z3633⟩,⟨(R u93 Z641 93),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u37 Z2706 37),Z3991⟩,⟨(R u26 Z873 26),(R u101 Z1932 101),(R u57 Z2928 57),Z4129⟩⟩,⟨⟨Z157,(R u71 Z1169 71),(R u37 Z2281 37),Z3261⟩,⟨Z493,(R (R Z1442 u90 90) u124 124),Z2548,Z3754⟩,⟨(R u71 Z733 71),Z1658,Z2788,(R Z4015 u22 22)⟩,⟨Z919,Z2011,(R u121 Z2944 121),Z4161⟩⟩,⟨⟨Z289,Z1219,Z2385,Z3321⟩,⟨Z529,Z1553,Z2613,Z3910⟩,⟨(R u14 Z769 14),(R (R Z1787 u3 3) u33 33),(R u120 Z2833 120),Z4069⟩,⟨Z961,(R u121 (R u106 Z2093 106) 121),(R u121 Z3036 121),Z961⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1017,(R Z2194 u171 171),(R u121 (R u93 Z3150 93) 121)⟩,⟨(R u71 Z362 71),(R u121 (R u93 Z1280 93) 121),(R (R Z2456 u64 64) u176 176),Z3488⟩,⟨Z581,(R u93 Z1590 93),(R u60 Z2656 60),Z3953⟩,⟨Z811,(R u101 Z1899 101),(R u120 Z2908 120),(R Z4109 u100 100)⟩⟩,⟨⟨(R u65 Z67 65),Z1125,(R u60 Z2233 60),(R (R Z3232 u64 64) u191 191)⟩,⟨(R u65 Z431 65),Z1386,Z2488,Z3647⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1641,(R u101 Z2740 101),Z3997⟩,⟨(R Z887 u22 22),(R u101 Z1938 101),(R u121 Z2932 121),Z4141⟩⟩,⟨⟨Z161,(R u71 Z1175 71),(R u101 Z2320 101),Z3294⟩,⟨Z500,(R u93 Z1482 93),(R (R Z2565 u58 58) u178 178),Z3816⟩,⟨(R u71 Z742 71),(R u101 (R u65 Z1704 65) 101),(R u120 Z2793 120),(R Z4038 u100 100)⟩,⟨Z926,(R Z2034 u56 56),(R u121 (R u106 Z2980 106) 121),Z926⟩⟩,⟨⟨(R u71 Z319 71),(R u120 Z1223 120),Z2394,Z3328⟩,⟨Z540,Z1562,(R Z2619 u179 179),Z3920⟩,⟨(R u14 Z773 14),Z1817,(R u120 Z2841 120),Z4074⟩,⟨Z970,(R u121 Z2106 121),(R u121 Z3040 121),Z970⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1021,Z2217,(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u71 Z367 71),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2466,Z3545⟩,⟨Z594,(R u93 Z1595 93),(R u60 Z2667 60),Z3959⟩,⟨(R u65 Z843 65),(R u37 Z1906 37),(R u57 Z2919 57),Z4117⟩⟩,⟨⟨(R u65 Z71 65),(R u7 Z1137 7),(R u60 Z2243 60),(R (R Z3236 u64 64) u191 191)⟩,⟨(R u26 (R u14 Z446 14) 26),Z1390,(R u121 Z2516 121),Z3665⟩,⟨(R u7 Z714 7),Z1647,Z2758,(R Z4004 u22 22)⟩,⟨Z902,(R u37 (R u7 Z1962 7) 37),(R u121 Z2936 121),Z4147⟩⟩,⟨⟨Z181,(R (R Z1205 u22 22) u56 56),(R u14 Z2333 14),(R u120 Z3304 120)⟩,⟨(R Z514 u3 3),(R u93 Z1497 93),Z2590,Z3825⟩,⟨(R u71 Z749 71),(R (R Z1734 u33 33) u42 42),Z2797,Z4043⟩,⟨(R Z943 u3 3),(R u120 Z2053 120),(R u60 (R u57 Z3002 57) 60),(R Z943 u3 3)⟩⟩,⟨⟨(R u71 Z328 71),(R u120 Z1227 120),Z2408,Z3382⟩,⟨Z547,(R Z1574 u29 29),Z2639,Z3930⟩,⟨Z777,(R Z1842 u164 164),(R u120 Z2886 120),Z4083⟩,⟨Z982,(R (R u106 Z2164 106) u110 110),(R u57 Z3110 57),Z982⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u93 Z1054 93),Z2221,Z3206⟩,⟨Z386,(R (R Z1362 u28 28) u155 155),Z2470,Z3609⟩,⟨Z598,Z1614,(R u120 Z2686 120),Z3986⟩,⟨(R u65 Z856 65),(R u37 Z1910 37),(R u57 Z2924 57),Z4121⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1149 7),(R u106 Z2262 106),Z3257⟩,⟨(R u26 (R u14 Z457 14) 26),Z1425,(R u121 Z2529 121),Z3690⟩,⟨(R u7 Z722 7),Z1654,(R u120 Z2781 120),(R Z4009 u22 22)⟩,⟨(R Z911 u90 90),(R u101 (R u71 Z1988 71) 101),(R u121 Z2940 121),Z4153⟩⟩,⟨⟨(R Z191 u100 100),(R u120 Z1212 120),(R u14 Z2345 14),(R Z3313 u124 124)⟩,⟨Z522,(R u93 Z1530 93),Z2594,Z3896⟩,⟨(R u14 Z762 14),(R u106 Z1758 106),Z2817,Z4049⟩,⟨Z950,(R u57 Z2076 57),(R u57 Z3012 57),Z950⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u57 (R u26 Z1244 26) 57),Z2414,Z3388⟩,⟨(R (R Z570 u28 28) u140 140),(R u93 Z1581 93),Z2644,(R Z3941 u22 22)⟩,⟨Z794,(R u37 Z1875 37),(R u120 Z2891 120),Z4094⟩,⟨(R (R Z996 u28 28) u148 148),(R (R u106 Z2168 106) u110 110),(R u121 Z3132 121),(R (R Z996 u28 28) u148 148)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1009,Z2188,(R u121 Z3143 121)⟩,⟨(R u7 Z342 7),(R u121 Z1276 121),Z2432,Z3430⟩,⟨Z577,Z1586,Z2650,Z3949⟩,⟨(R Z805 u78 78),(R u101 Z1895 101),(R u120 Z2902 120),(R Z4106 u100 100)⟩⟩,⟨⟨(R u65 Z64 65),(R Z1072 u69 69),Z2230,Z3211⟩,⟨(R u65 Z418 65),Z1374,(R Z2485 u110 110),Z3641⟩,⟨(R u93 Z644 93),Z1633,(R u37 Z2712 37),Z3992⟩,⟨(R u26 Z878 26),(R u101 Z1934 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4130⟩⟩,⟨⟨Z158,(R u71 Z1171 71),(R u101 Z2313 101),Z3262⟩,⟨Z496,(R (R Z1443 u90 90) u124 124),Z2560,Z3756⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1692 65) 101),(R u120 Z2790 120),(R Z4016 u22 22)⟩,⟨Z921,Z2022,(R u121 Z2945 121),Z4167⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z1220,Z2388,Z3322⟩,⟨Z531,Z1558,(R Z2615 u179 179),Z3914⟩,⟨(R u14 Z770 14),(R (R Z1788 u3 3) u33 33),(R u120 Z2834 120),Z4071⟩,⟨Z964,(R u121 (R u106 Z2096 106) 121),(R u121 Z3037 121),Z964⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1018,(R Z2195 u171 171),Z3158⟩,⟨(R u71 Z364 71),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R Z2458 u64 64) u176 176),Z3500⟩,⟨Z587,(R u93 Z1591 93),Z2657,Z3954⟩,⟨(R u1 Z814 1),(R u101 Z1901 101),(R u120 Z2909 120),(R Z4112 u100 100)⟩⟩,⟨⟨(R u65 Z68 65),Z1126,(R u60 Z2240 60),(R (R Z3233 u64 64) u191 191)⟩,⟨Z436,Z1387,(R u57 Z2490 57),Z3651⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1642,(R u101 Z2742 101),Z3998⟩,⟨Z891,(R u101 Z1941 101),(R u121 Z2933 121),Z4142⟩⟩,⟨⟨(R Z162 u3 3),Z1182,(R u101 Z2322 101),(R u120 Z3298 120)⟩,⟨Z503,(R u93 Z1494 93),(R (R Z2567 u58 58) u178 178),Z3820⟩,⟨(R u71 Z745 71),Z1712,(R u120 Z2794 120),Z4039⟩,⟨Z932,(R Z2035 u56 56),Z2999,Z932⟩⟩,⟨⟨(R u71 Z320 71),(R u120 Z1224 120),Z2401,Z3351⟩,⟨Z541,Z1563,(R Z2620 u179 179),Z3924⟩,⟨(R u14 Z774 14),Z1819,Z2843,Z4077⟩,⟨Z971,(R u121 Z2109 121),(R u121 Z3041 121),Z971⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1022,Z2218,(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨(R u71 Z368 71),Z1341,Z2467,Z3547⟩,⟨Z595,Z1597,(R u120 Z2674 120),(R Z3980 u22 22)⟩,⟨(R u65 Z849 65),(R u37 Z1907 37),(R u57 Z2920 57),Z4118⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u7 Z1139 7),(R u106 Z2250 106),Z3239⟩,⟨(R u14 Z451 14),Z1391,(R u121 Z2519 121),Z3668⟩,⟨(R u7 Z716 7),Z1649,Z2770,(R (R Z4005 u22 22) u100 100)⟩,⟨Z903,(R u37 (R u7 Z1971 7) 37),(R u121 Z2937 121),Z4148⟩⟩,⟨⟨Z184,(R (R Z1206 u22 22) u56 56),(R u14 Z2339 14),(R u120 Z3305 120)⟩,⟨(R Z515 u3 3),(R u93 Z1498 93),Z2591,Z3854⟩,⟨(R u71 Z751 71),(R (R Z1737 u33 33) u42 42),Z2798,Z4044⟩,⟨Z944,(R u120 Z2057 120),(R u60 (R u57 Z3003 57) 60),Z944⟩⟩,⟨⟨(R u71 Z330 71),(R u120 Z1228 120),Z2409,Z3384⟩,⟨Z548,(R Z1577 u29 29),Z2641,Z3936⟩,⟨Z778,(R Z1843 u164 164),(R u120 Z2887 120),Z4088⟩,⟨(R (R Z992 u28 28) u148 148),(R (R u106 Z2165 106) u110 110),(R u57 Z3111 57),(R (R Z992 u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1056,Z2222,(R Z3207 u110 110)⟩,⟨(R u1 Z389 1),(R (R Z1363 u28 28) u155 155),Z2471,Z3610⟩,⟨(R (R Z625 u5 5) u29 29),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z2697 u100 100) u124 124),(R Z3987 u100 100)⟩,⟨Z859,(R u37 Z1911 37),(R u57 Z2925 57),Z4122⟩⟩,⟨⟨Z141,(R u71 Z1161 71),(R (R Z2274 u100 100) u124 124),Z3258⟩,⟨(R u106 Z470 106),Z1426,(R u121 Z2532 121),Z3691⟩,⟨(R u7 Z723 7),Z1655,(R u120 Z2783 120),(R Z4010 u22 22)⟩,⟨(R Z914 u90 90),(R u101 (R u71 Z1997 71) 101),(R u121 Z2941 121),Z4156⟩⟩,⟨⟨Z247,Z1213,(R u14 Z2349 14),Z3317⟩,⟨Z523,(R u93 Z1535 93),Z2601,Z3900⟩,⟨Z764,(R Z1761 u100 100),Z2824,Z4066⟩,⟨Z952,(R u57 Z2080 57),(R u57 Z3013 57),Z952⟩⟩,⟨⟨Z334,(R u57 (R u26 Z1245 26) 57),Z2415,Z3390⟩,⟨(R (R Z571 u28 28) u140 140),(R u93 Z1582 93),Z2645,Z3943⟩,⟨Z801,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u120 Z2892 120),Z4100⟩,⟨Z999,(R (R u106 Z2169 106) u110 110),(R u121 Z3136 121),Z999⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2470677 ok2470677)
