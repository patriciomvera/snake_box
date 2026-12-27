import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2287668 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 138553901154406) (lf 57349) (lf 57349)) (lf 62125695688745) (lf 123709622493385) (lf 3326217)) (node (lf 10805715085) (lf 173727132631092) (lf 140202833862871) (lf 3277149)) (node (lf 990879889489084556) (lf 98530627489893313900199942) (lf 16040960235) (lf 16644276344)) (node (lf 2751782947) (lf 62128917192781) (lf 132506789224625) (lf 13893107776))) (node (node (lf 319495) (lf 1080961229026328720) (lf 14967070875) (lf 3227941)) (node (lf 5704425491) (lf 4228341791) (lf 53332622934096) (lf 1277959)) (node (lf 10671579287) (lf 128107668906181) (lf 139104396091597) (lf 16643981352)) (node (lf 22542538801160) (lf 132505178546321) (lf 136904768684216) (lf 16643981379))) (node (node (lf 9664798854) (lf 101167217803412) (lf 121510733455517) (lf 3178813)) (node (lf 5838725143) (lf 1144019321196232862) (lf 1013430876934635680) (lf 1105999)) (node (lf 123708011454623) (lf 1925327) (lf 69826438324327) (lf 16912842876)) (node (lf 129205167022243) (lf 50583239802948) (lf 16980476124) (lf 14362992726))) (node (node (lf 1433745) (lf 16644571321) (lf 1826911) (lf 3195211)) (node (lf 1270064574955216914) (lf 1613893) (lf 131407277777095) (lf 17046683655)) (node (lf 11476983971) (lf 13758931085) (lf 9372022478413690945710) (lf 105565599039546)) (node (lf 3288719399) (lf 51682885648454) (lf 140203706269886) (lf 136353669906516)))) (node (node (node (node (lf 1335431) (lf 139654083887216) (lf 1335431) (lf 1335431)) (lf 62125695639569) (lf 1008925627905638600) (lf 3260687)) (node (lf 11879587985) (lf 173731159212084) (lf 122610245099679) (lf 3293535)) (node (lf 2214846487) (lf 963883583378350214) (lf 1925291) (lf 12080021544)) (node (lf 6912548903) (lf 62127843385361) (lf 1085498367650955440) (lf 126456722931776))) (node (node (lf 1368199) (lf 3557187619) (lf 68725987057755) (lf 3227943)) (node (lf 5704687637) (lf 8523341871) (lf 123710025212113) (lf 1409031)) (node (lf 14966841503) (lf 8560226109437932765320) (lf 1135039063399416012) (lf 12483657786)) (node (lf 32438747488291) (lf 8855446076609906966672) (lf 8389615675) (lf 13893173320))) (node (node (lf 112711552966797) (lf 12148048020) (lf 123709890928797) (lf 3309885)) (node (lf 10604437638) (lf 4362477601) (lf 15705358498) (lf 14362001415)) (node (lf 123708011454609) (lf 5436448837) (lf 110621361578709332567638062) (lf 12080144436)) (node (lf 97318390292621) (lf 50583239688212) (lf 16980476124) (lf 15436734566))) (node (node (lf 1433759) (lf 8254906427) (lf 69825498701911) (lf 3342667)) (node (lf 119857371906203) (lf 46734143692805) (lf 136904835915977) (lf 12080873524)) (node (lf 2751766563) (lf 8707854109071898083468) (lf 62129856716849) (lf 13893058618)) (node (lf 4228243495) (lf 122610110881991) (lf 3195139) (lf 126458199326806)))) (node (node (node (lf 4630585349) (lf 11216124835161333678096) (lf 1117015867454554312) (lf 3195163)) (node (lf 1543675923) (lf 35738356244511) (lf 9371954918371161129118) (lf 3244399)) (node (lf 6375596059) (lf 44535120453701) (lf 8389501035) (lf 13422362664)) (node (lf 88859811084653856798556166) (lf 101553901350691461298487312) (lf 679987) (lf 139650862661696))) (node (node (lf 2751537157) (lf 417811) (lf 68725987057741) (lf 3244331)) (node (lf 12080873621) (lf 106115691405471) (lf 123710025113761) (lf 12482723847)) (node (lf 53330676293663) (lf 745549) (lf 1135039063399170220) (lf 1409103)) (node (lf 1342130966965370923) (lf 6107619411) (lf 8255266875) (lf 126457259802696))) (node (node (lf 385041) (lf 4228177943) (lf 139103053717709) (lf 3350935)) (node (lf 2214764553) (lf 869299194036617376) (lf 7248314404) (lf 15435874311)) (node (lf 1335331) (lf 7315497029) (lf 140203907735783) (lf 116560312827956)) (node (lf 130304007577741) (lf 990910679573102740) (lf 69826438225983) (lf 16912449615))) (node (node (lf 1187857) (lf 12752216234) (lf 52232909938719) (lf 3260753)) (node (lf 86322065875085) (lf 5704818693) (lf 136355080093896) (lf 13423050824)) (node (lf 2751766533) (lf 778319) (lf 508967238280806448) (lf 126456320278586)) (node (lf 16040468655) (lf 118761685827734) (lf 3260675) (lf 139652339056726)))) (node (node (node (lf 4630814725) (lf 106114751766673) (lf 6376087579) (lf 3178785)) (node (lf 5570224147) (lf 8523358271) (lf 53332690051153) (lf 3342703)) (node (lf 3468267126628559306774) (lf 43985364631560) (lf 8389501005) (lf 14362001448)) (node (lf 22542605918217) (lf 123709085556881) (lf 16712007896) (lf 14362001475))) (node (node (lf 4899086345) (lf 3557187621) (lf 123709890978005) (lf 3178801)) (node (lf 2080563219) (lf 140200551866543) (lf 8302034753247350751392) (lf 1105987)) (node (lf 53330676293649) (lf 1695949) (lf 62129856929839) (lf 15033794656)) (node (lf 129204227498147) (lf 1744981) (lf 8389615725) (lf 139651399532616))) (node (node (lf 647215) (lf 4161060886) (lf 9298167940976811344076) (lf 3211591)) (node (lf 2147647496) (lf 106115221553312) (lf 61029808136231) (lf 16643981319)) (node (lf 2886000675) (lf 14832771277) (lf 140203773485231) (lf 131953475846196)) (node (lf 1062944631225090188) (lf 1761367) (lf 69826371108926) (lf 117661971955796))) (node (node (lf 3288604689) (lf 4362559541) (lf 105785658228184424664121374) (lf 3277139)) (node (lf 121506840682645) (lf 14228717765) (lf 7315742763) (lf 14362574934)) (node (lf 11544076450) (lf 1827023) (lf 132507192107217) (lf 139650460008506)) (node (lf 16040583343) (lf 136903762043093) (lf 3350935) (lf 138553498501216))))) (node (node (node (node (node (lf 286725) (lf 139653412798566) (lf 286725) (lf 286725)) (lf 62126769446959) (lf 136904298930389) (lf 3162383)) (node (lf 10805715081) (lf 1423205656265441332) (lf 123710025162911) (lf 3211615)) (node (lf 990878240020267148) (lf 98531217785703672605851654) (lf 1941739) (lf 16912711804)) (node (lf 56627600613411) (lf 53331750395921) (lf 1085498367919587536) (lf 116561118134336))) (node (node (lf 581639) (lf 1080969475564880016) (lf 122060556427418) (lf 3260709)) (node (lf 46732801122323) (lf 8523341883) (lf 53332622934048) (lf 1278087)) (node (lf 12819095707) (lf 128107668971721) (lf 139104396091565) (lf 16912449576)) (node (lf 26391030841352) (lf 132506252353681) (lf 8523849851) (lf 16912449603))) (node (node (lf 13422895238) (lf 12349513892) (lf 139103053766813) (lf 3195197)) (node (lf 712727) (lf 1581121) (lf 1925351) (lf 1695879)) (node (lf 106113677893777) (lf 1925339) (lf 69826438324271) (lf 17047060606)) (node (lf 1053937981860438178) (lf 50583239802900) (lf 2072812) (lf 15033172047))) (node (node (lf 1695889) (lf 1531963) (lf 53332690034775) (lf 3244363)) (node (lf 102815008792731) (lf 46734412161093) (lf 1071984270166769830) (lf 17046757502)) (node (lf 1400995) (lf 15906611405) (lf 1974385) (lf 12482797626)) (node (lf 4228259887) (lf 51682885648406) (lf 140203706269886) (lf 138552693194836)))) (node (node (node (node (lf 1327238) (lf 138555109113976) (lf 1327238) (lf 1327238)) (lf 62126769446929) (lf 1117015867454570708) (lf 3293455)) (node (lf 14027071633) (lf 1564735) (lf 140202699612319) (lf 3318163)) (node (lf 4228128799) (lf 1035941177416278150) (lf 1941613) (lf 12482723880)) (node (lf 3154436131) (lf 62128917192721) (lf 1085497268139327664) (lf 131954281152576))) (node (node (lf 1630343) (lf 3557187603) (lf 68725718605909) (lf 3309863)) (node (lf 46732801122309) (lf 8523341855) (lf 123710025212065) (lf 1409159)) (node (lf 1318945) (lf 8560262138234951729288) (lf 1135039063399415980) (lf 12886310976)) (node (lf 58827831861283) (lf 5839167571) (lf 8523833451) (lf 116561655005256))) (node (node (lf 112161729937549) (lf 4228276263) (lf 139103322218701) (lf 3326269)) (node (lf 2214780949) (lf 35738289045536) (lf 7315431461) (lf 14362402902)) (node (lf 864779649745649808) (lf 6241787981) (lf 110621361574202983892762670) (lf 109963242962996)) (node (lf 95119232770189) (lf 121510599237781) (lf 2089087) (lf 16107044943))) (node (node (lf 1695903) (lf 4501284809600976371738) (lf 53332690001951) (lf 3178833)) (node (lf 119859250970779) (lf 4899512325) (lf 136905372803273) (lf 12483526714)) (node (lf 3557072931) (lf 1695823) (lf 62129722499121) (lf 116560715481146)) (node (lf 7449468967) (lf 122060287959238) (lf 3219847) (lf 131955757547606)))) (node (node (node (lf 1409392645) (lf 106114751783085) (lf 1794139) (lf 3244315)) (node (lf 1812111379) (lf 69823350956091) (lf 9371954918370892693662) (lf 3260783)) (node (lf 4228112407) (lf 44535120437257) (lf 8389533805) (lf 647208)) (node (lf 127005338427555) (lf 123709085556937) (lf 8187953202) (lf 13422362691))) (node (node (lf 4899020805) (lf 3959840803) (lf 68725718556749) (lf 3260715)) (node (lf 14228357269) (lf 140200686117051) (lf 123709890961617) (lf 12483354682)) (node (lf 4362346513) (lf 876621) (lf 1957999) (lf 1695916)) (node (lf 96218878664867) (lf 5839151123) (lf 8255135803) (lf 131954818023496))) (node (node (lf 385031) (lf 4161159206) (lf 121510330736797) (lf 3178821)) (node (lf 2147663892) (lf 106115624272048) (lf 557092) (lf 15436144742)) (node (lf 2617548835) (lf 7315628109) (lf 132507192058031) (lf 117659824472116)) (node (lf 792728653582860428) (lf 120960776315028) (lf 69827176546398) (lf 16913129596))) (node (node (lf 2214731785) (lf 12752216218) (lf 69825364451359) (lf 3293521)) (node (lf 121506572230805) (lf 97926090784102505085681668) (lf 136355549880520) (lf 1278031)) (node (lf 3557072901) (lf 909391) (lf 62129789599792) (lf 131953878499386)) (node (lf 11745452199) (lf 122060220711062) (lf 3285391) (lf 126458870415456)))) (node (node (node (lf 1105927) (lf 132504104607917) (lf 4501428942933745877018) (lf 3211553)) (node (lf 3025491222364862709779) (lf 69823350956079) (lf 53332690051105) (lf 3252619)) (node (lf 10805829787) (lf 43985364615176) (lf 139104396091627) (lf 15033172008)) (node (lf 26940786663433) (lf 132505178579089) (lf 16712007864) (lf 15033172035))) (node (node (lf 40134926016521) (lf 3557072917) (lf 139103322218715) (lf 3211569)) (node (lf 188435) (lf 140200551866527) (lf 1013431976714764448) (lf 13422362631)) (node (lf 10625756967207516225552) (lf 1794253) (lf 69826572574823) (lf 15436447846)) (node (lf 129205167038635) (lf 51132995625029) (lf 8389615709) (lf 14227767375))) (node (node (lf 9961593105864873607174) (lf 136902151184565) (lf 8265136760400524181660) (lf 3227975)) (node (lf 1269787) (lf 565315) (lf 7382818886) (lf 16644104312)) (node (lf 225203073663139875) (lf 15906513101) (lf 140203773452463) (lf 136351522422836)) (node (lf 1062946280693858444) (lf 52232641470535) (lf 17114710238) (lf 123159530176596))) (node (node (lf 5436088337) (lf 8389140539) (lf 105785658223678075989245982) (lf 3342675)) (node (lf 121506572181645) (lf 14228750533) (lf 8255299691) (lf 15033663584)) (node (lf 12080947362) (lf 1958095) (lf 132507192107185) (lf 12885450816)) (node (lf 8781505959783715651750) (lf 123709622509769) (lf 3178761) (lf 139653010145376))))) (node (node (node (node (node (lf 286739) (lf 136355548954736) (lf 286739) (lf 286739)) (lf 35737416572945) (lf 136903762026697) (lf 3211535)) (node (lf 11879456905) (lf 173731159212090) (lf 140202833862815) (lf 3244383)) (node (lf 990879889489035404) (lf 98531217821735768159698950) (lf 15906726059) (lf 17046929534)) (node (lf 3154452519) (lf 62128917192777) (lf 1085498367919587504) (lf 117660629778496))) (node (node (lf 1122439) (lf 434227) (lf 1810525) (lf 3326245)) (node (lf 3556941829) (lf 69823216705583) (lf 53332622835744) (lf 327687)) (node (lf 14966579355) (lf 8560262142083443769540) (lf 132507057627309) (lf 17046683688)) (node (lf 26391030824968) (lf 8265082710607389065360) (lf 8389615723) (lf 17046683715))) (node (node (lf 1155085) (lf 12349513876) (lf 123709890928845) (lf 3244349)) (node (lf 5838659603) (lf 4362592289) (lf 1892515) (lf 14227767303)) (node (lf 123705863938193) (lf 128657491869900) (lf 69826438291503) (lf 102266661453876)) (node (lf 1053944579064422562) (lf 46734747664404) (lf 2072796) (lf 15034081376))) (node (node (lf 1302663) (lf 4228341811) (lf 69825498701915) (lf 3260747)) (node (lf 120409073885339) (lf 5167980613) (lf 136905372803303) (lf 1277992)) (node (lf 1351717) (lf 14832738445) (lf 62129856946257) (lf 109963645616186)) (node (lf 7449485359) (lf 47834259308566) (lf 3162371) (lf 139652204838996)))) (node (node (node (node (lf 1409359877) (lf 139654620758136) (lf 1409359877) (lf 1409359877)) (lf 11215908654132681310224) (lf 1117012018962530504) (lf 3326223)) (node (lf 14027202705) (lf 4362592315) (lf 140202699579551) (lf 3342687)) (node (lf 6375612447) (lf 1035945575865442438) (lf 7584194667) (lf 12885426216)) (node (lf 6912532515) (lf 101553310987325458780586000) (lf 1007699) (lf 136352327729216))) (node (node (lf 1122313) (lf 483379) (lf 53332555767885) (lf 3326247)) (node (lf 10182981059645083369476) (lf 96114251527134608856825886) (lf 123710025179345) (lf 12080021511)) (node (lf 4362346527) (lf 8560262142083443769480) (lf 1080994218401956012) (lf 1409091)) (node (lf 1342104577880973346) (lf 6107603027) (lf 8523833435) (lf 117661166649416))) (node (node (lf 139271) (lf 4228276247) (lf 123709890863261) (lf 3211583)) (node (lf 1543675913) (lf 106115691389105) (lf 884804) (lf 15033171975)) (node (lf 1008894837821505680) (lf 7315529805) (lf 132507192090855) (lf 12080242740)) (node (lf 130303739125901) (lf 121510330671253) (lf 69827243663455) (lf 16107823216))) (node (node (lf 1695919) (lf 105015911211163) (lf 69825498701855) (lf 3211601)) (node (lf 88521223397525) (lf 5704884293) (lf 136355549880550) (lf 12886179904)) (node (lf 29139809902597) (lf 663631) (lf 62129789829200) (lf 117660227125306)) (node (lf 7449600047) (lf 999917878962077846) (lf 3227907) (lf 136353804124246)))) (node (node (node (lf 2483200005) (lf 132503030849709) (lf 6376104027) (lf 3277083)) (node (lf 5570207763) (lf 4362592303) (lf 9371950412022486253726) (lf 3285391)) (node (lf 6375596055) (lf 43985364631620) (lf 7584194637) (lf 1695784)) (node (lf 95668720124038) (lf 132505178579145) (lf 2039929) (lf 1695811))) (node (node (lf 40134925950981) (lf 3959840787) (lf 12839366271999406669900) (lf 3309867)) (node (lf 14228553877) (lf 140200686117039) (lf 123709622460577) (lf 12885426183)) (node (lf 6509830161) (lf 876635) (lf 62129856929895) (lf 14228488276)) (node (lf 102816082665643) (lf 6107586579) (lf 2072701) (lf 136352864600136))) (node (node (lf 385055) (lf 4161159190) (lf 139103053717661) (lf 3195205)) (node (lf 1476558856) (lf 106115624272032) (lf 7248314404) (lf 16107044871)) (node (lf 2885984291) (lf 3984911095072614285324) (lf 140203907735727) (lf 123157382692916)) (node (lf 1062946280693907620) (lf 118761551593620) (lf 69827176546366) (lf 17046683727))) (node (node (lf 3288473609) (lf 104466155389082) (lf 69825364418591) (lf 3342673)) (node (lf 121506572230797) (lf 117111747322053) (lf 1925227) (lf 1695900)) (node (lf 10773132748219717271556) (lf 1712335) (lf 62129655382064) (lf 136351925076026)) (node (lf 16040452267) (lf 123709622509781) (lf 3293443) (lf 131956428636256)))) (node (node (node (lf 73735) (lf 132503030833297) (lf 14967087323) (lf 3277089)) (node (lf 1220629) (lf 69823350956063) (lf 53332689952801) (lf 3187075)) (node (lf 12819112095) (lf 119311039013063) (lf 132507057873069) (lf 15435874344)) (node (lf 26940786647049) (lf 132506252353737) (lf 16711876792) (lf 15435874371))) (node (node (lf 4899282953) (lf 29140413874196) (lf 123709890977949) (lf 3309873)) (node (lf 5838659603) (lf 864796144299262110) (lf 1013431976714698912) (lf 13422878792)) (node (lf 106113677910173) (lf 1925325) (lf 62129856897071) (lf 16107536496)) (node (lf 102816082649251) (lf 46734814781461) (lf 8389501021) (lf 14228774996))) (node (node (lf 1187975) (lf 12886417588) (lf 9298167940976811278492) (lf 3342663)) (node (lf 50031738707987) (lf 581699) (lf 7382818854) (lf 16912449543)) (node (lf 11476967587) (lf 14832738501) (lf 8855513644349823500462) (lf 138550545711156)) (node (lf 1433647) (lf 52232641470487) (lf 17114710206) (lf 126458065109076))) (node (node (lf 5436219409) (lf 8389091381) (lf 123710025195735) (lf 3178845)) (node (lf 720662262378037388) (lf 1630279) (lf 7449960491) (lf 15436316774)) (node (lf 1368103) (lf 1712209) (lf 132507192074417) (lf 109964048269376)) (node (lf 1450033) (lf 136904298930391) (lf 3211529) (lf 131956831289446))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 138554572243056) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 62126769446953) (lf 136904298930377) (lf 3244303)) (node (lf 14026940553) (lf 173731159162932) (lf 140202699612375) (lf 3277151)) (node (lf 1302559) (lf 127008023060679) (lf 16040943787) (lf 1409064)) (node (lf 56628003282983) (lf 53331750363153) (lf 1085498367919390896) (lf 123158187999296))) (node (node (lf 1237127) (lf 3959857203) (lf 53332555817045) (lf 3211559)) (node (lf 5704425477) (lf 69823216705567) (lf 53332488618016) (lf 1105960)) (node (lf 14966579351) (lf 7969930299079227113608) (lf 139104127393965) (lf 12081004596)) (node (lf 1400875) (lf 8855378520966094717072) (lf 8389615707) (lf 13422420040))) (node (node (lf 95118293082253) (lf 101167217803412) (lf 139103322218709) (lf 3277117)) (node (lf 5838725143) (lf 35738356162593) (lf 1925283) (lf 14228185172)) (node (lf 123708011454621) (lf 1679437) (lf 110620845065368920025317422) (lf 105565196386356)) (node (lf 97318390292645) (lf 414377900465750036) (lf 16980476124) (lf 15435874383))) (node (node (lf 1433735) (lf 4228341787) (lf 53332690034719) (lf 3293515)) (node (lf 102265185861787) (lf 5704851525) (lf 132506789404873) (lf 1409180)) (node (lf 29139809902627) (lf 15906480269) (lf 62129856946225) (lf 12482895930)) (node (lf 7449468971) (lf 51682885550102) (lf 3187075) (lf 123159664394326)))) (node (node (node (node (lf 2483101701) (lf 139654889193596) (lf 2483101701) (lf 2483101701)) (lf 11216124826914795094032) (lf 1117015867454570696) (lf 3277077)) (node (lf 7674638256168252833928) (lf 35738356244527) (lf 8265145767599913156766) (lf 3211631)) (node (lf 2080595991) (lf 1646665) (lf 68727060930667) (lf 548904)) (node (lf 6912598055) (lf 101553901283135817486237712) (lf 1007667) (lf 138551351017536))) (node (node (lf 22541129293829) (lf 417827) (lf 68725987057749) (lf 3195179)) (node (lf 117110136348821) (lf 106115691405487) (lf 123710025179297) (lf 12080701492)) (node (lf 6509830175) (lf 8560262142083443753096) (lf 1135037413930401964) (lf 13423181896)) (node (lf 1342130966160039970) (lf 5704933395) (lf 8523833403) (lf 123158724870216))) (node (node (lf 253969) (lf 3422871575) (lf 139103322218653) (lf 3277119)) (node (lf 2214780937) (lf 106115691389089) (lf 884772) (lf 15033491552)) (node (lf 1008911880453079184) (lf 6241755205) (lf 140203907735787) (lf 13893009460)) (node (lf 97318390243469) (lf 120960776315076) (lf 69827243663423) (lf 16644694136))) (node (node (lf 927837191354318982) (lf 104466155389082) (lf 69825364451415) (lf 3244369)) (node (lf 88521223397517) (lf 46734412128261) (lf 131957033582792) (lf 1278019)) (node (lf 3557105701) (lf 647239) (lf 62129789829168) (lf 123157785346106)) (node (lf 12819243183) (lf 122060287959190) (lf 3252619) (lf 138552827412566)))) (node (node (node (lf 4630683653) (lf 132504104607919) (lf 6376087635) (lf 3326235)) (node (lf 1812127763) (lf 4362592287) (lf 1843297) (lf 3309935)) (node (lf 6375858207) (lf 40136872591368) (lf 68727060930637) (lf 14227767336)) (node (lf 26940786663461) (lf 132506252353741) (lf 136904835801273) (lf 14227767363))) (node (node (lf 2751602697) (lf 1482805) (lf 12839492374438441861196) (lf 3326251)) (node (lf 1237015) (lf 140200686117023) (lf 1013431976714764496) (lf 12886007872)) (node (lf 6510092321) (lf 12175328519692063703106) (lf 69826572574827) (lf 14362706006)) (node (lf 102815948431523) (lf 102157552558725185994768402) (lf 68727732019293) (lf 138551887888456))) (node (node (lf 647199) (lf 3355754518) (lf 139103053652125) (lf 3227973)) (node (lf 2147663880) (lf 106115624206496) (lf 1892455) (lf 16107233392)) (node (lf 3422855203) (lf 14027432133) (lf 140203773485287) (lf 126455917625396)) (node (lf 1062946280693907596) (lf 120960574849172) (lf 69827176415294) (lf 17047347326))) (node (node (lf 5435957257) (lf 12550750362) (lf 105784551419033653416149022) (lf 3227987)) (node (lf 88521223348365) (lf 13691846853) (lf 7449976939) (lf 14228357204)) (node (lf 99517413499043) (lf 1695943) (lf 132507192107241) (lf 138550948364346)) (node (lf 12819226791) (lf 119311441764553) (lf 3326211) (lf 136354475212896)))) (node (node (node (lf 188423) (lf 132504104607889) (lf 14832853147) (lf 3326241)) (node (lf 3556941843) (lf 4228341807) (lf 53332555735073) (lf 3219847)) (node (lf 14966595743) (lf 128107132035271) (lf 139104127639725) (lf 16107044904)) (node (lf 26391030841380) (lf 123709085524113) (lf 136904768684216) (lf 16107044931))) (node (node (lf 79791760605864921497911300) (lf 101716973625493) (lf 139103053766869) (lf 3326257)) (node (lf 253975) (lf 1144019871287591070) (lf 1013431976446263456) (lf 1695751)) (node (lf 123705863954589) (lf 1794255) (lf 69826572574767) (lf 16644407416)) (node (lf 129205167055019) (lf 51132995510293) (lf 68727664902236) (lf 14362001487))) (node (node (lf 1302673) (lf 16644513972) (lf 9298154428528259072156) (lf 3162443)) (node (lf 1270046982769172498) (lf 680003) (lf 6912786470) (lf 16912539772)) (node (lf 1351843) (lf 15906480325) (lf 9372026984762365821102) (lf 139650057355316)) (node (lf 3288719403) (lf 47834326425623) (lf 17114579134) (lf 131955623329876))) (node (node (lf 2951695242168969035784) (lf 8389140533) (lf 140202833862875) (lf 3244381)) (node (lf 990879889489084564) (lf 56630687899719) (lf 549499634927362090) (lf 16107405424)) (node (lf 25841275035683) (lf 53331750395977) (lf 132507191877809) (lf 12885549120)) (node (lf 35737416622121) (lf 136903762043081) (lf 3227913) (lf 136354877866086))))))
set_option maxRecDepth 524288 in
private def p2287668 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e1c4cec42f133a2542507c35b011d283605a81048aff121425e857f0bc1282e10e821500dd282635b884a940f0eb42c945ef81c2001c2f786128cc30cdc2a386610d3e1a3a502c41d0bbd280e1b1836503ad25de3b489769403153c2ee49ff8b4616fa4fec27d0edd27ee054827d0ec61ac43b3870b12a216342df89e78a2e143c4f349f986b20d8c2c349f7815225124fac27d0ec127ce28085dc93e3087c1d1858693df0acc2f049ed83a6142c4f5c165099d27a6159827093cf25141e1816d02ce0ebc1d6882a93cb11d42378866903b207402d49e38a1625224f0c99b0781277e2a8858493bb14cc2b6461980b6180c34e861893b70acc46449d980c2017c16049d78b1a27124eac5570bb9274e1be89d18a6615ca4e7c27d0dd5273613e8768939714ec26e49c986f20dd425f49c78b46271628985be8c9f0ab4327805a8c131a5430449c384a6168c2ea89c182fa14cc27149bf81fa0d9402549bd813a252a4ddc225120126e62928586936f0a2c4b686e311261de24dac28b05ad267e21280a9133d26ce15982d690a7214c37549b189ce15442c449af82de133a4d6c12b05ad26ae12f82d89353153c28e8586895712ac0a48841116a15542f049a7916a01bc10982d6934b02a44a549a382de08f24d0c1fd0b0d267e44a83c90786132c4cec58d0b7d266e1de84d2933314cc2c4499786f60ddc27149958da6002a4c9c5890b160d8c2808344932314cc2ea498f883a0faa1aec35d06b20c924c6c37b06f21c543e485e113170a2c4804989805200ac2714987856609cc16b80e311e5261624083ea93070e7c25f445f867a117a4c0c37b06ea16224bfc58d078125f61d583e492f70e142ba4979804e00ac1f949778d6601ba4bac0b708c20fba4b9c507038525c617384d292df0ec423183e092db168c2eb45e58d3a179400346578d36195a4b5c28b04a525a606180d492cf02ec06a45ff8d3617fa4b2c23b099d258e06183e292c314842e0495f84fe1e42334c669066d25760b781a4914313ac450495b844a095a4acc3f707a5255e1c3831892ab02a406c495385ce0f124a8c42f0785253e2c683c2929b02fc05d8834929705bc44a494985ce13324a3c03d1241251611e85910785250e23083f292830ff42ce493f8306137a49ec0c304a924ee158826f81c609ba49cc2ff09bd209610c821300dd0836106882500b524de05787048c0b181402d493585fe136a499c0af048924c609280ea925f13a42cc492d80920762495c4070b3924a602d866b0d3a180a493c0d901a600dc2f5492584b6166a491c3ab078524861c2831a923f0e1425346638cc60cda48ec207123700f40d2491987560f0248bc49b01a5245609b80d292270b9c444491185ce0f22487c03d01b1243602481048ccb02a41e245f3866e17cc332490b8092076a2f5c22d017602fc00385e90bd6181402d8909830a0a7c12949078312137a482c03d01a9240e1c2831892030624129484585a60b6415b884491ff007c010825691fb06240cf48fb8312068247cc41f01d1193e30486950c9d23de35188f5898a002a479c21f042e01ba478c2b50bb923be28d88ea91db0e8403748eb8a420d12474c30707d5197e04481f100dd179e2f3865f066d239e1dd84cc91cb082c1c5857491c709cc21085e291c314ec40c48df80ea01cc16548dd89ee133246dc1250842124246cc3ab07c5235e2c785d691ab0a8c12a48d3836e09c2468c50b0b91233e18383f2919b198419b48af815e22ba465c2b9057601ba464c4810bbd231e1518790918b06dc13b4893855e224a461c4690bad212e4258270918310942e248bf857209c245ec4eb0b3122ee22785c491730e4c26048b784f21ca245ac2b5056e01ba459c4050b3122c613f8740915f11541e948ad898e0d12455c27f101522a60bb8248914f05dc12148a5884a1702451c35f06ba1702450c4070b31227e2a885dc913b148c2e0489b801e00442694899860e0fc244bc4050b3d2256112823c91270ac4037489183de0474037488f86ea0ddc196488d856609ca445c2b30bbd0cae196832b06ae0bea444c3ab0789221e29185c28c231a7c30848858dae002a441c6db0015220621283d290ff1abc005487d884a0f3a43dc6ab001518be34f862e90f31b1c3de806e90ef1adc00548758d66002a319c6950c6521ce09280e890e30d7417b486f87f21672436c15f048521ae15185d690d314f429a886780b60cdc302869f0cc1219622483d290c711542e248618516217e23085de90bb09c40b1800a82430484064485b81ca108a42cc4690945215e22a85c890ab142c2e14853889a10f41a2485180b600fc301869d0bf5213e0718272909b02bc124484b836e002a424c4250b7d211e02381da8c1b19742fcc05b0bf21832422c14300dd210e10d82d6908305040a4806e907f0274122483d8756164a41dc1db03ae05740e24839874612f241bc15f099120d6003805b0bd21a7c3024833800e17be2f785ec90630fcc05b8254905f017c03082bc905b0274124482b800e0cdc2f688298d36198a22fc34308bd17de00385f90bed209e02d820f104b180c34e86389047051409f806e904315542ee481f8eca1dac17383c0903b181440dc5eb0bd2060400348198312137240bc0c307c9205622184570689204e0c7853d09b920461f1859104a9) (q (ReplayFast.packedGroup 6 0x2b3c56f8b250c0a2c542c685b1166b2ccc3334b15959e18145678b2516292cce1e1834f07892cc62f98681086d19f658b86030c1219f43438477075622241e1834f086d2cb609b8b2c965f00dc06c807915422c7456781a5045a2c942d78af916531a0c5944b2d81b200c45334b2b8b5e2c2c1518901150d2ca62d782a3127a175c593cb1708ed2c9616f82db07892c8e56786050b5e2c52590c28d05952bde5848acf15ed2c7e2f4868308ed2c762d78b0f15b2034a58dc20502660b2a58cc12d022a034a58bc3ad082a0f0a58acadf15f52c1e09a8b0696270eb4213846508352c3620c8b0c95b316bc08a8ad8962328ac4194b0f821604342eb46198c3204ea586c0970bdd2bde57b860496170dcc1b885d296130b7c2c94b07806e08241c5807e960708cc5814b058b5e11b456c4b0382d22c064cd8592954f15d42b78381154d2bfe2d782a515fb14fc2ea4afb95f616441198235078a0bc42f44afb95f22bce5708af309a52be60b4817115ef28ac2f44af595c21354579c2ed0ccd268e4d18af18b8a1c8a577c7150689021e192808700812bb628a866295d705cc2694ae98e8205dc4c94ae78a76174a572c2790f192b8e25285690bb12b8628684ce95bf0eb421383c295bb15cc24e85d895b714dc286856e95b30a9c2eb4ad780d2017c1114ad5898a220a569c76b04f21d42568c78106892b3e00f801d01a92ae655c85dc853b0a6c14e85f4959b0e3c2f3866a95971d3c1a24a7f94fe1cba564c2e706352b1e09b86fa958b081c561c13705952b061c28572957f16bc4614abd83e2157255dc427085a19a255cc5330add2ade1be84bc954f14dc3334a8d8a7617524d1ca8d0b8a1f8c3bb880b045a268c5534ab58bea2ace32d8302956313ac5474aaf845a268a556c48d0bbd2aae054823c934702a44d14aa982de25c2553c78f0eba096c4368992954b016c30486350c2a06bc070826a954711942368866954300dc09a80d8953f0364069803712992a7601881a095370ebc05d809a95330ff451248eb8e6623ac39e4a97875e0f0a54ac18504a52a4e13c877695230ff42cc4a2781b6289a546c5c5151a1dda547c3ff0b312a36146822d12022a2e4008a89898a264a543c5af0baa09ac0f384fd00b61a5c2a34a83950620ca542c4610902279c3f74a8382a2264a540c2e9063529fe453869a94fb229c5194a7b914e260253cc0930176034a53bc38110cd29d627e8a73800e18d40d74a7181d60402537c4e50b3529b60b2824294d70c2c262868894d305944164a67854608b453088d494cb229c43a4a63914e1a8a530ca5904a5297e01e890294b3061452c4a5d8516177a52dc93d10c321844f346138c26038252cc1811299295e12d859c94ab0ba41e4460d86de18341824a538a16133a528c4e50b31293e12d8244949b19ec3498834949714a40ed4229845208ac4194a4986c20f5a523c36306be0f5a522c213043209ba521c46508d217cc30385929483144c38f426f912609bc0374a3f883e09da51ec16f0dc928ee1128254947308941294a37836a06dc328806e946b075c28e83448bd7007c2f54a338d9e002a4c9c6df00152606363800a919b1b2c00546a38d46002a34fc6e300151a76353800a8d371af400546958d860d12349c6c100151a2e00d800a8d1300ac005467b8d72002a186c37706190c261bb830886170ddc18546518d86002a182c36f06090c0e1b7830286030dbc180430585ba0c12181c2dd06050c0616e83008c971944325463f8ca218fa31bc6510c6d18b6328862c8c4b1944312461f8ca2187a30bc6510c2d18063288600866f1a2c19b405b8d16016a003c68b000d19ce34586728cf31a2c34445f18d2a17c233bc6950d2519c634a86708c471a5431143b78d360eda314c69b0c51188634d86208cb71a6c32d46678d3e23322f4c69f0bd1195634f86548c871a7c32146038d3a180a1dbc677076d182e33d83b68c0f19e41db43378cce0cda02dc60b00b5180e301805a8beb181c02d40078bea001a2f8c5f1000d25ce4c08992929b007c4a6466186e61982428c01d10a1214e3b4885291ab08b446a4191804206421dbc2df076d15261b98548871f0db41c7454786e6151a2a5c3730a9511ee1b8847a88ef0dc423b447986e211e2179c2db05e500fe00e803e860b008c182430380460c0a180c02306010e361b6838c87230db41c8465f86f6197a020c02500810e9e1ba83a6874b0dd41d243a986ea0ea2064c027019115761bd855c832b00a40ca449186f212422afc37b0abd12561bc8494891f0de4247449386f2124a2b0c37b0ac1010e012804291f307d44b940f381e623e246dc37911b50486013812093f722d45194829885e27ea2f6c27d0ec61d9c41485a30b7a17b42b74a33890a274e2f089d3097928c61cf806e945f0de41bb8a2d87e61f02512c4810975279e1d589629053279c4ff45ed8a6e17b44148a248c13182402d481d830a2072512c42b144917b62f6823d02da059c0038a2b875e164a509ca131357165411b89aa9453145c4ff45e98bd2001a513c09d01fd2896219833694470b9c18b4a21816e0fc250fc56d0aea14dc1048866943b06e40ea4a1b885e16fa50cc33b068614a250bc42f128922460448890942b12041ce83fb096d284e0548a131129275e21789d712a1284e0b7870c9423) (ReplayFast.packedGroup 6 0x175c3fc80d708c211d401e84bb0fde0fec3db428995fe16bc3e882890eba02a4113823d165e05b40b38af6851317ac05380a1046e16bc3d186dd16060a222f5c7d10dba2bfc59786090d0e18142d785eb05462cd22f5caff0fa22cbc3d18b2284d31e3c3f1880f04d202743818105045a2a042f580bf17412a0636f87d303fa0b5c5c887408bd71c0c04e8105008a029c05088070dbe1f4c3e887a30dba2e0441985eb00e22c1c45a87f905ae18c411081f10bb909a61348a4b817e034c08589fb845a0952134c8070fc609a4104820103fa1e3c40787d10f462c5416b87f9051608b4129893d04aa066c3f78a59144a12041fd84bd0f6e0df454042698fc6201c40782690ff2201c3c786df0fa61f443d187410c6201c410c82d7051608b412a8253086e29624d1c05f008e0414538823f06760d0c525463193f6269a134cadf15e903764d185c50fc61ddc06e8269150a01540278291025a2ed4318880f0b5e2c142eb87f908c22bec25e46318e821c0c04e8105009203fc06d81fd0ac618c43fc8afb097a26a423f8b928c63029c05087d10f461b743184a85814e028413c875d0fa21e8c36e8a85101e0a4c5d9809d16ae2db2542c0a7014209e43ae87d10f461b745d9809d16421fe454284bd073a1edc01e8b58965b04cc2fa4b21826e2c82134c9a30b8a1f8c06e877716ee09a458c812d176a2c7406980d903fa203c060819d03361fbc48784d305da2cb425287f915f6120425e4b2d8f6e158c1be838f136219bc40088898cb61a0618084de84d3268c2e287e301ba1ddc3e887a30dba09a42d782930bae1754230868103fe07ac5a181a30ff200f425e839d0f6d1a062d782930bae2ddc596867c84d3268c2e287e301ba1b743e887770ac609a43fc880f16ee1b7c3e98afb097a12043f7888905e21a040ee870311b21d0257dc37d073a1edc4e9c03d15912366242847f00de011c53846818fa21e8c36e85f90bea18145ce8b9512e21edc1ce84bd08c212043f783ab167a2362134cb77026e245448780d900622cfc0ff8b4281bb1ddc403870316a209e43ae87d10f461b742ca80dd013a028405380ff020a01143a0804704d21fe4340880f15fe0a4c58d8baa8d03029c050809d040e1b7c3e987d10f461b74340806f03ba2eac01b81a502ca2eb41204681890a048c4e94269814e02841038b0716862eaa06ec777100e2d443e887a30dba2ddc06e85af15fe0a4c1348bb081bb1ddc40387d10f461b7413482070d02037421bc031066305c40d240dd840e037401e8b3881bb2ddc1038b5101ba2b8459d819e81bb081c0b4843706620eb41e28b49099615bc49480dd034510de5cd84368d0309a45bb8b510bf22e7457d8681075a05c45cb4b9d8b1a16c42d98b330cd11a065bb8b510c0a17d41348afb172a2e72134cb77026e2d3c340826504d2164a541c1a502a6068a318c6310b1a16c42d98a830cde198c5dc842d078118c605380a10f461b7458188330c6208b45db4bb985da0b9c1df8b54976f09ac0d784f90b260ef42664bb5852204b41654bb3840a07fc5d54bb18cfa175a5d7ca6903492eb61618260968704dc5a14bab8bf217d441981691606134c2d885b305da19a25d4cb7114cd2e9e15185d4972b05a45ca8af8955f2abc3ae436980920da22f5c22d0bea17ac0c282568a7314e42b74afb8bea181457d8ba58142029c5818832974702fc1168ba18542095205cc0a10172034a5cfc68f0a952bd63e887a30dba2e7c570819f034a00dc57a85150cce06143024b9f8fa21e8c36e817102d22e6c2ba838b0fa21e8c36e856f0aea0e045b783af01420f0c24f892696772cec5cec3ad172d03762d98331007a00dc1c6866f0cd620cc301823501ba0a3c0f3826a9737145428684cb0cd217dc5ccc3af01420f125cbc5b3066a0cc4103891b033e06940188037172e15cc1c6866f0cd6180c147817f05962db441980cf046a037404d4b9783d6016c2fa86970a96060c2c98b95846a20ca494c56f0aea07ac494838c96772bd428a86670cda18141c68b3a95eb15bc57a81eb0c0910de2b7857514c210dc54b8b6e97271f4c1a24b91808e22d25c7c7bd06892e3629185270f9a0d125c5c39d09792e260fe82d6966b2c9458585d70baa2c5c23b853707562cd25c3c7270a4e147c5654b85851617725c1c2ab055218125c0c181045e095c06681a296ff142c4d74b7d82d2133a5bdc11301a52de60a8887496ef00dc09980d8954f15d4553838b0c092dd611a8a2a96e72c5c1e18b3196662cc25b8c19f001e068a5b7c5e91066181429c866296db069406882ca96d7054443b4b69845a164a5b3c4fd04d52d960f285d496c700f40d04b61845a2c225afc42709452d7600f801d01ad2d6e23384a296b306945abc16504912d561c784a696a70db41b9857296a30a440968b4e94c30d2c1a483c88d03034c06c803114c110de21b86810c1214e42f94b4f840e0b2a5a6c13716812d2e10081e903da067c265856e969308042b9857503d6132c0cf42898512001c3244b478c960a225a2c2330b252d0e14782ca96830db41b884a4967f04dc56f8b250c06181430485f50cd61a1c5308b33167e16c43334a618b220a345304b3f95be2c94599838f094a11ec59ec593017a08cc419435186a20f2259dc1eb0ae52ce60c281a2966f00c400c81a4962b))) (q (q (ReplayFast.packedGroup 6 0x15e10a8a4b00ae2ed21ddc2d505b2086445a42159496015c10a83bb0bd6027421a87df0d8e1ef42d4822d12121cd437b821b020a03fc16b804701b60a2c45a8253120209ac3f2818109f206bc2ea862f0d1e151a2f5c4350cee142c3ef82c30f761b1c3de86c50b5208b45d189090e6a086c421828b04aa094c48080bb03021444594861900f2033c03881a5116a05943f281d50bae17540d3854704d61a3c20c85ea8cef10d428587df0d8e1ef459587350dee1f9410d82d705b222d402381050c6f08fc0ed44358fbe1b1c3de85a90b7e1cd437b821b045a2e8c16b828b127a09541298901017606040c2867f013a041402388b50fca18dc2eb85d5086a19da33fc28b05861eec36387bd0d8a16a44d184351652186403888b50fca175c2ea8677882a11dc2a386770d0d10d619a8333086a236433f49a38b5210a455089a28777144c1dd4b11806e2c4406c4a85806203524d1c5f511b30edc2c943bb8e6a2d0c5be87bd0d8e1cd411686f70ac60b0c3dd86c50b6a0eec3ed8b3b0fca2ca458888d90c62018410c89a3108923661008b3d017e18621ddc5a90b7e1eec3cb86c5085210c45978b22842b015c5d98a4a80af292c10a83bb0a260eec2d485110a32015c04e80a1014e16f45ce88d916160dac36086f315f21cc43e187d50afe29c65c8810491b3015c2d483bb014e1464050851116062d841618b6917551e9e0f581e5033d01662d48b6880af0eec28c85110b5223641e183c9163a0eb41738a7106de0dcc02b805915f22c2c26d87a694e30f0c1d68b1d164a2b3c3318bcf17462aba46cc5bd07751f2e42182b5116a236441c47a7955e2a143e187cb0faa1e9c3e3821b073a26c2484c22d121114e64828109121d106e1008538842b292c2d48a710a262f3413d878b0dda1cac2888519042a104c1d683c107860b9c04e877d020a03fc02480db15a2106c2308b8b0f0e11943c88b6b8a9e176a10ac6b50efe2bd43318bcf042a2e9458ec03707920364265863f80f2069210acaf50efe19a431f86630e561ad44338211086e08540508b6b106508563c5877f15ea2c743c88b81042a1e1a5e7caf5179e02840538833035308cc0b481a8979f2bd41e183c9177216441d784cb106606a60bf81a902b52f3652585bd14e12f2e0538832979305942694bc78d421bbc4334bc596ae134a538c3bb1495085635b878114e208541be839d13a61df210ac4bd1352085446c4a718b2a29c425e84bb06fa0e74206877d007a241418c80b717870bf41f94a7188fe1214568804914e10a9e24082a69783086c5094bbf84a2068a5decb0f177702fc0694a278ece1d8c37582810c8e17cc56f8a2716252ee6178817109a52ede1168bb0976b09f43a84ba984f609f43a34b2b8f2e16a42de8ba709ee0a8c2eb84651656014401b8135094e0e0c03e866116cf06240d14b2b89ee1eec3cb86c5165614645514b59845a2402595c7bb0f2e2d9a31bcb050f761e5c36285a90b7e10c421486f716b219a431b8ba9013a03fc06d822d05462cac129826b00a206040d74ba9960a1eec3cb86c5154217e415285d516cf07ac0f28ba896b31bdc5ac809d01fe036c11682a316ce17525accb59160a0b0c3dd87970d8a2a8402d86030c0a18f4329821116fa133421b85e905e608d448280990b252ece13d878297630a8c1354b9d8f962e725d5c6690c7e17dc00e8021009a014c5d0c21103452da61d68b68973b2bd436a822d160620cc5038662972f05445194b95875a0f025c0cadf12462a8448886670cda1a0c1c784a7094204bc23d43bb8b5216fc26683bb16d12d661528b518a8617525a4c6e10f4a219a5a1c09d16852d1e09780bf01ad2d0e4548980967300f418b4b3584022ce2591c5a90b7e08b4550843108522c8c59a80d8967f14dc2ea4b3d81aa066c12b4b3b95fe1eec3628b1d16522c4430c4b35825e127c43382010ae92ca606c803116512cbe5be8aa10f761e5c3628ae102e22ca4097849f0ada15d45b7819d12cd2ca63dd87970d8a249a591c03700620a24150829f10cd2c862198b158a2e16fa588c20915f701ec2ba4af986da0dc42504af7819a068257ac2df05b60f02578c36d06e615b24f5c9eb04912abe5678b2510cd2a1639886a90e5a219a525c0dd15e10a9e1fd84ba84d3058c0e940dd8b8a1f8c3bb80dd04d20a9c5578a85163a292a542c2370b5e158c3e887a3013a029c38180ff01b608b41518a6704d624042ea8051168e13f434c8546949716bc2b187d10f461b7411682a311aa175c12980bb08c206045258037154203643fc8b2900f201ec25e85e9166e0e7418d87b6949708b41518253030a16bc2eb8b1711aa02ec59586050bd7184407042a78f1e1b7c3e987d10f460a9c027810711e6292c16b80a7051608b414442a7901e1e3c36f87d30fa21e8c36e82a70142029c11685eb0ff22a140388037026a22d406b82d7018607f447987ef034612340c485e10aa22002542c22d05120a2c14f82d70bea07f45c08832854f203c3c785630fa21b7411685eb0ff22a8415381fd05ae0a2c12981e10c062a0631c82108bd71b7c3e9857f051622d449e883909021fba2bfc2d70afe23ca153c6dd0f461f44550822d086e0a2414f85f50c0a17e45ce8af9033e0604588428984a6296412a42698fc6201c13485af05120a9c56c8b05161e) (ReplayFast.packedGroup 6 0xf43b1859d04b61d140b788fa8ec706243b289390eda0fe41fe8762858f096c121429589ca07da042c295058e1d945fb8295058e1d9404282990ef20a2c2cc83ff11671db442f89e6810b22cc3b5808505fa0b1c3b282950b320ffc3b689918756205a459c2c70eca0a5445948d9826e1d9a042c0850eda0a541638a8f0ec91d9e21784a2810b02143bc80c3052a14843bb825902fa06243b884e30a6615443b98513040e15ba359cb3b0c09021629087770b460a5416387650d66020c3b98a8d1829020e203839d065a0104041808511b212fc20e89728d6714843bb85a311861dba163c295061e30c410387730ece1db43598309058e312c3b885210eee31343bc85a30186313c4c884e2989f05f412c4c4d98961dc40fbc551113e138c26281f70329312e0618c4383120962163c0c3007a0b1c06b4c3d8b220f923b3c29518861d9a40fc3f918191d9e14a8a910ec71dbc29087770ed610bc18786b10ec61d9c488881f1292029c05083ad1336146461ac51102d220aa618cc35186230f43b94c4981860bfc4be4c3d85321de41458c3d113e1dc261acc310ee600f418782950a421ddc3598c350612068c0be81890ee2138c29985510ef2311e2d185d4986b0a545488ac30edd30c661a876b052a30c4621c3f90b3130c61618c3104ba1db40618c42982b30543b84c43807a0354534891c986b148459487769827144c2664b9981aa0a5e05080a70bd10a5616185210eee1ac43b18767186a1dc427484e50eca1dcc01e8513040e2e6414a82970dd6310c3b78c130ed615d41c4860503462a0c21b82510bd2311605080d49887081c4bd4c41977e035a609c4030b3a30fc12e4b99986a1dc42748765007a13943b9820712ba1d140d18185086e2a0c29087770d621d8c3b38b1b05962b0c532812d0ede165c3758605182617a461f8b990ed530fe0578864986b1ac43b18767031230d43b984eb0eca00f461e8b1b04a609640d081a3045e08c405f817103fe20d261ec03d03121ac43b18767052e0a540d081a302e205a4102894d0c0a30ee59d8256986b081c0c48c350eca30e601e81a2986f163c4804c358a421ddc28982070312068c26684df0aea00b417082fd06fa0c9c2cb8a64986705bc47e4c318a4229943bb4c2f880a22f2616c513135d30ae289857498530b841eb4c278a7e14dc4334c25875602a44a841c583a614140e24c2382ca2472610c2ff0631307e272859e983b14ec49a4c1b875626943a2883f12a1306609b80d689f713ec2c94c1785c2133260ac4c510e9304e17082e70ed6100c057844907a130461c284a4981b0fc460683ea981f149c2e44c0d824e0322605c53b09b530262b48a770b561752603c2cb0bb2230c09881390a7e14dc2d68867154e29dc1a984a0980b082c1654c018b563002601c29b04060b2a576c50d15d930062d6886697ff10fc1e94bfd8b5a174a53bc38b14ed1586061881083e3162c2c181f10ac12f9e0ce80d88a432f9c3b987690b86171428d85210a460d1422186e697f716441444bf98bb611842524bf791661daa5fac43f0b892fce202892e97cf1bac2e1850317e61da42e2852717cd2fce2e185030ac614b45f8c3630b892fbe52b874497db0ad42ae4beb8a1613325f4c5c5084a24425f3c44306892f9628f86e697c7147c1a24be1823e12525efc4030b392f760c4825697b70bfc483487190e20f4a5ecc8a305ed2f5e22385c497ab09fc13d874494cb09ec5324bd387f20faa5e8c3ab075e137c5e7c5e90cb20c025e6c17304792ed646989929757166427284eb06152e961fe83ea973b089414c8254930b0ff44c24b9185320b2a5c2c3010cb6198a5c0c16f09a52de617b83ce946312ec260848514612da621c847f09752d0e2c785d4967b0ec41d9882a88e3198c23885f4817b030405e8834967708bc11885e8965f0bcc32a85fc937308741cd89b8965716fc2d285a70cd12ca628989488ab315642ee4b23831213742998b8504a50eee12d83ba963b0a642eb4a6584fe1d145328728962305dc4c04a7188d2174a513c3c915be0b8c43349a382ee28ca46cc39d10d3101c26048478e6e250439c482d8aea15bc1c5838110d120a61518abe8f9705dc43b47bb8e9613a43ab46c782ee221233fc22d05462402318c4bd064612ea2f6c2a1053e17d210ac7fb0f721fc41ce83fb0981015e52580570ed608543a2827f0ec202a43b386b10ed21acc3948a1303fa086c10c88250ee6041c414876f0c621de42d18b210bda164411c83c3123606940cf85bd006e24a22f5c219108d085602b876b149608542f5858d0b760f0c05080a7058608dc3b186b1050219145bc88328bd71ca42f586ea8ce32ee414445eb8ed60b0c3b486b30bd61dcc10d82d7051608dc3b3876305021914323865b0ce216f428885190be619fc1d6876f103e1f2c5c584350ef119fe16187670ec61da43598a2717021de404e8a708cef011c082467184360b5c14587690d661dac3b387630b2a16fc50d842b08661dbc2f987cb0ef225b42ea84610a822e2c25e84bb0eca0df4206803d07b20c1418c45eb846e0a0432386490a2619c427c8b210ece1d8c35885bf08560cdc20d887502ee20b458886090a7202fc1c680d501a615d40cd810b04b113e62898a1a842b015c3948595042910d6230896c842b21d40bb82610485)) (q (ReplayFast.packedGroup 6 0x7f414585250f161ff40c48d0c933b22b467988c5001206dc67881510ac6337c0bb81d303b207f456b850b06c60d6c124824304e209dc04e80ed19da232c1308071133a1e0c3c48a11153221a43c28bdb0ef926762678ce30fba133417387b110d226743f94ce382e20a2c1658189099a0b6c48082591032204c118801f02120dcc41a4cdf99e600240db8cf119be3444687816f19c61d7c14c8c8a99c700240db8cf119be33cc68882070b6a054413888cb00e2338a683c2fd09bd337e6798d07040e09fc68948ad99be22b268ac8fd0ff9344e47e87569a2305940e98a4502de1d1a687c16f0ead34361658cff84b2033c0d14cfb82e20bc46754cf592ea175a56ecadd059533ce66f8cf319ea2f8c604880699eb06dc6788cfe99e7002467a81b704e2232c678828b13d2231466f8cf317c633fa679c071036e1f8c3e887a30f1e1c8c10382cb19e607640b28177033e33ec3ae4cf38f461b7413181510a16133c0b78171050e19144198231120233ca67ac1b719e227b40fe815f19e933ee44a8a3b0156028c084881c99eb337c0db8cf103b2142c5f1880f0ade14ec679c4c5100128d62298104918b131446288d293db27b40eb48c599e206dc67a8009036e33c46798cef02a207f40f78a45118a048c51a806f00e2057c0ec850b099e342c671ccfb051605bc35687490eba1d1c3ab8c8b0596240440c8813031208c429a82590212338a685c71f02de1d62684c8050a26202a683cc2d0e8d341613f8758865f0cbc19384e90619340e3ac82070e1128d60db827104ee048c678800919be282c51a4d018e36081c3fa4cff82be076267ec5a3118533ee384872304fe1c3267cc225127933de0db8cf582be074a678ccdf19e133ce66f84550b922f8e2938be299e301244564a3583ae149451a4cef82ee2132676c1ef148a0afa675c51309a933a617a8453079d339e05e80d299cb2fc42e14ce386e6181402d85e90d2e2dc4103854892af00ec4ab4c3198fe0354618860499c30a8c1294cdf81ca2312637c0a9179a31bc11e4cdd81520f0a54bc0a1152d336e1048201154515962d684650ba6159425042af855e09d266cc35707a1335e0d981d299ab16241ad85848c6f03c431b408f8086023a669c42f079133462a785e0999f175c0f685d2854b0a943d385d4999b016c34b4c9b87f2207c6178c9a999703941394cc9815e0f5a44bc4eb112d331e0b681671065331627184c511e20652661c1650349330649e87ee997f235c4804cbd8b3213ac2728cbb8616303265cc22517b932de0c4803d1202096447d81a3045e32d60b8820503fe253264dca5106153026292851d1725290e5848a4286db0db46044929804224a222fc06108bd31fe01b8bee96e72c945b94bd185be2f425c2c03912ad2a6e16e8b848a63028454d452b8a560cf42984a4386e2290a603c469180d287e5788a1e944f0db463f43c7878e289a494cb53125119f61b8867c88bf00ac22f482d96a620b25b9c37116e52dbe1b98b6e98d3089455546b3803a1aca613c2db19352fb61a18bec97f70dcc6134a7786da29da40ec021103928c616f8bfa817b007c05e447186e211c24f2c37113c927264e48a30949b1a2c5264aa386e22a8a5c2c37117092d2616d8c68967b0b7c59e47d58faa2d225e3c6f3178d020e2758082975700ac5d54a9b84622a6a589c5ad16251836011860c91d72e344754cb3815e26025c6c51f171932c63998344995f1da41a24cad8f9e0d12186c02b06190c2e015830a8eeb02143ba40f581b603d413581a703ad1ace01b80310d6532ae28f85c295d70bac5754ca98fae0d12653c74b183a1d4a63fc56b18fd117e2ae830b073e12fc25b814508bd329656a87fe970b11a42328b849947168c2188429184e174a650c02700560fc2637c16b18dd0c260158308993f115c2e34c9d870e0c6a64dc2e505d620aa64cc5a30ba5325e16c82d3056a317a64ac4e10bb5324e1f485da992317742ed8129091d21c643883d4848f02740b28246991f1d0413e8726991b0a6c2a285d49917168c5464c89856a2082643cb830c0a321623685d6990715a426e4c8186720dd41bb82fb06490f1e16f82db078d31fe53b856909fd31f609b890e8deb1bd41a24c7b87ea111c5bc48ef8f9e23ba63cc37706f20fca63bc00b119a1a2401383f298eb0dec1bc85da943b147450e47638ec6095a639c94f0b7d31c60b7822b013e08f2637c4cb17360eb41e24c6d870a12825f5cbeb0b9130a661484d298d72dfc2e34c5d98aa227c4798c5c98d31794329c65305e5319e28984ce91e3156c4784c6582d620ca631c16f09a9258622b896098af154462b4c5f8286317a630c7691029317e09e806e937f0fdc1f549b1937e03fa476c9b118aa23b262ec9b1074222d262dc51b0b85316603a80770ae92fb620e8a0517da176a62bc4810bb531562a885db02521772629c07700e61292628c58f12790216042870a989f17cc343847a989b051c16c4c31814a027c2f44c1b825e035a60ac0bf0216035a5f7c13501ad2a3e2128c28810b021460a476383320352290c449028e0f3c260835705ed021604287610a421ddc5478763080e1dbc202876b07fe1db4612874504b6306a547c0850ec22fbc2908777151e30b43b94a8f844a0624547876d17ef030c12b4a8f95621d8e04287610eca) (ReplayFast.packedGroup 6 0x16a439986f50082144c2df8425109a1ef450d83750f8909b606489cd044a03241bc828b056620c451d87d704da1f021bcc0f304e50dde595827686eb051c02b436b85da1332177c2e109a90afe0f4819e84db168c2eb83dd0b2503ce19f806b01e603aa056c60f0159088e40e825681e703cc3a78733044a284414587cc81e73204016856300da018c13680f304460cfc1a083390e661bd4020824901e2074a079c12105661f5c54c802d051603242d185d50a7e25b4508879506d601ac1ba8379059e31e43e08cfd08ea1f1435984bd084a03cc4ff824902ca159c0d240c9867e0d041bc833906f60afc3c082ef0f8a0ddc65789ef0fae12e4508858f118603243e044b986820cfc19c8377195e0a2c1398121097218c427982568c630d0419f833906ee32bc145827302420afc3c0837b06f227bc3eb82a9055600b417787c50f2a1afc1b5818904a231fc63c85f50f82196c23483e307ce0c0c1d98385007a241418d8017103913ce0618a2e89730afc3c0837b06f20d0419f833906ee32bc4f787d705de1f142c7824b049a26321bbc2ef0c621f12177c2bf0f021f4c19f834106ea0de419c88c4857f0b0c3e9806d00d60ddc3a78c750fae0afc25c87c5053200b410387950d7e0dac27987bd169e04e40988add180e14fc29b87c10b8a181441884250b22235c59d83c105de2a8a279c33f06820ce443186f489730a640a6802d040e0b0c1ba837911c20b2c3e4812b0ca21ef422384b90802098427982428ca30a64016820705960ee43d4865089e7053401682070ac605940cf817d09e6265a328c12b029a1f3c161826100ae09c4121815d0ca11ea619f83410672113c37a4377915a0b0c19f806d00d60d0419c85cb04f20afc6408cae832b331c331414d832a1f14016814d0f020de41bd8b91158906561bb8379032a2e943e04195832a0534456878117a6101c2cb87a91a222f6c3e44bd3805a0a64103837506f212fc495c12b059506560a68781032a1d3c5e9892b0f512f4e0168c23048505360ca874f005a158c19f806d00c60d0419c825b029a1bd4626822100820b1a0a6c1950e9e096c016856300da01ac03187c5115a03243e0888f0f7a090c4998041029a088416c419599be22b40ca8bd30f8a101c2018ce297a70aac1548bd3007a1ea41ff84050f82223c3de4bd3844a1e5435f836b17a6030c12b818118612f4e1bb837917a61f02671cce30f790656112837706f20fac3e081951a19339e04e80d4832b030c5ee416182c2065266fc37706f2337c1f5837706f2337c5e9cbd30f7a0ffc671caa90f51337e67c87c0918b231437a4c818d8601ac0318271146e1cca54cca990e65302622785c697230a2c14c85e10fad284649e88310f811f364698650817b0efc269402d817a1f4c01685c2817b02f43e68a1095af0fd41f547cd8f9a1f1405e802d0d860cfc035806306820dd41bc833904f61ccc65786f515322b5c11f8a3703b203ec07b84bc95af01041244a99914e1942516c16510991f3645680bd005a1f341ba837b0b0e07f45168139172128b61a0833f06721bd439981fd0b461e5435f813705960a6c020884d15ae1ef428c851115461d9a05ec781005a1f341ba837b017a161a4c6c7950d7e0dac12b825918fe0aa41558c870d662cec0d0801501a90f7e1ef84de81930ddc035837901920fca418c37706f220c2318c8ad06ee0de415188d5157e28b2020c1770ca100b63998041131a1e043e6802d0a160cfc5c68c09099e059454c87c918ea18c43eb4a99899e05942738a98931b0cfc1a088eb0082142c38a802d0fa634144c64a2d816e28b24c6cb7d0f9213c40c489af099e133426e874f02ca05c44c687d70b460cfc1a08339190216fc3e2842f19cd2636671898d045a1da2640c37506f2168c2a285bf084a12dc25e84010256337c3de402d8f9a00b41ba837b0b1202f610d8732805b22b43e6833f0e2a1ccc5c68c090f02142c3ca837706d60d041ba83390b4609fc3a786f516fa16fc68684cf191a13340b2817105c22b5c42687c50f7a25241df87a919020fec19487c1005a03545bb80bc9a2301b44cb84c50329010638a87cd1a1a142c0204d0f82de0682020c8ad1a1e1ea427588a10f8a01043de8c8107fe1f04447c46913cd010603184050082223a687c37706f225243de8bd317b61f02686c7c91a0b13143284cf78122095a678c2250532094a676c1630385339e37a884d0f79338e1bc837b13dd338611880bb04ad337e3ca836b077e2a7a508c27f0e9d18c638a85a309ae1e541b5837506f213c450887bd191a133c2668b7d0b7e2b5c0b88425077e1f1431884b707f604ac3e08b7719cd2a663d4894915312cae0db865095af286c54cc7bd14230cfc1a0833904fe1d3c42686f4933b08b467048c5828e113c25e48ad86f60de42ed87d690d3101c1fe830883df1314046c009036e33c40468a4513d9023600488d319e206dc67988ad133a33dc44888c50e2e1c34046852503b205dc13f8708811b1c3467b81ef068e06dc0a88a41044602340af81d906c609fc384824304c21c3c38984cf099a252400c871102ea21a4312871b085e2caa4cec99d1422234a4cec99d115a33cc0db8cf103ae074c29281771a0a1e2a508c009112207f44ce88ad118a06dc6788a1103b205940bb80b51a2a03f40718a0a9423)))) (q (q (q (ReplayFast.packedGroup 6 0x36a60a981e112990b1646082c48e2b054c4a642c59b86199438a82c5053233c409b813115f236a26e1c29919e22e746d286651586252c10280a514b137062d684650bad199616f82db0cca1e5a38ac01f0e2a1b12162c5ad08ca0b142eb4dbb9b761d0a6dfc8150e8536f63bc87338e661d0a6ddc8d30d3d36de6db897c9b7300ec40e4db78cb20c0a6dac5c5005a316c3fa4db383d630026d8c5f70c1536be3ae8dad8dd235545ea4341868217124fac7a90f9a27d2504c28b141136ae0a981909b530b2c6d484a6826311b4098420f8596129c0f2820e9b530784107413982720b2c03e84a69b4f02ac5e64da586e60dc42ec4da385b6134a61bc299186d36864548a329b3f0b845c04d9d88d231b267accf51475366e2628788941328243954d9984f60212584c7a30b462c22025c361009536261388d8904ed25d665f897518850e0e53b85470cc21a641c185f89b2f21340af869c9b2b202c307c60f0e01364e3a0827b0e512f161708bc49b231e2c443872a9b1b1c3435b88e11b19363e6b586ec9b1b23d43c44d8b97f630042ea4d89824603a261bcc371519298e53186e69b0f1cf46c2c1ef1109360e3938d8183de21fa6bfc9610b8a170c221851b159535f600e8021034535ee212842f0b8a1e3a6b5cd6b15252d0e0f081e506db2d0c129420f80fa016c1b6863d041d183e39f827b0c1d341e0c48c43016e341c1f64d7984f634943b54d778b5e33d446a4d7591522652453c8a700151f2e12187cb0e5534865348d209ae7007c01082589ae31d1c43b8cef0e5535be2de84ce9adb269c3834d6b8f9a1ea26b4c5a316422fea6b3c349078135962e28ce50b86110c28d8aee9533170c2938a989a9b01e46a64d638b921e3a6b0c72b0f9609226afc1771105357659d82529ab70b9c39745cf8b26173c26e4d598b86149c28f85c5087e0d126abca7d0e7135063e786e899bf350466f8d5590fe07bc4584d538e76354604689949a6f34dc3ab4d4f84fe1d6a6a6c07d0949352e1be84a696bf11945af4d4991b6124420e80fe9a8f0bc42694d45876602441f24ca7994e1d626a1c2ff062d3506374827f0e0534fe2ea8c8d0a822a8a2e6c5cd09b9338e28d8ce2858b0b1425143e185ba0b7c3cc846907c134f622b8ca89a77007c01183e69a731ef409180fc9a6f131443f4d358b52164a699cd2d0edd34c637d8d2f8e7234b60f78a32956b0dbc55a4d2b8dc61de43e787429a531dac69287349a4f05a4419429d8bea0a740ff82ca9a4b07bc4c04cdf99be22c2691c49107e522c645887268ca3194438448b7916e1c9a690c2e713c22442098c1310945347e5ea8a930eb9347666786610ba5346e3e287409a3307bc4664d178886115c6894d158882114c5654d0d9a1a177a4c3c9871465344e26183449a2312342f04d0d891a01ba25cc4b90e7d341624385e2897312e43804cfd86fa0c6a679c73f0a4a14746564ced890e176a522c6e5148a1c1a674c51f0689338e2218ca899bf09fc3e247c18b8a33942e187050f821d0a64fc527193d33660a38700944b0fd40a38449144932be0b585f6952708dc5498ba904fe1d82549ca930f1d325e37682790dd532063f7827d0ed931ee3f1827d0ed531e63c1827f0fc531d6243834498bf262447a4c5d81ca0d12618c3b9036209b2611c3f719d1301e2e48451087e32a2318c6310e7d2f9666c84c097c70acc27948b9888a100445c4bd987f612fa5e9c38f09412e9e183855109ce3312474c3fb11d12e9624083f295af120456b45838aa2139c2c148ab91561e325c8cab11721117e22f806e97231c8c3db8aa90fc52cae3ed844f0ded2b763fd844f0e092a662e2851f08862e3a522c4430a3e2bba51bc7cd0e55282e04e82e1141528be22183449423339c1ea4a0b884a0f424f7c4470d7d27360b78706936f129c20a847a934f07bc34e481583de1a7a016c02d102907be01681ee811b00b40464997805a2f8a4c6c02d192d261e0168cf291db00b4476495f805a317a479c02d18b90eee01683ba8aff00b42bf4825805a2092465c02d148909be016826e868b00b41a24891805a2242462c02d134d22d601688ca915b00b445a44ab805a12aa451c02d130d224e01689b6908b00b45054841805a23ca418c02d1081208e01688448faf00b4449406f805a01ba3e9c02d10451f3e01681ef00151f3601681ef10ed1f2603183048f8b00b40f789928f83110c28f8ca88f7b03f4082841f01d51ea6458872a8f2b1c0c3c0c27f0dd91da64af880e8e9f171467285c3117610ec5f286f48e6700b438281ef0d3d1c5605489148a43148405888708d8710fc2288cac8d7f2f641e7465184fe1c8a318c27d0e02183e25c877489e709f43ba4377888e0ddc1e744d589d6168225cc02d03de220a1eec4c511090dee45d86f686f31f6455487ac86ef228c63d4375898a28ca1a5c80b0ff20ff43f743418fc21c0422a880a8337066c06b433f89460d2c252433989ee133a136c7e30e06114c2208b928363115421f84510de905360d8815a81e731442ea40c98a7601b62d78ba680d7192c14240638bee1972020c0f103b100b638a8733005a1e0407980c9067e0d0419c827b06ee32ba016c341005a01b46768040805b00b4361806b00c628dc020c02d01e609da016c26d0e9e03240a687cf005a0cfc1a083390ed2) (ReplayFast.packedGroup 6 0x2ada65ac08d0c1d2cb639e86ff04f636143b945178866145a3a7c407125d189e3338627032108e60968238811b02343a78130938714b42828d888f7f265c39747938dce1eb42e287930b851eb62258c0e8f33170c2e28ce50a3610ec1a247938a3e1b2621d86f48a4f1c9c2e185270a3e171421d8aca8d772f6c400408d8262023435d834b07561f443d186dd0e4622843db803d01860b9c1e280a1014e035c0968133103a068c0ff86c91a4e2cb2364c81d03410d2e2ca8497069632f43f746bb9abe023465d86bb09ca0b0c12e859a8d77139426b813111422a4418482990d921e4c35d87ad0756030c49e822f12fa0c0c32c8b3b052e0bc41e246c9853200f41738db30f7e1b243cc8dc5138608bc12781a1196a068a6e2c25904aa06140c0859104620f1405380d710662cb26d9c2e7007a0eac06183c5013a09240b280d7059206926ccc1eb0cc132ee098808d114232ea6a1cbdb0ea50dc61b888b099770a646a1813107fa32ea6a1c27b010a35f46a18d6998961eb26a1c03d1a8635a26becd530df935a63f487bf0f3232da6a1c2e71a852cb60968b2c811b02343918299100e081c165808d100e1c8c10381330fa21e8c6b28085086e299a6b2cd1b0e05023604683dd1abe168c585829904f6021428985a3040e175429b853f1b322c842df842b059604b40998bc71aca35f46b44dad85b613326ccc2070e5a1aa459085bf085619a4165812d026617e26c7c1b50fa60402046cb5f011a357e13d8d51927e0212046c08d186e1bf413d873b1aa202125bacd510df92d7e3918807186e200253ec29d0485023637f873d1b3202344424a09916209fc1b8492b9a321be246fc7c50f291b1e363873c885b17142e1843b11dd0c4e5ba882a858b0c0426d429d9b1e1c1a107cd5f0e7d04c6098820f0e3508e60998604841f0b0c098820f077208e453e8754841f04c416183b904721d5414e816504920b14098820f0ff21ce41dc829d02ca0a6437d888714663404016892b01b90b16098820f0ff21ce44438d01130e0a6456382ca853b04c416183b9053a1fe4107cd99026234c20cdc19b04b106e628884ce826304c416183b9047236b43ae82990dd235fc189413182622d5c107413185860ee411c8dad053206e409b8b5d013a3694592813716be0b2c06c88df026210b45a882c50bae11b45044131929e04c20dcc20f053236ca016c0fb088600b44cb81b903b136b616183b9047237142da8dac9b8b10bc2d1820f026e2d7414c81311b6704dc0b28249013a03640ce8ac29b1f05dc34e4d8187fe16726b6cd870dfd083e16183b9041d35960f7867a9a97029c6e24d3f8e4e0dc66c086e88263175c232837115ea04c2107c299041d2c7649f870a8e2714442df45178a3216fa107c239053a04dc5ae820f0e461c3c38985a3085e175c2328130841f145c56181fd040a07fc6a5820e8c2b09ec3ba420f826e2d746d28b1d0baa14cc107827b1a7e1dca107c13716ba369458e85d708da182432387a3041e0a1c21686149a97098c56181ff040a07f409b8b5d1b4a2c742ea85d70a6611b43048647050e352c69f879e9a9710bc2eb85d5158607fc102813716ba286c27b8aa3069a129a69fc42f1436142c6a58586963b168c3d1820f085a2d4228bc13716ba2b14391870f0e26168c50d85d70a2e1194162413182622c7268bc1f510750a7614c829d04721c6c39c88870fea30dc3f98d010f361f0c165812b026604b469f86fb0e72221c3fa86cd0f361f0c2da8d650baa14fc3048647050e098c68b8a4a9acf06143594d658b1a2ccc5a84d3f814e0284065881d04b12c7e2c7858d163e094c5998db30bb12cc6598894e94fb1ce41308a7c97a706943d380d10cf92d966b286e4941336945b2493f9ada1b9233ac707110e1c7a2b4cb3b05110a7614c8239026e2d7446085b5041f04dc2518469094e04c457a813916be0b2c6d28bd30baa15a410781e5053a196c49f803d0ce924fe6d2860515ea2824199834907060c0449f4bd395ea16346b38b5096cb2d445b2882696a316bc2d585ad050e2a1e325866894130e3c336866b0cce180c2d58b508c2b04dc5a0846d0c1218545af8d3f16ea03841168a86927f0f2449f82968ceb036406b81a1014e2962162c2cb04160b12189cd031585021e19582fb010d08e611c83131b1d06560548adf152e06521e3c5f9154619d45e94313862608e41e3823914120c4a6e6c52715a137260f484dc878f0a8c3b0431384720f1c6c840778792129c06c807714c20c4c1c7803f0c0219d2473c8e70b2536a63228284878f08e43c387831b920f1c21285c716fe1c321e3c0a915be1ad43bd877f0786248c2c687850bae1754546846108da14fc29b87890706129c09a83c71b521df406a80b7119d372e17882289b9308e4634878296e710b45b94dc787022dba629cc5301ad371601880d89b87073413b4da9801e02a41e183c90b1a0eb42ea853f17f605bc171885099e334b437d4cdd884a25125b9c2ed07912b8e2168381094d0b1660182cb1b1611b45714239858a31e4162827f01521fe43d187d1026e245406c8c690472003c14c82531586237c6d445fd8bd217f401f4b1d841e1752162c2c50fb6230458e4b1f8b1a16ac5b94b1d81521b343cd8a9713ee337449183c90b1a0eb400c8cf1173a02fc58e8153163d)) (q (ReplayFast.packedGroup 6 0x33942e2851b0d9111ce6b6877286f709fc6b24371811a0dc41bd84730d8632ac39f48af84a609540c7818d129911ce2e2837086f7023423987e086e302341b8880a86ef136412c4371811a183a1a0c4690ac102361a0808d06e22ac440f82fd060e0ddc38f8c0b0e390dde1bb808d06820dc4558881f060e0dec17e8299158a241c3fe437b86f61fd21bac15f13290dc61a08371011a1014161837504ba13541bb88af0532237c5628da51ada1dd246fc755135e142c216c8570df50dd61a0808d080a0ddc457842d14a20a641ba8bd5158a1faa1bac377115e0dd421648af8e36329438c442d811a0d046178341011a10141b888af06ee2b1c2168299158a1fac62587fc885b172c5f28d0105950dee61b87f2811b0dc46ec83771ba2023414c8ac3040e375c6e2437786e20d0420388a1125e2f5c1bb8dd886e30dec391834106e202343f1881f05fa0c1c483880086f70dc41bd827b0eea24fc1a0881f060e0bf41ff842d053225d46a9442d920e1bf21b8c2c306e210b43ae87a904f2237c3ba442d94120dc61b8842d0ff232943f7492b99de28ca216c5a304f624ac3ba4371868210b41b8840513de30fc38149ef8682168c14c85d50a6613a462f442d868222845af85a304f632f414c8a8d16590dc61b8837b811a1cd413d8b1f0ee90dde04689ee86e302343f1434186ee0ee41bd83710b6a0d021bbc37b06ee04c43f0437786f60dc4216880505261f8460e83f506ed30761bd87ed183a1fdc652c4690532158260ec37106f61ed43f6842d100a30746524a6b87ae291c17b49ef8fba30dc3ef437b86f627bc0468a6b0e2d3766046871695fb35fc374437b86f627bc57e8db987f229446dc4afd86f62bf41b84dd7910e1cd257ec887011a1cd21bdc9ef05320dec57e8a6b87f232845354afd9b8a0a4c1038ac30fb50dee4f7837107fa0ddc1bd49c38a3e270a4f7c37115fa27bc3ba4dcf84f21d526d2c2790eb127be6e789ef10c616bc6d286f89bab08b449e49ef93de373a6e9c6f917b61bf26e7c37b1b9d374604687da9b9f02343ec88290fb5371604687de86f702341bd4afd9b8a2bf46e2886319ca170c2e2843f1386147c0d84dc5811a1c5c3ec87ab17b61f741bd84090fb6294409b846918221f7a6dcc30b103d27be20189ee9b670fcc6cac121084535061fa8c3e85df0594177437186e23652692c1f307ad0e46301866b07211ebe3d787e717b61fca47bc0c311ed31466b2886886e30dc462882791aca1dd264bc23710d129ae535881e98a309fc1b84a898a4a162a1b8cc9718a20dc440f8a89061531461b8872306e21fbc3ae8c97053234943fc8bd598a22f52692c7b70fde030c01e840301ae04ac38180af089230f608281f307a123de61e893c86e309ec3ba893f04f61dd464b837107f232846a083f911ee362c1fc86f1158e00f414c85a30bae11841f780b701ad23de40f83f90b460d8461f8d250dce144c2df8425079e07cc17b86a306be05dc0db81d886e30dc42d188f7125724ac6d28bd51a5d36965ea86fa925724ac39b48f7880636cc6d28bdb1afa30fc47b4db3987e1be26a0cd41116121c61fc88709b4b30fc3784d8b815e21c2692cd250eb135e61d883e29a4b30fc37f4d1f8806294265ac3970a4a0da264bc08d0fc61cd4601cd790ded2f5614c88c29383030c07989c104b12f4e2918c08806b00d46dc43dd87ba1ff2504ca0917a92d4e39a8b1f9a4a1bda57ec5c508a210fc62d8344932f265c2e448e984f61baa313c0230042137a239ccb5101602340988293085a20121b5c51909990a4e14c829301522c7a149c29908e60a4c3a4874d0d5a1d142d78131092e2bfc2eb8b51163e0dac09682390bf20a5c3468b4507562f4a1b5c29308e60a6409887450b5e175429b8b510bae2bfc54687570596159c4a4874b08c223a41b5447385260a6458f80a91a7d0a4e23986270e160a4c58f809d053a0922239c299163e027412481651b4635cc64b8299163e029c5a88da504c6189c11b85b515fa300c14386470c12044423980bf02312bf66d280cb04aa2cec2c78afd04712c7e5678b2516a236940988497192e16d458f467d8a12058c2644627992e16d416182070c4e16541308131092e30145a9829905962d440968245013a2c9433e4627811a189a64bc563156d2be664b86e882130424587858f04a9189e61b8ca48223044408788d704a911ce6c28da508e6045412a82590b1e08bc2ea8a8d0a6e189a1b6c1850a7e0db21b5c7490d5a1d4c1b589e4878f2be41e34d1b9b4a362a60dc5a31a350e0e1b9838297cb0a643fd40c18182306a54ac2a9152929161b18a44975711145f24ab580462ad2434c2c31a3d0d864348baa83e70d8417b416183e605826c2c51506d5301600e80210d4a081c0d14bd3875a11da5ddcb3b04a92c7e33e812d177519f658f867c962f2c6458b8aae96a304cc6024ab796a22adc5e94d1b8b5616b4598467d8baa175c29f867c97a71c0c13c8d1b0eed2cc62c68b3096a32adc40387230dba1e8c3e88299040e0b2c099812d0262125c5a885d50bae14fc33e8bd3047205a414b4b519b0a14545a84d858aea13341a48b50956f2adc5964be78b7e133426783bf17cd2ade55b8d5f84f62c7265ecd7d0ee132ee69f8744956f168c10381310532175c16584610256144c4ff8575084a) (ReplayFast.packedGroup 6 0x5b444a467b85262c6c144447188e2279a307c44d087a1a521c6c92905e20e341298b3b0cd90e461c88d5488bf250c3b34391872207bc3498993047224fc2ca8293058609841228243013a05945dc8b77146235bc1e14391872208e42ca82c3001609844364391801221ea11cc45f04720a4c37388870f260e443724583971a23ac28d873c88bf08e42e284430b863394430431d99f21cda11cc23918a208e450442f9890e0fba11cc23910160c741498d650eea08b466088070e460a4c35d8ac50ff108e611c831d04f61dd449f829305f20e462c186fa85f30e4469681ef05262b144424239863a09ec3ba860f04720a4c1dc845f127e1d3c6be885d04f61dd4307893f0e9e35f4203829305f2312c68c4527884a31ca17cc27b0eea1cdc17c887b13ce0ae415d800908c21f4c4c1806e8473149c596893f040e19ec37786a10de61be411c86f08cf724fc3d7820703de3464345867b0d261a6c11cc3ab018600f40d180d7030a060411c829712a51ebe10387370d521cb439787310756030c01e81a301ae06140c08d5b04720a5c1e245278772117c49f839119e2149c1498583958a1bfa293c1ef115d0e461498739158a1cf218ec31d07223142264c34309910e4618e8a08869733541a2431d86960c744058723052635943ba822d11be2ac4660431d8c1e09ec3ba834b0722149c2758599127e34c43d7855113120a5462a85db063a123c2c4858306760d0c422852e8f5f10bc13d877505261ebc41b86fd10bb312c37c48379a32279c4918461013a2dac41b82488f5f1cdc625873a8a4f183c13d877507721024528893f0f5e0a4c2938d690f610e46307827b0eea0d2c558885d127e0e444c286fb0a4e1bc24c2c1ef1a5a22be34d8527885e348463e439185261cb43978731196e1cea1a5c3910696202a1c8c27b0eea183c45083610722289c4c28d7d115e07bc68c8527127d22be39b872f17b61c1a417cab30cc52086181897c8b8301bc45a882083f307e42e045b1915e0362186c30d064915e62d885b316610af60048c76854f00ac4c241f991921204153811d0bb607e415e42a791921204153882f0bb612f42bc8a8c9523121c6d94a8d86b60e9a430c50306890e463728361130a2182171c31706320b8c1c84a89873a12045ec4a2786c20a524d3c407134309742ce48af807200cc457497589d6166a46fc7770772237c11682931202200246fca5110ba102235dc723152212044c28901192a20021a5c72306960d8445082950d761eda430c36111420a54430485d94a213942a88c9303ed117e4648a9107fa12044c282bb0572176c01584e108bd0a4e08182930dc60a2c146885d0ef123662d885928a0f101c1cf84c085270a2c283829305160a3445987768a0f17742e28a0519ca170c280834483eb141c0fa855c8bff0eb41e1447b8e0611343fc400380b618d430486870bea17fc06c8adf11a611ec0d68c11000600fa469c6090d0e2b7c06c8b2508f61294608885100220f142c68a26916f059448d48b3976a1d02439cb4d0f850e6e366813716b908761cd821d151121a60858b7a90bf16d4504437986f21c62149c29310be040c13d877890bf09ec434829305161dbc42f88d890d309ec4348293051622ca434c28b119121866e986f090a709cc3e2c5df0d87108443942938516040c6dd829314ba118446c42938516040c6dd828b10c2040c149452797b61a6a149cdbb0526234c46688d3119228ca17cc5dd04e2058c47c42938e72232439b41318e0a1bec37f86fd18ae1be2081c13102060a4c375827b0f261c0a149c13111760dc408182930dbe364c55b852702620ee439182f902ee1b0c02b813f0fa621140d981d301ee0922361c43d089a27ba17cc99305270dc4081827b1b262adc2938131052605dc00483b90e1622a417c8057027e03dc3e9884519ad0be6263885285272a34081c1310526040c17c86c30dfd0be608188bb0261040e08187410f8a027443d87070d520a6417c47c586e2149c2ca82c30d13098412242f996be131439d41038206149c1dc86a3016622a20e6c6c909a630d42664103956e0be428e85250f8a1a2462e850b13fe10942d18b0b03de04c414981cd0d160a2c4b685d51b860404081812b013a0b2c06c8b1903ca01d441346898a4a147462e850b13fe10942d18131039a0a2c6e1810102562f9c16541cd999609d434a81cd1b1d0be655b82f90f8a269c2d18b0b084a27fc54b8af5026207bc3458bb90a2e144414c896d0baa14cc43484cb05ce1e9c34d8b17073a26845b642f9956e1f144d382990b4604c44b685d508c214cc3448acf16be216c0f783b9132a130c3e78695131232d427382f88d1307bc34585a303de145c33d8689014e02842ea896d161604c43e7802510d20b8417383bf0d3627fc1ce83270a22132c1fd87a7119a279401b8205034921a636488dd0cc6349c269452782620a4c161852710d22be445b844f12ea09e444e87728a4f149c098829311be337a293c13105260b0c293886915f2113c635897592ea1d62293c13119be149c0548b7f1812171c51e8cdc96bf168c2ea896d191a150458bc5a3161604c424b8b771632182458b86870866248c5934a8d84f621d24f7c4c706890d261a484cc92eb1ba45e9872691bf1c7c3838bd30dc90dee1bd8c968d9310ac5ca46c38b86))) (q (q (ReplayFast.packedGroup 6 0x56c1198280922b128425380d115be248c627417f92222a5c0cf81a502fe20ac4198adf0cde03445aa42bf8f1e22d43c1842f0d6a1dfc3bd87910b462a5c5dc85170e26144c45c81cd0996244448a87a70baa078c15f4915885e0f1c551812f0ecd244609a8037094e01f40d248b98a2e0b9c0e648b59ad635c2268c4d1151e27fa318c1890c19141e6b789f689db108449844a98402082430443cd89ca1544662430d8b262bac1d983b1167a309c1b540b197ae1004318809d061a0f340588449028e2da445c850709820d1427684a90d5e21964a586a689db22b415986af09e61b7a058c0b10c610f3612e8bde861b2b545eb891117ae18c443284ed061a0e4c2008b69195a0e7c3ad86db079a12a62ef8559095227221e6c6db116a22b45728774861b100448884bf098212041e6830c9223336448a48658c620274617875b12961c82318c631185e1d6c43284490e01219620083d105c22e04390463197ae2444432880b0c621d6a432c40117e61ebc43240e981d209d2488cbd7122124a635b86af04fe1b7a488c911134e24564058d4f0f19244620082b310cb219437489cf0e0523ae42e872a91d30f3c17a89ee91bf06646d548d38412068a468c2a31aed22be11688a1854624f2439c03917dd217628f8dcc87d30fa4184483781860eac1f289e704ae24f40c08189030a045c55a8303006e2e6432c4835807a23ea111c22d1746088a40acb5703411f360538a5483e30e540f843618f9a1d1c1b08d608fa328dc37645c1916a17042ef812504e50d863c583610efa13ac2cc83610efa0ffc3c284050f06101c3c3809d0fa11f4e0c48c431032095c0f686b28fa30eac4a8892311821e3a1b0c3610f0a1c3443b8bdb1b350d86187878b1b721e0c1b08787013a35ec48843618f160d843e8878507fa30323e8c7d10f06027448947cd9b222a4c3ca87cd1b221ea23e8c78b08060d8440f87850e1a2284528877d17b61e223e0c2090402219a389c5a50e251ebe13881f50bb9082e09b820a8f330e842c4479388d20f9a3a6c0af02091c5602f848519a20882157c95f036a0aba379c27d0e811aee1b880030fc91a4e2b388fc8d170fe4184466587f20f3a30ac1e90c9d14be19d83430a5d16ce2e985d903c630022d8c34f063513261468b5888f302bc5234417883a0f5a1eac4c9091d045608a8a3a87370d3c266439186e633342a442f98e0e0be46ac8003071b2a6437b42f98e4624fc30a4293890e365417c423992863042105c38513a22fe2101cc1707a905ce0b985dc83f3218c39a419b87ca0f9c20b847882e714cc49a410382e63192001c1030006066c3bc827b03571f04407419b8006040c38281030006205400181030e85062e4b085c519c6170a001c13100061b9c0cd88870f262b1c14981030dd61bbc35086f30dfe1bec5a7838c825b110c56540b99076011c03740038262066c1618003017204dc0c581f9025902e609880030206066c14982c307222d3c1658b5116ba080c0c581f9017209e43a687490eaa06ac1168ba304aa094c0538605041625320fcc44f03f1062e149813304f237543a941338e8a33e43b6412d9b9e1dba001c13103360a4c45d8003025a04cc09b82c90ede36d43cd87c30d9a08b439c8c9f04aa094c06580bb0d16109422183c307920d141d684f51b0a0bc4433818b1055000e1c88239033622ec1cd8b4105260b2c5ae8b5102062d3c2ca82c30d12027459281ab00050e6e0cd813111760e441498b4f0b6a1dbc3cd87c30d9a08b412982cb16a207845cb85b0871b08b45d1825305962d440f081ab0c0a0a5c105c15315e6266c2d98b448263040c0cd82930cca0e6c0968133026e0b2456386ef0d421bcc1c686e9041602a467c8a39044a063c35d8130871b1a8437787990b861bfc285838d013a27aa1cdc26303361a4c1cd87af01730a4c165820316a202e21cdc6650f26066a105c6ef0de61ba451d8225015228e444a8da70e29000e105820305262d3c081839b10e6034c05f80c300051ebe0cd86650e631b9c44386fe8d27199411c859507720b0c05986888ccb199409b86931a5d1aee637838c8d2722ec0cd468b8d9a1e6c468838c8ccb1a2c14982cb07222d4410186648cf7003c01f466584c6066c45d80b996ba0a4c1dc8873017202a451d89551472225433280bf0176054c0078834817321cc1498b5d0b6a1d243aa82870c8a191c30480bf0172095433d89148d17066c45d823704c616d411c859505260b0c35d888703de0a1c3238689013a1a4c4c388850d162d441658915040602fc30446bb8722066c45d823704c616d414982cb0526080c10587390d521cb439882870c8a191c30480bf04aa2454118867b845e2f2a1c8c19b058b171422185830b8507fe474870283370e4437986ef05261b9458d8bb90cf608c4117819b025a0b2440e8cfe83372c6c16581ff129a066a0d5cae3045a094c0f08ba300b618ac2fa8605127a2b7c4698867035613f4162439187221aec3918777045a1e8c3e883b90cf6029c01880d902560b2406e8425166e0f223a7cbc3062d16c65d1805b0c5617d4302822d04aa02ec129829703220b142bc85350b260eb455242c58cb6094c49e8297032216c416246bb84721654161826114c90e362ba8949099a29841c64391872208dc328827f0f461f4411280a90cf6) (ReplayFast.packedGroup 6 0x19b42f54013802610c45144217833620043b885a900fe056c1ba80510fe6085c40182a311aa2afc4b685d5016e1fa4230853307420b344ec8585063e161a1d0c47905ae16142c38143063f0e9418f832307d9085e1ba80510fe6056c369821706860e841a3847984361cea1a3c2d712be15542c28587068e17821d0c6d3059a0adc15a80b90e75085e1ba871d0ee224245d1822d00fe056c3e3879d0da60d142a7821705160b34456893d04aa094c2c3807103020df41d0860d129a1ec40188318842f01fc500834480ff01fc10b87fc868f118423c407f8e761bf403f8563068e0cf40ad83750092123416682b5107512360ad833d0dfa158c024850500fe12342f0450583ea2af40eb448d8a0a1c7402887f30336200437e807f0ac60d1c3b889091746056c3ce86d30da21184246882505ae242c0958165094612942148ae114ed1416028833b0dfa01fc2b183470ee22e8c19e87e90186186c09582d7157a1784230848f13ce01a402f87dd044202bc229890c868f0acc3d7407f868e01443f9819b10021c743e3879d0da2200c10b87fd197a004e2d18ba312120a8c46a899d12da175405d818108ca14dc5fd882b07061f0409a8aa1006e004c03f44ab94921d3223cc37d0b0226b425242178e761bf40ad821b0cda242a0adc19b042e1bf43e388010a1612ac2df879d0b520b0c11b847902b61f72255c0510fe610bc3ee84790df9085e0cd88010a1601443f9871d058608dc3e3879d0da2085c27a85050a0212ac21884290bce0cdc32086970a1e200c14085a3085210c45d18909054625b42ea8499143e151a287c71d0f8e1e7436986d113d21dc45d1890910ce01c445685dc8957142c2df89ff0efe27cc4014217868a066c40080510fe6085c21787dd0dfa14bc0578d7485c7039444642178a16066c40085bf13fe16a43bf88030ee209cc21085de833717142e18ce50dfa110c1a2851f0e75014602888010f5a1cea028c6fd03360b8c3f480c311aa1dc402887fd09561b4c0a382d7109e21020cdc80300a21ff4644819b0ee2200c02887fd05c61fa425586d310620b5c10f85c08337200c17187e90186125c38e82c30f8e1b446ea829f0542085c0cd803d0c32035a10bc0510ffa0b8c3f484ab01861c7401b80d70dfa04ac42182168337182455a86870335085e02887fd05c61fa425586d3028e0b5c2bf8217108210f42268715068912ae24b871d0516030c16187c70f3a1b4c368893d04b2204411681850ee20acc3eb880300e211d430486b30c3a04ec06b42e380a21ff41ba86d3127e0b8c4ed88030a1e25b42ea84610a6612ac16787d7107227c4318c4250a1627fa287c28b0957212c171c77105c60a2c151893085c71dc411683d900a21ff424b871d0f8e1b4c368850f100612ac18587b115ae00f43ee8ba31212094c46488ad00e218c4171450f8ee224fc1ec805106ea096c3ff84970e3a1e743688ba3121226744b685d503021bf40a38d410fba015c21289ff09ee151c3478697052e19e4593405180a2030c3f4850f0516232440182a31979143e37e805101861fa46a087dd0e3a125c0a38961127e2c842878d4b116e082401b81a514d2036245bc7c70f3a1b441448569045a18143b8836d13b6200a287c0bb0e3a0b0c3e386d10196033c2878b350c31143e3ee837504b61ffc38e87c70f3a1b44104807b150615d4287873b16ea015c21283c90bfe2cdc415405192c21c7424b82c30f8e1e7436889830c36014449e8259030a1acc30c80d504122eba30dc71d0f3a1b4406980d7013a00f401b800d12a6351445b40519306258437e871d092e0b0c3e3879d0da201443ee861b03d218641048037145a069230dc257045a32f2028c9e7130a095c117899500a2080409d8b711676186a4c2c1e9030226524c1c9610dfa1c7424b82c30f8e1e7436887e91a821f744c2898704ae07a44c180d301ae352c01b80a11039265630c8209006e01ec06a85750ae60a5c28785d1173d261e24b82c30f8e1e74368824b045a1dc44ed880305521acc0d180d700f218624c2c49705861f1c3ce86d104aa09640c286b301ae260e30c820900f630aa086c0bf01a621a4086881092c32e8c65e48b781861c743e3879d0da2207412b859116760f94302824912a6080445b495386062ad432c81851875212e39d86d3109524fe2d1877f126323244014915880a295a255ca890956285245cc1e10c1922d6202859c8f5b1eb42e285c3087633a23c4c9ff0baa1c4c2898d988eff16a42d187710566200a339c21705a50dd61ba82428cdf1e24001884d0fb90716412806f008e07142f5466d82ee265215fc2a3045a168c4ce818111aa2e8c13585d5017613f40d78a730c6a18bc21b805b0d1e08242a34233900209f465e417f855e040202ac0550f1e22d43c1817f0ec2077e2d48a1a82ff1e3c45a8783085e01546b5877f0ef6098c50d815b8b1a16942d383c105da2a1c14040558f1e22d43c1842f0d6a1dfc3bd8055177216e454b88b880ab1e3c289878f0a22056c28c805482b722d45dc878280ab0afc2e58d6b116a1e0c3c786b50efe1dec2178a97039a132c488805502b608440d2817f071e2b343358adf0c0603445ad417f894e04bc48a415b8c7218f43018673025e2d5202ac42f12222a5c02a817f03be07840d08915071e19bc33688330c86)) (q (ReplayFast.packedGroup 6 0x28cc015802707421abc0b28895013a0f5c1708bc885c7019402e814f03961b2c04d83f7001228cc1e582e30d4510d66928104882f08842058009109a1a8a205c40b0012059435180af1851102e0048a3303961b2c1e5c02b004e0e86212894309450b9601e891b11f622e40d042e3815e0f2a110c0090136165409586a30442033c17186af05ca104405783a108820f2e692874c8743165409580090d46026c20883110d4e1a54426816511f60d5626186d2862302bc22984aa85cb002411080cf017628cc097813503961b2c04d86b90d820fdc4c086a705ca2ee40b4881d051225340f181a285cb1ae436081a117722962171c22101962192110c00914661a8c09b812f026a04ac0e586cb01361654032802b0d721b0400d802704aa095c14581e90c12016c323862b04421af420882e30d5e0e84068889511be0c4437188d507e611846a488db09220f2c2098101008a0a1464c854110ce0dfc21882e50a320d52188c6c100360c421d0c0091466095412b82210b2a072c14581e90136104417186af0d961a8c09b812f026a04ac032802b0d82006c01380d5013a0fcc6a483118b96218c327827d0dbd0b8e36583b90d7a002451986a3025e04d409580650056009c65986a703121b4c3068a5f07e61b5c44f8d4884431b040048a33026a006c09781e90c12191c14586a3026e1adc09581cb0d96026c18783f713020b8c36f822105061b0400d86030bf602a406a889502de19ea110c00911aa1a7c2ee82d700ce01742e184350af60882171c1350d8204bc00d81e90c0a1ae42178a970d4e060440e82971509072e004809b14661654360801b07b2030c207840b07720c440e5809d021a034c3518135026e32cc3578863044a33e436f825704fa18520e5c0091466165404d83d9081e0c4434f830f0816030c033806500ba1ae43608417102e0f8c230846b0bfa035c0958135026e126c35b86a310c61b7c35383a10d5e1bf411682490da225dc17189e90d2a070c0e58a348dfb030c49e825703d2062455a45fd801228cc061859501360f64207840b082e0f8c23585fd127a096435386b90d82359a2fec0091466030c2ca809b07b2103c205841707c611841888a5d0d3d105e0048a330622164449e841708c20a2c00485df0d3d105e2c8893d0186095c0f483b10766002451983110d3e0c3c1ec83e7082e06240c6862d0bfa293444d80d50cf3005400b84d28bfb1ae400d8869182a00342fe462d826a314a30ec4cf0032133220bc1e905160c3c04d800914661ae436086d30606197432d862d082e154436b861d0322054c57684ce8c3b196c32e81e90d721b0400d8c7f030217d42fb80311829105e03285e31312123c190841686230c3c061846906821e4c1f182a9055616442c6825714e2136455a8c7f0d4d026e33c861d01361bf404e80091246099e65986a2813702740048a330d82006c3578225112a0c442e58ca10d96030c0868cf904ae035406981e902a601cc00781370c9e293413383b301350c4630e800914661b8c18886fc8cf319e437ecca10d951a660528bcc8cf30024519861d0d321abc188869f07b2017403380650cf221e467c828b0dfa123c2ef46fd80ce019402e800917fe1b7c13e897719961a8a188ccf90186089412b81e90d72006c23487930556216425083e3026a16341d88a7109b20e0c55a831111b91a6602e806700ca19e443c80090186187451986b900361a64371846910520d043c982ab055212841f18977051616442c683b104e61a8c1e9825714e2107c22984d90d2a13d41c1469980ba019c032867910f2002406183d90c3a1a6436f86a307a6114c2208695091e1b462618051049205943538c4303120a2c12b819f09ba33442c786d70ace16fa34ccbff0b86171422886950a3e1aaa33cc0090c3a28cc00489e708d21a7c49180a9000602840538a5b0d72006c339c22f045a20cc32282808c3b00245198ca10d9619cc04e842507a62604217861c8ce71094033806500ba0024061810d0cde035406986a310f201cc24d83e3102216441d9825703d20f4c65986af112a003c0a98a4c8cdf279c06189168cdb02fc09780d28c3b171436f4435993e171465584430d2908ce2288694833700ac013893d0d960fd451283ed086a1b8a028c0510eae066c119461b8716179e10485748b832e8c55089090c1a297a2c0c51312ca275a2bfc285020619122b9c1030cc5152e5fd85b30add0426608810b021114be16c82d504321f5a287c5050286257c3eb86728a0b0b5416c821f0fad12364568d0c8917149428e8c5c88f3257c15781b501de075a1d0cb47044a31fc06a8257014a027c40e434784360d1a1bac5c506db33942e1843f10c1014602886fd0cde19b439d431f8b4e10a42df421785520db20adc5af10d501fe2a3869908ca11b41c186610862129c09a85f880a31bf46be807f00a21fcc0cd88010e3a1f1c3ce86d30da21dc45d18909042e1ff439d80131006056c18f82d703fa20941ba84f507422ab43f443a1818631fc2fc86990a962b042b98ab512de29da1bac345157a122c2f0431f82b61b443ce87c70e3a01443f9819b10021dc410b87fd0026200c5d1807f0da604ac4af831f0fd2030c30d431f8ab231d42ef415b8da21e743e3871d00a21fcc0cd88010ee2085c3fe801310061cec0ad86d3115a) (ReplayFast.packedGroup 6 0x51c1208c4d020a073c0bc440b8d96030c01e86ab07db0cf400480d701aa04ac04e86a3039624321e5c2b30bb905ee0048029054e026c36d8a570d5e00f419d806700ca0174015817b155221e440f859d0d96123c06180d5013a1a8c2ef82b3059a0b3c075890b13610a9e04d86db14ae1abc01e806700ca0174004819b0d96030c554887901aa02741538baa805307c436b833b01361b6c033806500ba00a41e586d309d21af420583ed0b3a096c3578aa90a4221e2205c09b0db60f2c36984e90d7a00242cb83ed12822f7c365898105ce2aa41d583c5107e1aba1f6c0090dc6019435c86c1003628cc24889790d96030c23483410556170c36f89c718fe328a1e5c8e10dc50e562e186de8053019c0f8833d0abe00ac01484e300a21b8c47086d683e3026c36d806700ca01741e5839510f20fb40f886bd0d4e0cb402843ed81361b6c02e806700ca0e5443c83cb0dc60dc435b86a717e6139452886bd07f200f436580c307da162c1ac835719ce0f5a1cac09b07961b8c1b886b70d4e1b6c015802508161b4c2728a6f04b61abc5548b810d7a0b841ca83288817102c35780a910c9102e1e5809b0db61b8c1b884d703e21af435b825b0d4e062419d80650056009c49c86cb1282348a0f8c33d09d607c21e5c3cb08161af4353802b01361b6c14a8051001220d4351816510f6086c485440b81361b6c27583950b160fb610d86aa8797026c36d800910ee0f2c35e8c2f07410f2e015809b0db60a5402886a7001221dc19683a180062602196c09b0db600ac40f8bdb0d950af604d86db00560094275832c854f051c35142338c1e1a8a0cdc09b054e1b6a09dc28b16b1036e21f82328137026c09d80db057a0b0c45d892881b70024351813b0d5e089404d86b700ba019c03280db10f222ec36f819b0b2a051c145837784be0b5206dc13b01b60ee405a42e3885617fa06dc13b0d5e02a444a809b0d6e051c1718263044a125c2ca805d0d72006c1bb899f01fe036c29886a704be1d8c66382d5018602fc34282b3164e224a1bbc6b7028e1b7c22780ff01b614c420b435580fa0c6a171c0090d4604ec357809b001221d413e88bb0dbd04ee2ca813b05c6002435182c3001232cc34442e385c61ada086c0d5021a1f4a171c009013601740338065027621e415e8c3f0892051c659874d0802349215ec0090d4508e615987c5111904ee001809b04721b2c35b80090d46051c09d809d05c60d5413185cb00ba22ec12486df057a11844498165001205e442183a1099d0af611c82bc86ab002425588748277002404d82390d9600ac013813b174a1a7a09dc6b700121a8c04d8239092e1ae43608c1b06aa22ec14586df12da2ef404d86cb0056009c23083ed07f61af424b86c10d72306c2ea801b164e1a0c343868d0c3e0ddc09d860901b207ac0198d5c86ef026c365802b004e11841f683fb0d7a00e406c807b15910d5604d80090d4608e4365802b004e22ec36f83f301360024351814704721b2c23083550d7a0fec353837700a2238436b88430d550dde013889886ab026c4b680090d46051c16b81fd0d4e00f45df890485c71b2c004869f09020af211cc0090472000c43b423987560f641dc809b0b2a002435181470186279c1f2846105c622ec36f84bb097a1034191830f0472279c20a84610d7a2e2c36b80c30756002421983550d3e12f41be85130ada14cc4c485e100a20a2c1bb43558dae019c01580290d721b042e585a306aa03cc1e586d30606138c32c855f09ea199a1e5c4dd0496164a1aac6b90d8214dc29d882e8623191c1404239846e248c0538a97058608e2171c09b00121a8c30782e318920d52171c2370586109454b8923014e08e635386b9003619cc41b4221833e01d40d041cb8882114c34a409b801228cc033806500ba00ac01381cb0d9608842c88225045a1abc4bb83cb0d3e026c056887907e6121c351884d047227a4205850902560c4434a423980ca01740338221044a1abc0048a330b22026c056887910ee04dc17140ad8786254411c409b844200240e586cb013602b41fb89810d72006c118822f014e20cc3228003044a08b414040ad84420894118822f0136165435c801b08220ee433c85f101590f2e032805d00ce088411286af046208bc2c8858f03961b2c004809b14660f2c66785d7055609343168a4d08be029c00b88790d462f24426445f80ce019402e80d50066004435e83c507ee21e21e5c1cb0795105e35c801b0afd08e646086de844300245198239130208840e586cb0056009c20b845f0dbd105e0048a330442072c46084168957056c2308978882f128c1e5c46105790e8628986d68473072c365809b07ee1af4110800914660f2c1d082390dae148c35543a183961b2c0048a330056009c1d085c887970f2c1108417001228cc35786df0d46072c365809b07ee1af4033806500ba24a413e897710f612ac2bd85fb04721b5c29285fd0d2908e60158027047117ee35e86cb001228cc01580270a3a08e436b457b801228cc0e586cb01360fdc35e806500ba019c4bb84ab0bf616f42fe857b0d7a07f410d897b0dad17f6032805d00ce25dc42d8461090e224c66545fb8956128c48f84610dae216c10d857b921607540dd8694895710942208453123e1a5436b851d0376086c0ea43cb844200240e586cb082e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20920bcc0091195036e004826e8163002444840ad8012231204dc0091159021e00488a281070024422406f8012197a033c00910810196004882280bb00243eb402b801201ba014cbb905c62a5c41540278a261f7a012c46d161e128a005c0090015006e2aa82b50bc100262bf8009004a006c34d84e500121a740c4809b00520dc443b80250afe006c34d8405004e21fc12d85a109d6272c4424027844a002434e8189004a009c5fb88cc805300942bf800900361a6c01388cd0d3a030c2728189005221dc48a895b10fd00a6004801b0d3600942bf869f09ca009c041806500520f5452e40298012006c34d80250afe30bc442808314662b1434e401b8012009401388cd0d3a020c51980290136019400d85cb09262f6c41482a70eea1a5435181cb10b5006e004801b110a009401388cd0d3a15fc015869f17b60a5200dc0250012009c46680831466026c1c280671326017443b801b0d3e144c043828b056637543ba408793ba177200dc009010628cc0338993004a1a7401388cd0d721b0400d85a308d2144c2df85d301860d0421484310a6e14fc63f82ab10cd019e0048025004e233434e8bdb054e036c2e240278afe00ac01383f907e1017601282c30012020c519857f0056207c0bc88cc804b002434e80ad119a0094004805d00ce019443c857f00520bec043869b155221fc0588885026315345368834816300240418a3305ce251a043c57f07fe02c2012c009015a233402e806700ca21e400188770d3a020c2bf80290056009412d887f05f62aa434d83ff010e0caa056c00900ba019c0328879000621dc34e857f015a096c4d2887e815b002402e806700ca21e434e8009010628cc4d2887f0756091404e80ac8163020c2bf802900ba00ac01285a1010f0c9c27583a8810715fc033806500ba002404183fd0806101c46688790d360eac196869d05ce2aa41e2883f10fd020e2bf806700ca017401580090d3a04c4043888501061a6c05888cd103e0bd443c825b155221fa058c009005615fc043888501061a6c34e8bdb0aae0cb42ad4087801215fc098869d010e1a6c01e802900ce019402e802b05ee295c43f8aa910f2207c46680c301aa02741e884490d45021e2bf80090d3a00a401580b10d3e23841ca84e5010d02c6004857f004a04c434e809b0056066c52b88cd10fe02c4061832b12b606241ca413180121a742bf802b004a08cc34d8267110a04c41ca84e50655099e1ce82bc8263002443b869d00ce019402e813113262f5c00188788263081c004809b06e21a7c47e8c3304f6059443f8775049204c41334233801221dc2c7830f005201741d3809b06e21a7c0cd88cd17b60a9c34a847f046612da2c7c009013621dc1b8869f033623342bf8bdb098915fe04d86da89af135c33e41f589ae07d21eac4d707a9014668980508af7135c3d743cd879a01422afc4d71ba515764e080508ab7307c02845579a3e01422a9c92f00a1154647a80508a9b29bc028453193aa0142295cba700a11486467805089e323c402844ef89ae2fb2274c8ed00a107de0fb805089cf227c02844e597e6014214ac29500a1138e479805089c3277c02844c594a20142261c89900a1064e0c98050860f0c1c02844ab8aa60142243c55b00a1117e2ab8050887f15340284417898a0142205c4d709dd0fb627080508743135c278439589d201421c9c4e700a10d7e26b855c865f138c028430b8aa20142153c4c300a107c626b830a839f13940284029854e00240e7809b0db6100c4c080030d6e0ff436583ab03e21af4014836706c60b9c1e2809d0d46051c082432d8012260400186b701361b6c12d86a715521aba153c009054e21dc1d0802906530d7c1b183ce854f0a9c35342f58136250436d42a780ca0cec0e7802906b60d8c25b81f10d7a0a9c650849483e3073c014835b06be026c36d802b004a101c19341cf80520d6c1af833d0676026c36d806700ca00ac0128009039e1af4193832907fe13ac274848f0d4e1b5c028855d0312272c0f841cf80520d8c2e282f482f3002443b81cf007a05e217ac32d01361b6c02e806700ca0bd443c802906c60d7c33286cb018614ac353803d07d90cb604d86db00ba019c03282f510f200a41b1835f0cca1b2c0048a33067a00ac29286a7065a070c36982950dc60d04414828b04e225da17ac9e30051073e04d82f8805300a4353417b8152244a014c009005221dc0e7817a83e3176c34f41cf81361b6c033806500ba00ac012800310f20bd4202832706b20f3a0bdc09b0db60024014887700ce019402e802b004e1af4001803d10f2073c1f8817b0d9609740bc8bdf0d9d073e02e806700ca000c43c809b0db6002420183f9146605e4365417b80ba019c0328009005221dc00188790d7a00f4015802707e21b2c06181790d9e035c0958267175505e60618c18805305e435e809b0db600a40f8833d0676019c032805d0056009c0bd887917e6245420283f10aba02c4648417b82f21af404d86db004a05ec0e784070726295c1978d9f0d5d073e19e81f1005205e435e817b01361b6c19d8067134a1abc12d859b09d21574648417b81361b6c015802707fe0fc20bcc09b0db607c436b802b001205e440f898116520e520bcc17b061e026c36d80090d96102c4c0840905ce2aa41d583c50d5e027412d86a3089a) (ReplayFast.packedGroup 6 0xc8c40e464f8646193a30cc323173518261918aa68bdb0c8c2f6460586461862144c3230511180e1918b828bf30c8c43345f586462aba19bc323066d17ce19185f28a4f0c8c33344d7864619a2244c3230bf1108e191860886cf0c8c302405b8646016a1adc3230c050d4e1918a58864b0c8c3314313864617d2134c323153d077e1918a66829f0c8c552410d8646253207dc32310a103e605487e081ef0e5c25a40f1849e137a076ca0d1086011c02e40898646109439686a9078a13341d7850b06a6171c0e6874080830c8c061810c80530c8c217894f0e26145c014402d837a000c43b81ef0ec205dc1dc80f1011200b43c785a9143621dc0bb8089008203b407d81ef098e0d141b3835b020213b425e40ed889a131c56840b18772149c02b408980821c3407c8089132e0152044c0f70e1a21dc0f7876102ee04fc0a2802b0366074c058806f082e177433f8790808321dc0bb83130f0a010407c80ed011211f4211408981da03dc07c8423023e053c044826880830c4c078887703de1d840bb83b9008200b40ef878e805b07bc016832480831c3443b81ef087a0c94020856306c2015c3c640418f0a11f421e8343067621dc0bb841709ae108c2948040864b16d4525431390ee07bc3b0870d045a030c5ee841681e321dc0f7876102ee054404e850b01e21e142448413064a358c19183ab0ef61ad42d485110a320f1417883128913142c43b817701f503c6285887702ee19943c580f101f7105c26b84c7125a0d12078c87702ee105c26b81d503b2020c07880fb0912108a332c50b0cca144c3c746658cca21da2a8c323045a0eac49185930cde1542332c177005a1722192c0fb02c607620dec0030e55052e1cf814902fd046e18383fb0649039e21c84bb00160f4c30a8423015e046c073814b005606f44f4465f872e111425b461f860e26fa30ac4bb011612da307c25b07fa16722fecc5b0bf915de2bb8cec86470c8c15e416182c20cba2fec5c50b3f339421d83448af3111c2e245598056019c25585888a972bc42a545518b5215e2260c2c3178112fe04d889286970acc1a54497888e2caa208c4970821053e24b814e88bb125c22e445b892e116a22cc49708b1103e24b840e8813125c20443a5892e0e92248c4970921123e24b848e82ff12fc0bf44bd897a05fa25dc4bb02fd12de25b817e896b13040bf4149829205fa09fc13f02fd05060a0817e88fb11f40bf443d887a05fa21dc43b02fd10e621c817e895f12bc0bf43f587ea05fa1fdc3fb02fd12b6256817e896712cc0bf44b1896a05fa1ccc39902fd0e8e1d1817e891712c40bf439f873e05fa1cec39d02fd120e241817e890b12140bf447f88fe05fa240c48102fd0e5e1cb817e888b11140bf444d889a05fa225c44b02fd1126224817e828b05140bf444f889e05fa223c44702fd0ff61fe817e8807100c0bf4147828e05fa200c40102fd021e04384079912099a1dfc05d04e10dce203817e86df00f418c43698e7e1cf439a8c2f0e5d0c8e1b7837309b50c86272868b0b3109963c085b513e9071e2ea85d3055227920bfc73904ca1d546d082650eaa05fc05786fa83630acc2bd417f8e7215440d88615036205fc3fa81c70fee1f6c38d87c30f361b342d48b2104c6144c67d8b7d0b7e109402b812b124e02841df81cc84cb17f437d417f836234c43b7817f0fee071c30a417f9a621dbc0bf87db00061e1c37d856303621c6c3e1879b0d9a0c84095826703ba0c8c3fd8d4b04ca1c6c3e1879b01b200dc53342658b52145c0508b03052e073434783bf077a1c4c2a3859304ca1752191c00309e21e1a190c7db1a621dbc39c80030f0e086c38d87c30f360c843fd82d70516026c038822d0ce10c860d88d310ede16a40bf871b0f861e6c3668057084a0a8c4ff896d133a242428c878908320afa0bfc73902fe1fdc2a881c70c1d05fe38d817f0ff634c433f876e82ff1f6c00187870e36165439c821b0df6167c0c4884309be1374133848b05fa14cc00d876f08c208b44f382570fce02dc68283f10ab205fc1a2841106460c8429289f906d1060e17183c90e260b9c014866703061964340448b8e720cb424582ae8c1f183c3aa461584fa1d52307c27d036117f60d88d2f13f90d2e644834b10a517ee1168d348b3f0a2c1598901045a1dba2adc3950b3d0d2e133808682ff15642aa834a82f305e40cd81c901c605fa0e3c55b0fb6000c3c3825b1aad057612d82c7056627a416985dd02ba071c47c424199860902281c5030b8506c639c81b10eaa268c39c85fd0bf61fe40d88755146622a401680b28bfb17143fc45fb86ea1fe20afc15f0015163e20e857f8616176a2adc73912561bea2abc4d704e114be1fb84c2836306c439c442d860e30320d8c52f0ff206c428f842c8aa334cc37d452f8e361f6c05487f90a5e143e5bf850e8a5f05bc38d450f914a2512282c4610a4113a604d85de89c70e243064493851633e20d8c1b10b89123611b8d0b18d111e617e830713221faa1eac25b01690eee0db81ef1b110026004852e8753002428743a7801214121a3c00909190cb60048478865700241a341c5801207120bfc00902fd0abe00482ae8173002405c432780121f3a17ac009114d0af60048550852b00244c6426f801213a2133c00912bd08ce00484e2839700241dd419b8012)) (q (ReplayFast.packedGroup 6 0x19e43408661003200ba198c6a10dde20a4234829905560aa406183e30b2216341d983b104ae29c40c0803506620e1c369831b034a0064419864502de0a02198c6ef006a1a841ad86630c720cc42d8c38518da16c45fd433184220cc2369c4691a9908161028b668d9f098c02b457381a615cc06a42b1901e0c3c20182b080e701cc32746bf84fa36f22b4c2bd0f7200f40c488351872066410082070ad21afc00c8c83063515a606a80d7002a06243d28ce10446310c08585688d7f1e94100810d02a21a7a0b6c16d014a2252359c0c3017e2224189469b96762eec12980bb103515a63d286e106ce193c2b446678e262df42668bb905da1a02233cb470cc50cd60b88a9c866733bc00540bd977202f40cf816919c220cc199819906260cd41d68adf084e03341e08b4b04b10cd630c85751b8e15ba05ec3330402067457080bd15be2dcc336868e817b033406880bd04ae096425181170cdd0cce0cc8bb9168e18d40d18169040204345cc8366833300dc469419783022ee41a98467066a0ccc570850d032e06642b78b4701aa02845b74467830a060434d86630bee04bc33384a315c6119c340469b875e02845998adf0cda17d231acb47034a068410082090302043462286628a5b110c69e448b851626ea22dc40307a50d561ce8972865b0fd41e942cb815e1aca158c4470d7d084e4c78a9083bb12041fe83ea805f082401781a4835f001c569410f8136178204bc46106fa12da031c13d05620b5a013c28b09cd006e09b828b0595001e0038734802717142e18ce50a5a0d0c22d40078026142c3678007163e1dac11680130a16009c38b827b0cfe1e0c3f2898b00360cac37b4007963e1dac003828b05461f9400984e7004d001e0098513163e1dac37b822d0f2e004c13d878304a616a428587df04361464288871712120604003826b034e06bc0eb863500920cdc209869a800f2c7c3b5822d0f2e1b14009827b0f06094c3ef850b0b52086c0ee8717030224241c987ab0a2209540878097006a001c34b85470baa1f94185858706fa24f41b7831b060a0bac031400780b6001c0b882eb06aa06920eec58509c214cc2ea87e4808b05040a4819b01360b4a009c0450fc2004c245878280272c7c3b580130b8609ec3f14045963e1dac19687e3008a2eca00dc21b05ae1abc00d41b38516026c48083a30616161a022c717065a1f8c58f876b0b5201144248056808b004c02287df065a1f8c58f876b0b521bdc133814703ba2e8c2df831f086206cc3f282b5065506ce38b86c50f2e19fc46a806d133a19840c086d6808b1c5c58f876b065a1f8c2d486f70b7e109400989090426015c0a3831f08622e8c37b814704ce1b4c3628797008a2c1c2fc86df03aa06cc4c046df82ca2b82109c21304ce015a36dc16519d51b4e58881da8aef345c0eb432d8b86004e1968c030f06004c3f0848b84b629ea009c6f7163e1dac5d1848b0fbe2c7c3b585a90b7e1094601878300261b143cb871700ae099c0a3831f086213c440c882d0a6a1a3a009c48b0fbe300c3c18b1f0ed61b143cb87e50dee0a8c4ff8c8b084a1c5c02b8013028d0d7e1af85da8917122c2098563163e1dac2d486c50f2e1c5c2bb827b0f061b4c3f2867f133a06140c086f711aa01b42df8ad9084a1b5c3308431028e015a36bc22d09fa23742c984cf1762006404c85ee8da72c7c3b5827b0f0616a437b85bf084a101c02b45778fc202045d9438d85160ac402e85d5074614cc10e432d871a1f8a157c43b0b890876041858681db05040a4802a81170e8c0bf40818e2e03b40c48081044a022c10e83ff17ee1f6210ec71701021eac0b780ed106a1c5a045c0ed01021c5c45e87ab03e2022a076c0ed04c602046eb8c7a81db1dac39a86f7043603b4421832d055e039424540ed8ed602042bb8735054e1c5c37b81cf046e01741678047043a03b45c7841f137a03f2186c14705ad06e60dc830c8aef15342bb828b0e6a086c16945778e2e26ec040c5770ed61c5c3a8825b0a9a020433f87e48aef1b4c27587ab0e2e1d4412d83a7048a0274095890e810302042bb86d3924a1d422bbcdd718f6021c37b4081839e13ac38b87ab03e2020412d85970ea2022e5ed8cb914421f62040c73509d61eac38b81cf04360b6416982b301360ad45ed808b01021f644d4883b0aee122e292851d171d006e10d81410056155400d847f091626a42c38525171d1b4624085de8d9f170c3f146cd98f20e3439a46cb80120b4c0a4805c8d830dcc1fe83088cef050c33b455983ba00aa1aec2a719510bee210849082370e741c983fb060e156408d84b506ba0bea2acc1490282156235ec445087232a235cc8090d6f221c3a146b388920f4a357c149043e0b5a046c2610e1a165404646ab85e61a9e32b83248d472cbc01f469b854e2e3a235c4030b310f9617f838518420f941f38033076611ac41983128ae701cc3024323864615ca0c1c323030501fe191807e857f0c8c15f40138646004a254c32309511a561918aec8d1f0c8c3e0430d86460c32346c3230fa5088e19182228b670c8c2d9468b86462b320e6c32303991a06191882a806b0c8c01a467d8646306a33dc323104d15a61918568832b0c8c0ca467986463002338c32318dd19be19186b2841b0c8c10646698646309a333c323157519961918c868cc7) (ReplayFast.packedGroup 6 0x57439b873f00361cf406d872b06e21d0c1b48bdb0641036e06d872700361cf439f825b0386225c39741c382ba006c39e873f01b61c9c12d83df0a99036e0ae873701861c1c06d873f003630bc39e40db82ba0c2439783b70e6e1cfc00d873d0e5a00f45ed8321039e0a9c3a183710e561b9c68780d510520d040be80a5013e1dd4155832f0cc612ac20b80710386036a0aec73f0036326c39e401b80361cac39f815d04b61c9c38381f9185a1d020aec15d081e1cbc6c0873e82bb103c397873f02ba22d439a415d8e6e07e43a08707081e1cbc00d872b076e1cfc2c0872708d60e541db873f0186223c3a1815d17ba08b4394446b8b361cfa207c70708d60c3c6ad840e88d700f449083b6881f006c395873f081e096c39a89330dcd103e39383b703f21d0435489cd07a3144c6388b7d18c62b8418f86688763144c4bd401b876e0dc43a187070036081c105401b8e0e081c39f80030e6a0dc43a183b703f21d042b1872f09ca09ec3ba801b0af50c860e7832103ed07e60fc81bd069f0ec439a41f98dce07e43938707069e1cbc1e8809d015e2fa439a43d18e7e07e45278726869f1cfc0fc872704b636041db859b09d60e5439e818913960d3c3a141f98dce273463481f8876f1cfc1db84030e6a0ff439b83d1081e1c1c1c6872f007a356c554872704b611aa28dcaa90e5d103e39f83b708061cd41b9872f07fa312439b43b78e7e167439f83d10e0e096c393816f081e1d0463483b6881f146c207859d0e7d146e383873f06e61cbc20187351ab60ff439b840f07a200f4554846b8e4e0eac1e2809d0dce051c16c824183fa0902207c73f07a2096c3938707185a103a1abc14708920f3c5bc83570969103e39f873d081e1cdc1fe85990e7e1c1c0e784eb03e21cbc39f873707a2211c39f825b103e1c9c5548734881f1c1c39e873f07a2103c393825b0a9a0f8439f85a117b60dcc397440f8e7a1cfc1f0840f155211ac39a440f939a31a41b443e18e7e073c2758bdb0e5d0f4639f872b037a0dc439a87430e0e100c2cc83d10e7a0da40e784eb03e207741efcbdb0e6d0f461ef872b11620f7c3a0873f037a1cd420186e7109a1124057816507a20b8467543df837a0ede2bc8734869f171467285c3088632c428085dd0bb604a41a743b190c61b9a1c6c3730aa50dfe04c80c3076d0d3e20e848e86670e7c01541c7889e1712099c133005e051c199839d097a11840e380070756168c1a785d6866704cc017814707b216540e38007081a279c23084ba838f04cc01781470b2a071c199825f07510cce3b5874509821ca2198c3df01fd071e2d1822d04fa20f43a8417988020e7425a4133915e03ca025c3330892051c3a6804b08923322079c5950b960f640178063028e03cc421872881e716542e583d9005e018c0a380c308920a2c09980af0e9a23dc079825905fa13641eb855d072607ca099c3d90265018e1d48449028e018c03380e302f1018e1d48449028e018c16b805d074612f424a80e502f3097c05780fe82a700bc35080c302a61ba45ce8a3b05560aa42b9809f014a05e40e386e480d701ac26b41c78dd2256c3778663006e18fc06b417982a61ba401786a101862e7451d82ab055208ec2b941538186054c14c88f701e6096426c82bc82a71b9c06188d502a61c0c11b86a10dde00bc0bc82810c8a1b940618b7d099e05940b8824910660274118876282f3030c46a86ed0b461bac35086ef0a16144c37f838d04360b5c372812b01ae00dc01e86f1073a146428885870a66071a0a9c0c311aa1bac0178ce50b86171421d86f50a36270a063c6ff0e7a05e43b940c5876603141f1402f868211a42c68c99005e031c1f08330818f0ec42c6402f82a600bc234858d1932089447f80c716120d041ec859506620c3c1bf840f1101054e017858d08d2326411288ff018e2c241a0809d112a030c2d8815312b516c623483e3076618b419880d50c0600cc2f4458d805e089447f80c706820aa4155846907b2165406189e70c5a256c1f183e70fc6016c2c6862b0d2e29c419884d9061e103c2d883d3013a225446f80d48b6310941368d9d09ea151a250c5a30b250f7e0718066805f11a41a082ab018e0f7c01784a10662326202ac0550dd90cc623480c30c5a0cc41f344a18e46030c31683e7049a1bf2198c469049a0aa41558ab509b20cc2017c4a108d200bc2d889e707c100be01786e487c311a41a0824d1a760f641f080c705561f8c38b837f007a030c06a80d70c5a0f8c12b849f07660c6c00b86628b63165418783d9081e362a250c46914e216344b143df86821ba41518d830e890dfe1a082a9055611a44ff8035094213dc1bf80c31af217e21d8c5a3068211a41d5834f849a164a01ac03509450ce627b854685070d6c54040c78b6a0d0415582a3053211a41ec80c307c234ec12683e30c5a095c1d986030c86031c331816d0505031e23480c307ce0d041268257069e0f8c2c68a7105520aac69d862d00b61a5c31586030c862ad41d883d907c216d415182990322054c19c8c110b62034406343398672151a1a7c34108d2030c12683e307ce095c2c684d914e109362c8824d07c50cc612b83df0b9d031e44a8282806b01ec250402f88d21a843778bdb0662230c40885d911ae16b42d580c7018a094c0f58181006a0e0c250831b069e))) (q (q (ReplayFast.packedGroup 6 0x2b2a030c74b117a0182137c035199e0f1a126c0c3111e1d7c3748c89010e1d141168bdd09ce0b3413740ad88d2030c0c48257049a310a034cb3b0c0501863848759063a01843ae88e10ebe006c6558ce50b8a13bc56540618eb20c74289859500c21d4426682e100d21dd43ac81b10ebe21f44e340698b5221241e740618eb21c2418e874b08ae23843af801b084a10bc19986e900c201a40a380ac88af144c3a486ad152e16fc2d38666882b052c27443eb8a260d2e2178a97063e199a18ec7bb0b310b2e03286e88537244434540138b86171467280130a3e13bc37a41f98036356437b407b8806167201cc039063201ec06b41e989f6149a0e0c1c1094d070e2328bfc838310542524119884e0f02079c1ed1b9102c61fa88d08053118425e401b88ae006c397802905361d02014c6e70e8200a439a844903f21bcc39481190e5603cc0e0828b05661d0c2d181f9044a00a439a831d127a33d439b4073886e198a00dc01b046e0fac39a81c30dcd006e22b874100360b2c2508737005e0fac39a81190d521c9c64780b10e7a33e4061895b03d2144c4b2866d01a601cc06a42cb88ae1d0425484570e820b2c3a183eb0e6a128439b81190d5202c439e8cf905520d2a165c4570e8212fc39481190e56006c2ca82b305961b9c0a383768597046439584570e8212fc39482b3046e0b2c429451b8bb6177415b848e89c3198c12b44a189420fdc27044a18942138639a83eb88ae0faa25fc27d09530b2c373445788ae1b9a250c6e710c61b9c0e18237191e1ca425086e702321cac0e18237191e1ca43a0828b05661d0c2d186e719ea070a250cccb184632c40e0c271038221ea248c3fb09021b440a5809a822304bc155811088af171422184570a0632c2236c1891032241c67083010cb21a6c2f48b3b03da05a412b82210d650496092848e866703b425d84b5090a0cca0c1c5e90305046608c874100521cd4373815f11610d3e112895b1472044c1b383130c5e17a4081814c8233000c1a74111817e0444236811888d70d9c32a84cd081f0bcc00b801101b10c761fa831c85971c9c014873508020b2a1f5c0290e810bee09282fa853700a439a85b5053607e21dec56d03ca08320fcc6e7005207e2129c02f15460aa423285d5064a07ac2a2865b19c2094c182822f106619a40198316875f04bc5ad4357885216f41ab436b8e2616fc28c84d686af168c2c984cf195e182a14dc2250d321d0439686a90e0e273401e8d0f18e220d41e88b47030217a4331873d0cb22e14058830481e70a6c07943398c520c4a079c5c50e821c9c19c873d0a261aa43d488b10dce03cc39b80c319f2256c14581e906961d0c18681fd15710d2e0618513055625942b940f38e4e17143a086e70f520ce439e851304fa0fd40798cb1028e12ec25a846106fa0e642ba84bf03fa0c3219cc7270b8a1ea419c80b10e6d0ce607983f519620e5c1f584b484970fd41ab40f387ea11f46ca83ee81631d0400d82370162323c3d486e701e61d0a0dec09b0da102c637385b5016100a60de8727015200a20dec1bd05861c1c11b80290e5a1aa4125801502d20ce41de82ed014220cc1b5834b0b250dae2d285a706490ce6014824b002a1c1c39686a9049e0f0421980a10399093e1d7836a8497134c2678d5b05ce0bb401480171336144c288846b01421c1c0c281810e7a103c0de872d0d5220cc2fb86810d2219742d383390606164c125824f0baa25f43a1852b0e6d11ae2078d5b0a261cf41c9850b0052005c383899b037a0b0c11b8417033e07f42708743069612821b5c36b0399103e01487070312105c207800d801a00540d04417846233da207c707031206f416182370052103c1a58256881f062404e80cd10290ede21984cd177216dc1a8c10f03990d2e39686a90ce50cde2b783b70ad904ce03389b4816309f43d480870e5102260fe81a2805300a400d870718e61b9c2178433084a02c439e83b9037a051c02b80870e8604cc04440b180361c1c014872d0d5231cc21786e7037a000c0a380b104c60cdc20d834b0502191c3208351017e21a406a8255006208bc11885e486a312a4211857518b201ec06c434b844a05b455581670ec609a4086807915f50cde0148c7308660b8c39683370c920d442dd834a86a3098c00182808697089439686a9081e0c92087c231145500a628882e300521c1a020c14705b100a628986a90e5a043c1a883250cb6149c39e80290112244c0618041104100a65dc8029154208bc0c1c6030511022639b8bb9037a060c21286e7028e02246ad839d07f612d20c1c1bd0e6e0ee439686a90792060c08d8d5a821f1c1c1a8872d0a2606f43a1873d066e1a5c354834b0e522e8c48485510a9217e439b881900e22a84240830b021d0d2e1a581bc86a310cc1a8440f847a28ac66343eb828e1b9a1f0c2d505a6050403343df86b6194a06dc3f701b50ede03e820c86d30fd41e7429b82be1b9a0c3c545030e0a6c64685cd0bb107e639a81c38e4e057e0af884c82bb10041e940db860e130c06d83ea824f10142ad40db824e124200dc70701b6057439383b703f21d0400d873d0e7e309439b8ab10a35057606d81bd00361cf439f825b0e0e057439b83e108d5057606d801b0e7a1cfc0de825b0a9a1c1c558872f007a06f439f825b14da23ea06dc7070e6a) (ReplayFast.packedGroup 6 0x14cc00d80b70186115c3c1878507ea12041f743e98b5208b448082a10516062412b899d1212132440c85330b2a0fa413e8b210036117422b82610dda1d1c016824488bb206429a81890332281c3ea43e98b520a2c116801b07d20a343828809028e210a1f4c53307d2115e2f08481090a066c186844f81861be21f4c53307d220f43c2444b83360b5a146c28d118d10ee2e185c50876217221fc0070ea110864db84a4882b067c11081e30505003632c865d0bd212240068aa084e330e45b88bce83eb148c00d412584e609c40fa88e3024a178a204c5030b3d0fde00d85c30b8a147c2cf43ed9372006a1f4c4810bc10f96176897f0a2d0f6644e801a878f11144f743c18aea07942b643b181860a5c6db424f887a093a1b2c3f708590d6604087de864f0c9c00d434790120dc41b04341887e32b2198c47f08290c660c482bc85eb062419a81990a262df408682010a7a15ba166cc7f08cd0b2e00581b7147e11741b1836503b109b613d826c8557096c17a424f849e112c23d424f9726113c37a410b8a2a14341c2803d0636132c48d856719b6082460885d9021616ca109c4290aca0c7a105c431162901d61c285270bf21964182831900ea0ec20eec4750bad025e667803506cd018604b875903ba1c241098061098a082c3a983fd0dd21d243568d7f049d086e3e48a228417082c109c0610b2a010c3af83710e8e025c3ac81dd0e1200f4262875108060fe415387530186035406b809d02561ba468a834110520a2c3ba833105ad077604b875900c20c3c38481dd0ea236e46a141dd812e1d642ca80430ebe0dc43a3801b0436084c03082cb0e121d2435686e91afe01043ae859703ba04b2109c061012e1d64384830f05561d4c6dc87510dd235fc3ae842f04250b2e04b87590b2a010c3af83710e8e018418782ab0ea636e43a887090036086c4e9837d13322062155c4e900c1025e03080430ebe0b2c155809708060b32165c70900c200f41658751070a2b22166cb290ea10b2e03082cb14be1c22165c56300c20c3c021875f05fa34dc40f8ca6849f1d74126c42f025901a6331825900d2095a109c0610e921ab4096420b84161ba410981c70eb9084e126806180c21d2c1ff8753080a1d441b9820b8086223c3af412d85ce2ee409641f79772093a0eec03d05ce1094374814719fa12d2096c24f0781010e0fb875900860184096875303ba0e14384803d0416207c56487508417010c03081dd0e1207dc3ac82fd14bd0776105812d0ea612042ef809b008605240bf861506b2176c2cc870903ba0fb422f8213159504b6021806104160f64096875101861c245ed82cb068e13c429885df059a121423f802b07322b2a166c53109e2177c076847f096a111456542cb807a1ba418782cb0882345422f851a8597035406b809d025630f2096c04300c20eac1738709025a0f1a021c0430556010c1fe875306e61d2c2018751049b1c24096c2e707561d2435683c5014e028417383ab078210cc0e640b986fa12f2021c0430e9610141ff875301720a9c3a8820b025a1d74165824d0e890b2e15985c519ca2814565424d845a296a096c1f70eb21d2435683eb0e1102e6021874b07fe1d4c10581f70b2a1c2405c81f501860624374812d0eea0acc49d82750bbe1084247412d845a095a05cc7090ea6082c1e58745018608b45ee4043849a07f410581f70eb20c3c165801b059a121c22f812d0ea21ba4431826705ae26cc04d82b7008602e40238a0f0a5104b600d8b290eba1ba464f812d0b890b360fb875900360b341fc8ced0ea22ca43ae86e91956327c56542cd84161d4c2ee828b056637543a242cb85961d441fc82cc868f0a2c1598255045a1d12166c75303ee1d643a486ad05fe2e1449c80c3031a063c1f242cb83ee1d64594894910aa1d72126c1f70eb2082c1c283b10eba215412689490ea109361fc88550ae214cc5fa851a841707dc3a380030ea22684201840504161d2a0fbc1f70b3a11a4384859508ae07dc030830f098a2f6c00d87531b720d1a0fbc3e903ee09343a382cd0ea6166c2048c8905951026033857d1a210b3638482cd0e9607dc5ed854c87d309343a3809b043e0ad40fb82ca859b07dc4ba424d83ee1534126874b059a1c22126c40504990b361668d4283ef07dc12e43d582d20682166c3f9049b000c3a841f78e1212a40fb874b080a0ffc3a8824d0ea507de2cb830f07aa0c2c19081f708120fa46768b6b0bc22b2c1668cd487ab2f6c3a9801b07f20d1e37480871912099c1a3805f008e0f543de44e997b61c22271c21b00350776030830f03e207746a144bf910e006a254c37307fa1b043a5875317b60f32234cafd0eb9082e3ac8d0304150f1e1e3842507810f1e2e2875c85571d742e2875d089e1ba204bc0610e121654289809712da11842d183710e8e1ba40a388490975025e04b83710a26168c01e82ab05c20b9c3a883c70ea621241b443c781862842155c2ab051614fc289803d0e8e1ab41e387530186035c0958b890aea0e2430243c787b20aac29f88e1061e0c743a8824b0dd10c7601e8a2309c60c6a04bc5130b4616fc2b685d3084a025a0aac15502e9018618e859500c21d1c1b8875f08d21d7438483c7094314cc40c43c78bb6006c2e185c519ca147c1e344698b2a018422bc74704f634fc3ba43c7883a)) (q (ReplayFast.packedGroup 6 0xd8413f8286855709fc021428780061f8a136c3731179021e271808704da1c4461780810556010c644828704da021c2b182cb06271c6461282c78cea1c8a155c25b12e90a1e275837306660cc41aa426d84da1284185426d8bba026c15b8067050e021c38885dd01360adc033826d050f13ac3cc426d8bba00b402180870ac62694143835906ea1eda043c08702e700b4021408784da05cc1878309079a32e42b18aa901860d641498863010e32020b9c30f06120f3438c849302e509b6163825b0086326c040831304da0aaa189cc9b010202a44a582cb95621c42163cc9b010200b402182c7059609b44d2871084db2aa413642cb87fe1352163c04319360aae25f8b90850f16545f1427784ce011c189426d84fa1b94043808481670e542cd4045812a181a016c2ab008a001c092802d0165091609a8602808b115c022884d058e1bb2022c0450b2a0dc40ffc00b068e1c12022c045024b0a1c00540458b2a0af41dc8045015e002c0bb84c706ea049412282cb04da1dd2092c59500160dd417c8163098e02bc15e8045024a30bc149412583fe049413b82b90d860d7a149c55f0de109161fc881f03e20a4c474416183ae0eec0b0404587ee011423c800708961c0a073c7ef17b61eda022c24508f2001c20180e70b2a01143ba83b18762002a073c47f01cd011613d8479000e01143c7804506c2144c20184cd05c221dc1e78439078d11e6022800306c21e3c233c6ed005a072e124816518cd0116122825b008a072a122c4670b3a100c233847910da183c1228491091e2332248c46706e629fa23cc46708f21e44248877d00f616741fe8785091e0912248c361071a2384386448f813a244c00344798b2a01ec35d44678b2a119c1b886bb08961c12233c25b0f2236341b0445d836e002a22dc8e105790c76173831c88af05dc005444b889202bc22d401b88ae006a21dc44b0035105621d801a85970b2c00d42ab8556006a022c0450035087610e801a87d3303c00d43dd8d96006a1ddc57700350ede33b801a87630eec00d43ab8982006a004c009003507160e2801a86570cac00d41ef83de006a1c7c63700350d1e677801a81eb03d400d431993da006a174ca1d0035072e0e5801a858b17ac00d419b8336006a156ca030035020e041801a850f22a400d4047808e006a0e8c1d1003507260e4801a837706ec00d42478a3e006a0dbc1b70035090e41d801a83b3076400d41d783ae006a024c049003507560ea801a83b7076c00d42418a3a006a10cc525003505de0bb801a839b086400d404180d220143ef8041039a000c3c541cd8e3e295c12d860f06e61fac3d983ab007a0b9c1e2809d0dfe090414a404180d220141a3825b048a02cc12d824302ca1c7c02081fd11fa0e3448d87b2817302e41238cd2817310bc4f08cd2814f0f7438f87df1772033c3b985b5046e1c7c3cf86d5014e0a2c2ab40a7920208bc11888330c8a0a1a034c06900f3201c16286fe80d31f7c38f879f0daa01a403c8089825a0b9c1db40798daa1e7c38f818919c22064044890104b208bc26f80c3017e0c04138865903ca01e42f440898daa1e7c38f8189103207b404480c3017e11b403cc0031a962dc403c8282811306246708257045e022414b8a850bd102260f6864d0cb2000c11684df0602279c2e88117055901a63ef80030f161c7c37f8069028e02242128d8700ad0226034871f0fbe1e7c36a80890f660c0c23c87eb07f63032044c71f01721f7a034c0890fbe01a417487b280d3202421785a3004a01a41e18591039901a601787eb085e2a5c2d1871f004a1e7c36a80a700d202dc06585050ecd01a663f806885d31c7c1c787de81731e7c36a812c81131f7c04487eb13ce1184001878b07d2296a044c7df0e3e1bfc18c87b3007a06f4001878b0762051c240808905d21f3418d8425017106f605089668113000c3c5848107d21c7c01e879f011201c40de408985120a2c60a82d70cc602221f4c22d07d10ec638f87df0dfe0c643d9838f8f3e1b54126431980061e2c38f879f0daa0c3c18187eb071e124418c80bf039b10bc54b871f00061e7c36a8bb907ca0d2c0e684cb1222198c20a828886331c7c18c8256871f08b41c74303818620dc4be822f04620c0c1d8865912d200c42f443e991161dca1c8c2f10d010e3e6c3877280ef02a450b842f12aa003c03b435b87ea120425d431381360b5a150c2b305a506d60da801a83a707ac0f68a38822b045c08a40df83a6006a049c3ad08ca16b42e9853f1626009404b8adf023200d41898611002e024c4198b4501bd0a362d58b3e8267118424181330bad033e0c482dd08ba08b448082a1051623fc12b899d1212132440c83e9051a119c40785a9019e0d6c0f48499071e16fc27b8391006e01f462041e98186108425381c10d0a1a0c218842f06fe07a2067c1890256033c5c481a288cf06244ce83e9045a095c47f89090d7206642b4830f0d650e3e0c48199070a1aca1adc1890542129419f847b08ce016c1ad863d0cd60e3c01e8ba085bb0b7426f447b806e353462044698e060c7c2188bc688cf06240cc8c110d65117617a8189133a0fa44078add0b890fa61168b2285eb0fa42d48b61045a2404145818904ae267440c845d051a1c1423382f51011119e0a3845f9086006a22ec189045a095c480828b0992) (ReplayFast.packedGroup 6 0x16c4e788fd03fa0a8202dc05b0de200fc059405b8dca010c37f803f0dde1a8401e8aa90dee01ec437855f018100d60318705147a00fc02d86f7024e00d4378406380861bfc0318704807f00b4372808101321bdc27286f1007a010c37f803f0dde1a84030825d01a20306687816d18e206042fb865d007a25744818209060a030433140d18af21c0c4e7888b09e21214076819b1365026637280030dda096c044c9a500c1020601f8173007e010c11b825d0102273c38185c519ca13bc28186f48103010c0d8403f8dca1c1401f804311c21bfa032c5790ded018e29d88190dc900fe2ca870506e21bb412d80610dca00fc4d286f680b7016c37880430dfe16041c6405b95521b9201fc5950e0a0dc4376825b00c213943788a3d006a0dd438140358dca089402186ff0d42168c28983d1080608f46318a0b0b7d00c628c85110b7216f428986a10dde09f401280270456027c638823d0996164c1d983b501320dac29380d301aa180432c8097026a127401f8bc7062a0c142a280f30ba9009e01280271b8211940e181ed012e00d402d85e90d2e0d3c0c68546804f0c9411480250a4e025c19189f71485003600b804309c6003418583cb004e018c14a825f09ce0adc04d82b5059e011c018823f1a71018e119830b07960b0c2b180630136178423086f10dd61a8448d8ba31212353414140638ac601c437886eb0d42246c5d189090505009e18583cb02ca009c27382b701360ad4038803102e2012e37586ef045a0a22018c30b07da0f2c271804302860b1403281c50482097c1a383450b1e015a006c4e30586158c40c802300960034018404b8a6606240218563061e00f461c83a1168e0794141858919aa01c41d2400d8046033c40c84e3002e158c00640238046241a006c53303120b0c006890104ae0a2c08981ed05ae1784327812b08c211ea006c18919c20b7411784df00962d1c0d181e5001a0a0c18080c318fd012e0c484df045e164467082dd033a09c406183e31886045c346403183120b743d381a10442067c00e803104221acc61d863a802f1c9435b880f0096005c09781350e0a1afc3af87a50dc2018c2d3831f1b7e1de40ff87e505c61b240688b030996068414b81a503c20d9a031c6bf0ebe1e943708dbf0ef216a40af87e5085e2ee454b85170e260dac2fb81a90fa9012e35b880f01ce1adc40787250f4a1b84025842500c61f9409680810e09018e02586b7101e05743c886bd09c61a7c0bb82e880971c1400b86b7101e1c940ae879102561e94370804b0fca0224098404b808605e412580630526012a0aec0030fca1c1435f815f0ebd039e35f875e81b712d425e847d081902060988724802f0be4040801701ce10c4253834d0691020606d87e502ba0204407415d89ea07d4603408181021d7c06d87e50a22133438982e1084a24dc1eb40db8ac6039c35c880f085e1c4a00bc56301ce1c943d286e1002e036c35c8d4b101e10bc2538a970d0210bc09681690535036e040875f03fe1f92048c3470d3d005e2b180170d72203a00bc41301ce1c943d28429063e07041d784a30a16118423187f101b600f4487838701ae024405b874f0996005c3318b6281b71fc407387250f4a1b843dc813b0726036c18382a70fca32a400187910e0a138c6df804902c104ee23681890669039e38280810ebe1c940738449015e0cb43f880c301ae00f40ae87b881cf1c943f280030f22352c382814701ce04c401e80d7037a030c09d822f030225ac22f413b8e4a00f43d286e1043504c60018791028e039c3d286e106060854226843d06b9039e00187911b7e117c09d877881031afc17c4043808616542b1808106c20dc4382856301020d84021859506e2062c1554081837207c4040845507b102060bd80810262096c03081b903e2326c3f780c304da0c243db80e7007a073c15380d51a1e30c404e817d065e12ac133843482f706e40bd8130837307c40988c9b0102096c0308043044a1c143508a3d0df2113c13686f1007a343c0c081b9056312fc38141b98b4606e2136c13104b601840f88081197213920f8c56306b204c412d8061134a02020bdc25b00c2165419384f2810307c4021872502f609b40408db90e3220a46a84293843e050c4ec82d684db09b45b2872284db04c40f8871105ce096c03080a919a605ea0f8cc2f0262096c030817b0ac60d64558831282f709b40bd83fd098a07c4606417b805a01842b182b105260d641bc82cb02f61c42165c02d00c20ac42b18293134a0d62149cdb90806010c14982cb08921b92165c2f7079d0a4e19984bf1b720c841658085064e0a4a158c02d00c2010c2ca856306c20dc435d8c2f0f7209fc158433388061312190c0e70e4504c62b1832106c21534016806109c60b4c14589bb0dca158c19083610262165419942f785ee0cec1cb865f17c212d21aac05d02920e9a199c3a906630b2c3ba413182621c8c2b18675026325d409884bf0f6d02b605686f882630cc4098806086630c3c2b1832106c22aa4040886f0a9a12fc0734321864200b413f80608643010c2ca837105f312fc40742cb84fa0a1a155c59506e21da4143c02d00c1021e366843e8087158c0438361097e010c143827f02e5010e64d8321005a158c0438361097e010c2ca82f90556039a021cc2f097e158c043802d0086)))) (q (q (q (ReplayFast.packedGroup 6 0x3142085c0030215057e00b81b5117d042e085801282bb239409b8207158615d44bd8291051e0e04235410b9a520b0c131810a82a7007401081a082a3120400b4093884e024a099c33d06861162093c5a3074605243578133051612f42ea84250a6627fc285812680bf201402f8017074608742c583a1061504160828012828f0fec23e817e8263110c009412d849e004a095c4410025049e1d1821f0b0d03a6271845f00620c340df814101d1048602185fd1155045e021858b0b0e0e8425541138e1a000c38b410b835e1e0a084c0610eb503d602a870c81c30f5c12482e10db502be39080430e3d026e11684770d06184429380e109fa2ec2046c7230136005c14e808d0222168c3878013109a1c5c2178a1b152e142c52084e303aa069c58e85a3045a0a8c5d88dc101c2185c1b5409b8e460424386810b0e16026c084870d002616a405780f51436365c38b40f58a16290419584e3059e0ad413b80fc815f004c2d486a50e1e027405787170d3a10bc28b82e30792054454b87130721026e084870d02161c2c009822d0b52026c38b8a1b0a1603d452084e3071d026e084870d02161c2c00980af045a16a407a85bf084a0f5c1db82e10136044c38f8b5719d5044e203845e81eb16a42858a410656138c145809b01ea0eda085c9e9036e1a72084c02d175903ce2228aee81cf23ac2e140d1822a0422060ca2f002502ce0798117066d02b662c80fa8133059c0c0889515ee256a00bc017035502460f7801280cb11240094017802e039a031c165109a004a01ac0af0025005e0318791006a004c6df8779002e02443f24017802e202439287a50dc2071c5dc8ba3017a06040cb8135006e08241c586350aea070430c4035901e01940ff87e50e4a1e9437080171012144c1a58733006a1c9402b8077828e004a032c425101e1c146df87790b52005c4e2880880c7004c031880f04f634aa031c5c50a0614b202dc3270025012e0af8012806b00b4406401b8fde37543bb401380261c0401a86f700ee006c37f80990dd2019438280630e06144c372804b14c602b437585a9019e16fc21280b30182016c167835b089d03062f08533090e15bc0768b8881671b9403b801b00ca1c1402586a10dfe018c3818035015a1bac4848ba30a261bdc1618481090a113c0cd857300b60b5c04e84af040502b64f482b30bbe06d424280ed0875012e031870300361bfc28980ad0c36012a056c17118cd012e03b80650e0a012c11c86ea80971bbc350801b0dfe018c381803500960d4c0c28513063e16a41168ba3044616fc234842315c223643b183b30089012e03b80990d42006c37f80630e06144c5be82c30dde338419a81991066191414082630bda012a032c0350dee004c380801b0dfe1bbc35086e511c2054c10b86f9015a1c0c032811106ca1bc452f83850216179c30640ad806a1bdc009870102a61be4372801b0dfe238437786a10a2627fc21280ad06d20fd41708c0d085a0bf459c86f0815b085c18f81110862182450f82090932152a04cc06300361bfc51e8c670e05022e29b80748103074c2b781e103c628e2018c0ed08bd006e372801b0e0a0ac40098701015a1bac03b80350dee054c37c803101660a2c02e82cf013201c4230808b0026006c38282b10b461754056807705861bbc350825f046e0204140408b87ea022a040c64b0c86168c6e0866506d607940f587a70a8610c421b8ce102d21a02018c0350dee006c38282b1015a1bac03b808114c61ba40b7894b013a05b401884d081670af401a86f700261c0400d870502a61be448382fd016604841f983f105f60fd2059c0ad04e61baa056c2b100261c0400d8705006a1bdc056815301621be2056c01b0e0a004c3808b050d421bbc2b180350dee1b940a9815b00da23544ce867f1212060415f80bb0df21184232861f00fe17bc37882eb11b9006e00987010036172c03b800d0dc9016e03b828b056627ec375401b8dca01dc271805b00361baa02dc07705660b5c07681b513d1006e03b822d00b6139c40c81890a66006c12b405b80ee0a2c0d989010432090402d409980ee0a2c159896d0e0902061aa83e080cb00d4032407780ee004c1308a6280ef1bb4374827f0e06018e01a81f880b7016c2bf403f80ee04ac5094029874600a44b64035857a00d400186ec806b1bbc0098701058600d4381803f00c61b94350867f1032150404081530b4616f4140864b01321b24173813a81331bbc1b5408193fe10cc215807b8502192c26b40638dca00d438180130e021c1403186ef0d4200341f586fe80c700d438180130e021b9417a88190dd614cc1e5405b88fe1bd201fc0130e0200d4381803f0dca122c11b88e1103226ec37f85d1075604ac12f876707c100fe01f86e509160b0c3508705103232e44dd853303a6044c327801b01522a8201fc03504fa1c0a01ac7310dca1bbc3508189103214d45dc803502d2170c2e2850b17e2091c2128949099a1bd45e882ed08261a0420b83c2806b206434984ce8027010c372803f00b6004c38280350b36102c6c080ac806b00fc02d80430b3600d42ce401380b600fc021859b0b3a004c01ac3730815004e01a8703007e167402d804300c61bc420286f70006004c3764063808600fc2cd805b061e102a02dc05b050d00d614386e50b6a1e5401a8a3d007e) (ReplayFast.packedGroup 6 0x5c0d5c1ab039d06e602f81db037107de23081510ac21db20dcc5131b5a005c13b814903820b0c04781b9087d076e2ca8017046e05bc13e825f0a0e023c156876a839f01dc16b41b980ae109403d41ab83fa066c2b781d30421063663d875082cb2d24266415f81da0b5a02fc05f011f005c03b829b011e097c1bb82fd05b1023e00b807700ca100c25d84b503a6066c17d82e480bf005c03b815f005a202c0be8775045a06340a88165011e201427182d704ee0e8c02f8241097905960a88164811f057c0168721002e001c0be8775045a06340a880770f6a06ac0f18563002e05f403b81c504ee066c0238279011e041411c823f01d628640ed408f8966023a0d5c17f06fa274a0c6c0170fda01dc49e828b05ed05f60e082c082ef2ca43da415f8212057c39189a50fc5057e084801700ee057a0b2c3fb05c5057e17c84f2828b00d40d5413f831a1a02090c2650e8d04761238aee820315e440540fd82de143a00bc01701071c340bd8709005a044c01a8688802f005c0018087010603f4001817b010e15e46d740fd80ca00d41e9829b080212c409f814514d607fc10e4083802e000c0438579010605ec0438065100e1d7401a83d3049210040b281768107005c00180870096217a00bc3f702421e3c15580170e8e020c0438065006a0f4c10282b70535020e3bd86b501fa04740b281b90efa0e74041813f028a00ac0df815f0ec20a543c2822d106d020e25e81d302fa020c43b809105d213b41a28049020106e6173811d02ca1dec35a8249013a07dc1e2411d92e21df41ce811d027e051401581bf14a6087208ec0fd07720a4a07ec42503ea07e4138834503720a543c2891905ce1df41ce821d03a604740ea40178f1e0aac090823702de141c0438065040a1df4267850b04fa246c3b081fd002e04fc0a28306802f16540e783f501fa0ac425e837d06de0bfc00b41cf896a12ec1d181d3039d08160328179073a100409f8145096e00ac0be81bf040a087410c8ad085571e2c61687470556021c03280e1806a0382155c4670e8d0a4e3e8805682430fdc1558293010e0484032810905df00d41e9829b08020ade258813f028a29ac15b429384060a4c155808700ca00d4016824907ae342417742ab8006080a107c3f71015080e107878c838f057c0e3802a80f713342df871305da169c2d4807a839f00ac0e7820284bb097415542e382960b8a156c07703820b52071c0e501c6116401581b505590c2e072834480a304ac0284309828604f4183c15f00550c0e02381050026039422c845d05590bf60e2819a8393038c0e442fb80ca0e641cf8b7885f3070417bc1e305ae074c0cd42f583820782172c27705ad0b8e13b81e28577033415d41f3897a09c42c341a9822200bc171850b03e600d408883d7084a09240b28911123606a414141f3807a0b840f98c9d062e076c0b282e485c727fc212803505390b2e2c5858709420e4a162c5a308521194012427f8a6609fa14dc035043601941eb840105350b060af81c7033600ac0a182d6857700dc33784e0836306c458780d28573061412d42b78056020c08b41c7838e0ada060c5c30b8a339412380c0856f038c13942b5851625b423084bb097a0fd41d1875300ba22bc3a2426f88ea11bc4f284890a320e6c1b54025804a09ba155c2770555094606180b70f4609440c481af0cb21fbc297830512ae1eda159c42318fe00dc05d85f103020f5200bc1b3002d0ac63c2817b0ea50aae0d981e0854b011c02e88b2851f0a3c62883750215086e01a821a85432ba4124429d87ae0a6e0f98104851f042c01a82c3035509ee2c2827183ea09c2120c63104820d8c147827a852b054400b429382f60422148c67f0eed09ee13d834484db010c136428f8a020d8c0fa834484ff20640d9427b883a005a13cc07705b109de0e281c3005509c61b1886084db1ed44e9872084cf07ac46e866084bb0e4c3cc425b8b5e09ac58685d6849f1e2c2fe878e84970fd40a883ee8473011c080423388c202dc290421f808e04120e4c101039209d210dc06507a508561948b78832b02a40ca8944842314cc0ea420f8e1a00b43a38361135e30b442a878e840f10543c740e78262039a08ec28b038e04743b0817f045a0fec49e8784840b090410e4203837e078207ec401095a161c07e858a83ff06fc01540fd874206ca009c0fd00250406080801281ff03fc009413f827e004a0a2c145002507e6226801283eb10f4009413d827a004a023c0470025050e0a180128093012400941f188a6004a072c0e50025038e071801281df03bc00941ef8b960b020f2c5cb0929005e2ed801683c7177c00b41e18bba005a0eac5e1002d074e2428016839f0ae400b41c78576005a0e2c2b7002d070e15a801683830acc00b41bf8aaa005a0dcc54f002d06ce1858016812f009404b41b1959e15ca0d7cd730d3506ae016868883530aa45a141a79ae62eea0d2c43307c9068e16d86aa82330eb408c401180221a8a063c4e3018d067e01684b8833b010c6794199805a083a0cbc04311dd062e1ac8086814f17f40538758807700ec102418583ce29d20bec47f002d058e22883e881bf058c06f417b86f6004c13c805b02f631842e2417b848e215c0854177923a1eda0b9c5af0549007e00f802112b5059e56f823d09a6372c192416190be)) (q (ReplayFast.packedGroup 6 0xa9c014843901e500a627183dd000600c414582cf00520172018c0310d5e06d41df40398186000c2d182ff127224d401c83e7031e1504137406781721c7c0018067024e02c421c84450e162bbc02e80e8819b087c02e40b98e3e17f4391408d8006089434c808d085210c42de84cf12ca13340b581a31692150405d89171931023611280030b46164c4ff87130a320b14012832515360dfc26d85d104a900fe16385b50e3e02bc085811309c600fc384808d000602e438886a50e1e00bc066871900f62c7205cc2e70171033621780030b46286c05c85110a3200941788a9b058a043c09f84de815f000c0b185a3015e13e438b40cb8eee0a8c058801a818b180c4b640ad832e04bc134406787ea08545bc80f7072e05040768067022d0266182860d0cb20a5c29c409580ee01940bc40918c4e062416e813a81072f141eb407b82b608cc46a406f854624240368dc10cc1013e67080bb032221cc19c40178a8213fa009c225013205b40c1401186fe0c92006c2a901f5001e0c587e08007005c009807b000e004400181cb0a2636b404e80350cda2b3c4eb898101221dac067806f007a25a42e04003802e004c03d80030022003403480350492005c009807b0006003436380108027004c0018011005a001c00b8083009e1f82041c1510021013e16182370a2610bc027401380060044016880509c6004c3f08083002200d400180cd015a0254095819c8027004401688050006138c00380170026020e08e82d680270ee40be80cd09c616d413b82cf008e031404180950026107c0ce40c584ee011c06684e3005a08fc06f8882815b000c0be84e304ee070c02382430a12075a04ac277059e087a041c27703860b3c02382430266041203dc011000e16d400b808d14f9013e6d6807a8023005c00380110006013c041406f8a2616a42df820b0c360c7c5be834b18ce05c403780fd0402106c2b7868103ce07b411a8a7904d501be09a849f078203f2027c109009e1ab43a48513063e2df403785a9019e08b44848ba3012a082c4bd8947070a297c104868f05d615b430688d916de0f6c062406f80c2097c0378744812b1d2c08486ad0e92144c1a58751063e16a4067822d12122e8c105814918ce31fc12b81710ec617e4331809511b1020e00b8003000e004402782c31976144c3a486ad0b5208b45d185bf010602b44bd8385078215b40f48873041902b63568513174616a42df808309f21d44105822d063e1d2c63380cb0292095406980d7053e005405640cb9026187426683370a6a068a041c135093e020a027c1090eb200343844011800e000c00b804f002205bc13e8c67019a1dcc0d380ca80230334008871e81df03bc13a404f82fe04da008c01f0586144c6d6858104fa08940408699099e05ac086804f022a04bc5a3833f18220044609410d866e043409a838b18b207a406b410d821a04c20d3c1cd09c6071c3b9417f8b2a097a09bc007000609f40be8774819b138c09b40cb83820c2416840a584fa2c72003c003002e0294060816302fa1ddc0bf88070dba1e8c0038ba3121208b45dc8107017a0acc41b81810d0e065c05082bb059a198c06580cc832f2a845b98adf0bea04343b18ae082ff05f43bb817f000f0584003417f845a1e8c36e81070f6e20dc09d817e820f2ee448482e712e200f40b481bd193a043411140cd87161082052c0a5032e0dd400180cd0eba31c42ca894b02da097c3d1813700de07f40cd877712ba041c48482ba819b065c1ba8722814b065c1ba875d1016005c39187a3019a13943db803d1296027c05281a70fde030c1668d0e834f065c1ba875d10161c8c06684e51296027443840cd8312252c65c80cd1a1d065e00180c10fc61d743d186dd05861c8c0b78b8115560bc411382291b51047609e8143023905fe0d984e304b9058e072872282bb202c0218806829302dc061852f0ea504de16982d9028609da098c64f034e0d9a08fc131100901be0e082f503c60b54169811f00dd04c62e185c50262065a08ec1ff03c103f61ef84cc81070ef42ba40038006020a073cbf1023903962e18a450b89012e05480fc800705240bf814901ce000c0438017026e058c5a7828b180a05ec025836d0b92142c123815d159603943a240e78292039c2e241998b2a09844d287cb0e8d05fe2e185c50262160a0b0c035054105260a48003010e012c0b0415f8d4e103a0a8c03503320922072c0e504e5052607a8016816b02d4082401787ee005a038c93d0fd9017e13e8108802f017c3918017029201c40f1414b8fde0fec1fa87b7063a1f8a038c7a30516070413b877700e208b449e87ef051209540b88d47016e092c3f1414988c2074c0a8819b038a1fba047c063099d017e02f80170372023c38f84e3029605240ea81bf02bd05262ca80170516070413b870b02920e8c11684bd02fe07cc13881b30b160e8449e83fb0e31052e0ed8016811f005c04785130355023e00b81db0a260a2c0e082770e1608b449e827d0e32023c21f89490e220fec0a541db88c2074c0a8819b0e3207160e7828b0ac106e60dc8017038a078c0e9819b039d071600b8277029201c40e2819b03820a2c16181db1ae607dc3b9822d1746242414184370f3e0a220fbc27f074607ca0edc28b1ae607dc11685a917462424141843716c20a220dcc5130372) (ReplayFast.packedGroup 6 0x240b78bb9003e368c5708093004a134c01082ed0b5e059c5818680804b08ac051823c804300240018da301262b8400d83b90216134c176806a803b006c0b1801d005a022200ec01b1016047c00d880b0db21e840b1801d0212067c3ba88c1000600242d782a3190a08b454a867f133a2354036828d1b82060405d8383029e04d4253401d8772006c0b180f91295006e004842f0006006c57a89ff0a3214442d184f90772042c012801d0042013402981a11742132c31d81190a4d009600d8009085e000c57a89ff0a3214442d184f90772042c0ca824d00720b14012891106d62a8c3258173050100a623280968037000c2d183b9001213e401f40098052002400d87e3092e171200dc0290012006c3f0818b005a0184085820304fa1dd4020842500b10026014810b00ae002400d8203005a017c020842500c2010c02c848c808301dc020804700b9010603b8041039d017e00d80090662015a02cc9c7000501060e4819a801300a4085801b040601dc0208009033e097a020c01b000600a4085820300ee1dd4151822d008201640ce805f073a051c038405f80361dd40208059033a09c4014810b040601dc06d837d04d9010600d80570082017a02cc01b00ca00a4085820309c601cc014810b0036080c03b84e305ae09b41be85870b1601641d081f903ea0d0202cc0290006036c25e80590252079202cc0030052042c00d820309c612f408b848303dd0106032801b00520104033806900b21fb2034c22d1142000a033c057003605da032c01b0e41015e00d80570152252c0b14059800619fc03d4057821200b4107401b8052006c5a980590052006c3b580570fc609f421f4057810e01dc204805680b3006c0148716808f011c05a403982e2132c1a8401b8072006c014810b0fa100e6001801b00b200e401481a502161d842d78bb90d6a1dec46a899d00da026c05d81810309016600d80290216081a00dc05900ca006c0148069000601dc27182d7014a0a2c1d18c4712da14cc23081f280b3019400d80030b4600e428b80770b2a00a402b842500d209c438984e3039e0a2c623853304f6161c1be839d07422bd4033890900b21982033c9d30ec9019600d80030b4600e428b80770052042c28989ff1b5a2df4212842b135e1b3c01bc311000618cc2f9853709fe106c0d6401b80ca00e40148037100e006c025c4e3054a02e418c40378096029a00dc0390052000c5dc80650f461ddc40384e3039e0a2c148801b035e077c6ea811b0cb200dc1828a2300cd019601c8029021601940b78da315c20264131801f02de000c4a58217044a028c05582850c8a191c41986330302053204cc03900ca05bc6d18ae100ee026420485c70a16007c1128b7d18c6369c11e82ed013a028c340810501fe104c0e880eb0246073a04cc003007201940b787770b5e089c580823c810723541518ad904b5019603b859501061d2412f800900c9020e04183f70f45020e03b806507ee1b74041809903ea0ec204cc0991292019a041c2a5000600e410b88e11772142c0418067013204b40dd8ae903b1026615280030072085c47080770052042c04c8105013a19f40d84099816e02fc061814b09861fba041c50d0a2a0b9c01e8a23037a0c6c2b5838915060264419847080cb000c01c8bb9005203742128409152e1b743bb88d5133a0a8c1168ba300da060415c403980ca00a408580830e8e0994014810b0106093c03280290216020c3a382251b4e1ad43bd80a90ce2133405882ed0bfe00e2041c07700ca020c38f83ab0e11020e0b18513000636b44ff8433085602c428980031b5a168c014810b00fa020c14040b1800602a4112867d11cd019603280290225026e0ad808308322eda032c00300ee019404d871f09c60b5c387828b034a311c4b6853308c207cc1be839d07461c4405282e70e161b2418a899d09b2099a04dc0030052042c11b80650b46144c4ff842b086601f41408dad010722bc5d188d502b601b405d809a80fb36b400186450c8e18842f98ae1099a14dc27f801902a90196391840900c901ce1ce82ca80cf1edc20487b7055e1efc2e34065855e039a01cca9713ee05ac00181030bd21a0434a8537051a2b6c2b6807d0c0500a60148067000602c42d1817b00720fd420080650e921d4c3a5803d0532030c49e8b1b03ba096406b8231059201ca032c065006a020a01cc0390436019c058817b1a7e03a2058c03900ce048401c80b30f16019417740a580ba117a04ac527018900e601c80b10212037c01c8101012a0a1a01cc0a5007202cc001806500ee02c43ac84e3056a0b5a059c00308b600a201cc0a5007202c603b829a814b0254032827d014a031c03b89aa814b30b40144095812a02c406740958052000c0328077137a02cc04a80ca8053000c01480a50e1a0a3c2da851313fe194421280e0814b03cc39180770536029438440f3888e2fd4073c0e70b8d03b61b8820281d3086c5d4874481bf016c27940cf800610042bc8777054616bc67a801a817306dc4c940b3888e0a72033c067016301942e28d64812b0a940824067800615e406540398eba111c5fa8b870b8d00c600185130b4614ec64580b315cd00a6014840100621c340bd821b0e1100c638f8095005302e40148d5f0e1900a638f8711000602e4352870f00ce1c64457870b0072))) (q (q (ReplayFast.packedGroup 5 0x4444ff87130046146405d8ce1076a21cc0c785f8801700340018009044a1a64088802f0036002c01083570047000c004827d0b4627fc3898519004d00860048003000a02ec02782a91475002e112800300121a640888021086216f44b2800b099d00860018009044a1a6413e85a313fe1c4c28c8027058a027c05d852701a6091451d400d800600241128699022200bc2d1851304160104633823b001705ac00640018042000c00482c3005e000433f818910320244011833519c22d8c2a0802902d210a4218868080030b0c0108001004a002c01a8cba804b000c0048111054601b44ce88d502b624246e08d73030202ec03f82bf0a2217bc0b884ce80170b0c010800100060024088802f00161dcc3a286b10eda138c01c842507ae25641708765007a06a418b8c9d027a050c2ac860c80170b0c01080010b2a002c0f880508017031c012813d028600ac02e8473095606d40fd81930015009601f812504bd000600180090b46144c012821304162df430d800103be00da010c003001205bc638801f002635bc488401d800e006c00e8716801b002400180210176034c51d80d5026a0032010c01b02c9007600d87e30012000c088802f0fb21b142ca82c3003a00840c4813b103230e418785450506353420884610ba2341a010c2c30012006c36287e3003a000c01787d9004200e4214843100861dac116806d00f6267403782670f56060427e82eb0105008600d87e3046e05bc010818d14a600b200ec02502de0072003c003000e202c0ae8a8b00b603240424007800e037c0a88108805b04f40a1819b00ba00ac0da80ef03ad001e00d80090fc61f8400380af005a30b4030404380362d4a020c0030b46002428983850426020410580d1011615b201fc0cd05a100e60128009000627fc38980290a3201ba014c0030b4600244ff8713050214643238643005217ca012c0090006168c289821704162df418f861b006e2c141518d1a8043006c11b816f112a063404e802118ce1f7a010c00909c60a9c181805d0042041407f804906150086004830301c609ca00ec0030b460024289821715c2082c109861b1546025200dc01b0772042c012801d0042066416340258036008401287a30f3e2bd421283d8804b0094010801b097e01e2012c01d0012006c01082c7000600bc3f780250eee0a44083807b0f6d009600d80210096201a010c02500420392012c02100361c8a010c021004a2b3c3568a6902a5009601c80251b4629a45924025800600245dc802480730084001800917721d24012c0930222085c05e8181004a028411880ac804b0604004866310661a5430d40218006) (ReplayFast.packedGroup 4 0x4c63f825104410016003801d0e46000600086a500060024000800d0586006c0028015001e27fc0148519054623542fd8dc10021005600185a30a22150400b84cf0c3a1374036815902ea0a043118646801f00242188429000600bc2d1801b0be60c9429386570cb6006400f8593045e08c4419800f05d600cc00a84d2801f000c004802f00360c0420780f109a6003c06b4005858600040068004803f0dfc02280d280330024001813509360312002c01f0012008c21480210862000c01785a3003600642888d1d064a126c32b865b060a00142078b8504a5001626b86250006168c68e800509a6003c00ac01501b1001600180090b46006c2698175000a055c521401980060024088802f0502191432386430032196c2f98305170a108c3018543188d008600180090222168c00d822d00da235401084fd09f602ec5db837f0c25006600d86450cae1334267801905e5008e38980290043000c004806d133a056c0f5807e803f000c0048111005e168c00d851300b2084c105807d05020a8c57f815b19160a346b984cd093601d40af400d8586002e00f80030012168c00d802f0222089434c800b006202342c9800d085210c42de84cf12ca05ac6d880bb19c2034c439818f093617e42a085d2801b089400185a30012164c00d808d0d32)) (q (ReplayFast.packedGroup 3 0x21c1ba80090006000400582bd001a001c02a89ff0862189c40c85410021001e000800b000e0af400680130002002c001801b010e27fc0a286ad0532003c2a08c468027000400d8087011e1d1a006c2bd0002002c00485110a32003402a86270023000c0c380090532241c65f8aa300762a6a006c0010016144428982bd0006168c0048627001a323414c800f02222b0c09c867a801b000407a800880170a3c3c7400782f6002a000c01b00021e5c16d800706da2faa003c0010f46000c2d1800100361e5c16d82df0b260894002c4d300c61d22000c0c10012000c003801d00021b740b0875d044a1a64002816f18e2) (ReplayFast.packedGroup 0 0x6000407680070ef60b6c00d808702f60012003c01b0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2287668 : (runProg 6 (evenMask 217) (s2287668,get4 s2287668 0) p2287668).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z3 := (m.upC 0 0 [1, 2] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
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
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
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
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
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
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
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
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  intro h12 h14 h22 h27 h28 h30 h44 h50 h52 h58 h59 h64 h66 h73 h84 h113 h128 h188
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := posOk (f:=f) (i:=113) ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mpr h113)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u91 := (R u27 Z1341 27)
  have u94 := (R u30 Z1500 30)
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
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u136 := (R Z3394 u210 210)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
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
  have good : Claims4 f s2287668 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4160,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1189,Z2260,Z3359⟩,⟨(R u71 Z362 71),(R u30 (R (R Z1521 u14 14) u22 22) 30),Z2414,Z3746⟩,⟨(R Z702 u94 94),Z1787,(R u101 Z2729 101),(R Z3977 u14 14)⟩,⟨(R u27 Z919 27),Z2025,Z2904,Z4069⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R Z1231 u84 84),(R u101 Z2317 101),Z3491⟩,⟨(R u12 Z444 12),(R u27 Z1565 27),(R (R (R Z2456 u44 44) u64 64) u176 176),(R Z3897 u14 14)⟩,⟨(R u71 Z742 71),Z1858,Z2793,(R Z3996 u84 84)⟩,⟨(R (R (R Z994 u28 28) u52 52) u148 148),Z2056,(R (R Z3103 u123 123) u128 128),Z4097⟩⟩,⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R (R Z1335 u89 89) u94 94),Z2362,Z3598⟩,⟨(R u12 Z500 12),(R Z1605 u91 91),(R Z2487 u128 128),Z3919⟩,⟨Z794,(R u101 Z1896 101),Z2817,(R Z4015 u22 22)⟩,⟨Z1067,(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z3205 u122 122) u125 125) u128 128),Z4117⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z1445 u76 76) u84 84) u91 91),Z2382,Z3663⟩,⟨(R (R Z621 u5 5) u14 14),Z1712,Z2626,Z3937⟩,⟨(R u65 Z849 65),(R u101 Z1938 101),Z2858,Z4050⟩,⟨(R u7 Z1135 7),(R (R (R Z2191 u44 44) u59 59) u171 171),(R (R Z3262 u123 123) u128 128),Z4137⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4164,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1201,(R Z2271 u76 76),Z3386⟩,⟨(R u71 Z368 71),(R u30 (R (R Z1526 u14 14) u22 22) 30),Z2421,Z3755⟩,⟨(R u7 Z710 7),(R Z1813 u97 97),(R u113 (R u101 Z2745 101) 113),(R Z3981 u84 84)⟩,⟨(R u27 Z926 27),Z2030,(R Z2910 u128 128),Z4074⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z1244 57),Z2332,Z3501⟩,⟨(R u12 Z456 12),(R u27 Z1571 27),Z2463,(R Z3901 u22 22)⟩,⟨(R u71 Z751 71),Z1867,(R Z2800 u114 114),(R Z4001 u22 22)⟩,⟨Z1034,Z2061,(R u57 Z3112 57),Z4104⟩⟩,⟨⟨Z293,(R (R (R Z1339 u89 89) u94 94) u122 122),Z2368,Z3603⟩,⟨(R (R (R Z540 u73 73) u76 76) u91 91),(R u30 Z1620 30),(R (R u113 (R Z2537 u97 97) 113) u114 114),Z3923⟩,⟨Z804,(R u37 Z1906 37),Z2830,Z4020⟩,⟨Z1105,(R (R (R Z2143 u44 44) u58 58) u170 170),(R (R (R Z3209 u94 94) u122 122) u125 125),Z4123⟩⟩,⟨⟨(R u71 Z330 71),(R u30 Z1451 30),Z2388,Z3670⟩,⟨(R (R Z647 u69 69) u73 73),Z1727,Z2681,(R Z3962 u14 14)⟩,⟨(R u50 Z868 50),Z1957,Z2869,Z4055⟩,⟨(R u7 Z1146 7),Z2201,Z3319,Z4142⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z1206 u22 22),(R Z2275 u76 76),Z3443⟩,⟨(R u1 Z389 1),Z1556,Z2432,Z3821⟩,⟨(R u7 Z720 7),Z1819,(R u50 Z2758 50),(R Z3987 u84 84)⟩,⟨Z940,Z2035,(R u57 Z2928 57),Z4078⟩⟩,⟨⟨(R u12 Z155 12),(R u57 (R u27 Z1251 27) 57),Z2343,Z3521⟩,⟨(R (R (R Z487 u66 66) u73 73) u76 76),Z1582,Z2470,Z3907⟩,⟨Z768,(R u37 Z1875 37),(R Z2805 u114 114),(R Z4006 u22 22)⟩,⟨(R (R Z1047 u5 5) u22 22),(R u57 Z2076 57),(R u57 Z3123 57),Z4109⟩⟩,⟨⟨(R u7 Z305 7),(R u27 Z1358 27),Z2372,Z3613⟩,⟨(R u12 Z557 12),(R Z1653 u94 94),(R (R (R u50 (R Z2564 u49 49) 50) u52 52) u178 178),Z3929⟩,⟨Z811,(R u37 Z1911 37),Z2837,Z4025⟩,⟨Z1118,(R Z2165 u105 105),Z3231,Z4128⟩⟩,⟨⟨Z334,(R (R (R Z1495 u89 89) u94 94) u125 125),Z2395,Z3692⟩,⟨Z683,(R u50 Z1732 50),(R (R Z2697 u84 84) u114 114),(R Z3968 u14 14)⟩,⟨(R u50 Z880 50),(R u37 (R u7 Z1973 7) 37),(R (R Z2882 u52 52) u184 184),Z4060⟩,⟨(R u71 Z1165 71),(R (R Z2220 u105 105) u123 123),Z3323,Z4146⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z1222,(R u37 Z2291 37),Z3469⟩,⟨(R u1 Z402 1),(R u27 Z1560 27),Z2437,Z3825⟩,⟨(R Z728 u143 143),(R (R (R Z1843 u44 44) u52 52) u164 164),(R u50 Z2770 50),(R Z3991 u84 84)⟩,⟨Z973,Z2052,(R (R (R Z3099 u122 122) u123 123) u128 128),Z4087⟩⟩,⟨⟨(R u12 Z159 12),(R u30 Z1293 30),Z2356,Z3545⟩,⟨(R u12 Z494 12),Z1594,Z2483,Z3913⟩,⟨Z778,(R u101 Z1889 101),Z2810,(R Z4010 u22 22)⟩,⟨Z1056,Z2117,(R u30 Z3167 30),Z4113⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z2376,Z3644⟩,⟨(R (R (R (R u12 Z572 12) u28 28) u44 44) u140 140),(R (R Z1658 u94 94) u128 128),Z2613,Z3933⟩,⟨(R u1 Z823 1),(R u101 Z1933 101),Z2847,Z4030⟩,⟨(R Z1127 u94 94),Z2170,(R (R (R Z3236 u59 59) u64 64) u191 191),Z4132⟩⟩,⟨⟨(R u7 Z342 7),(R u30 Z1501 30),Z2406,Z3703⟩,⟨Z691,(R (R (R Z1762 u66 66) u97 97) u114 114),(R u37 Z2710 37),(R Z3972 u14 14)⟩,⟨(R (R (R Z913 u66 66) u84 84) u114 114),(R u101 (R u71 Z1999 71) 101),Z2888,Z4064⟩,⟨(R u71 Z1175 71),Z2252,Z3328,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4161,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1191,Z2261,Z3382⟩,⟨(R u71 Z365 71),(R u30 (R Z1523 u14 14) 30),Z2415,Z3752⟩,⟨(R Z703 u94 94),Z1788,(R u113 (R u101 Z2732 101) 113),(R Z3978 u14 14)⟩,⟨Z921,Z2026,(R Z2906 u128 128),Z4070⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R Z1233 u84 84),(R (R Z2325 u105 105) u125 125),Z3493⟩,⟨Z450,(R u27 Z1566 27),(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3898 u14 14)⟩,⟨(R u71 Z745 71),Z1861,Z2794,(R Z3997 u84 84)⟩,⟨(R (R (R Z995 u28 28) u52 52) u148 148),Z2057,(R u57 Z3106 57),Z4099⟩⟩,⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z1336 u89 89) u94 94) u122 122),Z2365,Z3599⟩,⟨(R u27 (R u12 Z503 12) 27),Z1606,(R u121 (R u113 Z2525 113) 121),Z3920⟩,⟨Z798,(R u101 Z1901 101),Z2821,(R Z4016 u22 22)⟩,⟨(R Z1072 u69 69),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R (R Z3206 u94 94) u122 122) u125 125) u128 128),Z4118⟩⟩,⟨⟨(R u71 Z322 71),Z1447,Z2383,Z3665⟩,⟨Z628,Z1723,(R Z2645 u123 123),Z3938⟩,⟨(R u113 (R u65 Z856 65) 113),(R u101 Z1939 101),Z2859,Z4051⟩,⟨(R u7 Z1137 7),(R (R (R Z2193 u44 44) u59 59) u171 171),(R (R Z3263 u123 123) u125 125),Z4138⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),Z4165,(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u69 69) u73 73) u97 97)⟩,Z1202,(R Z2272 u76 76),Z3388⟩,⟨(R u71 Z369 71),Z1553,Z2424,Z3756⟩,⟨(R u7 Z713 7),(R Z1814 u97 97),Z2753,(R Z3983 u84 84)⟩,⟨(R u27 Z928 27),Z2031,(R Z2911 u128 128),Z4075⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z1245 57),Z2335,Z3505⟩,⟨Z460,(R u27 Z1572 27),Z2465,(R Z3902 u22 22)⟩,⟨Z758,Z1868,(R Z2801 u114 114),(R Z4002 u22 22)⟩,⟨Z1041,(R u57 Z2067 57),(R u57 Z3116 57),Z4105⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R u27 Z1352 27),Z2369,Z3604⟩,⟨(R u12 Z547 12),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u50 Z2560 50),Z3924⟩,⟨(R Z805 u76 76),(R u37 Z1907 37),Z2832,Z4022⟩,⟨Z1108,Z2156,Z3211,Z4124⟩⟩,⟨⟨(R u71 Z331 71),(R Z1473 u157 157),Z2389,Z3689⟩,⟨(R (R Z651 u69 69) u73 73),(R u50 Z1728 50),Z2690,(R Z3964 u14 14)⟩,⟨(R u50 Z873 50),Z1958,Z2875,Z4056⟩,⟨(R u7 Z1148 7),(R (R Z2217 u105 105) u123 123),Z3320,Z4143⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1210,Z2276,Z3445⟩,⟨(R u1 Z392 1),Z1557,Z2433,Z3822⟩,⟨(R u7 Z722 7),Z1831,(R u50 Z2764 50),(R Z3988 u84 84)⟩,⟨Z956,Z2048,(R (R (R (R u57 (R Z2929 u49 49) 57) u58 58) u59 59) u185 185),Z4079⟩⟩,⟨⟨(R u12 Z156 12),(R u57 Z1253 57),Z2346,Z3522⟩,⟨(R (R (R Z488 u66 66) u73 73) u76 76),Z1583,Z2472,Z3908⟩,⟨(R u12 Z775 12),(R u37 Z1876 37),Z2806,(R Z4007 u22 22)⟩,⟨Z1050,(R u57 Z2080 57),(R u57 Z3124 57),Z4110⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z2373,Z3632⟩,⟨(R (R (R (R u12 Z569 12) u28 28) u44 44) u140 140),(R (R Z1654 u94 94) u128 128),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3930⟩,⟨(R u1 Z814 1),(R u37 Z1913 37),Z2839,Z4026⟩,⟨(R Z1123 u94 94),(R (R Z2166 u105 105) u122 122),(R (R (R Z3232 u59 59) u64 64) u191 191),Z4129⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z1496 u89 89) u94 94) u125 125),Z2398,Z3694⟩,⟨Z685,Z1734,(R (R Z2699 u84 84) u114 114),(R Z3969 u14 14)⟩,⟨(R u50 Z884 50),(R u37 (R u7 Z1974 7) 37),(R (R (R Z2884 u52 52) u64 64) u184 184),Z4061⟩,⟨(R u71 Z1167 71),(R (R Z2222 u105 105) u123 123),Z3324,Z4148⟩⟩⟩,⟨⟨⟨Z88,Z1223,(R Z2299 u173 173),Z3470⟩,⟨(R Z410 u137 137),Z1562,Z2439,Z3854⟩,⟨(R u71 Z733 71),(R (R (R Z1844 u44 44) u52 52) u164 164),Z2781,(R Z3992 u84 84)⟩,⟨Z976,Z2053,(R (R (R Z3100 u122 122) u123 123) u128 128),Z4089⟩⟩,⟨⟨Z160,(R u30 Z1305 30),Z2358,Z3546⟩,⟨(R u27 (R u12 Z496 12) 27),Z1595,(R Z2484 u128 128),Z3915⟩,⟨(R Z782 u14 14),(R u101 Z1891 101),Z2811,(R Z4012 u22 22)⟩,⟨Z1058,Z2122,(R u30 Z3168 30),Z4114⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1433,Z2377,Z3645⟩,⟨Z599,(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3934⟩,⟨(R (R Z833 u49 49) u145 145),(R u101 Z1934 101),Z2850,Z4031⟩,⟨(R Z1128 u94 94),Z2181,(R (R (R Z3258 u123 123) u125 125) u128 128),Z4133⟩⟩,⟨⟨(R u7 Z343 7),(R u30 Z1504 30),Z2408,Z3706⟩,⟨Z696,(R (R (R Z1763 u66 66) u97 97) u114 114),(R u37 Z2714 37),(R Z3973 u14 14)⟩,⟨(R (R (R Z914 u66 66) u84 84) u114 114),(R u101 (R u71 Z2000 71) 101),Z2889,Z4065⟩,⟨Z1177,Z2254,Z3351,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4162,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1199,Z2263,Z3384⟩,⟨(R u71 Z366 71),(R u30 (R (R Z1524 u14 14) u22 22) 30),Z2418,Z3753⟩,⟨(R Z704 u94 94),Z1791,(R u101 Z2736 101),(R Z3979 u14 14)⟩,⟨(R u27 Z922 27),Z2028,(R Z2907 u128 128),Z4071⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 (R u27 Z1239 27) 57),Z2329,Z3496⟩,⟨(R u12 Z454 12),Z1568,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3899 u84 84)⟩,⟨(R u71 Z746 71),Z1865,Z2795,(R Z3998 u84 84)⟩,⟨(R (R (R Z996 u28 28) u52 52) u148 148),Z2059,(R u57 Z3110 57),Z4101⟩⟩,⟨⟨Z247,(R (R (R Z1337 u89 89) u94 94) u122 122),Z2366,Z3601⟩,⟨(R u27 Z509 27),(R u30 Z1609 30),(R u121 (R u113 Z2529 113) 121),Z3921⟩,⟨Z799,(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2824,Z4018⟩,⟨(R Z1075 u69 69),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R Z3207 u94 94) u122 122) u125 125) u128 128),Z4119⟩⟩,⟨⟨(R u71 Z327 71),(R u30 Z1448 30),Z2385,Z3666⟩,⟨Z635,(R u50 Z1724 50),Z2678,(R (R Z3960 u14 14) u84 84)⟩,⟨Z864,(R u101 Z1940 101),Z2862,Z4053⟩,⟨(R u7 Z1139 7),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3317,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4166,(R u1 Z37 1),(R u1 Z37 1)⟩,(R Z1203 u22 22),(R Z2273 u76 76),Z3390⟩,⟨(R u71 Z370 71),(R u27 Z1554 27),Z2427,Z3757⟩,⟨(R u7 Z714 7),(R Z1817 u97 97),(R u50 Z2754 50),(R Z3984 u84 84)⟩,⟨(R u27 Z932 27),Z2033,(R u57 Z2924 57),Z4076⟩⟩,⟨⟨Z141,(R u57 (R u27 Z1248 27) 57),Z2340,Z3506⟩,⟨(R Z465 u14 14),Z1577,Z2466,Z3903⟩,⟨(R u12 Z764 12),Z1869,(R Z2802 u114 114),(R Z4003 u22 22)⟩,⟨(R (R Z1044 u5 5) u22 22),(R u57 Z2070 57),(R u57 Z3117 57),Z4106⟩⟩,⟨⟨(R u7 Z303 7),(R u27 Z1353 27),Z2370,Z3608⟩,⟨(R u12 Z548 12),Z1637,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3925⟩,⟨(R Z806 u76 76),(R u37 Z1908 37),Z2833,Z4023⟩,⟨Z1112,Z2161,Z3225,Z4125⟩⟩,⟨⟨(R u71 Z332 71),Z1487,Z2392,Z3690⟩,⟨Z679,(R u50 Z1729 50),(R (R Z2695 u84 84) u114 114),(R Z3965 u14 14)⟩,⟨Z878,(R u37 (R u7 Z1962 7) 37),(R (R (R Z2880 u52 52) u64 64) u184 184),Z4057⟩,⟨(R u7 Z1149 7),(R Z2218 u105 105),Z3321,Z4144⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1212,(R u37 Z2278 37),Z3446⟩,⟨(R u1 Z396 1),(R u27 Z1558 27),Z2434,Z3823⟩,⟨(R u7 Z723 7),(R (R (R Z1839 u44 44) u52 52) u164 164),(R u50 Z2765 50),(R Z3989 u84 84)⟩,⟨(R (R Z964 u84 84) u91 91),Z2049,Z3052,Z4082⟩⟩,⟨⟨Z157,(R u57 Z1254 57),(R Z2351 u14 14),Z3524⟩,⟨(R (R (R Z490 u66 66) u73 73) u76 76),Z1588,Z2479,Z3909⟩,⟨(R u12 Z776 12),(R u37 Z1885 37),Z2807,(R Z4008 u22 22)⟩,⟨Z1051,(R u57 Z2083 57),Z3158,Z4111⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),Z2374,Z3633⟩,⟨(R (R (R (R u12 Z570 12) u28 28) u44 44) u140 140),(R (R Z1655 u94 94) u128 128),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3931⟩,⟨(R u1 Z817 1),(R Z1931 u166 166),Z2841,Z4027⟩,⟨(R Z1124 u94 94),(R (R Z2167 u105 105) u122 122),(R (R (R Z3233 u59 59) u64 64) u191 191),Z4130⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z1497 u94 94) u125 125),Z2401,Z3696⟩,⟨Z687,Z1749,Z2700,(R Z3970 u14 14)⟩,⟨(R Z885 u22 22),(R u101 (R u71 Z1988 71) 101),(R (R (R Z2885 u52 52) u64 64) u184 184),Z4062⟩,⟨(R u71 Z1171 71),Z2250,Z3325,Z4149⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1224,(R u101 Z2304 101),Z3472⟩,⟨Z440,Z1563,Z2444,Z3866⟩,⟨(R u71 Z739 71),Z1849,Z2783,(R Z3994 u84 84)⟩,⟨Z982,Z2054,(R (R (R Z3101 u122 122) u123 123) u128 128),Z4093⟩⟩,⟨⟨(R u12 Z161 12),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2359,Z3550⟩,⟨(R u12 Z497 12),(R Z1600 u91 91),(R Z2485 u128 128),Z3916⟩,⟨Z787,(R u101 Z1892 101),Z2813,(R Z4013 u22 22)⟩,⟨Z1060,Z2126,(R u30 Z3178 30),Z4115⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z1441 u76 76) u84 84) u91 91),Z2379,Z3651⟩,⟨Z618,(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3935⟩,⟨(R u65 Z843 65),(R u101 Z1936 101),Z2855,Z4032⟩,⟨Z1129,Z2183,(R (R (R Z3259 u123 123) u125 125) u128 128),Z4135⟩⟩,⟨⟨(R u7 Z344 7),(R u30 Z1507 30),Z2409,Z3742⟩,⟨(R Z699 u94 94),Z1765,(R u37 Z2716 37),(R Z3975 u14 14)⟩,⟨Z917,Z2011,Z2892,Z4067⟩,⟨Z1182,Z2255,Z3352,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4163,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1200,Z2266,Z3385⟩,⟨(R u71 Z367 71),(R u30 (R (R Z1525 u14 14) u22 22) 30),Z2420,Z3754⟩,⟨Z705,Z1799,(R u101 Z2742 101),(R (R Z3980 u22 22) u84 84)⟩,⟨Z924,Z2029,(R Z2909 u128 128),Z4072⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z1242 57),Z2330,Z3500⟩,⟨(R u12 Z455 12),Z1569,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3900 u84 84)⟩,⟨(R u71 Z749 71),Z1866,Z2799,(R Z3999 u22 22)⟩,⟨Z1023,Z2060,(R u57 Z3111 57),Z4103⟩⟩,⟨⟨Z287,(R (R Z1338 u89 89) u122 122),Z2367,Z3602⟩,⟨(R u27 Z512 27),Z1614,(R u121 (R u113 Z2532 113) 121),Z3922⟩,⟨Z800,Z1905,Z2829,Z4019⟩,⟨Z1103,(R (R Z2142 u58 58) u170 170),(R (R (R Z3208 u94 94) u125 125) u128 128),Z4122⟩⟩,⟨⟨(R u71 Z328 71),(R u30 Z1450 30),Z2386,Z3668⟩,⟨(R (R Z646 u69 69) u73 73),(R u50 Z1726 50),Z2679,(R (R Z3961 u14 14) u22 22)⟩,⟨Z866,(R u101 Z1941 101),Z2863,Z4054⟩,⟨(R u7 Z1145 7),(R (R (R Z2195 u44 44) u59 59) u171 171),Z3318,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4167,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1205 u22 22),(R Z2274 u76 76),Z3417⟩,⟨Z386,Z1555,Z2430,Z3820⟩,⟨(R u7 Z716 7),Z1818,Z2755,(R Z3985 u84 84)⟩,⟨(R u27 Z935 27),Z2034,(R u57 Z2925 57),Z4077⟩⟩,⟨⟨Z153,(R u57 (R u27 Z1250 27) 57),Z2341,Z3519⟩,⟨Z485,Z1581,Z2468,Z3904⟩,⟨(R u12 Z765 12),Z1870,(R Z2804 u114 114),(R Z4005 u22 22)⟩,⟨(R (R Z1046 u5 5) u22 22),(R u57 Z2074 57),(R u57 Z3118 57),Z4107⟩⟩,⟨⟨(R u7 Z304 7),(R u27 Z1355 27),Z2371,Z3610⟩,⟨(R u12 Z551 12),Z1638,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3926⟩,⟨(R Z809 u76 76),(R u37 Z1910 37),Z2834,Z4024⟩,⟨Z1114,(R (R Z2164 u105 105) u122 122),Z3226,Z4127⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z1494 u89 89) u94 94),Z2394,Z3691⟩,⟨Z680,Z1730,(R (R Z2696 u84 84) u114 114),(R Z3966 u14 14)⟩,⟨(R u50 Z879 50),(R u37 (R u7 Z1971 7) 37),(R (R (R Z2881 u52 52) u64 64) u184 184),Z4058⟩,⟨(R u71 Z1163 71),(R (R Z2219 u105 105) u123 123),Z3322,Z4145⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1217,(R u37 Z2287 37),Z3449⟩,⟨(R u1 Z398 1),(R u27 Z1559 27),Z2435,Z3824⟩,⟨(R u7 Z725 7),(R (R (R Z1842 u44 44) u52 52) u164 164),Z2767,(R Z3990 u84 84)⟩,⟨Z971,Z2051,Z3098,Z4085⟩⟩,⟨⟨(R u12 Z158 12),Z1288,(R Z2353 u14 14),Z3525⟩,⟨Z493,Z1589,(R Z2482 u128 128),Z3910⟩,⟨(R u12 Z777 12),(R u37 (R Z1888 u5 5) 37),Z2808,(R Z4009 u22 22)⟩,⟨Z1054,Z2086,Z3166,Z4112⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),Z2375,Z3635⟩,⟨(R (R (R (R u12 Z571 12) u28 28) u44 44) u140 140),(R (R Z1656 u94 94) u128 128),Z2594,Z3932⟩,⟨(R u1 Z819 1),(R u101 Z1932 101),Z2843,Z4029⟩,⟨(R Z1126 u94 94),(R (R Z2168 u105 105) u122 122),(R (R (R Z3234 u59 59) u64 64) u191 191),Z4131⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z1498 u89 89) u94 94) u125 125),Z2404,Z3701⟩,⟨Z689,(R (R (R Z1761 u66 66) u97 97) u114 114),(R u37 Z2703 37),(R Z3971 u14 14)⟩,⟨Z895,(R u101 (R u71 Z1997 71) 101),Z2886,Z4063⟩,⟨(R u71 Z1172 71),Z2251,Z3327,Z4150⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z1228,(R u101 Z2311 101),Z3475⟩,⟨(R u12 Z443 12),(R u27 Z1564 27),Z2450,Z3868⟩,⟨(R u71 Z740 71),Z1850,Z2788,(R Z3995 u84 84)⟩,⟨(R (R (R Z992 u28 28) u52 52) u148 148),Z2055,(R (R Z3102 u122 122) u123 123),Z4095⟩⟩,⟨⟨Z164,Z1328,Z2361,Z3551⟩,⟨(R u27 (R u12 Z499 12) 27),(R Z1604 u91 91),(R Z2486 u128 128),Z3918⟩,⟨Z788,(R u101 Z1895 101),Z2815,(R Z4014 u22 22)⟩,⟨Z1064,Z2135,(R (R (R Z3179 u58 58) u64 64) u190 190),Z4116⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z1444 u76 76) u84 84) u91 91),Z2380,Z3661⟩,⟨(R (R Z620 u5 5) u14 14),(R u37 (R u1 Z1677 1) 37),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3936⟩,⟨(R u113 (R u65 Z847 65) 113),(R u101 Z1937 101),Z2856,Z4033⟩,⟨(R u7 Z1132 7),Z2185,(R (R (R Z3260 u123 123) u125 125) u128 128),Z4136⟩⟩,⟨⟨(R Z360 u136 136),(R u30 Z1513 30),Z2411,Z3745⟩,⟨(R Z701 u94 94),Z1773,(R (R Z2722 u49 49) u181 181),(R Z3976 u14 14)⟩,⟨Z918,Z2022,Z2895,Z4068⟩,⟨Z1187,Z2257,Z3353,Z4159⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2287668 ok2287668)
