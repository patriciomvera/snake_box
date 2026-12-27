import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2479550 : Store4 := (node (node (node (node (node (lf 286725) (lf 22542605918217) (lf 51132995624981) (lf 3309933)) (node (lf 1216014783430770704) (lf 132503030833321) (lf 141302345474257) (lf 11544100904)) (node (lf 100615985504407) (lf 69823350956087) (lf 68726792429645) (lf 109964048269376)) (node (lf 35736342700049) (lf 5436416009) (lf 3293455) (lf 14362312790))) (node (node (lf 4630585349) (lf 11745468587) (lf 118761685827734) (lf 1597575)) (node (lf 5436088337) (lf 1482805) (lf 6778560549) (lf 11275321384)) (node (lf 101715094462613) (lf 35738356260897) (lf 131957436039342) (lf 1597524)) (node (lf 11476983971) (lf 6241755205) (lf 3178789) (lf 1032316))) (node (node (lf 1237127) (lf 1062946280693858444) (lf 68725718605909) (lf 100065759117336)) (node (lf 29138736029715) (lf 34088551858198) (lf 15973802182) (lf 1409150)) (node (lf 87421711769747) (lf 581699) (lf 6577340466) (lf 13422461000)) (node (lf 95119098552453) (lf 647239) (lf 3277119) (lf 95119098552453))) (node (node (lf 110511187435657) (lf 8781505959783715651750) (lf 69825364451415) (lf 12080873524)) (node (lf 702645114753925252) (lf 101716973658265) (lf 827465) (lf 105565330604086)) (node (lf 6375612447) (lf 918844288368394372) (lf 3187075) (lf 16107823216)) (node (lf 10847144912193109426215) (lf 132506252353741) (lf 3342667) (lf 10847144912193109426215)))) (node (node (node (lf 1204357) (lf 216195324652584968) (lf 46734747664404) (lf 3309935)) (node (lf 1695889) (lf 106114751733905) (lf 1153045214564909264) (lf 11274838056)) (node (lf 118209782145171) (lf 69823216672799) (lf 132507057627309) (lf 117660629778496)) (node (lf 10625612834976808763408) (lf 972888033719779464) (lf 3227925) (lf 131956428636256))) (node (node (lf 9463472261) (lf 97318390292645) (lf 123709622509721) (lf 1106004)) (node (lf 14027202705) (lf 29140413874196) (lf 15839568036) (lf 1409091)) (node (lf 101715094446217) (lf 35738289045536) (lf 62129856946257) (lf 15033983072)) (node (lf 55528894275619) (lf 14832771277) (lf 3260711) (lf 55528894275619))) (node (node (lf 22541666164741) (lf 4228243495) (lf 68725718556749) (lf 109961363914776)) (node (lf 46730922074117) (lf 104465954168998) (lf 130857387475110) (lf 13087703092)) (node (lf 86871888846994) (lf 1630403) (lf 8389361724) (lf 131954818023496)) (node (lf 125905424130181) (lf 1695943) (lf 3195205) (lf 125905424130181))) (node (node (lf 86321394720901) (lf 35737416572945) (lf 123160269275294) (lf 1597596)) (node (lf 30238247673875) (lf 864792845495894168) (lf 925737) (lf 12214460470)) (node (lf 6375858207) (lf 56630687899719) (lf 3252619) (lf 1695870)) (node (lf 127005338443943) (lf 123709085524113) (lf 3342675) (lf 127005338443943)))) (node (node (node (lf 1335431) (lf 101716705222821) (lf 51682885648454) (lf 10201653272)) (node (lf 1695903) (lf 8855234388183685070992) (lf 6778806307) (lf 13892911144)) (node (lf 7896026202252887867526) (lf 12953575583) (lf 1957999) (lf 131954281152576)) (node (lf 2617548835) (lf 876635) (lf 3227927) (lf 131956697071716))) (node (node (lf 10000375941) (lf 130303739125901) (lf 123159866687640) (lf 15436144742)) (node (lf 3422740499) (lf 12349513876) (lf 129757741613220) (lf 1695916)) (node (lf 828746454143238280) (lf 141300197744817) (lf 141303419347121) (lf 15436636262)) (node (lf 10773348921001831055364) (lf 15906480325) (lf 3309873) (lf 10773348921001831055364))) (node (node (lf 40134926082057) (lf 12819243183) (lf 15034196172) (lf 123155503644696)) (node (lf 10182981044251920580612) (lf 106115288719541) (lf 6913040457) (lf 12080283700)) (node (lf 121506572181645) (lf 46734143692805) (lf 8523726910) (lf 14362992726)) (node (lf 125906229436549) (lf 53331750395977) (lf 3227975) (lf 125906229436549))) (node (node (lf 112711552868493) (lf 97318524526761) (lf 53332622934096) (lf 1278036)) (node (lf 47832446984211) (lf 1400987) (lf 7315742819) (lf 123157516910646)) (node (lf 14966579355) (lf 7896134315035445444742) (lf 3326211) (lf 15435874388)) (node (lf 127005875298467) (lf 8855378520966094717072) (lf 3211615) (lf 127005875298467)))) (node (node (node (lf 873787397950718084) (lf 828755251310133384) (lf 122610110881943) (lf 12080701492)) (node (lf 2214731785) (lf 3557187603) (lf 6778806309) (lf 125355600674856)) (node (lf 17593863946260) (lf 12819292319) (lf 69826438324327) (lf 13423370312)) (node (lf 6644097059) (lf 13826097346) (lf 3178785) (lf 15436054630))) (node (node (lf 13221666949) (lf 1062946280693907620) (lf 423388948615282714) (lf 10470227992)) (node (lf 10403094675) (lf 1499191) (lf 61029808365607) (lf 15302230116)) (node (lf 972878684850667656) (lf 140750441922736) (lf 9445818464107209818288) (lf 1597564)) (node (lf 99517413499043) (lf 15906480269) (lf 3244349) (lf 99517413499043))) (node (node (lf 92919001325701) (lf 16040452267) (lf 53332690034775) (lf 10201563160)) (node (lf 86321931657349) (lf 106115288719513) (lf 843849) (lf 126455917625396)) (node (lf 990878240020267148) (lf 125907840344261) (lf 17248944352) (lf 15302516836)) (node (lf 30239724216359) (lf 62128917192721) (lf 3195211) (lf 30239724216359))) (node (node (lf 112711552966797) (lf 132503030849705) (lf 141302345490653) (lf 15436316774)) (node (lf 10256777044239291965458) (lf 173731159212093) (lf 68727060930667) (lf 12214829110)) (node (lf 999903581552459926) (lf 44535120453701) (lf 3162383) (lf 123159664394326)) (node (lf 8486322024707362447494) (lf 5704933395) (lf 3342687) (lf 8486322024707362447494))))) (node (node (node (node (lf 286739) (lf 26940786663433) (lf 51132995510293) (lf 3211631)) (node (lf 1187975) (lf 106114751766673) (lf 1013431976714764496) (lf 98967321215016)) (node (lf 118209782161559) (lf 69823350956079) (lf 13429734148749317144652) (lf 12885549120)) (node (lf 53328528744465) (lf 360328107062231048) (lf 3326223) (lf 14362329174))) (node (node (lf 2483200005) (lf 11611234467) (lf 999917878962077846) (lf 13422878792)) (node (lf 5436219409) (lf 33538661834789) (lf 59930162274341) (lf 12081004596)) (node (lf 119307280507029) (lf 35738356162593) (lf 131407076245678) (lf 14362001475)) (node (lf 93469629776035) (lf 7315497029) (lf 3227941) (lf 93469629776035))) (node (node (lf 1368199) (lf 1433647) (lf 53332555767885) (lf 105563317338136)) (node (lf 46730922074131) (lf 30239925518358) (lf 15973802150) (lf 100067638165556)) (node (lf 10671595675) (lf 680003) (lf 68726792364093) (lf 123158724870216)) (node (lf 125905692598437) (lf 778319) (lf 3326271) (lf 125905692598437))) (node (node (lf 110512261177481) (lf 1450033) (lf 69825364418591) (lf 12215091254)) (node (lf 810731505810817156) (lf 106115288604825) (lf 827433) (lf 12214362166)) (node (lf 6375596059) (lf 1026930679425286276) (lf 3195139) (lf 1015887)) (node (lf 100616656707747) (lf 123709085556881) (lf 3178833) (lf 100616656707747)))) (node (node (node (lf 1335429) (lf 97318121824421) (lf 50583239688212) (lf 3252619)) (node (lf 1302663) (lf 132504104607913) (lf 1153045214430691536) (lf 13087604776)) (node (lf 118209782210711) (lf 11732417495893667069982) (lf 130307497500845) (lf 123158187999296)) (node (lf 10625756950164884619280) (lf 972891882211819656) (lf 3277077) (lf 15033401440))) (node (node (lf 10000343173) (lf 97318390292621) (lf 119311441666201) (lf 14362402902)) (node (lf 936845489248239752) (lf 32988905898004) (lf 129757741613220) (lf 1597612)) (node (lf 119307280490633) (lf 35738154827808) (lf 62129856946225) (lf 15301640259)) (node (lf 29139809902597) (lf 15906513101) (lf 3195179) (lf 29139809902597))) (node (node (lf 40133852209157) (lf 7449468967) (lf 12839366271999406669900) (lf 10201194520)) (node (lf 46732801155093) (lf 104465954168982) (lf 130857387475110) (lf 109963242962996)) (node (lf 86322065875085) (lf 1613893) (lf 68726725247036) (lf 13422788680)) (node (lf 99517413499013) (lf 1827023) (lf 3227973) (lf 99517413499013))) (node (node (lf 95117487743109) (lf 62126769446953) (lf 122609909481630) (lf 13423050824)) (node (lf 47830433718291) (lf 864792845361676440) (lf 7583899689) (lf 13893025846)) (node (lf 3468267126628559306774) (lf 12027736546106405347394) (lf 3260675) (lf 14362001492)) (node (lf 127005875314855) (lf 132505178546321) (lf 3178845) (lf 127005875314855)))) (node (node (node (lf 1335443) (lf 6789194545579406164104) (lf 51682885648406) (lf 1278087)) (node (lf 1695919) (lf 8855301943827497287824) (lf 7181459491) (lf 11274977320)) (node (lf 1253401) (lf 106115691372719) (lf 69826572574827) (lf 12885917760)) (node (lf 3422855203) (lf 12175328519692063703106) (lf 3277079) (lf 15301836900))) (node (node (lf 11074117765) (lf 97318390243469) (lf 119311374549144) (lf 16107233392)) (node (lf 5570224147) (lf 101167217803412) (lf 1892455) (lf 1409108)) (node (lf 972861642219094152) (lf 141300197695665) (lf 1153054011731837136) (lf 16107044931)) (node (lf 95119098552483) (lf 13758931085) (lf 3309875) (lf 95119098552483))) (node (node (lf 9740205152083120300036) (lf 16040468655) (lf 15034196124) (lf 125354526933016)) (node (lf 86321931657363) (lf 101717107974313) (lf 6913040425) (lf 117659824472116)) (node (lf 86321998758028) (lf 55531042086981) (lf 8523595838) (lf 15033172047)) (node (lf 8412526037914533249156) (lf 62128917192781) (lf 3260743) (lf 8412526037914533249156))) (node (node (lf 95118293049477) (lf 106114751783085) (lf 53332622934048) (lf 14362574934)) (node (lf 47832447049751) (lf 12752076954) (lf 7315742763) (lf 125356540198966)) (node (lf 12819095703) (lf 8486430125394151096454) (lf 3350935) (lf 16107044948)) (node (lf 127005875364007) (lf 8855446076609906966672) (lf 3244383) (lf 127005875364007)))) (node (node (node (lf 1089541) (lf 828759099802173576) (lf 122060287959238) (lf 12214919222)) (node (lf 3288473609) (lf 3691405347) (lf 59930162520133) (lf 126455112319016)) (node (lf 13745371906056) (lf 864796144030826654) (lf 69826438291503) (lf 1695811)) (node (lf 3615787041520735256611) (lf 1679437) (lf 3244321) (lf 15436071014))) (node (node (lf 13221798021) (lf 8707655931444491223180) (lf 1810525) (lf 92369177608216)) (node (lf 10403111059) (lf 34638307680279) (lf 61029808136231) (lf 15436447846)) (node (lf 972878684850651272) (lf 140750441873584) (lf 1153054011731607728) (lf 1032259)) (node (lf 125905692565667) (lf 8707854109071898083468) (lf 3277117) (lf 125905692565667))) (node (node (lf 110511187370117) (lf 12819226791) (lf 69825498701915) (lf 10201579544)) (node (lf 99516339658901) (lf 101717107875993) (lf 843817) (lf 131953475846196)) (node (lf 120956816359564) (lf 112713432342661) (lf 17248944320) (lf 15435874383)) (node (lf 56628540153895) (lf 101553901283135817486237712) (lf 3244363) (lf 56628540153895))) (node (node (lf 918820095555379332) (lf 132504104607919) (lf 141302345490641) (lf 16107405424)) (node (lf 87421443301523) (lf 173731159187508) (lf 68726792478821) (lf 12214845494)) (node (lf 35736342749209) (lf 4899528773) (lf 3211535) (lf 125358687682646)) (node (lf 8486322024707295297670) (lf 6107619411) (lf 3309923) (lf 8486322024707295297670))))) (node (node (node (node (lf 1161964990027153412) (lf 26940786647049) (lf 50583239802948) (lf 3244399)) (node (lf 1302673) (lf 132504104607917) (lf 1153045214564942040) (lf 100066832859176)) (node (lf 100615985488019) (lf 69823350956063) (lf 132507057823949) (lf 13893107776)) (node (lf 53330676293657) (lf 972891882211819716) (lf 3178773) (lf 125359358771296))) (node (node (lf 4630683653) (lf 11745452195) (lf 122060220711062) (lf 1105999)) (node (lf 11879456909) (lf 32988906012708) (lf 486444291670442020) (lf 12215222326)) (node (lf 119307280507017) (lf 35738289143856) (lf 1974385) (lf 14362894422)) (node (lf 1351717) (lf 7315628109) (lf 3211559) (lf 1351717))) (node (node (lf 1630343) (lf 3288719399) (lf 68725987057749) (lf 10201096216)) (node (lf 46732801122323) (lf 34088551759894) (lf 130857387475110) (lf 105565196386356)) (node (lf 10537361555) (lf 811075) (lf 8389492828) (lf 125357748158536)) (node (lf 99517145063557) (lf 909391) (lf 3350935) (lf 99517145063557))) (node (node (lf 110512261243017) (lf 35737416622121) (lf 105784551419033653416149022) (lf 12886179904)) (node (lf 810733704834072708) (lf 864792845495992488) (lf 6778593321) (lf 13087719478)) (node (lf 4228112407) (lf 1026932878448541828) (lf 3219847) (lf 1695868)) (node (lf 127004935774371) (lf 132505178579089) (lf 3342673) (lf 127004935774371)))) (node (node (node (lf 1597573) (lf 101716705222823) (lf 1761367) (lf 3187075)) (node (lf 1433735) (lf 132503030800529) (lf 6913040483) (lf 109962437656616)) (node (lf 6715326495144419672198) (lf 12953575607) (lf 131957302001868) (lf 125357211287616)) (node (lf 10625756967207516225552) (lf 972891882211803272) (lf 3326229) (lf 15033417824))) (node (node (lf 11074084997) (lf 130304007577771) (lf 123709622395033) (lf 15033491552)) (node (lf 1204243) (lf 101716973625493) (lf 15369535652) (lf 13423181896)) (node (lf 119309428007061) (lf 106115691389105) (lf 62129856716849) (lf 15302418532)) (node (lf 55528894308389) (lf 14027432077) (lf 3178801) (lf 55528894308389))) (node (node (lf 22541666230281) (lf 7449600047) (lf 12839492374438441861196) (lf 13892780056)) (node (lf 46732801122309) (lf 101167352037526) (lf 7584145509) (lf 12080242740)) (node (lf 121506572230805) (lf 46734412161093) (lf 69826438225983) (lf 688207)) (node (lf 125906229502117) (lf 1958095) (lf 3342661) (lf 125906229502117))) (node (node (lf 95118293082253) (lf 62126769446929) (lf 1843297) (lf 1278031)) (node (lf 30238650343447) (lf 12819194011) (lf 598057) (lf 12214501430)) (node (lf 10671579287) (lf 12027736550504854511682) (lf 3285391) (lf 15033172052)) (node (lf 100617059360931) (lf 132506252353681) (lf 3277149) (lf 100617059360931)))) (node (node (node (lf 1597587) (lf 828759099802173604) (lf 47834259308566) (lf 11275395112)) (node (lf 927837191354318982) (lf 3691421747) (lf 106993846205060452603936802) (lf 117659019165736)) (node (lf 18143619768341) (lf 106115691372703) (lf 69826572574823) (lf 12885934144)) (node (lf 6644080675) (lf 1695949) (lf 3326231) (lf 15301853284))) (node (node (lf 13221601413) (lf 130304007577741) (lf 123159866572952) (lf 1106044)) (node (lf 3025491222364862709779) (lf 12148048020) (lf 7449927751) (lf 14362706006)) (node (lf 972878684850667668) (lf 106115624272048) (lf 1153054011731837104) (lf 16107724912)) (node (lf 99517145063587) (lf 15906611405) (lf 3178813) (lf 99517145063587))) (node (node (lf 84122371432581) (lf 11745452199) (lf 14832730268) (lf 126454038577176)) (node (lf 99516071190675) (lf 101717107974297) (lf 925799) (lf 123157382692916)) (node (lf 120956816408724) (lf 55531042021381) (lf 69826371108926) (lf 15034081376)) (node (lf 1368103) (lf 62128917192777) (lf 3342663) (lf 1368103))) (node (node (lf 112710479093893) (lf 132503030849709) (lf 53332622835744) (lf 15033663584)) (node (lf 10256632915856673923090) (lf 68723839311925) (lf 7449960547) (lf 126456051843126)) (node (lf 14966579351) (lf 8486466157489704943750) (lf 3178761) (lf 1015892)) (node (lf 6715398561535624495238) (lf 5839167571) (lf 3277151) (lf 6715398561535624495238)))) (node (node (node (lf 1409359877) (lf 828759099802157192) (lf 999917878962077846) (lf 12886007872)) (node (lf 5435957257) (lf 3691405331) (lf 55531981545509) (lf 131952670539816)) (node (lf 17593863946248) (lf 1581121) (lf 110620845065368920025317422) (lf 1695939)) (node (lf 11208532131) (lf 6241787981) (lf 3277089) (lf 16107143280))) (node (node (lf 7231862348606289805445) (lf 1062946280693907596) (lf 53332555817045) (lf 11543969816)) (node (lf 84672462880915) (lf 34638307581975) (lf 495452590436827174) (lf 16107536496)) (node (lf 1269787) (lf 1597507) (lf 1153054011597390000) (lf 1597566)) (node (lf 125906229436579) (lf 1695823) (lf 3309885) (lf 125906229436579))) (node (node (lf 110512261111941) (lf 16040452263) (lf 69825498701911) (lf 11275567144)) (node (lf 99516071190661) (lf 106115288703145) (lf 925797) (lf 12080611380)) (node (lf 2214846487) (lf 125907571875973) (lf 17248813248) (lf 15436734566)) (node (lf 56628540137507) (lf 123709085556937) (lf 3260747) (lf 56628540137507))) (node (node (lf 918828891648401540) (lf 106114751766697) (lf 123709890961617) (lf 1278076)) (node (lf 100615582834835) (lf 1564735) (lf 68727060930661) (lf 12885450816)) (node (lf 53328528793625) (lf 40136939708425) (lf 3244303) (lf 126458199326806)) (node (lf 1384489) (lf 5839151123) (lf 3195245) (lf 1384489))))) (node (node (node (node (lf 1106053) (lf 3288670217) (lf 50583239802900) (lf 3285391)) (node (lf 1433745) (lf 132503030833297) (lf 1153045214564942032) (lf 105564391079976)) (node (lf 118208171532435) (lf 69823216672815) (lf 132507057823917) (lf 12885590080)) (node (lf 53330676293649) (lf 936859236700815496) (lf 3195157) (lf 126458870415456))) (node (node (lf 4630814725) (lf 95669055742114) (lf 123709622509769) (lf 1695879)) (node (lf 11879456905) (lf 32988906012692) (lf 15839568068) (lf 12886310976)) (node (lf 119309428007063) (lf 35738289143840) (lf 7584211053) (lf 15033172035)) (node (lf 29139809902627) (lf 14027432133) (lf 3227943) (lf 29139809902627))) (node (node (lf 1122313) (lf 7449485359) (lf 68725987057741) (lf 13087473688)) (node (lf 29138736029701) (lf 855785096552431766) (lf 15503769766) (lf 12080144436)) (node (lf 10671579283) (lf 1614019) (lf 8389492796) (lf 126457259802696)) (node (lf 125906229469349) (lf 1712335) (lf 3178821) (lf 125906229469349))) (node (node (lf 7379454313395251101828) (lf 62126769446959) (lf 123710025162911) (lf 1278019)) (node (lf 1237015) (lf 833265998702641304) (lf 925769) (lf 109963377180726)) (node (lf 6375596055) (lf 1630279) (lf 3227907) (lf 1032271)) (node (lf 100617059377319) (lf 132506252353737) (lf 3277139) (lf 100617059377319)))) (node (node (node (lf 1204359) (lf 101716168335497) (lf 47834326425623) (lf 3219847)) (node (lf 1433759) (lf 132504104607889) (lf 7181475939) (lf 11274936360)) (node (lf 7895918115861830975622) (lf 12953575599) (lf 130307430383788) (lf 126456722931776)) (node (lf 1335331) (lf 876611) (lf 3211543) (lf 126459138850916))) (node (node (lf 13221568645) (lf 95119232770189) (lf 123159866687688) (lf 15301927012)) (node (lf 1543675923) (lf 12349513892) (lf 129757741613220) (lf 1409103)) (node (lf 119309428007049) (lf 141300197744825) (lf 141303419347153) (lf 15435874371)) (node (lf 55528894275589) (lf 14832738501) (lf 3260721) (lf 55528894275589))) (node (node (lf 40133852274697) (lf 11879702695) (lf 123709890863261) (lf 10201235480)) (node (lf 10182836929063844724740) (lf 104465886920854) (lf 843877) (lf 13893009460)) (node (lf 121506572230797) (lf 55531042054213) (lf 8523726942) (lf 1695828)) (node (lf 125905692565637) (lf 1712209) (lf 3211591) (lf 125905692565637))) (node (node (lf 112710479126669) (lf 11216124826914795094032) (lf 53332690051105) (lf 1695900)) (node (lf 47832447000599) (lf 1564827) (lf 7449976939) (lf 117659958689846)) (node (lf 12819095707) (lf 127008023060679) (lf 3293443) (lf 15301640276)) (node (lf 127005338427555) (lf 8265082710607389065360) (lf 3162463) (lf 127005338427555)))) (node (node (node (lf 1597603) (lf 792726454291169416) (lf 51682885550102) (lf 1409159)) (node (lf 1187857) (lf 3557187619) (lf 1876069) (lf 123156577386536)) (node (lf 18143619751945) (lf 12819292335) (lf 69826572574767) (lf 13422362691)) (node (lf 3422871587) (lf 1679555) (lf 3326235) (lf 131956831289446))) (node (node (lf 11074183301) (lf 792728653582860428) (lf 6376104027) (lf 1106046)) (node (lf 10134659219) (lf 101167217803412) (lf 61029808365639) (lf 15033794656)) (node (lf 7969822186296669536392) (lf 140750441922744) (lf 1085498367919390896) (lf 1015875)) (node (lf 125905424130211) (lf 14832738445) (lf 3195197) (lf 125905424130211))) (node (node (lf 92918464454789) (lf 12819226795) (lf 1826911) (lf 131951596797976)) (node (lf 99516339626131) (lf 106115288719529) (lf 7584145449) (lf 125356405981236)) (node (lf 120956816408716) (lf 97926681079912863791333380) (lf 141303419248833) (lf 15301640271)) (node (lf 30239321546787) (lf 53331750363153) (lf 3162443) (lf 30239321546787))) (node (node (lf 112711552835717) (lf 106114751783081) (lf 53332488618016) (lf 15302099044)) (node (lf 10256777031044749778962) (lf 173727132655668) (lf 1941613) (lf 131953610063926)) (node (lf 14966841503) (lf 1646665) (lf 3211529) (lf 1032276)) (node (lf 8486285992611741450374) (lf 6107603027) (lf 3318163) (lf 8486285992611741450374)))) (node (node (node (lf 2483101701) (lf 163834346455083) (lf 122060287959190) (lf 1105987)) (node (lf 3288604689) (lf 11289650596080848748562) (lf 7315693637) (lf 11275305000)) (node (lf 17593863929864) (lf 35738356260913) (lf 132507192058031) (lf 688195)) (node (lf 11476967587) (lf 7315529805) (lf 3326241) (lf 16107159664))) (node (node (lf 1122439) (lf 1062944631225090188) (lf 68725987057755) (lf 98966247473176)) (node (lf 1220629) (lf 34088551858214) (lf 131407143297191) (lf 1409148)) (node (lf 155037179559963) (lf 565315) (lf 679987) (lf 13893173320)) (node (lf 99517413531813) (lf 663631) (lf 3326269) (lf 99517413531813))) (node (node (lf 92919001391241) (lf 16040583343) (lf 69825498701855) (lf 1409180)) (node (lf 99516339626117) (lf 106115288703129) (lf 7584129065) (lf 12080627764)) (node (lf 4228128799) (lf 125907840311429) (lf 3162371) (lf 16107044943)) (node (lf 10847144907794660253730) (lf 132505178579145) (lf 3293515) (lf 10847144907794660253730))) (node (node (lf 253969) (lf 97318390276241) (lf 141302345474265) (lf 1278078)) (node (lf 118207768879251) (lf 35738356211759) (lf 68727060930637) (lf 13087801408)) (node (lf 53330676293663) (lf 44535120437257) (lf 3260687) (lf 131955757547606)) (node (lf 26940786663461) (lf 102157552558725185994768402) (lf 3244397) (lf 26940786663461))))))
set_option maxRecDepth 524288 in
private def p2479550 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4b4422861f0c3618ac14a891d87ea15142a084f10935246e48b845308a20edc0a98919909e08f2422c91711ba114c22883a9075e1f2c4228375070d211628483b70a6e054c28f8844922f0e54228480b9222201431b862d08ba18aa3e5c3eb0f9509de46e845305160b8c10d821d106a07540218277066a0bf440586a512270a5415f480b904e0704405801901a604c40b980bb012a242603681528ff3155c1f3890d050a24243fc8919085a245c244806108ae244a48cc2a105ce0a142ab833a922f0a141f38557085a122422b890f12270ce4488c2fd0aa618dc402490f81560edc48747f98aae242414283e70a7a24443fc803f0aae244a48ac8e911ed244e40283388ff3155c1f3828512121fe4489800d11ed244e1f3853d076a0d94489838686cb0d1c1b24913869223da488c3b500c602ac487c06d08a9243635886ab0fa6197a485c2fd0671126e1fa88870a82101c1d1849b019a140c1ab85cb0bfd242614288e0920f02642ba49058196224224fc7050dfe0e6424f868709c61c3435384e90e22141c1d784a692071c1437f839892031c3447fc4fd0a8923f61a584b091f7070c25448f18e0a1bfc3e947cd89361502250c4f70f99127e370843b093e190c06587b508160694250834b0e1a22964528544893f019435387050dfe10ec2a284f711f623c438483f5080a0d2c24f870d0957070c25548fb8d4e187438784d5099e1fc438681c30fde08e411081fa91f310ec2a4482f85960b24080882e91e323c447948f790d214f247ac5110aa123ce215836f11de1142478c42d06de0e64477c3af07520e123ebc36f0982108c28887d686270c54189809491db010c02284c891d71a2c3e9865c8f9f1f3c27684d90d3523a61a3834907091f3e3e7868c91cf185427686228fff0a243ff48e580be02aa471c03f026123861e683c70a75237e1fa841491bb0e5c22848db808e082246cc457083d235e0d988d5844608da469c223034523460d281b303821ed400c80bf119f05140aa48cd851a232e031821a88b30fec22c8410919301b40ad48c78c1a157c00245cb8c16172a462c0cb0311230e077811a9183019410d48bf888a1512450c8a1054d22f616e82b691770bd438a45e18bc20e4a45cc295058522de065811e916b03640698018916701941c448b1888a101a457c36f098122b607680e90f7122ae0d687b49153102c453c5450696229627b84ae91470aa4450c53f080d227e07782c0913b0c4444dc14305e5226614182730129225e28885388af715ec040489580f208fa449c1eb059122461fa8406911f071c446c2dd055d222e0e682b487ab0f5423b488982120b322edc5db0725221e1fa8404910b040c2104883830a0462440c34f081521fe08182ca90fb0bf4164487b80a2047a43cc10305b60b2a43bc07902b521d60658408906f10b441b45ed83c60b222eec5ed0adb0e4c2b685dc90e701e4120487180a2046a437c35d095921b6179816d029121ae06582aa90d30ed41cc4867817205222e0c57f0c0e17022c2c4fd0a8d034600280d10abe18342c24865839e06ec00c486386020c92147c2f50a9109e613c809484f70a3c13d80948baf0d5c2eb860d0b8d15862b085d707252186081881690bf145422e855490bb183c2b1485b878e0f3429b4859868e12ba42bc09b01320ca20b8c17108d121561fa841290a70a9c428c53f0811213e110884484ef09dc19a825b0435204e16e8812909b088c179484b8bb20e4a424c1c70565211e0a18178907f050c0a5883f012921160a1809490871114205484186320b2a41fc271046d15ce1c985730bc120161878804907b11742a9483b84e2025241cc1e7062e0b1a41bc3dd091520d610d819d043920ce222847690630c34165482f83ce0252416c2f50cb120ae111823890530bd435f48278502070c10e4825836e0862411c7b50d0920860dc82b4903f06e4157481d837e0a0410e481b83d6086240cc5930ba7181c2e9481786de108240ac1bf055d204e13e81bf043920460f182cc901f0064406c34706920e22405c3950e3a0f1c1e48365070d20263da86f0900f08dc11c83b900f5201618880949007078c1634801878e0f241c547ff84ee02523fec1b5055d0e9e1c58389074e0d923fdc3f508111fe6283828507ce155c29e47f786de131a3fac0d505611fce13e81bf05ba084a3f8c7f104fa0a0438847f18d4e0a2c35e47ef8386085a2d5c60f0b551fb6171827d04251fae0df86b88fd30b8417186c48e431c8400c47e787ce0e2a3f2c6290e9e02523f1c42d02711f8616f82e10d0d1f7e17081c7043116a630385a88fbb02041c9857b0c1e17623edc2c9059a05cc08747d982da02ec08647d788ae153a3eac1eb098d1f4e22783988fa3071c15747cf89b61d1a2bac08100a615e430685748f9b10ec2a24583810215cc2c147cb80da02aa0fdc1a103f51f2614283388f8f076c15f47c58a0e1f0e0e684a88f830fd42a047bf830a0c9a3dec0db05611eee03682408f73001404085630c1e15ea2b4c0050ad2159a3dbc295054d1ed614a82a88f6702fc15a47b1800a0e4c2b3860b0bb51ebe171833a8b5b020413785790c1a16b23d6c2ed04791eae0f5821a8acb15ec2be85650ad2158c2c8800503ae03d23d4c0ef08291e9e209853f05811e9637a84d50ded1e8e37984dd0ded) (ReplayFast.packedGroup 6 0x101c0d581a707f20fdc3d847cb89961d722b2c5650101188623e862109ce1d82310c47d09ce1f2a23ec47d0c42189c3e9861288fb0a142ab833905fa10ec23e892d0cfe0fb42a885450a2213dc29c447d850a155c21d892b124e0a1419c847d00da20141e683c70a71229624f86ff0e0a1f4c332449f84ee10ec24f86a512721a9431e80cb08160d2c3da81a50d5a138445286b892731ab4353893912a2139c35e4951851624ee276868092731a9c14a8617122e213434088e389da1ab2453c3af08a12136171833505fa201415f805f03aa086a2ccc599010120ce23883790821127e13b849f05422134142827d114e20cc17382851275229e13e88e7050609cc229891711ba238c49c484d84ee127c4268435114e0104022862d0c22032c45883f5084218aa453c4531256237415088e3123601b419a815305ce11440a288d7076a21cc0e08018909b127c13b884d0c36213445382e311cd253e2a885110995248e439836109612136229892b11ba238c426806d08a2054c1d48145121e01541da8019044608f2471c91712462012453c45312560a5448b833505fa0c4418789230582025407388e2893f09dc21d86e10e02127c32180cb11021ed4205870d034a229a4a6c1d91159127e24f84e70e21252e1fc8540929302040c485998af218342cc449f8a4a127c3f88946893f127c4a3c4ed0d0d21960a98241028a219224fc4531256127a2ebc5070955127e30e891b00be11441d4890e88fb1eb40a9432d8e2a15742a885110a6909de21d849f04ee175c196847d0d561ac43e9894688fb10ec23e89468ae7032c45184070356069c1fc83f7000a15142b884f909fe15ca4a3c6390cf6032c451840b034a0d2c2a284f709fa2166258867688fb24fc21d847d04fa2164499843b04fa21644a2c2a111d1216632688590196109c448875091d30a0c1398095100a050c179822b0fa6054c00a800d01c511f64a0843b054211f4173833b066a11fc4748859852a1934348890510b21d42474c80500da23a2486c927047923a621d892b02a6249c3d6447d887611f41e383c90c9a032c203840b07ea0d2c3a88427070911f6486847d100a0ce424088e8921b0fa4486447d88fa11fc19c8805121b018c487432d865a2432197c6b10d561f4a196c32d04ee0cbc13e867b128713a432e432d84ee0cbc13e8935065921661e483cb083a039c16181d503b61fdc3ae432d84ee0cbc1398283065a10ec42c89338c421f4a42cc095116a050c39a82f3045208b42a284fd0fc72164396432d885a0cc419687e3100a0f2c1e384888fc7010401f87e2865f0cbc4998277066a0b8c3fc867b09d223aa4a0c6210c4e1f4a499c32f0672120419a82e304ee24ca49fc6e50dd61f4a499c933126b1d842748690926710b4474c8e90fa51f2e39a87d2865f10b415087cb065e24b40078041000e00fc0728132925b1fe4402432f889e0cbc48fc6210c4e0e62211c36f08450cbe3e5842d087620143758295065e151405f815109ee247c15447f9872a1152197c2fd07960f1c3758489052a0b0419787ef81ce04d23e5c3e900c2243a2ebc49f04ee0ddc21d87f90f961aa435786a50d7a18f406587b5080e102c1fb80270a8a128c27c84ff0bae0e4a3e5c83305421f2c13e82e712751f2e41987cb05420cd4173892d007e010c31987ef09ba18ba3e5c45305420a0c03689350f9520ce48b843b05fa248c40286250c3e18b4319861b0c2218dc14a82bf0582032c451840b0aa2009c0c885450a52145c41981831159248e229828312651fe624f82770ff21a9435b86bd052a248c49b82e31277156419b493789d21a02422c1d503b62112491c2fd12460afc35a86c103aa154428a88458fee1aea3fcc49f04ee21143fc893704fa09cc49d8633127b13a430a493b922e23742298939812a22d60a182f3044608ac45a8152926f127c13b8845123b156419c45c18b8202022bfc6070afd211621d87f9123a0cb44228041007e04e4098842b017e2244315491d8ff2211401f87f908a6245c42280410c5a24ac099842b0c5618dc22e89108ff3114c141806100da1f2e05583a908a109de21d82a10ff209dc48e82850f9600fc49b8935050a24b249ac063126924de21d87f904ee24743e5803f122e201421d87f904ee24742298285126701b4495815312421eb248ec6a50c7a032c3da81a508160d2c2a284f7094612c435c47cb8ff209dc48b845308760a8414287cb123a24cc49ac2e7066924ce22987cb050a10ec49680430c22085c498c0cb125f0694451492d88a6246c495c43b017e054445181a512530904493c4f70a892476142891d100a186c308861501961ed40d281ad0c5e102c28388fc923b2014021861b0c22085c06588f3834a1ed23e5c2850f9509de3fc8277123a23cc3524925835a1ae2479c43b052a0194340837711e524763fc8277007e018442282851099202e47e840a84ef1fe41bb843b04ee202c3528681052a23ce479891d0d6923ce47984db0d75247635485251239248e17e883d0d81202e3fc827708a60a1440589230082186c30a8133017e05443da81a5035a0904283862e92470a1422987cb108a213646e84531236034c0a680d9109a006248dc91b12430ed4228491f834a0902422c9171009202e3fc8453050a1f2c48b852506ee10ec215880b066a)) (q (ReplayFast.packedGroup 6 0x23c420c845509d21bda20cc1a510450a1e0d2880884a31114451419f85c623940e1833b0a5e0eac28640a5814a1992054c4450a91029637f819f014a1c14072861d050e12040ab814304ea0a843e982510e1610642ad80a888330254138824f05d60b22054c27f01520bac243848b08d6106416547d38e0a187414380e50dfe12040ab814304ea1c441cc855b04a21c2c41b84e70e01094607286ff0e0a1874143848102ae050c13a89290e210296332828704a20bf40cf861d0e0a039418c871504ea02542ad80a50152056c05f855308ae121c3858445125e1f4a143c2870c3a1c1437f80e50542213c33248a582120b2a427c32d0902176241fc06d11e217660ad8157006e0514071455f804e00140d8855f0c1a1682143c6650bb2187438286ff01ca20fc385890f0902055c0a183990756156c143483f8bb21c4430e87050dfe0394222890f114a24022ecc61d0e0a1bfc072891b0cc9067e33286e1033e190c06587050dfe03942ec84810c3a1c1437f82a102b6055c0a1814501c600dc01c87b5107e08fc1108095073202a41dd483f8c3a1c1437f822d114a1c340d6868704fe20fa3e9c7050c3a09d438887030dfa11142a284f709f213fc11f892704421a1c13f80948bb3190c065861d0e0a1bfc07282a10f6a0694196c32d0902213c0ad8157028a038c1cc802b075602aa2b3c24b0322110422484650be617c4305860f0ace169c2ec8005072606ac28c81de833f1b840cf86ff0e0a1204382861d0fa61bfc45a82750e2203940ad8157017e0bc42ad839912461c2c494c4451255248e38287b5034a08fc1d582878916121c214846a84eb0a1c13a8094923723cc487491981ce0754161490f921e120448c8156921f01b4464823d01a6036448747d3852a187438286ff01ca246c48b81a50fa60aa248dc61d0dfe039446a49178902213e0ab884f046d235603688c9017e034c06c87b50032069446a48f38a120e623e9c0bf0fa50cb64398398833f067c37080e504a2187438286ff065a0254036827f1192055c34380bf05da1ed40d281ad047e1c34452c50b07310cb60b7848102ad04ae03688c907da122c09580aa833f1b840cf855d05fa1b8414a80e5057e0b0407387150ab6154c2a8845709720cb2301c3930a3a17643078602897310b41f38482865b0cb4214841e865b14440ea861d0e0a1bfc384837107ea150425c84c50e1d067e0cf868705fa039445288f3033e1a1c17e832d09d21c42196c54509ee0cb2479c4450e16067c34382fd01ca229638a855308ae1214216853b89da1c0222ac06d119223c41f7c0bf11e5067e0728455033e0bf414a870b057e075445284550c3a1bfc07288d111e201e4036807307de1c4438a85530aa211742a285150e1213dc27e870f0e1a1fdc49143ef85fa0a5415f81d50c3a1c140728217025201940aa83ef028614ec12f809491e3055c176823691d7051405e45af8b5e181c2ce48a581ca111422a870b033f0bf438286ff114a115c0cf48a5890a04b43e9c15b090301e41cc445581ca0bf414a861d0dfe0afc468827783aa08520cfc5530e29039613b80e50d4e197c35886ab0fa6067c24088a508aa1a041458558914b1ac435587d30902067c2ac86170d620ccc13d81011081120618686b10d5615cc3fc84810d011fe616b8334833f0c340cf868105ae0cda0cfc19f0d621aac240c7d308ab10ec31e8865035a1ae40d28451075e0ed4258419f861a0b6419b40e584ee067c072848088a7042c16540e5914a0394142827d08aa0e6c3fc84530876199c336867b11d618e4065891a81cb229414182730ff20a8416c80e5061a025408088e985b20b2a46ec3b5076e08f2452c573087611541da83b70482069443286388ae70b6424fc30d066903960078041000e00fc0728130890319940cfc277033e120424f828504fa24d4499849f0ae60b644a24573893e09cc141830d05420cdc23f8479114a022c2b988e8914b0254434c04100860b1a2b9c10102f2053409a449f88760c3419c83350aae0b5c16c849f095f0ef438d87610c9a15cc348449f8876127c06588a3034a12bc0a781a505e61f4c47582310fc706b43f144af887624a224fc6470fa51206478819e845314d42408536833f09dc452849f033e24c41398283122e025413e88dd0876050c44e8869045208ac228815307360ebc05f84af11fe1a6439587571237246c2a2419f914a09dc0cf89318086010418682ce833f22940cf8276925b032c153491b89f2249a24fc8a504ee10ec1868451076a127c02080430c660b1c14282d910e624c430848658196228a24fc451076e0ed41d789170876067c142827d04e60a0c34e8095028622740a98229017e12bc45181ad0f21067e1868451076a10ec1508873034a0cd416b819f017e228a0cfc451076e0ed411e8873033e0ea446e891b10ca127c0e948a5914a10ec495c54509fa1c3427b88fb09d21a1a487c2230031127e24f8240914b09dc2ae87110c3a245c21d854509ee22943f8828704ea1a1c04a83190286114417983af045212bc47bc4e30e19229648b88dd08a20ea447b48978a0e12c224fc02d121d09de13b865f04ee1ac435587d3093d18862ab833905fa20142a883ed112d11f649f866284ef127c13b847d0e7e1c643e9866a88fb229424f847d0c42139c33d49279146) (q (ReplayFast.packedGroup 6 0x17be31585f68bd318c42f745e78c2617a22efc62f0bcd176631b85de8ba318542ec45c98c2e17422e2c6230b910d260228348867b187c19e41fb808607ea1bac3c906e90dc61e48370865b0f2419643998c4e17121b6c3c106d90dae1e0836a86db0d041b6436b86820daa00bc017073100360068398802b00541cc40198e6a0062306c7290031182e39c80188c0f191c00c46038dca00622fec6ff003117ee36480188bef1c9400c45ef8e6200622f4c6690031179e39680188bbf1cf400c45d98d1600622e8c6ab0031172638c80188b8b1c7400c43498692006219ec33d00310e5e1cb8018868f0d1c00c45658b8a15922e1c5c50b8516fe2e285be8b3f17142cf45978b8a165a2cac5c50b2916362e2858c872717dc1c940818bee0202002c5f70009159e30385668b4f182c2d345a38c16168a2c8c60b0b21162630585888b6f182c2e845b38c1e212a143c60f050d161e30785fc8b03183c2e4457d8c1e16da2bcc60f0b0d15be306856e8ae718342f743458bf60d121ffc5e907fd15c62f383fe8727177c1c9429f8b660a7a040c581010115be2bc80808ad715f404040058ade00122b3c56b000915962b880048a5f0b6c417452391c22452290c3c50c050e9e40683a6892b01943ef43ff86860ffa1a2c34509290f6e1df83da86af0cfc1ab451d878a1472232c3c308c90d861a3836080cf00fc03343f1878e0fc21f9c3c707e5043e020810e821b010408641fb84aa07ea0fcc04303f107de02181f683eb010c0fa4469879611a21b1c34706c511ae1e6852088330f2c235437586920dd21b8c34906e10dce1e68522865b0d241b941118082044213bc259044d05360a6886682e30f2c0b8412980821f62052c1290cde0cb4052830d066a0b5c19c82770252197420c84e90cf5106631c80cb0aae19d42228251117e102c0d281ad0a5d0cb60948277014a0a8433186670cda18e414a80cb0f6a0cb4173865d066a06ac0d382fd100a0afc160809712990cb6094867f014a09dc31c84190cf6032c3da81a5065a151420588ff0a5f13dc1a58858865b07f414a852f01961ed43368667088a19d4196830709aa139c33c866b0aca19cc21385d88acb03bc3fd81190236009c483456387ea03bc209441981961ed40d282950cfe14bc20c8545081613dc1a584a310b1106614a866d0cce111433a85570ace0ce213bc0a50ae604a4052841904ed126e1b788b28833198c24d867b0832250a24dc2950a5e19b43338113083219742b180cd018a159419c849b0aae19d224dc525052a199c22288bf09b613b433c866b0c4219cc22e849b09de153a310c42b0bb31fdc48c87d68aff15fc04045c1800a21742c7456585fa201415f82c1012e07642b245638f6a06940d686770a0e188433a84451015106614a884c84ef19fc094c129083219340658277014a03941868339066a0b5c34885630eaa155c27487608ac7158c12845a585320a5c0d58568895f17041854455806e038a20cc2770252029407282a1061a213c19c83350c8e0b5c065868b0832155c274873488331ca42ac82510832115213bc129014a0394150827707960f1c1de871b0dd6193414a80cb0f6a158c3aa84870aae1da429785a505ce12bc19a856785fa227c15f82c10aa6154407485668b4b09dc37582950252193405280e501961c6c1de87b50ac61d541e583c7090e1da429785570ec206941e4871d054207f419682fd0b4a01cc2ec8231044600640a28155016e10943a883f50ff612a42a0849d0eb1176638e864d0dd60f241e582f3028a1f6400c842503461d440ea80ef058516963b0815702b60514071802b00720f241e384e7070e1cfa2b1c1a507921c741e588b107ea22fc3a884f7047209041118073003205140aa80b708490cb60658295057e0b042a88553113e0644074824b0a2a077c2b385a50816183c01382878ac6001213bc2870252029407282a104ee0ce419a855705ce1f1c372832d0bb207040d9822f0032051417947c78542039409487c7068e0e5c00a800d0c8e038c065815b02aa1ed40368143034a02541108239095a1432143c129014a039414347cb80ae084a143c2a104ee0cd414387cb05cd0a1e15086e50c821bc419680cb050d1f2e15087c7002a0034394864701c611140ad815510ca01b40a181a5012a088411c84f7117d1f1e15088d10659106627b88f3117e1ca213bc83f100904a605280e5025209dc2b986ea84ef0f2c1e382770906121c2ab8761085a139c39f4277852a09dc20c82e30d2224741e483cd05fa0afc3e381d50f9510662ac833a84ef09dc34884e30eb2141c42d4277852a1c7417188d1066a0bf413b82be825302942b98128825714542a84129814a03940958339066a0b8c20c855702511f8e1a285408a5f0c2416081670aa504a6094852f121d120627184e90f2104a609484810dee13a434244818a5e12023e9c0e708411206240891707de056a094c12907560e6437288d50a5f1cd4274868a825301b4464812901551066052812b066a0b8c19c80e50542156448d8347001a005c394868b088a151427b841908aa094405f8155028602541108239094e074a22ac1a50fc5106603688c9048202fc143c1a504a104ae072812b0149067e09684848257201403688c911e2055c05f81a50f5a067c12882870832155c095441980da) (ReplayFast.packedGroup 6 0xe36216838c94b303740e282b294af0f3c23b4a558ed2005c00a85d894a729343bd4a3b888a0a3a1f9c35d14760fcc2584a51861a0b223e5c1c10f95274619b89d106251f6e51f87da86e301141b84a4f83ce0c5c164410f821e0b2a526c5151379292e084842487af0f5c0c38476949305140ac4a47943a27b2522c2cd02e60b220bbc1770849290e32c863f05ea190a520c67701be28d251fc04100860b3202bc27f00ae28f60e0821c947701741ae8386947307ac166410f8176043a28dc3030a36154251bc05d039208721f9c3ab07e514a6222845d0a8a11c429489bc946b177c06b867694670bf42a9436587620d92518c45f0aa528be27e88be945b0e541e383c9005e0e12515c0630439043e0b6810e945307c41664a27826a00ac09c402f805e0d92053c215014e0862512c1c9036e0d2426347d98cde1f62264c36f0991288e222854512fe02a2510c25704b6068a50fc1bd055d080610082c2943b13ec2a345718ae2150250dc1d50425206e16d881a94330b6c0808138942f0b6c09d4a1583d60b6c1644a13835215a2508c28b05ba0852507c28110e503ee07d8130941b1fdc12e88ae9417141c47d4a09813a026423a4a0786d21042502c2950549280e140853494030a5444f473584da13fc39a49ff83060472100c201023505d60ba810c93fb111423949fb8a7e10524fcc36911bd27de08d89f58186032414349f383b627c6180891283ff0a540ff832493df10fc2a449ed8a92151c1d2843f0bb507fe15f81ff054927ae17e833493d30aac15280c70dfd279e2bd856b050e1bfc06082a6897b075425e49e589f2151a4f1c5170a261f724f0c2ab0b4a0a9a4efc0af01e927760f882ce8a5b14b42a849db87ea10424ecc30304ce0ca24ebc0b101e925664ac857a87a70f641e945338a7a14cc129837293ab081408f49d3830a0ca24e8c2890675273e180812a939b071c45e49cb82fe0c9a1efc3df0775089e12a82269393009c43a49c7835e0aa2113c1a1044d09e61468278938b0a5418082c0871b0f9c1c649c385aa0b324e0c29b053a0a1a4dfc3010aa526f622e854e91ab104446a854e93770a1419d425d84ba07d24dcc4410a9126de0e681d1037a26ca4dac1d10b9126ce32f880d0b91269e33c80df134d26c633180df0c0526be06b82b4935b11141fa845d1162104c08a847293571bfc45a8324935301f406b815a934f19e406b85e8934b0a0c3dd49a382ba059c23949a1855a09024cfc0df01ae17da4cec2470a41199e33387dc93370a1405249999246265e0768118932b09941818324932701cc0ad499183e2130a300c503072618024c7c3f7080926361348181065517760ca854088971774225498b8cea035c06f860c9313112427f8544930f0b444a682af03a207340de85c901ae197a4c2c3bf078611c24c1c343067e10124c0c1cd0d4925fe27b8543101525f649987dc92f71abc35487dc92f31d5c39587dc8927124c2a0497787421ec2487c2d10676243c19b4975857e1d441604973830215aa4b8c073007925be03c83ba92db01cc305496b8eca005c00680150c1518863a7862092d30f9c243496781ce0b2a4b2c309060e15ea4b1c6ff0bb5258616882ae92bf059408c495d852e0a640d585691169256e19589598afa0bea4a2c04d1289255e0dc8873002d255606b80df0c0d254e123855092a310f4239494d85a20ac24a2c181023d24fe024811e92730efc1e184748bd70e8c20543a1880e0e84204444d925e15bc2bf85eb0bea11941fa87fb080e0e842264935925e1192499c343067e1022498c17b02ce0462497c3f7086e101a495c45d01f124a61fb843d08b610e22e0c3f507f2170407c49278ade15ec2e3828707f2101c20483a106ad248e0af81610aa524762cc818c92370f141e1854e8fc70d0c3f149178a2e154248ac691001a005c00a85d0921f0c5413d49078a2a153a480c16d02ad02e605c80e291ff11d4296855491e70fdc21e840691e30d642534621801a1882472c1d501ce0b3a3ecc00d0fb123561b385110981234622f80f8916b0c0c182856a90471b3c41148b381ce046a44dc2c9059a05cc05b810e90cf1bac00b800d002a180a42ec25b033a07da42dc25b03ed21660e682ae909f0dbc3fb84c104ba11aa426c3d707a220fa425c56b0b6e0daa41fc45b08be1f7241bc04d0306047a05ac3f901d202d2404c00d101120be1fc84069047005c00a800d0bf5203606b82b087a70f4c3ee4809802a005c2e447df84d60ca23ecc017002a179a310c0170c411d460ec87508f8f17d4232475183ae22b239ec4ad09520ec41b04291810a0a4239cc06d046d1cd613384f90fb91cc60ea82c301ce04cc10781348e5b154c19383250a92058421b8465013e160c2fc4729844606cc0f181a28e4b0c3416c833511320404165472184fa0b8c19a471d850a155c19c471980c20fac05546ff852e0a642b446e582860c64179466980ae02aa139c273050619a2364c45b08ba17842b685710aca1aae24885408d171a6427e869c8cd3201444d80948c8f0a5416046298e9e088c0068621802a17da309c22104460e6404a41d3847a08dc2838017001a074a307c705001a1c1411180150bf9006631980188c1b18b4306460b8c6a182a303c6110c0d180e30d86028bfb18742fe45fb8c3217ea2fbc6290e41)))) (q (q (ReplayFast.packedGroup 6 0xc1c17981451002123c2a080b300ba19341ff80ef08fd01761e483c7099e12943ae84e106962a5439f838700ba0e62400c3950ec21ac452f85070eb213dc2a387d9045a0bcc0a282950a8a111c222843f05ea1c14348871b077a178432684cf05521d7429080af152a153c1cc801b0d91193638d81a9035e1594074847f8e421932116c6b1139e1d843b284f7045a2384486822d11c208c411185070e0a1d643b284f709a21cfc400847f151e1b3a23fc395124211fc4c84921872a24844c845718ace15c24f9c29d01d20b0a4e7c75d079a0f24260490d8aae24343aa49918fb2055c0ad814501be0e62486c8bf0e9d22ae3c78a530f091a2e5228a4f0129137e12784df0016243454a8017044629fc53e868b0dc920ee240869c8dcb1b5c27186828d1706e411f83b50d16056a127c011044629fc53e8017049e1b9441d84d314e51a863b986db14761e22269c2750a1208f2127c0170022088c53f8a7d049e09cc46b823d046e237428481a50372056c05f84d30dee2a8c37944d394de134c3da86d689a722ac36d84cd0db1093e00b822314fe093c0d9883b047e050c54d424f89a629fc1118a99002e093c350826305fa1a1c5498509047e06e454186828d43088c46b823d0a122a4a269c24f002e00441118a7f14fa0bcc0a1883b0d0e1a14350830109a608f42848a6e89a709d4544424f844600440fe824f132207e426982f30286068c13a81b913e5264612780171532088c53f8a7d047a08dc28481a503721c4453886da89a7093c00b822314fe29f4269823f0a122a9a269c26305fa2a641118a7f14fa06e44c8870d09a61c3a4c8c1fd150d093e0fe8991139d07e612781f8939f00441118a7f14fa2a145528a9114ea06b436189cf0dbd29d653a8794950b2a3454c8a7f044629f4542852514e12a9e3cb84d30f212a1654286d6954b069411b82730e1a06b43624aa3899a1bd2550c0db056d2a4e17e8a8895231e3c0d686d89343137c005890d152a088c53f8a7d0dae26460dc82b50d170abc06d82e889bf002c4868a99044629fc53e868b09be06940d6870d05ea29a44c844df844629fc53e8a990016268426f8a7185ea281437b8a930de5137e1118a7f14fa2434386868b1342137c38849a1921a2a541508a9914fe088c00881d304ea005c0a18509047e06940a98157017e26844eec0e50e0d1a2e4868a950016088c53f8a7d05422a64343868505ea1a2c0e9826310c61a82345ca950d15264611b82630649002e11186e50022002c13a82531321002e111800b11ba005a005c00b044607c40d181b914fe004c0ab815b01c60bbc0f889dd02420b22486ca7f04460044005801304e608dc0dc890d0e4a005c07188dd02b524361118a7f00222a6454a8273046e06e418e890d0d260294341490d952224341118a7f002229f454c8273046e06e40d2831d14e2137c36b4a7180221ed45384a91921a00441118273152a29fc11b81b903a60694548490d844629fc0088a9904e602fc0ad843b12192a7e34984e30edd2a76065825095370ed40ab47a987ea1ea2129c25308d52a6654d8a9914be1e7254cca9b0022088c53f8a7d047e08f40dc81b30d3e1e7413a81430dca2a6405f81529537088c53f8a7d09ba1e4a0ffc2f503fd2a6636e879311561be254bc2f50dc12a560f288d28d171a2c5474a9385ea161241dc01111ae09fc41d4a918db61ed437b4a8f85ea151a546c4d70e1d27ce3cf86db13e61c42545c78f0db222ac37a49f38f2e27cc37b4a898d3a1a84095869a94fb06ec53e823e950f2a0c36b8683150b134c36c4a8195020ca2541c2f506492a060c28325105a18fa53fc079002d074e11e850903a529f6285801694f71b6c09586d894eb1b5c379878f13e61c32539ca6f14e61e3c26b879094e7134c26f879694df1a6434e84cd0d35268617a82aa8f5b030c417422984520c7435282850df21eb438e83350de229cc36182dd0dda22fc27b8a6f1342056c03c88669343052c4d04a6f82aa0bcc1118a6e94e7186c538c0a50dd91eb635282850452186c375880500da055c3d6850910cd29be5378603136203641734a6f81a6035c173422994e608a21dbc14302a508a61db85570df210ec19c82fd0df6151427b85510a2208a21dbc6fb14e21b0c53783b70de626064c082b4876f29c437c86f10dda10ec2a4854514de0c7437486e30a0213ec1db8a7494f301cc1204929856e06fc35243b79252114409e83b702a529de2a9824d0a9d29d62f085bf8b7e0bda539c2850d4929c637c831d01ca1bb2537c6a514de0a140a8843b14e208f41208223034a180c06980d70c821b0c43286ec94e30ed44334a6f863a037c36186ed01ca1be2536c0d5119d29ae2bf859301f129a63ca83010de5299e17a89e894cb014408e4a638356069c2b445998b32062a530c1b90396182a469c1b311a5297e284896a945b017c09846c98fc61b224ffc04d13fd17061a185c0816b030c05a49e387920f3426246c987861b22493c933124d11361e1844c909b0f0c42643d3878a278a1dfc3bf07a520fe1e1883e87e707241f949d185ae2742333c66d0ccd21862158860941f142450740b5853a02d23e5c27f0f952006516880094bb1414478495581b62552404c6b110110dd60228374865b01141964a5b82b6055403981450bb129563b4800d14a9) (q (ReplayFast.packedGroup 6 0x164405888de939726543a981131246166404b878b0a9210ec35b875900f2056c0ab812d05dd148634b842b09da1d0a0bfc6d505ea1e2a00dc4b30572044c00d83770856148436386cd0dbe1a0c36986d108ba0fd453a885506d6173c2ea8595103225c40bf818714e62654425497188e6052c21e85b2903326f441e84f5060a275c2a04521803610ac1bb84b30572044c29083990cfe19c407a88190ce5148600d842b06ee12cc15c811312e202243d080a90eed022607a89cb0ed61d3438f86930eea11744ca8549151e153c21f844709de022429049cb815220643c04971872a01a417a84df0f02278c22e89a90c1601cc0ad8a7312e1206622e8a7510aa0dac40c80b081eb0c144e540b193be03d405882a694eb11744ed484b8782212a357c6b50d521abc22e83f510aa10441b585cf0baa16545398473029610f42d989bd107a13d41828541053203d2539c3211079006e00d8a718cc226ae1cc89ab0ce1294e21f844709de13ac29049ab815219f200dc01b0da2006c3b287750a9210ec35984df139e26a41d7c15b005301cc2fb401b8036249436f401b885e040c00d812d01a6036451485fb1476278a00dc029025e006c26f806901521afa034c8290d45006e4d4842f0206268452980a90dba1cdc3b186350c16006c04a814312d601d40a9401b8036025c034815b08a20ebc1d4803d0156069413189ab0549294e4f78a5314df13b43654a5393de0bd451cc4ed0e9527be34182f50d3d27ae0bf8472805310bc0818a3f059a0b2c09881f303e200a404a89a913d601542fd82f50c1527ae18c89a9012a0154054860a805302140b7802885df050c51f809505de07cc16449e381a6036430549d181a603642f749cf81a603642fb49a981fa23aa4d0c1f302e30c5c16740bd821205c405e472580261c924cec03909592386006801711c1022604487dc9323050c04a4971887611ca4b3c0d900aa04ca4abc103100924961ca80a90f41244606c8970921f0d6425648e1802a181a17fc2ff04ce0c9245ec00d002a005c2ef48bb83e2131a412c1e3104922660e480690079218e030813a905b018404a480585b628e223dc53508f614da3ffc4ef13391f6e06985fc8ed320b432147658e0e0bd43ba475d801a005400b85ee8eb3005400680170c191d1627684e30e891d5611486f68e9f0f6c2384735802a005c00685e88e4b07c43ed468b924a1a020bac175083509ae135832a8013002434544df8012137a127c009049d134e00484d28e3700244d0400b8012002a382c0090ffd074e00481d28dd7002453e46cf80122a62358c00913a109e600482788d2300244ab466f8012243a006c0090019005600480148c4f002444c4273801209ca00bc009002d156e004872486270024189452f80122442286c0090a5d09d6004827484f7002413d43ff8012201204ac00901290f2e3cc82f50e1d0f1e54b86f882e305c420f43bd80f208dc46e803702b50e7641486a6873319f417a8664872b22ec3d0420d8196220a085c0090ffe0cc408582c6829711cc1ce84748293164407c4093869e21d2048c26d065102260c3806784da0caa004c7650e9e0024033870511c2189c358827d014a223c367400980ce1c14470862700121b3c358827d07fd00263ac80670e0a238416e800909fa151421d866f01120adc06b80df0ffa0e62044c8e101120e540da81bf038a26a41cc407b84fa0292033c07b00ce0f1c3ac407b80ce002429283950a1a0c7417a86cf0d6219bc47081bf0c4e024404489af056a037c3098093029608fa033c8e100ce1bac1e582f50d9e02cc3584067863a238431380910112019c17a86cf0d6219bc0e3888b102a035c06f86130732024c0a581a3041a08da033c8e1077a071c033886304c61ac40a488e10c4e02440448395048208e42528613135e01ea033c3bd078e019c3ac43cb877a0f1c3ac88bd0d220f2616987d0878f161400443bd8d9e1da41e58301060a0c0c37583c90eba2a3c3b4800909fe13e41e380090e360ef4483832b0a9210dc39a43c7863a1c6c1de83c70eaa061c4f787dc87971b3c3b4800902561d741e486eb122607544f143c9917a1a441e487d4878f002429283c70796156c47c84868f7306443dc454b89fe152a431c8630ed1248606f807302b1019e44586b08053054c0148066921b117442a4761818a0a9a2d2c12d055d124603980d902b507d6248819a834306840fa400980121ac21e6c5a510d500261e683c700121d8429b828111c31a4445ec3c9079a136c260875c911b03f416648138dfe0a92403c2d50561200611781528e7f0b543de464d838229e2252c1c10062090223fc1bf11790ffe052874e845b259c08c420f93d620f2004c009041e138c3ac420f8ec2141c358414989ee151a02ec14b056900263b086b10012141c3ac89e3099e1d72004c7610d621a44004828111c1002634887610d6208b402e86cf0a0e0a040df8091011208dc1078807001200a40a488130125083e0df875907920f1c0398365111a024c0a2814b07320adc0f2820f0eba0e1c268873e8127024c04882f3063602ce169881480bb07543b086b114be1a4414084f70a8e0bd438280b300ba1baa059c2d7093d017627b87610d62297c28387590ed215142a382f50e0a155c3aa8445087e0e543ec8691045a0a5448982c305fa) (ReplayFast.packedGroup 6 0x19cc22e883883db12cc0818421059a0b2c42d832d03da0c6441681389443048c00d82b9022606244668a21145b2a0c3684a2183120ae4089880712a31b4c36e88d31079233625988cd15121a4a466ca3b10b9062608181348247048c383812305aa1b4409181890d250c5e22e8549088e10fc28d854f01ea14643ee8187065607de05184748313048c0c484b30ce2273c12786b28313048c0c4810309662a320c4c189024619c20c4c1230966006c15c81130d662a2402bc24f00ae0c5c0fb82ce8247048c0c488ab8cca12cc06c80d30bfa093c353418985aa048c0c4866105aa12cc06c80d30bf6093c35148998dba01a4054418985aa2aec51d81230966278c12786be8247048c0c480e70206243438441898246006c08982b911321c2422e88551396062244cc7030e26111446c8a9883ef07dc0478469083d0c5e18c8317105a04ca091c12307e6217626d869e82470b5455e82d502461ca626d86828d5f116c4a841239572048c25981031476023c18c82cf03ee05c636786be8247006c25980570d5e016c09180bd02061084416834903da28841674123803612cc02b80bd020605c402d8123110a0d240ce8319059d048e02d810300361084091882c8d5f006c0b8c1030265048e1a481ed02e1015e19688848037048c3bb81230f1a006c42e86af0f060fd42178057017e22c43d041b38366084c138827f0129015e032889901fa015c2ec87290d81015e08080650c6e0b6c3608057038202540f3821891330b6c09846af88560cb408182db15590fce22e8aa682ef22ac3c84125856606fc35b41238d5e006c3c3885d02ee040c07e8101024604941ba842f0cea0b6c31684cf0f0a2094306835d11320fcc13c8a3682ef05dc4668a2d0cea217e06c885e945b1ca435b48cd85b610bc032813082ef0b6c2158811065a05dc33a8ab310bf034c306484185b6200c48682b7036a07142fb4803856e06d40e285ee8d5f1abc42e82db0f7a200a41ccaa70cf9200e16d88070ffa255a38cc45d0d691abe00d87190d5e115c22e8709020610ac19684248d5f1c6435780e702061c1c42a87088d5f1c64332871910ba0b6c41c842f00ca154c17e88030d5e2adc2fe4839803610ac196885d0cca0b6c51f883910f20c6404a8811145a2acc3ed471994fa217416d801b1082010408180fd02020494217876b0ee211742a9890705fa1dcc13c821d106a17dc28680330e3116c62d8826e908329f442e801b156a10ac3b587710ce20b6c41c88410fca28b44e781e31006233417e885f0ee52ad653e867100360cb453e885d085e0b6c40889cf02ed29f653e842b15762af422e887d15692af63698a3b0f012aee3308ab9947619f255ac85d00ca0b6c55a8ab781a604c255ac85d00ca0b6c55a8ab102612ad651988029563278c06c8a3b0bf529f600d832d085e040c53e8ab0956703640bb4ab190ba10bc5198878955f154428d8519107d2ab61658425063211a20bbc10305b628fc16582cd04b604c402f817701292aae39f867e95530b5440380d501ba183440f86b688df11bc1934a8385aa201c06a80dd0bee207c359485d9506006c16a82b1055e048c4e1885d05952a9e054844515212a962838aa384ea090242dc2cd10b60b2a54dc799079602a2541c01b15061c5438587130e06044c54d870908ba2a64222870695371c0c089810308561c1c196844514fa2a6653b847308e2248c54bc0a112912a0e00d8a830d2e136c3c34a93864a0c9c1348598950729c400d82b902262a0c36f86dd15261b4c41e86d111a711144694a938dba040c21586d1065a02a42228a7d1523154c190847295072a0c542c9ef0d3e02a434949ed93da16440584a8380362a0c542877700362a0c5428a8d8572044c5444a53951e15244ca8a530a9d1c8e1a083430e4611742084a898ee21dd43b5874d0e3e1d942a4845d01a203d44de8447087e104c28c8a878b66163c0584a85924a0ae40898a3b0f0220f435f88d3049e10ec4f1887712d52a0e00d842b0f9d29fe2a98a7d88ae10924efc9bd096e15020c4c89108e611c44d189df014216442cd818894e7243435a482d807e20b2484c00f028a242404a48d3930a0c1422e889110aa11cc4ef81870b2222d212fc25f098505fe0de81d10bf9006e00d88d302fd2916338890d0ce5275e3c0890d0ee905fe0bf801b05aa28a4403895781aa03742f348d38246201a43ec0e710a905fe39f801b82fe006c332430b8b861c2200dc17f0e161c5400d830b0e12117416d81eb059a039c42a870686170b6c0f58103111228a435785fc82ff0c2c33a830b003605fc1fe842f05b607ac081888914521834357c0d900b204c2185c01b06161abc36f477981b217ea357c2db12ae170c369430b80360c2c1fe8957085d170e0f5887d10790ff616d81eb00ca086c131887d06490c2e1ca801b12ae0c2c4ab82db03d610bc35988d3059a019407e881b038217da185c2db03d612cc15c8113085e0ddc03286af043609c413f84c7008a291404a40d18a7e0ff415382a50356069c068401b80361c1c00d870b0e2a12cc15c877906ee10ac384845d14ea21541b585d50b8620f453b81650615272e22287128ef3006c290c53b0d0d006e00d876d0f1a05fc33a86d50d2e26543a984b30572044c290842f0ef20ddc4e5832b064e09a418288b51096))) (q (ReplayFast.packedGroup 6 0xe24301431781a60c5a044c5ed011219d22f6c0890cca022432e80890ce219f41f9867308561696276866a8b13222c0e685a4824f1a1412f86948113049c385800b0de21a5c18080890f161adc0ff86d501b60adc0e581b9101a1832093c0890016049c34386930b1210bc34f8a3b0d06036c34082b7062e137c0e585d08b131a14180842b107a1a5212ec0d901a61742093c089024e09742c487bd0d89162600586e1060e0c24383870302261624215870908ba272c2e1c473152e11c22c4c707085e14ee38980e501520e7426f83a7091b03643ed43a789be0c5c4c985fc824f0224005825d0602049c3de86c2824f002c180812684bb02243de825c862f03fc475425d84ba14ec215883d0e11097612e842b107a0eba12ec4ed062d05de2b3858b019d049e3768a3b0df10226096808900160b94093817683ef131c260819d04b905de35b88eb09be0e24306408980160b9404481768313027c0fb4177824e04b447581770bfa137c353417787121a9a044c00b01121a14180883d01121a54215868d02ee138434c417f880a176c01183f90b12033a0bbc08900161a140c482e4811305dc259800b022605fc206845d085e0ddc1d38301060a0c0c37186e90dda0fd442a8a7506d6212c2e785d5030e165404443a7907a05fa1c4c1cb0569097e22e89be82ff002c172817f04bd0cb64e082be84bf097c185c4e30ef5097e215874483db01cc0ad88a7007906ce35c834f0d5905fe005817f031304b444582b503a206f435a8127025a26fc22b842511d60d220bfc6ef085613b43734177801605dc22e817f0e1e26fc37a417f82ee117400582e5024e04b40bf86e10e0e0fd42a98855057623ac0b8870d091a15020bfc1770016044c41e83010dda234c37c41778016049c0bb870f0efa1bd42158301065a29fa0bbc7cf0856136c34a417182fe0ad2091c88b0d01034618089808017002c3bb800b01a22aac36f40d1801624943c640bd86ba006e0e7891080170344385800b05b602f400d817102460c2a0b8c0d10b861c2a068c00b05b6034401f805f02e207ac0044171801602f416d801b02e2035407e813482e3006c00580d100ca0cb444280bd0c5a05c43c384cf0f0905c6032805f00b200fc16d81710bd2078c004417185b613642e285ed03662042068c0bd00160b6c00d825f01a21f5440d81b5038a0d22068c1770036002c16d80bd04be28fc0688375071206240b887850f1213343c3417182e219b422e81ed074e13343b943a7899a0fcc3ce41ed920e1e420c4c38905b607b41d381c50439034616d81030312221440880d08bdb036c33541778036002c16d832d110a28fc05e85ed0c5a05dc267866d8e7e19e2316c2db0fa117b616d825f03da087441a81c5038e17a426785de84bf035407e813683db286413c41b381ce21020b8c67305b6036c0b88802817b002c00d80bd03da097c33a81eb0c5a0b6c3368a17020206cc42f425f83d618b416d805900be0b3407e81010c1a025412f85ec83db02f43c3862d0016006c33a84d90e86133c0f68784836706cc35b466d85b604e205ec00b05b6006c05e88390b871994387800b003619b44128708817b002c00d80bd0eb60b6c2e183ae878328ec30540bd817a29c218bc8ab0d9502f642d800b05b6006c51f82db017a1b6436886dd09b202a4365806900ca293c127817110fa2ac40808863012902f61d7845d017a1c8c26c88ab00ca21f407389d7082e0bd41e0831690fb0b6c408887c91571d2c51d874090fb05c409b8ab1139d216e005801b0cda29c241cc75b0615209622e870710fa0b6c26c870100ca04e240cc0d90bf91fbe0f58a2510351d6e0f582db020622144448811144e0d223acc0d30bbd19b616d818901a619b21c4c06505b620941c4835d101e03f409c466d85b6040c0c48885102203641a441ed85b601940b88825101e036409d417181fa034c09b400b80162aa4005870b0daa1e2c33a86b709be217c0f6412385aa040c0c4842114520354068c0dd0691002e005870700161c0c00d81130e26111454c845708ba1c24081841e8017002c091801b01a20b5406a80db01ba19e40b88a4501ce28a44ab417182061084514834881a3002c02bc05701b2034c06886d10bf6137c44c40d181a2273c26f86b281a3034c51d8171156102f654d87708017201c0058a84811320644b8400b900e0ae4089800b081a117439180890cc219b455d8399017a19f2044c00b0246006c04486dd07e61b42044c11305721d64206872308ba0224073885508261d940684089881a1c8c22e82b902261d6c04487ef14a61dd23f7ca3b11d61fba3adc8eb10711d66206872308ba1d6c36c8a9b0f320f2c05eca8f0a9e03d406884ef13da104a005c00b00af2aec338400b8246006c02b86d90da6040c05e86dd001602a4368400b934201a400585fb000e1d6202bc12300ae0ebe55e876a80af006c08180bd00ae20e43f78a3b0a9210ec359800b075d1fbe4d086350d7e002c3f74839934201a417a800b0c6a1fbe305875980e6259c1db809480af040c02b86ba8247048c3858759096619d442f824f0d6d1d663ac88070da91d6633a86b70f1607b617a8549087621dc3ac412383da22ac0f6801b02460624384845d0e0e062438487ef10a907b6510812300360ae408981ed119a28b4089895101b6) (q (ReplayFast.packedGroup 6 0x7436d8383850214f21bfc63f030a11dc1e78023152213dc36386190d060bac1bf82fd06021b0c22984e90db609d429e437f88ee0e7c3ef80a30aa22a0455787fe86db07140da80188687035c1a14353878a06b21a1c0df00310cfe32e868109be035c06f85d085470e0c26c836c848b06140c380a306520f141938551048e2562106c5b90b7616442b4856d01f20a6c24941ad92a616b200ec305060206144ec847308ee1eb41ea845d07b222d42c880f9023a046400e857480a70ca413680528007002c00187070e2606b40d2870b0c861c1c22280cb117e13dc205834b094612c438641ad80161c2c3218a9d0e2506562c1883f0bca1d3a0c4c4ff07a5049e504811c81eb1524153844112c501fe1a9840a80a70ca4211845f11fd000e00580030c9e1db438f874d0eca1dd40c2832b0ce2098c07a87bf151e062427b81a50d6608e443986288007002c00180530ca21d4c393878b01960a9c2a4853f052e0a642208449055621d4547802709461bfc46385db0b4213bc0d88551131a22d2029c0531476032c39b820d08862282029ca3b0cb1000e150800b0ed20bd41cc839d01961e2c39b8763030a220c08f80530546007c0018301057e2a0442b824480070614065811f05ea1cdc3b18053003e0a8c0d28883024e0c14181805100fe1e4c001804f1156243c4b54003860a22d42c885a30362000c0ca87c101f1014600f80cb035a013402881a7124d049e17a81a50196061408f873705422a04131820500fe1e4c4b5850b10e5024e0c3812680a7032c0c2811f11061ed443282a90886024c271805285cb0a643b04127824e15420c4c301030a0a9415589e9052e0a6406388b5050e026c0c4858f12560472106c185116e1efc496886b041a0cac180820500a6024a122c191048a22b2049c53f052e0a6443a8021050e231c2c785c706ae0dfc1be847514ea234203fc1850196083445b80530e320aa40d48093060a170403f409381960aa40d48719041a01fc51885c080ff21d424e854080a714fc14b8299012621d41aa82870aee163c029807f125628220bbc7ad14c62192092c45b0aa502be1a1833f0e3e21d4322402388b62a4200dc0230c8e02bc092400b8036002c37d878d0f421ddc49284450d821b7c39d81130cfe036c26f82b51116072c3ca85d9015a0c5c0bb878307ea22444438025019e162c355856680af015c46f4125864a0c9c489809f048a1ee202bc5cf06d5006e00d870b00161bc402b878b0ea6044c33a81ed0daa0b8406d812483db0c0417a864703da27c2159c0d5056507b61928327048a027c0ae85988037015c005801b0dda1c1c3ba867108de0bd4097c6d10f0a1aca00dc05700160b9409787430036097c33983af05c2036c15b81bf0d69006e206874302261bd41e0801b05c206fc0f682b700ca02fc29d88b1088a14fc1d343c1878226aa37ac75b0ef914ee33e80db056e04dc0da81c501fe182a296c0bf056d04be09782e58cca0b943f486c501b60adc0df86a685cb1c4c22286650e06044c54c845d0a761c22097c74305ca04bc37a825f0a5a19cc3c2c2e10e3504be215877d025e07b238dc1bf154107b600d81bf056e02fc06a80db01ba179c33e866b143e111444086768037044c36e86610d8e111438d853f053a0c5c26f84050bf605dc1a5805900361b5a097c2e1025a04bc33081ed062e137c2fd477d8cbe22643be80db056e22640e281b5062e17223bec2e111310b961508abb0eb60b941e0c3c100b203643be42e585420b923bec2a115761d6c0f683c08eb728ec35f43c1862e137c1e041ed838207b23a1c6e10df2198c3a18a3b0d86036c494474385c228ec36146e385c21fd43fe86e30bce0714157471b84be0e9e18080a3030e0afc1d382c082ef14fc14d8407080a0d540bb418788be27aa093c32908ee091c09340a3830e0ca405184768e3303344e346e385c21ef22f6c2e10fa10e9e1e286e3080e17b41d346e3878a02bc07b85ed8b2615fc1258550878b0f141e185548b8701640e082168b631b0c17087fd0562296406a860280af015c385869700161bc43c581710daa19d406d86b70b4b137c15a81cb0c1a05140a9815500f21142296c25f0da511be180854908de26fa211c3d30aa10e9e1fa83f901ed0c2e062882e83ff06e42f34171860207fa02bc0570d0e23dc02b800b0dc21a1c18583070612199438387030226272c0b885c2861723dc33287070aa605c622e8709062e05c438980a901ca0e741d384df103105c636280db02e1049e05180810a5a16c2044c1b91055015e04485ed0602015c32e883d0aa619cc26d84570cf2108c2d2405780161b8c09386e300ae036c2f68719137e1174185471991161bd638c89be8dc7015c06d86e30d020c5c26f83890ba11b8e02b85ed01121b8c26d8301137e115c3a2842309c61e3a371c0db062e222c316c2b5037a26d2211c36f0846039c336405780ae17b4172c25f075d015e54285ed00160b94044805709b60c04044800b0e8a18b41b787d30cd9015e26d82e506021bd43718057092e226436c871b14191bd636881ff0ee91b8e5378057938a039c02b81348cdb0b140ea894e8c5b1b6435d8a8b138a0c5c12780bf01ce17a402d8136817b016c05e45ed80161bb42f683f30df117b600586ed0cc61bbc37c8a3b0d861a9406d831709be) (ReplayFast.packedGroup 6 0x7437185a98cc216a435145818b02151a347c25d0c720e0631f863d037e137c1c0435380ca0d4a12ec25d0d1e1e72226c5510aa6145c226468f89d21a7a24ec7630e6e0c0c18283cd019612744a28321116a052445b86ff00a20aa21e6c67d0cb21afc36789e30e35097637d82f504ba1a743af87330e860f3434747438df60974399875f0d3a0bd424e868f8df60974344c6570cf60bd42a486bd0876137c2c580d901a6006212ec2f509d21a24347825d01960a9c2a4853f08920f544e4886a84bb13a431d82f50d02152432e843b09be245403c825d02b51c9e35f867d09be09ac38dc96b089e21da381c43b110d1bee37d86db063f19ec18f801c8b17137c2c543d787ae154a37dc01d09d2124e3508682863f124c35e42d588920c7a09ac0db026907fe16a80f9100e1cfc3fa82af01ba07fc32f46f58a16208a378c0791045014e0bd805280cf1bfc4f385a300cd0f361938995079a168a02ac05501551aae0a281568d4319743408577067e11bc0bf45e58f8a1a92127c679049e1aea2e0c6610b53137c134853b089e208a2d2c1610b31168e0bd897284d709ac33e449389be124a2c5c15502b6051403980188b0314ac1924577867e0ad22b3c6770d72137c52082b5039611bc2ef453b89be056c0aa8073028a17ea299c145084605521e6c3cd125914b601386fe893b2634496895d10d5124e1a182b5039611bc00c424f849e269c15a81cb0bd211be2118453949201e400a4423889e00521f9c679049e269c44543d98cc626bc4d882b48037057400d43d7932a0c9c0b08a9287ab279407a43af81ce040c4fc8780873f19cc26f89d083cf09e41cf81e704290e7e13c8a2b01290dfe21483710fa90dd621680650fce04dc081837486a7036c09d432986ea1f9a177c8c905de0552134c0d30ef1097e0da860a841b19dc38d86b8835b0fd4503417f82fe06fc0da81c50b9105fe34081cb0372174204ec09f0127091c2d64053830215ea00ec01d0d6e0c7400e80030daa19d426f898b0b49008e0de84a8803b0c740018023003a1b72011c31d0006027400e802304d20dfc0c281a50e6e1d8c19383290d5e0d4c05f80c301920adc0bf825f0126110c20080530aa6117c0d68857041a04721a9c1850d5e0ca408f88570126110c029855308be0d4a1bfc09d004609a40d282b5017e06144ea89d284d30c74005801d0cb1008e04e801d04d20c04011817f8df20b4c34f4023813a007418e8023034a000c15a80bf030a24e40c28305060620dc08f857b040a256a011c31d0016196200ec31d0006002c222817f0c7e06141cf8023063a002c001817f0c7e1b34222809d034a0bac44c81fd0cc200741bf86a080470c74005800302fe18fc0c28445013a06942a48545113219844d68187004611dc369839f09be13dc363861905fa0c0418186c3075e0b2c22986a1021209d453c85fa874f00d41b0437f941e208a0bfc44502fe06141bf839f812611140c285530a8a15444e980a3130611dc2778265073e20fa1bfc17f06fe02740d28301074e0f0e15a833f05a61a9433184df135e26c21d3c2b5017e0c141818301088a0fcc41b88830f5a246c535417f888a027418e800300161914325863d0a92151431c84df004625544458653094613ec280817f08150e064aa82b486ff0274134c1a5055d0916296840a813b0c7404e41e185620abc19f8037102a1ff44d941898cee1ae426f8a348293032449f40f98c720ac4122863c81a3073c552409d8016000c2ae837f01a20624180826905f611140c28303060a0c040fe88bf12360fcc4c187ad003a02742228148813b061423b839f079e1abc3d6898309ee0c0c18283010c0213c42798381013a0f5c08f811d017e032407c858f0b2616044fa85a906ae101429f819b03c212cc29986bd11161e421c0c7ad030a0c0c1828301116a15bc2c885e301f20f6c1c0811c85f70c0435f86f9037e0b4c33e82b709be09ae06b80df0c1509a631e8641037e0b4c31c82b7048b137c4aa418983fa06240c28245088a024e2a983c3012509160c281fd0e6e1d8c1228327088610f441e85530652014c22f83530136047c08e80c901861004106c20d05f5062632286590c7a111405488bf09ee15440518023030e14440c48a030cad034600580030aba0dfc13483a7030a0c0c182830101a21a7c34086890d1e111445f833f11161a641f987ad02931abc23b83d50a0213ec04e85db02920472068c0d104d50f5622286af063e1f741e0c4fb0a890c7e280854481a311140c28303060a0c0417e80a9117e0c7c48d89ad0f5a260c3578477073e0ebc1e0804d13fe20dc10480e7017e075427182cf01a21bca1e0c303060a0c0445a85830b22179407c8a6507b50ebe27c83be84d70614181830506021d8c37c83af04d6138c3ce86bf0f8a1e4a1d7c2fd063e0bec2dd857f009a27fc472820884d3002c001855d06fe0e9c0c282690d3e1a3c222809284d30ebc4e9826504d2098c3df8185078a15442a9851108be15fc2dd82fb07aa0f0439943d5888a154c2a889d304ca09a40c288bf09de20fc1cf84768783111445f84f714ae14e21d7c185075e1a7c34488bf0aa613fc22d8052875f06143ef43a78c7618e431e84df12aa222c271865286ff18fc36e86cd030a111405488bf113213dc4d68477075e0f3c1bf81fd0126))))) (q (q (q (ReplayFast.packedGroup 6 0xaac18e809d078e16c2174c66b0d961ab406d84df0a661714039844d02b507b6220898e81f3190407c83630c9611b432c81ed0c720e0431d40f98c820c740fe82e90cb205c407c863e85331af415781cb0fea0062136c28f06c611b413687570f26166424e426f848e0a62136c35b007a0a3c1b1846d093a0a84271826f0cfa1a7c16d83fd00d2137c4f1853304da0dd430587990e9601641d7813087fb1a7c26784e10f320ff43a5426f85560bd40c5c551064a0c9c123809f124609bc2d7818a893b0d6c147836308da1a3436e86cd093a1704034468d83fe0d6e147836308da192c32c835b0b330bd424ec2ab07ae02721adc63f06b60d8a23ec00f000e181a1adc63911c2113c347428f86c60c741ad843b051e1dd423e86d10eca152223ec301051e1a34376428f86c60d6c147830108f90a3e2cc836306b610ec24e879303fe0a3c36b449d807a16641b1835b05fa1274194868d0e061b3c36e470388761c0a24ec59906c60d6c21d82fd0d1a1c0c3a586dd093a0d3c34f888710f21e02381c54900d20bd42e0468d83fe16661b1835b0c72113c4704363863a002c00e864e86b70d8c2cc86530ede00f433b86b909be22f403c84bd02b60d6c3ac459986c6166418082fd0d1a1bb426e8a9f06521dca346c301007a1a34352866309be219c03c84bd02b60d6c06986028d1b1a3401e46cf893a1a7a346c2fd0652133c271869b0d02197425c891500f221840ab814308310cce18081ff06651a26032881c8b33193c01e863d0c72238426f8079097a0d6c355860686c71664329876f007a19dc35c88bd00f212f40ad80d906c5166618e86890b3201a452180f505ea0e6426f89e302b614cc4b645998602166427086e68b330bf42cc868d0c9d16662cc82fd0d1903d6351866109be03d22ccc03d0cb218f42a3863909ee238403c84bd06c600ec01c859911291a3626784e309c21d1c50a868c8d130c0434481ff0d1f18f431c84df11c2255443b46898c820cce352866301b629b426f83328cdb12ec1624019803206e435e4645817e27822d2c5470a920e9421b87fe8b330bc40ac459580f2055a2afc2f50abd145e07785168abf299c53180c113c1155626f899f1115149e4b58a5f10e5145e4fd889e87f70fec20944bd87c214244b7449b81de19b21c6c4df133d0ca621682db00ca21e4449832880b7016c1ae838c89230404423436985fa0da446f81ad01ce153425e82c6889b113c006426d84da07ac50b805f001110e61a7888684bf071412f437f83d60b3a199c15b00e6180a17fc1bf05690bee15a899d0e79042608488ea82c7058c2a942ef87ee10e2155c52500cd0a661938325013e16920cac985032909b6216837e801328fc004410b8666042a134c4df14b50836170820c81a3001c06842678856126a12ec0db04d1095616f8aa0834309540d040f584d214ea058c4910c05024614c82a680cf0074236825d01621e7401e82670196019c048855312621132033c7630e6e0bf41808303060a1be403380e7059e07ac07a40678196046408d8321054e21ac00f806684cf02c401e879d0ec61cdc12e86dd05f6024413386f90556032413680ef113e1e9c4e084630aa2145c2bd426d8e6e1d8c36e82fb05560324177809104da03b408a89d912b109b609582c503aa09b2177c32705fe014c08a89c105810aae048801d08da11340bd899684cf0974058879d007a044c16982670f3207ac136840d1136157a136c7810f321fdc273874a84cf0974058879d05f604aa0aec17f056d00f6058879d04ba007418e86590556149c36e815d10520e6436789e304ce1be413687810a66182c02c81c100e600f40ad834b0e0509b64f18429062e182c02c89c501ce04ca133c6cf13c618d416d812b0f3207ac177800908461f2c305415d85561d8c39b815d0df2006e4e283270f6e006c502415d8ec60aac2aa87990cb2007423682db03d60c94193826d04ce16543c0859902c2057442a45958852040c4448a29144e182a2aac01d08da14542aa8325064e058413682670b31149e12e80b10f3a0aac32c812b0a4d157e15b81bf0d7d0d4e21683528a4f1e6435f81bf05c22a5415b80dd01aa182a155c65905fa0c0437c82db112603d626a8798816309740fe80b10e6603d436d82f5151e149c06582a70a7e0a5c14c82ab10ea128c2af4527816203d434486da863f15342778a8710a902762a8801d08da027419282470e5902762a98551064a0c9c231809c81eb0c7c058c68f05ea160434782f50162044c06582a70a9214fc224891b10d602bc20489e5004e03d2058c3010d1e09740588a8f09ee13f435288fb14d102c617a830505fa13542a48441151e27944c48301003a11b448d86450bc216cc2ca85cf0be2139c29380b106d6153c46f84648c8b191450a872e8e3718f443c86b480cf0a5c033468f84ba1a3c38d891b0aa615444c485110a26145c048874f01921d4c3638a7b098607540f586c3058a0afc14d88ac8ea709743a981c7037e1d6e26e86b88ea71c6c34785531312154428985170122246c3d9874f926224bc4be40918302024238dc25d06020bf426a84e70e361b0c36c86cb03d61f543fb82cf06ce1b4c3a1c0e711bd1c6e38d87a50f461a9454a81c707b11c6e16980b311261aea37dc2d303c11a3e12e86fb0d1d16062c085508df7) (q (ReplayFast.packedGroup 6 0x6d417982771366202410883e10a6d053e00b844f02ad051e05880e189c61ae2049c1b3081101c6197815880bb019c02e80710a121f6203bc931012501c602e80670246044c0a7865d037e0a041208239044205cc03b80e1001e051c04a80710fb101de03b87d882e719741408123037e08e41108241003a044c0b980e1001e1f641f08071012a0ad405b818b05fa15442888536831719740df81e1078626fc22b817882e7197414081bf094a0ad20a7c05d0162138c33b410d863e0bca070c0e11042179a02ec067024602c400e84df029e14244b58231021a050c0a2800d117a247c48a827502fe017411b861307da02ac0318332821b13dc2a2843b02ae048c27b85450876062c17e855308ae15441a0817f09be248419e80b10bbe0d242e8891b00da078415a83c305a602fc0868173084a1d743fd889f01de0d544e08119058a092c029410d923e144417e834902260254086825b084a132c3ae85e90a2e03bc33642318a1202c427188bc83170bcc1188156829f019c091801d0316108c119817f04de053c178823e84df09bc00e842302fe137c2e882810482054415a428f80e608fa119c01d0846137c09180b1051e048c119826f81be01cc0a94233803a108c26f80b1046507fe17988010569062e26f8067024602c4137818b05d2050c0a281ff02fe1744507828104721eec48f861285d3137c00e892105d2154428883410ba2177c1408171066713842e242e989be0c040aa833f01ae1bec4d8426f89be09ac1378143028a07fc305426f82b201e44b5418b89be048c058818b05fa0c0419082e9017e09bc0aa42e989be048c058801d0232047c43d80e7008e0ca4147832909be2484174432981ae23aa174c3490c06171416783e700860d1c1c3418b824602c42a8851105d2062c19483330683035c22943339242137c2f4892109be0d24260432989be09be0a1814504dd0c7e11782b485d302fc0aa80b1028a137c091828f828609be0ff823389c6177a0ffc00700e6072c55141238246007418e806700d227bc0ff82f50732297c26f82810c9a182c0a28423045b165400a41ff80d200ee33084df1046113c25e8a0f007617ec0a281fe824702c409184e30f2507fe21186f102ad062e2a885530a361464137412381620bd40fe86e481630c74033812300d2062c05889ef038608b417a81ff073108b611986608317019c091806903160bd4330822d046629ba137c91b003a11b44a289310afe1d3c2fa8449112224d2119c4df112e0d741ac80150bf508b6091806903160bd433084df063a044c0fe82eb00ce141c00e81cf0bf605142118233045a1544288817114dd08b60a282fd045a0bcc05f822f149108ce1198156845b0bf41808321045a1b0a0c5c12300d2019c00e867d0dba062c51c81ff89be225c1ae8359002a182a0c5c0cb034a228c154843b0a7e21d41a584bd12d5048e09180670f8a1a0432f81c7056a035c06f85c90316008a091c06703fe048c52e880883ff048c471418b8a0a2022091c7c500cd03d62f6865d01b6048a058c9ef00d2141c0e182810482225c02dc3b3074d00f601e83cd06c500f60c5826f025e152401e843b066603d201ec3010316016c01e812f013a0d8c2a4843b088211242a381ff051e1a9433186ef09be0c5c058428f85fa0aac1478103059e010c2148497083e13dc48d845708ce153c28884ef08f6180413a86a8851f1ad433982e9073e264a0ffc30109da1b9c27684f712360c1418082fd025e027435687170c4619ac18f854f08ae12440ff80971192191445a41ff89be025411084a9094e0bcc0e78145068d062e0c5803d025e02741b186150cba1a042a4843b09be245425e83b306be0d1c069815a80b70d8c097803d00b607fa137c91b06c611b41eb41ff8a9210ec137855280b7016c18088f9007a04bc04e80f503fe1792136c4df0bd1016e18082fd025e0d8c04e803d00b6062c2a4843b088211242a3828f04da0c0421682ab05d20ca4352866309be0c5c30143299236125c08187d70652180426d872e865313bc46c854e85d31ad4339839f09be14cc2f7426d84da1a12147c03d025e0d8c147834104de276a147c91b060a0c040978363063e153c137c457097109b602d865d0d2a040c18b82cf0ba2067425485051229062e13681fd05560d8c236818a84db0d8c097803d060209b404e82ab123609bc50586a484df0bf419482fd05b6224c24b8549088211242a3828f04de1c6a147c2db10d2209c02f850c84df1aa435686bb0c0213c41b4426d85fa1be416d832911261d2c26c8798825f18e41558657013a0d8c31e861109be238422784bd00f20d7c3558396813b027413686930ce2193c18e826f0eca04ba137c09d0eea09b4147836308da16040c5426d813a0d8c32786710e9a0a3c236831d07ae1acc3b286d101b6137c29983890bed0836170868882e30f9c29b409d851e0d8c04e81710d321e4c329826f05ea083436b4171813a09b437983630ca619dc3c981710dae036c35c84df0a66177c039815b089e22f207cc6d906de1b4a04ec09d051e09b427180f906c600f4174869f0cfa1afc14087850dba27c426f81d513c614cc2e1860a85d309bc01e82f509c20ba424982f50b5201941708353103a197a137c46d078a154c2a8826f06490276147826d09c603e437c86850dd2) (ReplayFast.packedGroup 6 0x57c387846d003a1e6a0afc19703161e5c16e869b09c61f3c0af878e83b310fc2a2418b8a4a062c127855883730c1c48b402d805a02aa0c5c7350f32062c3b8824f0f0e06e40ec418b8d7619e40f08079050a1a4443987c9047a269c0c5825702a6050448441e18f3213dc2a2824f0f0e11143b841d98d760fcc3c7416181da046405881610f4d0716188827a837328bc3cb41978cf20abc4068196836f0d542b441af807a1dc20cbc6bb0317072c0dc85e882bf297439a40c182ae0bc41394039823a299a001c6a70e261c1c00186c511ee073415a80bf1445000e00184e30e1a1c4c0fe89dd01821a9c30e84df0072065c2fe8073039e055c0a1815f154a062c11f8241077608841f18292832f05141164039832e137c01c83610bfa0ecc35540c189c61c3435384df01820d641ae819b802a17f2060c71309c61c3435384df13ba057c25881cf0bfa00541ee896e812303040484199873a137c246819789be056c0aa8073028a17f20c9c0650431062e26f80150c1e0a3c2fe4121825a048421040ff81fe10820c0c2c3057e059407b417b8c3a05ce30c82f50c6905c60ea891282bf142c4814159834a1fc410e407780ee0562026c0ef07ea10542b182c3113e075c0ed81d902d2212c1b5804d13ee173a001c0030e29057622e856282b3203450f85fc82a3267c338414f8aa6154419285470a5616920a6c45d082d04be097864e80370c0400d40f388261044079884a82930674164414789fa1dba091c1b7042904760d78a12822f037c06b85d88223037c4d9410d84f20a0404fc00f000e00442e4407f888601fa000c001013e1e82075c2eb0595030e1fb8406816719f4227878a813f000404f86df000228ec3c680cb063a0e5439d87670a9210ec224867f10d6214c013834b07aa1e7c36084bd14a902c60af895e80e32704038854080c709e4031409f8002026e360867f14aa137c03c80930bb2035c0a281528127037c1c4407781be074415a407183320b0a02ec44105dd014e10f81f4807711242a54001923601741558001064a0c9c04f817b0076014c36e807701960994038405380760174000832702f60c9404f891b0a92151c2a8843b0882112412384ef016225f201dc01d0e4e0174000832702f60c9404f826312360aac2a485470aa210ec220844909ee091c277897d0cce02fc0ad8155028a00ec4bd8089111601cc4bc84e30ba100ee0fe85ac80030c14181805300ee01742a4843b0076024c0588181060a0c0c03b805d0a921124220854712360074236893312fa168c2bf8081143a13c427785f50a9e24d41fa87fb0a8202cc000868281270c14181805300ee01742a4843b123602c404940779236017436e8737019621ac4968853052e009c05989e70b460cac04d88b6807701742a385490892110421d805306060c1448d8067003a11b403b8181016224cc4be85a30afe13c427785f50a9e24d41fa87fb0a8202cc01d86a2816714b443540b1817e032c330807d8a761a8a03bc05d0a8e13dc029891b003a0cac0498263017e032c33086a309be193423785fa80a7014c18183050602019c02e801d00ee060439385490a8e110422484f700fa06fc140808901660f6203ec6a512f60f2450e86b880ef246c02981fd06060c1418082fd00ce0174155832b0162098c2d680bf012e026c03b811d0a8e039c27b807d0cbe1a9419482d302b901f60df82b7048208e4169810d0442198c30d899080a7246c00e807d0e4e01742a484490876151c15580eb017e030c06481170802048c19183030b46014c2c3811082471974340815b00f22452088c4e30a060e3c27885690a82065c0c9820881d7007403e872700ba152422484410a8e04441818305054211b44be857f0102287427884ef0bea153c49a83f50ff615040008681067e222c34c40018606168c2e5800110e2046c010835680030c0c2d185cb060203ac14f84ed00020d5a03ec01d00ba044448d807c82232634350407d80ba007419580b10192030c1818305055616b42bd807d040e047203ec0bf01ce138c03e86a90cbe1ae41438329056a063c4da407d9116159a03bc67d0d7e01f40ff80bb00ed02c602e832b04c6019c08c80e700fa246c049c05d0a9211242a3832b023e026c1818305055616b445a814910f6081410185cb137225f450e84f109e6249c1ab8851033501f633e86bf065201de530852680e3154403b855280c7018c055405d80ba197c02e806700e205140a181230162007403e80bf01be053408885c907ce00440a3868102fe09e404386a5060226fc2a884570a22120c0b883650125021e16981e680fb051405886b902460ad4271817e80e3017435f805d016201c427b85450876143c1dc815680e3017409181470d0201c406f81c5056901c602e8123003a01f403880d7029e172203ec05d00ce051c34081230162007418e811300fa02fc06b81510b92004404382fd0aa6154422b8511002e0f841d98483022205c4049827906321a92049c4270d6a024c02388c282231ae4084c4e10d59024e21383870d6a0d9c28b4087802205fc340801d05e6005c11283e100de025415783c305a60c044df8457090605e407381110582109c29f809280fb1a0415a817f02b20bf42a88511010e01f42278154810f021c042828d063605540b88109087606cc44386b482b3))) (q (ReplayFast.packedGroup 6 0x1fbc00e41ef83ee00720f5c725003907a645d801c83cb099c00e41b1900a00720d7c4b303f1067e54a801c832f132400e4191944a00720c6c8af003905ee506801c82e7235400e4121909e007208fc7d7003903c63fb801c8187205c00e40c183de007204fc1f3003902360f4801c811712fc00e408383ca0072028c1f10039013e1b7801c8097147c00e404583d60072021c4b303f500fe262801c8043130c00e401f898e007200dc4c1003900462598372801f1eac00e40078022001c00780c100421864312861f003e05cc00d85d8803f0044003800f0bce020c046808b0fca008430c801f01ca18d200fc0c10042186400f803f017e189430f86370086012c3da800f000e038c02282fd0c8e244c2a9819108ae24bc2428429085a18ac31183f50ff603c41a88976808b008401f804b001e001c071861d00220cdc17186150b921f2427486328087003c00380110bb2007c4a0804b0042003c003803f01c618740228043009e144428c817a809f15442a782fd08ae067c19b404b8182008430c803f017e1ed40d2800f000e038c30e801f0022155c31985c9036224f2020c441018500fe30b80210c3218d4072821e8043020c046808b0fca007c060804500820084315803f00021844214841d08ae26fc31b403f8c3a00fc05f81af05620b7430a804b08ae153c28888ed09b60072025c02100a218aa01fc007001e00442ec861d0022030400f80210c5600fc23e809f05fa154c4cc801f0c5601140208457083a109c311846d0c4a187c0608551126a17c42fa85f90b3e013c0c6857f023e092c025832c809f17cc2db85f1003e18ac022804108ae107421386230a2224bc30f8625009e047c05082a3069a16cc28c88ed0c61027e010862b008a0104212801f004218ac22b854f013e188c2138121066e0b7430a8197003a135c319871d0c2d065e02088168243109c02085570c66145440b8630813f007c2a78511008a010c04f85570c6614540bd409f86ee0cdc16e88e6807f00fc020842905be04e2010c011001e001c01085fd0002184401f80410bce255409981af0002184404e8589013d03de1d683f08043030400882a1000e003c2f3820308fa158c22b801f004202fc090894101ed0486021803f05ba086c14589cd040903de30a88e709d2065c31940218182158c22b83f501de105400f831d08da058420384090742046408d843b06f602640108623031a065c2cd86330b9613741ab401f8022003c00385f7003e044c090860d0182020c30f86250bce18d4222820904060c2c10882fd0c8e244c31b852f134620f42a2845b0c5603dc2a8842b0b1e164c12584ef0c4616cc2e9857f109a0d3423b8099054508460078011000e007c2f38209040618d42e4860d0bee111418e80e5042208b420542118412007c003800f0022179c101860d0bee18d42e487210c2a0c740728219043a0844479822d817e087e0ad8079123d0876003800f002218342fb8635074622fa10cc00f0022001c00f85e70412080c31a808b0c1a17dc22280c1052a0114020854509e215041fa862b08d21092108c011001e001c2fb801f0bce0824101860d0c6a1114060830b052a044c090861f0c4a15b42b085db0b26171c53187b5019a1ec40eb8181081a10bc1bb84e306ad0826005801e840700fc00880410c32097416f81308363010c01f87ec822b0b7c158401f8116020c04687e504120044003800f0c1a030400f82950c3214fc315847d0242000421a861d036202fc15882dd022906c64588634835f0044003800f0bb1007e0088007001e18342fb801f041218ac31a89fd08ae014602280410849007e0908435003e1864008847d000e003c30681850c3a08243158051022b185402184db0421014601f8043035d007e008847d003e0454003800f0c1a061430e817d030603040908043007e1ed40d284350406244c02881b10c29080e060801108fa1ed407482090c561894003800f040615ac18385d884231fdc3184203834a010c01f861f14c6185410b87f70516080a0d8c21704fa185a028c0c10c3e18940d58750803f030416082c30022001c007860d08fa17dc31a84450f5a05f43128183049215bc2d0857f0b7616742b581850c3e02a417b88c510ca046c028801f032204740d842098242103421841278306049a090c011000e003c306812108fa17640228041084218ac060808d0116020c22e85630fc9081e06389c682430044003800f0c1a17dc1038007001e00fc0208133017e04e400885f7008a2244090862a840f111431a42058c5e13743194203803a135431941af8fe6185a0bdc4cb0c610306060861a807b000401e40c18082010c31b8011001e001c167830d0bfa0bf416686250182044c00589c305b611b40bd83d70c29030602080430022003c00382cf061a17f4046808b0106030423e41978aae25a2060c0010fc900763b88799035e007436c80e50d76030433c415f85c60cec19b828907fd0306060819702be056a0d7c01d0db20c741e580c1022606bc3cd41ff85160ce2060c6550ee20004387801d0db218c43cc80e50cf21aec052815f018107d60a1815682db055419a816d0e09079e03282e30439078608e85da838b0cec19b828307fd065e06980d904d9062e19b81c50675048e0f1812282bf01e439a401d803a093c3c3401d8ee2) (q (ReplayFast.packedGroup 6 0x144409a864f01de22e420b81d506ce12ec01f4135829a1174175813505d9052e183830906021174107837508b2052c188414d88ba19642b1877480ef117403b8563107a0c6c18082fd13b6215416180e7057a1c4c33e8659065209541b080db05be097c0d2813104c6236c34f407786361dd403b82c10c9e03bc161814c85831ef433841278286086203bc45d107a0c0418d80770a9e049c160800305be193a001c0030cc90b0e22e854f107a09c42068723063601dc180820f0142111c21f82c3081e09a62a0826909ea0dac2db832e85870b0c25d836b0b9e15f41ad8346824f11740778127082e083e1838309096a212a09ac9db110e0de4238407780ee0e2c09a867d0712083c33842eb8ac6111432c413586ee1034175838b08ba0e143ba856310aa19640738134870b103439189bd066610ec2228384871701dc41e830708ba0b7c16e815d0ac606b432c844501e50e26276865c82bb13b43494077907a0c04332800300ee1f84321815d028d01de41e83010e2601dc383870d088a10e21b0c2df06690c6e36e86c706361b2c4de8333088a1b421adc4ef05ee151a199c83d060e0c24180845d0a8a11cc050847109de0dd41e880ef07f60d6a18dc6dd06ee0bb4368431188ba0ccc19f83d306b6178c2ea851907b60dac23a814d01de0dd2176c83d060e0c2422e83f5088a09c453a89df13b6028442540f381420fd4202883301e50b063f0864305ba18ea15fc1c910dd02860508472857713bc28e42718a7e0aec2094269896e26f207ac0f500d10286050847084970b8c1458334841f0c7429487f1041d082617e82110aa6154415f809709de092c41f41ab823209c408d41678aa61544160851302ce0d243e3411785ae011452840c784f20d82015c6c1005619fa055c1ab018e1ed2015c11703ea082452a84df00f2055c0a281430bb200dc1de802b048208841d580ab012908261348117822e0ed452a411784120c7417689a504220c44179822b022d0bb618e82ed04120bcc117831a8413082452a431b863a045a104c4df028a08242ec431190e62952045c08b0a6d0bb626f8715042201b41888247022e0bb40a285d9077a295208bc4df02a6055c08b86df0f4203943bb42b385c20aca169c31d0f420e542a4843b0cfe000432d86c109be09a406c80d30bb107c633885550d6506c60d880fd03e1051e0a386b2842b06fc1698045050208520a3c7750712051c54f81bf0ce2283c3104147828e0c6c2a243898aaa19c218dc67108760c6a1c3c5f7028a19c21c2c31b0d650dbe146838a8053273c014431b89be267c229836e8053137c0aa815b028a00a213fc3a509de0d5204fc297020603c4027841d013e09fa030c10305b204e4030821f10fd00be146829f009e0c6c157838b11de00ba1b7c0930bed09c604c836e839709c40e5438184e21ec21bfc2710b450dee13884ae86eb09c44a4437384e2291a1b7c27112390da6138897486cb09c4493436384e222d21afc27112c90d6e13887dc86ab09c4300435384e2112a1a6c27107250d26138856c868f09c42d9434184e2178219fc2710b050cf6138857a810309c4040433384e215ba197c2710bb50cb6138856a864b09c4456432384e215d2010c04500410a460478290863f18f400086a6838f071c3f5431b809e0a7c1c242b3838e0aca13fc42b04fe0254416828f07150c4e146853c861f068401f4305852e0aba003c31d000d01ee18e807a80c7021403140ff885603fa178c46d0ab10bbe236855c85d711b421742e988da1142005c48900150b3e241800a859b121c00542c5890a002a157c48b00150a8e214800a853f109c0054297885a002a149c3ed00150a3e1f4800a851b0f9c005427f88ce002a13dc479001509e61f0800a84ef113c005427587ba002a139c557001509c648d876684df0a2c13641e180021dd20e5c1e10c0107064f08a63019a204a023c0e503ea0292005c00b0f12011c27486968017072c005870b02260d8c3c6400b8396070400586d483831adc14282df1376070419a400b8396044c3b686b70f161e340058363000d072e3b6865100021adc38582850cea1db43c584df000e1b544c581cb04de11440ad426f8d6e137c03980150c19072e35b84df0a1201e4439815303960514306423384fe09c404a40478cea1adc023870b09be09bc11986d484df1adc4c5847e84671e2c35b870b04fa08ca023c31d008e002c32841b5836a020c508426d85c623020e0c67504220c4418784df00da09b40a9890905da183439c81c10396074c2ac426d8cea137c3c5831d13161b54119c0a50ed907d61198247045607d207fc04f01fd011e000876c801f011400782cd008e22ca133c0e70c8d09961b3804f0f521dfa003c0071335057e003815e82db001c0b641c5800e07120c5c007031501ee003807a80c7001c0314087800e021a12dc00709a5042e003810a84af001c382424f800e1ac2124c0070cdd091e0038626847b001c1a34237800e203a119c00704e508c60038396845b001c2ad40a5800e029210fc00706250876003850c8437001c13a4219800e09ea108c00707fd02560038094828f051c3b94209800e050c31382f10779081637087550cc5080e22f892308e507ee30380010bed05d60ba8420803b126c00e41f986fe00720fbc893003907ce3ea801c83e3) (ReplayFast.packedGroup 6 0x10ec49b86bd0a8e02dc351839d04e61b0400d86b50546038c15740b780661514222865f014e044c21d89370d7a036c05b86a7119e1b04316809c816f09cc0b740a7806600c435286810a8a197c22284490876010449b86bd0d5218f418f800104e6062c36082e70a8e006c15086b505ee16ec2da83490ae601842888519031a238a019c0310d4a1aa4019863d014e13f427c84ff0d7202dc3408041065e038435181050876197c06d8a6d0c590416354832f0b2200c43528891080e102c35a853f07f2060442281d70d5a0d441c040e18f6e1ed42a1830b14c502de07080a7816e13ec05380b709f61ae427b8109020a210a084c6810d8202dc27786bd006618f401886a50a9e154422b83010d4e09cc27686ad051a0a5c00541058696129a05dc29d129502de354804101760d5405b810389c61a0205bc6c1006600c435280410d5202ec1aa8497013a1a9c19780b70b221af431e84f70fe2040c144826f005222c40ea83f90301040e360803300821aa405d8355092e0274353863d05c61fc435e81b3108609cc19d40b78a7e0a6c14e81b7081100ce0198041016d00ce27c84ef00661af41a586c102260c7c2a7840b1086115c21d8273059a038e13c8808816f02ec089831f000213dc35480b70d02038c35e83550fe2040c1448108820702ec35480e306aa00c4352834d0b7a000442180a909461ed417b40e3816e1a04070c4fd014d02de01886a50d821aa405d83490bea0d1c05b81b901c2038c2a88061106e0d7a071c6b50a4a145409088e281c30004089803f01de05840d540b78d5202ec2718354814f00c435286b909ee029c3518295054e1ed42a181a51015029e0e384a880c3153c2a8830908c900ce27d84f7094e1ae2018c6a9014e1acc01882d705a20b6434086a30c7a032c01986bf0082018427b80b701760cbc27c86bd04e6094442181a511fa1a2a05dc4490bd502de06589e10a8605da030c6b3014e00c435f82d70d0200cc2a28445017500ce01880a705ae1a0407086b30062029c16886a304e20b6431e82d70d021afc1868809006622fc19c84ed0d5a09d452e82cd055e0a4414f84188067032c27b80330a860a9c435853f034a23f443a40338196219445081a512fd00c6053830d00661ab405380310c7a080449d40318226018401986ad0062029c0d686bd066e0cd427586810416095c163810b020a043c0bf845480c31b040538a5100620a3c0a4806101ce00cc35686b3121a1ad445285c909da1a0402281c909a21ae2030c831014d00ce36080a700c218f41478033020623a2030c28f0062029c05b82c7033a044401881a50d66018401940b781c60a3c01880a70292253401b80b70b91038e0198031034a1acc35180618196094435f4033814e0c340188061029222942e48033006e029c071827102b6197a071c031114a05242e4803702d901860308031014e087c01b80e30d460a3c0d686bd136e26cc35c84cd03d5038e0188037014e0a8407180b71061087e030828f021d06b61398336821f029c32f816d04e2043c0aa416d929a029a030c0a704021a0403080bb84e613a435e4061852e018419b8315043e10640d64031814e0c3401882c90596089c05d82f280630b24165822710da0af405382cb066e0cd4138803105821a02018c335040205b412b80e300622402160c4e909c61af435c85310951040e35980e7020629ca15ec961014d0a3e18680a684bf011412f428984e60c4a053c6c105121a9c359839d0079002616d8045111a00240c880a685131acc351831f0e7e197a138c6a30d660c7407286be84d3116c3578a770142080c1ba41118d46197c088894c82e70fd422e817280c70fac031425f85ae0c5410f82571195093e1b387428497273c338421d80ca0a5c1b741e3807a19fa091c70905ea1e02086c0591479040616d81e3024604340808319058d04e6032829702710806100824e841f017c50d420184020a24198821c84030b6c24f41ff8ee607d6033879e835b0a3c005412d80021dca08dc08301e1026607388b8803700a4139811b051a0b3422b8099028e0fd44ed83670aa6153c13885110a8212dc00d4099805209cc08d828d059a115c18282b903160b9c5198098823700a4139811b0e8204b40b786cb000e1ab2096c741081a10cc0d68648823704b408d416f85be036c19b833b02aa05bc10c41ad8ac6115c162412d805209cc0a3840d03160b7c21982c5055e115c14985630a5e1f2431e411b881a0dc401482730572062c08d827305ce10cc04c82af024f0a4c108411b84e6062c20682e302360b1415784570526153c29785110f920ce43598219035a0c3c44e411b84e6046c042829308320b3208dc273031608440968339024e055204cc27303fd009e14a80ef07ea21d406588df0f6a046c08c802704020df404c8322829b115c0b9414b8cf607d435e40f385c6092c1788336805300fc03b8295107a0c1c180845d00521c4c3ba814b01e60fd422e89db0fc60bf4221843d029a083c3ce824b04ab13b434f420f8a4a13ac178869f05c60cda0a6c2691379052e01f883d060200a438982fd149a136c3ce824b0d3d00a601f811300ee0a543f1883d08ba153c0a682ed029619c4050843b0051053603b845d0a9e00fc14a87e3066610ec22281358ce200a635984df005100fe03b845d0a9e)))) (q (q (ReplayFast.packedGroup 6 0x138c0f68676814319ec33281ed0161020633d867d0396020405041cb84360e62092c13b0cb902c6020867e8143078c3324081800e19f2029c2030396049422d80b1049a03cc0508081050e0dec304805303ba14720e5c32f0dfe080c1a380f303962194364421b800e19c2007c28b05ae003a10cc777000200aa10ac09100720dca109c3e505d107860f08658821f00c434e400d802e003200ac6e10dda0004320400d802a00340fd4005821e0012082c105000903160628004821b0434002420d8dea0012105c38d000908261c1800483ff085400241f7846600120fac8fb0009067e0cf8004800f001c00241ed8f8a00120e2c1c5000907ae2eb800483cf193400241db841a0012068c0d1000902f605e800483af282c00241d384b600120e8c4df0009073e2528004839b297c00241c98dd600120e3c6290009070e3078004837f091c00241bd91ba0012052c0a5000906ee46b80048373225400241b790e60012035c06b000906ce1178004835b08d4002419d84560012039c0730009066e1118004832b08fc002418f8476001203cc07900090606285800482eb08e4002412984820012083c1cf0009040e1408004807f0a0c00240198ee6006401f4093845a001201fc1f50e22195c16f829880331e743b9800100321bdc388800500621a74168885909010066018869d09b619ec00c843b000a06042c54019807e00c434e879f0ee60004388867b0572044c39981030e920124132877f053e00140838093003205d2083c29f0572035c061841b0252041c22b8155048e154c13d890a82eb26bc0ba410380621a743b984e50f2200140e688a9017e222a01fc773117e00fc0818748807f1e7c089803f02421dfa081c4f700621a7427281030f21062e018883a809303bc02688df05360a741b580570b9e230c0248286806300c433d401d8a2e0d9c00e413b85ba04ea044c089000905f62558004825b06fc00240318062195c096800502fa1b6c23f818189be0d0a036c06d000905f63b9807b0f3904b6096871082df0bfc002403180620b8c019c1ff0e2100c601980db0db607fc38882010dee0a5405f82a9034a05bc17e891303aa00c40ff87f082df07fc0bb8710806707fc38882010dee05bc0028721004f0bf4013803282df05bc36d407b80f600120bbc721000905be3fa836d056d05b6110800482d71f24002402b80561c520b3c21b000905960a386d0808f011c002416390b200120b0c88b000905260978642827f097c0fb413d8a12001209dc815000904e60e8886e8263146c181814e824f207c002411f951e13fc27c89070a9210dc1a941118a0e0012087c1c303cd042e0e6800480af03bc4fa80568213138c3a2804f0ef504160cc84df04ee066a081c7c3000903de0dd800481eb070c00240e384620ba2059c0b312d5033e14b80e2804b22444438025019d03ce53b80a1067903b644b800481c71b44066c0010c7d031e1428004818b086c0e940b7814229dc0ca40b584fa0012058c45b0a9d029e21e840480ef0a3406340758ed600a4376406f8d8601dc369406985ba0ac2030c381068202d42cb813e809705f4184804a80bf0a5c09d405d8a4a1fc429a4005800a1afa029c2951172244c0b2833d065a16ac143811d00a5012e076816308be05aa020c001013900ce13381308063084c013c05f0421006e1e085450a020d02002c6b3000a063c01886a500661a8c013865f052a02fc020806901ca006a020c2a50082152200dc15b02aa05140534005800a0e6c40440058d821aa401380330d4603140668569050e163c2ff85f3000a1af401886a50cbe032c31e8295017e01742a48545073a01a4072815502b6006c0a281430302012c1c0850307ee1f340f6404b83aa086401886a50d520e44277880900c201d4037820901e6172404a8681044a076c025826080bb17cc14a843b080211142208541065e13c427a854700c2006c1ce400580621a9401986a3004e197c065863d018a033414a80bf0d521b0415580e51312056c0588569000a100422284410a820cbc27a854f1012115c1d682cf052e139c3564005804e00cc35180c5019a1aa405885650b9a001414380bf019618f432f86c1055603940aa813d02b600c435289890a4a0a542a284fd09f20e041fb81ed04d201742a0835708ae11841a283770d6a04ac151835f059e025c07b40b1804e00cc351865f017e1b0415580e502aa05140ad818f014f172403a8808808310042ee403380661ecc0134033804e02fc02080a70d7202c401880330d020a840de80b7110e1ad40bd88e2816f10ec05b40b1804e100c1a580a70d72151427b84a6814f00cc08140418066136c3404033804e00cc18f82e103fa02fc32f82b7101a05fa019c2dd004e02fc1584027806622fc05380f5004e038c35e888f0eb5009e36081050c7a00cc07186bd00621a9435185450892010407a831d0d52042405883070356009c07386b509ce1354356829f023d042614a8a0102cd041635180310d4a038c35e87b5034a03d414a80a705c600c435284e70d5a064c48c813881eb029c0198547063e1a9c371806881c7029c0fe86c101c61a9c18f8001007a03d404e40e38d82029c01982730516151421d833905fa154c22b81270599038607788b8816f1a8c32f88cf0c59029e01980310d4a1514222865f014e) (q (ReplayFast.packedGroup 6 0x3ee06d8806816f035c05b40e3804a000a070c131017207e206fc02f09ba062a06ec701069e091206ac11b0c7502de06f81fa814304144114097861a0282017c097005d025607982e9012a05b40de402f8e1a1dbc3c9802f04361b5a016c06d03f2054c06282e9037a00b405b40c3866a06fc07982f3033606740a9807b01b2034c07140b78336038a050c0b50ff1027607280a5037e0cc404cc0f30245009e171815501e6095c013404986ca0c94438402f8f2600bc329804901ba03542ef8097024e1c32024c02f0ca6025c08a870c805f086404b870d01320b44379802f05ba06cc34c8745005202740d0876e805f025c386809905ba06cc34c84ed0e8a1204395802f0ef601243b7409b859a128429c4079887e116c03c40998562037c0c44097863a07040154079840602da035c0790e1100b603583b5075200b4094408d80e603640fc408389aa13a4273801f8d3e1d2c046801f0cb2025c0ea80450df2020c36e80e10f020a7c04c80c2810713a434f801f09ba1e4c44781ca803f139c3a584e90d3e13743c984d5003e12540418136803f139c3a584dd0f2613a434f877509aa026c3c0806503621be404682970dba0a54002871300aa0a9c05f80fb0266093c00f409b8142026a07dc055052a0a9c05f8730812f1354273874b01e21e0427480970d3d0236273874b09d21a7c26e879309aa0234078878101f6025e32c80790e26025c37c80ef003e0d9c46f877481f7019424a80250e260b8c136819304ae064406980fa811b139c3a584e90d3e13743c984d50106023409b8025000a1c4a09bc2b30272182a046c1cb09aa13a434f808309ce1d2c26e87930a4a023436e82dd04d62122046c659008a1be404681d5117203bc3c0846b0319017e10086f90f6a02fc171806500be00a43c0842b026e039c45c81d5038a09bc1784143818a0552005c4190015050625081cc807700ec343413f80f204ba006c00d120504d60cd81a2826301b403d403b91ee00ec389871100560a8437e849700fa05fc052854702ce15244dc827f0aa203cc17e812380f60674179403b8dfa1c4c01d807c823f03142fe411381be035c2fe410981b2034c2fe407b82ae01ea082c27700f501b6036807a80e701cc03d40d981b201ea06fc0df00f5034e069807a81af035c03d40f3828601ea068c14100f503160a2807a817b04141cc40b183320e62053c3f7014d028e063814a813b136c084409785ae04fa020c28b051100e60208038807b00f401c407d80721c1a03cc0010071015617a807b00aa07444f1807d12d601e40ad407d85420bd401280b280ab0bd40f0402580fa009402a80390002196403d831d03a200ac4f18041007a02c43058317024626a40f1407d80fa00e202ac6dd004b00e4000831d013a0bd403d863f03a2097401285fb00e6028c1db80bd012e076427b81e700aa01f6033802a80ab074412e8073076e031402a807c817b11141e088bf0dae13e40688032804b18fc03d8445062e0094369802b0af2080c22e80f28147027417a803905aa1b5c03d80010c7e074412e831d00e602f41db86cb01a2139c0194097813a01ec01c800105ea18fc0e8825d088a260c1a0858d012e00942fd80730146044c0ad40a381460cfc0c3802a8227027403d81d105ea00e4000844513060d042c680250bf618fc12e831d048601540898032804b18fc03d80ad062e0094369405580e60edc04a816704260152089c2ab0055025e01c80010c7e074412e831d064211dc239882302d201e41db8097060600aa04bc33f077e025c019809502da074a04ec0a90071010e021818e807300ac3ba81130ede027401c81648227044c0f8871f0eea05bc095814e82271c7c3ba816f026a0594098869301ea07c4292811306021bb40c2811f004201ec0068253036d0616089818500f60cac0068263036f06040db41f1863a00cc38f877502de04d40b281310d26044c03d811101ea040c0db800c826304c44c6855f06fe0d8c193416f85ea07c43684135825e1dd40b282f50a9210ec09a409182de082c03d403980021c7c01c82f5042900e608980af05ea287400085490a8e14041a9843700560bd42a385850a9e0bd409880910072181426782ba83cf07dc0f3421f851609cc3d7421b863a011a0a9c15300f507e60ad807a805f09cc017415582aa01ea093c2df024d06e6388817f022201ec0dc890283cb1e040f1c0290df1011e023807a83730d640f1404984e601ec12480490451068637980290ef622fc03d88bd09ee03c40f781a10371078e03c83de83bb01e403d41cb83c21c4a075c1f901d5070638680410edd06ce26784db0d3105ae108816a82ff1b144ee8712818b05b4062400380061a1a092c63b0aee05fc156807b028a049408dc11b0d0d04960a9806d03660844179411b80021a4a06dc0db00f503fe10086f881430d740f2409b88560282013c027066900ae04d802a816301cc1db80d08137026c36f82d30eed020608884a880f701ec3384005816a001203dc0810a4a19fc033866500f6198404084dd09d219dc447865c8143019408d80ff046d01ee050867d010219fc292806700f61992050c943010100ee17289b9007627940e0832e810319f433d80810cca028433081cb03c5028605080818cfa020432e867b05160c740528661024a020604086610cf6) (ReplayFast.packedGroup 6 0xe000800306ee002c03e804d007a1b8437e803b02fe0204384801d0111013603e86c50d86033c033828d137e115c05082ce80170004001804d00160154059811b011a07e4069860b00af066c0614055863a011c3768055020a188202ac01900a2069405d87b5017e01ca005c683052e020400584e90db5002e139800b02d50136001831d00020b9c02a80570eea1cdc32c86f90d3e0a541bb8081009a1e0202bc31d038a020404e86ed0c9e1dac50082fd066a06fc03180f3020a071c179405586ee1b4436186c70c7e007404086d2800300040154015819a1b12000c001002a01f405180670e261b140bf801f814a07dc079807b00b606b406e401580020c7405a807500ba02bc0608048800300ac001801f000200f40bf8015033e01e201ec0550079005603e8377027e052400a86fd003a1c2405380eb018d000603e86c5000204bc03380e100720194146821d0206022c10b401f86ee007a00ec3f501de158c00e88df08c60c1c1b581ab0b9e03240388056803f0c740fe80c7016a00e402e8031003e02bc060c0a50c4100a60148120812302ec048408182f6063407880bb0182020423540ab81a205e2025c02f0081000e001802a80330174310400f852a032c02580ab0f6a20dc0d3800f060e0da2001c01900fa020c00187130052019a001c08300fa22fc27b80f50052019c001408380fa01be01287130006013e45f84f7018d0066027806f0052020c00c40f5825a0142037c04f00de023e06f808f017e006a037c147009f03d4037804f01ee1d2c03a825481ef01d407b821b01ff05743a040f780ea03b207ac4f700ba01242a284450c41021612a874a80eb038405a808501b9013e063804e80df01bc03a821b03c903b636584ed0d0503ae01c80e10242024203fc07f010b016c094404f809e07bc028404980ba25aa005c08504e60a4c005400f801e0122006c1b9001903a6083800c81c303d40064005800a003206fc10b001903760be800c818f07d400640c38392003205dc0f7001902be106800c815b0404006400980120032040c081001902a6007827e814f0afc00640a383ae003204dc8f1001902660f5800c812b0bec006402380460032048c73d0019023e511800c810f261c006407f81da0032034c4ad0019017e1ae800c80bb06040064053894e0032028c4a900190106258800c80730444006402f86b20032016c051026900a60f6800c803705840064011824a058c006400f892e0036007807d001e1c7c0078a9f012e017400780390d26017c3b9800d0da201a40da8150801b003c00d803900be1dcc34980b50eea0c74008800f0d2600bc00686ed0056067c14a8207009600a43b580bf055206a4016843f09c212643a08041060e04dc0c1811901d215c2020c02b0aa204cc2a9402d8056003c006802f0a8a0f0427b850100a6073c05685f68037003c3278039001e0034349801b02be14941784011801e031c0088040804f077400b4011801a00b40078095004e054a007c05f002200bc00684e3001d01b616f80db0561004601c800d005e28bc0084063813206fa020c1f9004f0774310400d805e138c006869300fa00bc02080eb0dc6087c36887730eea13f42a2843b004e0fbc03f4041801a1a4c03e802f00c6138406f874100da0504020407383f20554039838680db02d4139816b052601b433480e080c70244006c02f09c6003201cc4e3005d00360158087001a00e403186c50d0e017c3f880a4811302c40a4408780c6052a03cc10900c1018e015808f00c500fe01f81bf01e608440914063801a00bc02f810f0dba031c139869f0f5e1964043843b09c201e43a5806d00c5021e065890511021e043a5829f051a148c157400d8056021c01c868700be1c4c3f8812d001a151427b8175025207740e1400d810e00ac01c86870dc6017c3f8810f0876022409e800c811302240898060810f00ac043808f80be043c063827306720bf42a885530a22115c04d829302d5021e34f8131003200ac34f80b500d20b7419a826b05fa04ac0cf407f85c602d40bb82fd0422083c48940798422028c19c406183f20554039811e80bf1374017405d899e00ba00dc10f00221a4c03e82e3018e04e406140118022003c222802b005e00e410d801b069e15244c1805c803700ac01c800f0022086c0178445130600ac2a284fb05aa02a403c801a8023003c222802b021e00bc01c86870dfa1fc405286c500220d3c054805d814e006e2df801a802304b401580390fe201840a482ef0dfa1c0402f86e103fe021c08a808f09ee004402e405f888a00ac017854500be0b5427b84fb030601e41a3805d06be23d2030c445005e029436287e9025a037202fc4450a8a11dc27b83cf0411003e3ba802b0072003c34f871302761b72007c69f00be00ac01c810f005e0184389865901960814267800e80c303fc389405f805e138414a802f00561c6401c805f015e1964065892d00961ed403f88f303520be403085b9091e02ec08e405f805600e40a582e30e9601940ac805e829700ac01c8712828b09640084139842201b401681bb049504de19e832d050e169c0ef89f2826714442a68171032d04c613982dd0389017e015802f09c2017c3a5412585ba0492093c1dd0775046e0ee896a81d71a4c10086ec81cf039c0754115917e01f206ec1db01b9))) (q (ReplayFast.packedGroup 5 0x1b1405f87b701b202f2000c001000a00cc01c80098176066c01381948003001400080330012007400a802100560066006803d0031008600085fb003f00f40154001800a00040198009003a136c343401d801a040c04c82db015a043411e4009801200740028001017600cc01c819b026a06bc0ba401d805600340048015002e00f42fd80198142023200bc00502fe018200ac00501c5002600280330072038408180990022005411e80770a6e006400480168033000402d8145031d0056006800101c2016401a8043042d0046007800500dd003e002807c801b00ac0008005001a1354019400d801a001406f80390052006c007803b0082016c02b400d800a000403e813f002a003426d80d4801b0014389800b82060292002c00109b6002c036800480170044002c003000a001e26a8000800b002c002869f021e0014003869280171a0c002c00500620a2c070801d00610016006806d000a002c006c00d0006037c09d8576801b0034002c00502360124059896b04ea00bc1dd400d800a006410d831d00c50016006806d00020034002885d00170004005800509b60c74023868280170004002800a801b0134006808f000204ec42e400f81be00e4011804100a208f2006c001009a003404b885d043602bc04d8822801b013400687370cb21b7437c801f0d3e003c015401f801225aa006c04d04360004026804f0e51002e26d86928013038402e804a8007136c000c001000603ec0018001010e000406f82b5005a00ea001c02b0002000c004800d003e00f40bf800a803f01f4362808300ce0284046801f012217ec0698142803f033c04f828d0da60b3c1fa814c801b000c0498000800700ac09f800300fa1c4c362817f001a1c0400f8946801b04fc010868709d20032010c00100fa0524022802103e603c4288836700d6154446f82fd01cd000e029800100aa045c0018019010a04fc0234019815e208c0828036800704fc36880190c42000c01bc1dd007e07e403d8129006e02e202ac053027e019402a813f008e02bc411810500bd0196368806380321884001805f805e09d409340538106014c000811700be021410d80ec80bf020c000811701fe014e0008083009a014c02ac049013625aa029c8bf02e613dc10d86d301f206340f485110a9e115c52585fb00a3017c0748040809b1884017805d00a500ee05b81128053035c00d40018002051c06f805100d20ec41a5803b0052025201dc0df056a02fc3fd875c803b00e403f400b816200ea001c10501660394310400180560004001800b01da00f4290400b8002000c005801d0436021200ec003000203fa005c00101da) (q (ReplayFast.packedGroup 2 0xac002800f0dfa00cc2a38549137202a405285510a9e059c17e84570155000e00180150002004c01080168007001438980050d8a00cc005800e8003000400f8005006600e400080250056006400485fa8003001400080030d0d004600280b1001900060028001003a00ca000c01100020086002800d0dc2) (ReplayFast.packedGroup 1 0x10036036c0064001800e000400180250056003401e80c501a602840aa4003800a00040bf86c50e260044001800d01fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2479550 : (runProg 6 (evenMask 217) (s2479550,get4 s2479550 0) p2479550).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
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
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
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
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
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
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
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
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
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
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h3 h14 h22 h28 h44 h52 h58 h59 h60 h64 h80 h93 h94 h106 h122 h125 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u124 := (R u60 Z3052 60)
  have u61 := (R u125 Z3105 125)
  have u126 := (R u125 (R u121 (R u93 Z3138 93) 121) 125)
  have u127 := (R u125 (R u121 (R u93 Z3144 93) 121) 125)
  have u117 := (R u125 (R u121 (R u93 Z3149 93) 121) 125)
  have u109 := (R u125 (R u121 (R u93 Z3150 93) 121) 125)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2479550 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z973,Z2124,Z3816⟩,⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z1221,Z2475,(R Z3980 u22 22)⟩,⟨Z525,Z1560,Z2770,Z4067⟩,⟨Z775,(R u52 Z1837 52),Z3388,(R Z4145 u126 126)⟩⟩,⟨⟨(R u1 Z39 1),(R u93 Z1051 93),(R (R Z2220 u105 105) u123 123),Z3914⟩,⟨(R u7 Z343 7),Z1288,(R u52 Z2557 52),(R Z3998 u127 127)⟩,⟨Z575,Z1609,(R (R Z2856 u117 117) u127 127),(R Z4086 u106 106)⟩,⟨(R u65 Z849 65),(R u37 Z1910 37),Z3488,(R (R Z4167 u126 126) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R Z1128 u94 94),Z2335,Z3943⟩,⟨Z443,(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z2641 u113 113) u116 116) u123 123),(R (R Z4016 u22 22) u127 127)⟩,⟨Z626,(R u37 (R u1 Z1672 1) 37),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R Z4105 u106 106)⟩,⟨Z902,(R u37 (R u7 Z1971 7) 37),Z3610,Z902⟩⟩,⟨⟨Z185,Z1177,Z2394,(R Z3962 u14 14)⟩,⟨(R Z488 u106 106),Z1434,(R u60 (R u52 Z2661 52) 60),Z4035⟩,⟨(R u7 Z714 7),(R Z1760 u106 106),Z3318,Z4125⟩,⟨(R Z942 u3 3),Z2051,Z3670,(R Z942 u3 3)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R Z991 u28 28) u148 148),(R (R (R Z2141 u44 44) u58 58) u170 170),Z3824⟩,⟨(R u71 Z322 71),Z1225,(R Z2486 u80 80),Z3985⟩,⟨Z535,Z1572,Z2795,Z4071⟩,⟨(R Z779 u14 14),(R Z1868 u116 116),Z3415,Z4149⟩⟩,⟨⟨(R u65 Z62 65),Z1103,Z2256,(R Z3922 u106 106)⟩,⟨(R u71 Z370 71),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z2589 u113 113) u116 116) u122 122),(R Z4003 u22 22)⟩,⟨Z586,(R (R (R Z1631 u28 28) u64 64) u160 160),Z2862,Z4090⟩,⟨Z873,(R u101 Z1933 101),Z3503,Z873⟩⟩,⟨⟨Z155,(R u7 Z1146 7),Z2346,Z3948⟩,⟨Z455,(R (R Z1389 u89 89) u123 123),(R (R Z2645 u116 116) u123 123),Z4021⟩,⟨(R (R Z647 u69 69) u109 109),(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),Z4110⟩,⟨Z906,(R u101 (R u71 Z1997 71) 101),Z3633,Z906⟩⟩,⟨⟨Z284,Z1199,(R (R Z2432 u109 109) u127 127),(R Z3967 u14 14)⟩,⟨Z496,(R Z1445 u124 124),(R u60 (R u52 Z2665 52) 60),Z4039⟩,⟨(R u7 Z725 7),Z1773,Z3322,(R Z4131 u127 127)⟩,⟨Z950,Z2055,Z3706,Z950⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1007,(R (R (R Z2191 u44 44) u59 59) u171 171),Z3896⟩,⟨(R u71 Z331 71),Z1231,(R u57 Z2497 57),Z3989⟩,⟨Z543,(R u93 Z1582 93),Z2806,Z4075⟩,⟨(R u1 Z814 1),(R u37 Z1885 37),Z3425,Z4154⟩⟩,⟨⟨(R u65 Z66 65),Z1112,(R (R Z2272 u106 106) u124 124),Z3930⟩,⟨(R u1 Z401 1),(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R Z2593 u116 116) u122 122),(R Z4007 u22 22)⟩,⟨(R Z593 u80 80),Z1641,Z2900,Z4094⟩,⟨(R Z887 u22 22),(R u101 Z1937 101),Z3550,(R Z887 u22 22)⟩⟩,⟨⟨Z161,(R u71 Z1163 71),(R (R (R Z2376 u106 106) u109 109) u126 126),Z3953⟩,⟨(R Z462 u14 14),Z1421,(R u52 Z2650 52),(R Z4025 u106 106)⟩,⟨Z696,Z1727,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z4117⟩,⟨Z910,Z2022,Z3645,Z910⟩⟩,⟨⟨Z289,Z1209,(R (R (R Z2456 u44 44) u64 64) u176 176),(R (R Z3971 u14 14) u106 106)⟩,⟨Z509,(R u125 (R u93 Z1493 93) 125),(R u37 Z2706 37),Z4043⟩,⟨(R u71 Z746 71),Z1813,Z3327,(R Z4135 u106 106)⟩,⟨Z958,Z2060,Z3752,Z958⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z1020 u116 116),Z2203,Z3904⟩,⟨(R u7 Z339 7),(R u57 Z1245 57),(R u52 Z2545 52),Z3993⟩,⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R u93 Z1591 93),Z2817,Z4080⟩,⟨(R u1 Z827 1),(R (R (R u101 (R Z1904 u69 69) 101) u109 109) u117 117),Z3469,(R Z4160 u126 126)⟩⟩,⟨⟨(R u65 Z70 65),(R Z1124 u94 94),(R (R Z2299 u61 61) u173 173),(R Z3939 u14 14)⟩,⟨(R u65 Z418 65),Z1341,Z2607,(R Z4011 u22 22)⟩,⟨(R Z597 u80 80),(R (R Z1656 u80 80) u94 94),Z2909,(R Z4100 u126 126)⟩,⟨Z895,(R u101 Z1941 101),Z3601,Z895⟩⟩,⟨⟨Z181,(R u71 Z1171 71),Z2383,(R Z3958 u126 126)⟩,⟨Z477,Z1426,(R u60 (R u52 Z2655 52) 60),Z4029⟩,⟨(R Z703 u94 94),Z1750,(R (R (R Z3311 u124 124) u126 126) u127 127),Z4121⟩,⟨Z922,Z2031,Z3663,Z922⟩⟩,⟨⟨Z293,Z1215,Z2464,(R Z3975 u14 14)⟩,⟨(R Z519 u3 3),(R (R (R Z1524 u14 14) u22 22) u29 29),Z2755,(R Z4048 u126 126)⟩,⟨(R Z754 u80 80),Z1819,Z3382,Z4140⟩,⟨Z968,(R u57 Z2074 57),Z3757,Z968⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z976,Z2135,Z3820⟩,⟨(R u71 Z319 71),Z1222,(R Z2483 u80 80),Z3981⟩,⟨Z529,Z1562,(R Z2776 u22 22),Z4068⟩,⟨Z776,(R (R Z1840 u44 44) u164 164),Z3390,(R Z4146 u127 127)⟩⟩,⟨⟨(R u1 Z43 1),(R u93 Z1054 93),(R Z2221 u123 123),Z3916⟩,⟨(R u7 Z344 7),Z1293,Z2560,(R Z3999 u22 22)⟩,⟨Z576,Z1614,(R (R Z2858 u117 117) u127 127),Z4087⟩,⟨(R (R Z859 u89 89) u113 113),(R u37 Z1911 37),Z3491,(R (R Z859 u89 89) u113 113)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1129,Z2340,Z3945⟩,⟨Z444,(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z2642 u113 113) u116 116) u123 123),Z4017⟩,⟨(R u93 Z628 93),(R u37 (R u1 Z1677 1) 37),Z3178,Z4107⟩,⟨Z903,(R u37 (R u7 Z1973 7) 37),Z3612,Z903⟩⟩,⟨⟨Z186,Z1182,Z2401,(R Z3963 u14 14)⟩,⟨(R Z490 u106 106),Z1437,(R u60 (R u52 Z2662 52) 60),Z4036⟩,⟨(R u7 Z720 7),(R Z1762 u106 106),Z3319,(R Z4128 u126 126)⟩,⟨Z945,Z2052,Z3689,Z945⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z997,(R (R (R Z2143 u44 44) u58 58) u170 170),Z3854⟩,⟨(R u71 Z327 71),Z1226,(R Z2487 u80 80),Z3986⟩,⟨Z538,(R Z1574 u29 29),Z2798,Z4072⟩,⟨(R Z780 u14 14),(R Z1869 u116 116),Z3417,(R Z4151 u126 126)⟩⟩,⟨⟨(R u65 Z63 65),Z1105,Z2258,Z3924⟩,⟨(R Z386 u80 80),(R (R (R Z1314 u28 28) u58 58) u154 154),(R (R Z2590 u113 113) u116 116),(R Z4004 u22 22)⟩,⟨Z587,(R (R (R Z1632 u28 28) u64 64) u160 160),Z2863,Z4091⟩,⟨Z878,(R u101 Z1934 101),Z3519,Z878⟩⟩,⟨⟨Z156,(R u7 Z1148 7),(R Z2351 u14 14),Z3949⟩,⟨Z456,(R (R Z1390 u89 89) u123 123),(R (R Z2646 u113 113) u123 123),Z4022⟩,⟨Z683,Z1712,(R (R (R Z3184 u58 58) u64 64) u190 190),(R Z4112 u126 126)⟩,⟨Z907,(R u101 (R u71 Z1999 71) 101),Z3635,Z907⟩⟩,⟨⟨Z285,Z1200,(R (R Z2434 u109 109) u127 127),(R Z3968 u14 14)⟩,⟨Z497,(R Z1446 u124 124),(R u52 Z2666 52),Z4040⟩,⟨(R Z728 u143 143),(R Z1788 u3 3),Z3323,(R Z4132 u106 106)⟩,⟨Z952,Z2056,Z3742,Z952⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1017,(R (R (R Z2193 u44 44) u59 59) u171 171),(R Z3898 u14 14)⟩,⟨(R u71 Z332 71),Z1233,(R u57 Z2506 57),(R Z3990 u106 106)⟩,⟨Z546,Z1584,Z2808,(R Z4077 u126 126)⟩,⟨(R u1 Z819 1),(R u37 (R Z1888 u5 5) 37),Z3427,(R Z4156 u126 126)⟩⟩,⟨⟨(R u65 Z67 65),Z1114,(R (R Z2273 u106 106) u124 124),Z3932⟩,⟨(R u1 Z402 1),(R (R Z1338 u89 89) u122 122),Z2594,(R (R Z4008 u22 22) u106 106)⟩,⟨(R Z594 u80 80),Z1650,(R Z2906 u116 116),Z4095⟩,⟨Z891,(R u101 Z1938 101),Z3560,Z891⟩⟩,⟨⟨(R Z164 u3 3),(R u71 Z1165 71),(R (R (R Z2378 u106 106) u109 109) u126 126),Z3954⟩,⟨Z467,Z1422,(R u52 Z2651 52),Z4026⟩,⟨(R (R Z699 u80 80) u94 94),Z1729,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z4118⟩,⟨Z914,Z2025,Z3647,Z914⟩⟩,⟨⟨Z290,Z1210,(R (R (R Z2458 u44 44) u64 64) u176 176),(R Z3972 u14 14)⟩,⟨Z512,(R (R u93 (R Z1494 u89 89) 93) u94 94),(R u37 Z2710 37),Z4044⟩,⟨(R u71 Z748 71),Z1814,Z3328,(R Z4136 u106 106)⟩,⟨Z961,Z2061,Z3753,Z961⟩⟩⟩,⟨⟨⟨Z35,(R Z1021 u116 116),(R (R Z2217 u105 105) u123 123),Z3906⟩,⟨(R u7 Z340 7),(R u57 Z1250 57),Z2547,Z3994⟩,⟨(R (R (R Z570 u28 28) u44 44) u140 140),(R Z1604 u127 127),Z2824,Z4082⟩,⟨(R Z833 u145 145),Z1905,Z3471,(R Z4161 u127 127)⟩⟩,⟨⟨(R u65 Z71 65),Z1125,Z2329,Z3940⟩,⟨(R u65 Z424 65),Z1353,Z2613,(R Z4012 u22 22)⟩,⟨(R Z598 u80 80),(R (R Z1658 u80 80) u94 94),(R Z2910 u116 116),(R Z4101 u127 127)⟩,⟨Z897,Z1957,Z3602,Z897⟩⟩,⟨⟨Z182,(R u71 Z1172 71),Z2385,(R Z3959 u127 127)⟩,⟨Z478,Z1428,(R u60 (R u52 Z2656 52) 60),Z4030⟩,⟨(R (R Z704 u80 80) u94 94),Z1751,(R (R (R Z3312 u124 124) u126 126) u127 127),Z4122⟩,⟨Z926,Z2034,Z3665,Z926⟩⟩,⟨⟨(R Z295 u69 69),Z1217,Z2469,(R Z3976 u14 14)⟩,⟨Z520,(R (R (R Z1525 u14 14) u22 22) u29 29),Z2758,(R Z4049 u127 127)⟩,⟨Z764,(R u52 Z1821 52),Z3384,Z4141⟩,⟨Z969,(R u57 Z2076 57),Z3773,Z969⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z982,(R (R (R Z2138 u44 44) u58 58) u170 170),Z3821⟩,⟨(R u71 Z320 71),Z1223,(R Z2484 u80 80),Z3982⟩,⟨Z531,Z1563,Z2791,Z4069⟩,⟨Z777,(R Z1865 u116 116),Z3412,Z4147⟩⟩,⟨⟨(R u1 Z44 1),(R u93 Z1060 93),(R (R Z2222 u105 105) u123 123),Z3919⟩,⟨(R u71 Z363 71),(R (R (R Z1310 u28 28) u58 58) u154 154),(R (R Z2566 u58 58) u178 178),(R Z4000 u22 22)⟩,⟨Z581,(R (R (R Z1628 u28 28) u64 64) u160 160),Z2859,Z4088⟩,⟨Z864,(R u37 Z1913 37),Z3500,Z864⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u7 Z1135 7),Z2341,Z3946⟩,⟨Z450,(R (R (R Z1366 u28 28) u59 59) u155 155),(R (R Z2643 u113 113) u116 116),Z4019⟩,⟨(R u93 Z631 93),(R u37 (R u1 Z1678 1) 37),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z4108⟩,⟨Z904,(R u37 (R u7 Z1974 7) 37),Z3613,Z904⟩⟩,⟨⟨Z187,Z1187,Z2404,(R Z3965 u14 14)⟩,⟨(R Z491 u106 106),(R Z1442 u124 124),(R u52 Z2663 52),Z4037⟩,⟨(R u7 Z722 7),(R Z1763 u106 106),Z3320,(R Z4129 u126 126)⟩,⟨Z947,Z2053,Z3696,Z947⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1001,Z2170,Z3866⟩,⟨(R u71 Z328 71),Z1227,(R u57 Z2490 57),Z3987⟩,⟨Z540,(R u93 Z1580 93),(R (R Z2800 u117 117) u126 126),Z4073⟩,⟨(R Z782 u14 14),(R Z1870 u116 116),Z3420,(R Z4152 u127 127)⟩⟩,⟨⟨(R u65 Z64 65),Z1106,Z2267,Z3926⟩,⟨Z387,Z1328,(R (R (R Z2591 u113 113) u116 116) u122 122),(R Z4005 u22 22)⟩,⟨Z588,Z1637,Z2869,Z4092⟩,⟨Z879,(R u101 Z1935 101),Z3545,Z879⟩⟩,⟨⟨Z158,(R u7 Z1149 7),(R Z2353 u14 14),Z3950⟩,⟨Z460,(R (R Z1391 u89 89) u123 123),(R u52 Z2648 52),Z4023⟩,⟨Z685,Z1723,Z3231,(R Z4114 u106 106)⟩,⟨Z908,(R u101 (R u71 Z2000 71) 101),Z3641,Z908⟩⟩,⟨⟨Z287,Z1202,Z2435,(R Z3969 u14 14)⟩,⟨Z499,(R u93 Z1487 93),(R u60 (R u52 Z2667 52) 60),(R Z4041 u106 106)⟩,⟨(R u71 Z742 71),(R Z1791 u3 3),Z3324,(R Z4133 u106 106)⟩,⟨Z954,Z2057,Z3746,Z954⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z1018 u116 116),(R (R (R Z2194 u44 44) u59 59) u171 171),Z3900⟩,⟨(R u71 (R Z333 u69 69) 71),(R u57 Z1239 57),Z2511,Z3991⟩,⟨Z547,Z1585,Z2811,(R Z4078 u127 127)⟩,⟨(R u1 Z821 1),(R u101 Z1889 101),Z3430,(R Z4157 u127 127)⟩⟩,⟨⟨(R u65 Z68 65),Z1118,(R (R Z2275 u106 106) u124 124),(R Z3936 u126 126)⟩,⟨(R Z410 u137 137),(R (R (R Z1339 u89 89) u94 94) u122 122),(R u52 Z2600 52),(R Z4009 u22 22)⟩,⟨(R Z595 u80 80),(R (R Z1653 u80 80) u94 94),(R Z2907 u116 116),Z4096⟩,⟨Z892,(R u101 Z1939 101),Z3598,Z892⟩⟩,⟨⟨Z178,(R u71 Z1167 71),(R (R (R Z2380 u106 106) u109 109) u126 126),Z3955⟩,⟨Z469,Z1423,(R u60 (R u52 Z2652 52) 60),Z4027⟩,⟨(R (R Z701 u80 80) u94 94),Z1732,(R (R (R Z3235 u61 61) u64 64) u191 191),Z4119⟩,⟨Z917,Z2028,Z3651,Z917⟩⟩,⟨⟨Z291,Z1212,(R (R (R Z2460 u44 44) u64 64) u176 176),(R Z3973 u14 14)⟩,⟨(R Z514 u3 3),Z1513,(R u37 Z2712 37),Z4045⟩,⟨(R u71 Z749 71),Z1817,Z3351,(R (R Z4138 u106 106) u126 126)⟩,⟨Z964,(R u57 Z2067 57),Z3754,Z964⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z1022 u116 116),(R Z2218 u105 105),Z3910⟩,⟨(R u7 Z341 7),(R u57 Z1251 57),Z2551,Z3995⟩,⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z1606,Z2829,Z4084⟩,⟨(R u65 Z840 65),(R u37 Z1907 37),Z3472,(R Z4163 u126 126)⟩⟩,⟨⟨Z87,(R Z1126 u94 94),Z2330,(R Z3941 u22 22)⟩,⟨(R (R Z436 u89 89) u105 105),Z1358,(R (R Z2620 u59 59) u179 179),(R Z4013 u22 22)⟩,⟨Z599,Z1659,(R Z2911 u116 116),(R Z4102 u127 127)⟩,⟨Z899,Z1958,Z3603,Z899⟩⟩,⟨⟨Z183,(R u71 Z1174 71),Z2388,(R Z3960 u14 14)⟩,⟨Z480,Z1431,(R u60 (R u52 Z2658 52) 60),(R Z4032 u126 126)⟩,⟨(R u7 Z710 7),Z1754,(R (R (R Z3313 u124 124) u126 126) u127 127),Z4123⟩,⟨Z932,Z2048,Z3666,Z932⟩⟩,⟨⟨(R Z296 u69 69),Z1219,Z2472,(R (R Z3978 u14 14) u126 126)⟩,⟨Z522,Z1553,Z2764,Z4065⟩,⟨Z765,Z1822,Z3385,Z4142⟩,⟨Z970,(R u57 Z2080 57),Z3811,Z970⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u52 Z989 52),(R (R (R Z2140 u44 44) u58 58) u170 170),Z3823⟩,⟨(R u71 Z321 71),Z1224,(R Z2485 u80 80),Z3984⟩,⟨Z532,Z1571,Z2792,(R Z4070 u106 106)⟩,⟨Z778,(R Z1867 u116 116),Z3413,Z4148⟩⟩,⟨⟨(R u1 Z45 1),(R (R Z1072 u69 69) u117 117),Z2254,Z3920⟩,⟨(R u71 Z366 71),(R (R (R Z1311 u28 28) u58 58) u154 154),(R (R (R Z2588 u113 113) u116 116) u122 122),(R Z4002 u22 22)⟩,⟨Z582,(R (R (R Z1629 u28 28) u64 64) u160 160),(R u52 Z2860 52),Z4089⟩,⟨Z866,(R u101 Z1932 101),Z3501,Z866⟩⟩,⟨⟨Z141,(R u7 Z1139 7),Z2343,Z3947⟩,⟨Z454,(R Z1388 u89 89),(R (R (R Z2644 u113 113) u116 116) u123 123),Z4020⟩,⟨(R u93 Z637 93),(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),Z4109⟩,⟨Z905,(R u101 (R u71 Z1988 71) 101),Z3632,Z905⟩⟩,⟨⟨Z190,Z1191,Z2415,(R Z3966 u14 14)⟩,⟨Z493,(R Z1444 u124 124),(R u60 (R u52 Z2664 52) 60),Z4038⟩,⟨(R u7 Z723 7),Z1765,Z3321,(R Z4130 u127 127)⟩,⟨Z948,Z2054,Z3703,Z948⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1004,Z2185,Z3868⟩,⟨(R u71 Z330 71),Z1228,(R u57 Z2493 57),Z3988⟩,⟨Z541,(R u93 Z1581 93),(R (R Z2804 u117 117) u126 126),Z4074⟩,⟨Z811,(R u37 Z1883 37),Z3424,Z4153⟩⟩,⟨⟨(R u65 Z65 65),Z1108,(R (R Z2270 u106 106) u124 124),Z3928⟩,⟨(R u1 Z389 1),(R (R (R Z1336 u89 89) u94 94) u122 122),(R (R Z2592 u113 113) u122 122),(R Z4006 u22 22)⟩,⟨Z592,Z1639,Z2899,Z4093⟩,⟨Z884,(R u101 Z1936 101),Z3548,Z884⟩⟩,⟨⟨Z159,(R u71 Z1161 71),Z2370,(R Z3951 u106 106)⟩,⟨(R Z461 u14 14),(R (R Z1393 u89 89) u123 123),(R u60 (R u52 Z2649 52) 60),Z4024⟩,⟨Z687,Z1726,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R Z4115 u106 106)⟩,⟨Z909,Z2011,Z3644,Z909⟩⟩,⟨⟨Z288,(R Z1205 u22 22),Z2439,(R Z3970 u14 14)⟩,⟨Z503,(R u125 (R u93 Z1489 93) 125),(R u37 Z2703 37),Z4042⟩,⟨(R u71 Z745 71),Z1799,Z3325,(R Z4134 u106 106)⟩,⟨Z956,Z2059,Z3750,Z956⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z1019 u116 116),(R (R (R Z2195 u44 44) u59 59) u171 171),(R Z3902 u22 22)⟩,⟨Z334,(R u57 Z1244 57),Z2541,Z3992⟩,⟨Z557,(R u93 Z1590 93),Z2815,Z4079⟩,⟨(R u1 Z825 1),(R u101 Z1890 101),Z3449,Z4158⟩⟩,⟨⟨(R u65 Z69 65),(R Z1123 u94 94),(R u37 Z2278 37),(R Z3938 u127 127)⟩,⟨(R u65 Z415 65),(R (R Z1340 u94 94) u122 122),Z2606,(R Z4010 u22 22)⟩,⟨Z596,(R (R Z1655 u80 80) u94 94),(R Z2908 u116 116),(R Z4099 u126 126)⟩,⟨Z894,(R u101 Z1940 101),Z3599,Z894⟩⟩,⟨⟨Z179,(R u71 Z1169 71),Z2382,Z3956⟩,⟨Z472,Z1425,(R u52 Z2654 52),Z4028⟩,⟨(R (R Z702 u80 80) u94 94),Z1735,Z3310,Z4120⟩,⟨Z919,Z2029,Z3661,Z919⟩⟩,⟨⟨Z292,Z1213,(R (R (R Z2461 u44 44) u64 64) u176 176),(R Z3974 u14 14)⟩,⟨(R Z515 u3 3),(R (R (R Z1521 u14 14) u22 22) u29 29),Z2753,Z4046⟩,⟨(R u71 Z751 71),Z1818,Z3352,(R (R Z4139 u106 106) u127 127)⟩,⟨Z966,(R u57 Z2070 57),Z3756,Z966⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z1047 u5 5) u22 22) u29 29),(R (R Z2219 u105 105) u123 123),Z3913⟩,⟨(R u7 Z342 7),(R Z1256 u29 29),(R u52 Z2553 52),(R Z3997 u126 126)⟩,⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z1608,Z2839,(R Z4085 u106 106)⟩,⟨(R u65 Z843 65),(R u37 Z1908 37),Z3475,(R Z4164 u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R Z1127 u94 94),Z2332,Z3942⟩,⟨Z440,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2639,(R (R Z4015 u22 22) u126 126)⟩,⟨(R (R (R Z623 u5 5) u14 14) u29 29),(R u37 (R u1 Z1666 1) 37),(R u57 Z2928 57),Z4104⟩,⟨Z901,(R u37 (R u7 Z1962 7) 37),Z3604,Z901⟩⟩,⟨⟨Z184,(R u71 Z1175 71),Z2392,(R (R Z3961 u14 14) u22 22)⟩,⟨Z483,Z1432,(R u52 Z2660 52),(R Z4033 u127 127)⟩,⟨(R u7 Z713 7),Z1757,Z3317,Z4124⟩,⟨(R Z940 u3 3),Z2049,Z3668,(R Z940 u3 3)⟩⟩,⟨⟨(R u7 Z304 7),Z1220,Z2473,(R (R Z3979 u14 14) u127 127)⟩,⟨Z523,Z1558,Z2767,Z4066⟩,⟨Z768,Z1831,Z3386,Z4143⟩,⟨Z971,Z2086,Z3813,Z971⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2479550 ok2479550)
