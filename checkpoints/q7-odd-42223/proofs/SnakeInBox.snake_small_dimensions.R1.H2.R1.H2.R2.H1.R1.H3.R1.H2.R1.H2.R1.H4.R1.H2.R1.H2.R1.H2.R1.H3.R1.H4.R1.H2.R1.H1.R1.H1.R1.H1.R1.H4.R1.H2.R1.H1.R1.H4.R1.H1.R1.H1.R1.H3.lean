import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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

theorem spliceBase {f : Nat → Bool} {depth n : Nat} {s base : Store4} (hb : Good4 f base) (hs : Good4 f s)
    {p : Prog} {a : List (Nat × Nat)}
    (ok : fits4 (runProg depth (evenMask n) (s, get4 s 0) p).1 a = true) :
    Good4 f (carry4 depth base a) := by
  have r := (runProg_sound (st := (s, get4 s 0)) depth n hs (hs 0) p).1
  induction a with
  | nil => exact hb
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

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s2471332 : Store4 := (node (node (node (node (node (lf 141839281831940) (lf 1417261) (lf 5973401673) (lf 141304291655872)) (node (lf 5435957257) (lf 30239992635415) (lf 123709890961617) (lf 3244383)) (node (lf 120407060603027) (lf 4362469408) (lf 15638241481) (lf 11543429164)) (node (lf 11476967587) (lf 1925339) (lf 549504032302579762) (lf 126458870415456))) (node (node (lf 1409392645) (lf 12819243183) (lf 14967070931) (lf 3211535)) (node (lf 10403111059) (lf 101717107974297) (lf 15369789603) (lf 10470088732)) (node (lf 10805829783) (lf 125907840344261) (lf 7315693645) (lf 105565330604086)) (node (lf 6778298373) (lf 15906611405) (lf 974903) (lf 6778298373))) (node (node (lf 1677860873) (lf 12953460911) (lf 123709890977949) (lf 3244321)) (node (lf 47830836387863) (lf 12148121757) (lf 1062975421309026468) (lf 98966247473176)) (node (lf 35736342732825) (lf 44535120453701) (lf 13503584176538449985582) (lf 125357211287616)) (node (lf 1368103) (lf 12396644407632502292496) (lf 8523833435) (lf 1368103))) (node (node (lf 385041) (lf 1499315) (lf 105785658223678075989245982) (lf 3227975)) (node (lf 18143619751945) (lf 17114341567) (lf 9076870068535266164902) (lf 13087506460)) (node (lf 123708011454623) (lf 8560262142083443769480) (lf 17248919785) (lf 139651399532616)) (node (lf 7046750245) (lf 14765719762) (lf 572024230805094462) (lf 7046750245)))) (node (node (node (lf 1597573) (lf 486415151055323172) (lf 6510288921) (lf 3227907)) (node (lf 10805715085) (lf 531458844581576726) (lf 9445746397716005191840) (lf 3178861)) (node (lf 1286173) (lf 17248559281) (lf 7315742819) (lf 139649520484396)) (node (lf 8338730055520019054755) (lf 6241787981) (lf 2023603) (lf 139653412798566))) (node (node (lf 4630814725) (lf 16040452263) (lf 16846119067) (lf 3326223)) (node (lf 29139004465171) (lf 101717040857240) (lf 1876069) (lf 12886007872)) (node (lf 12819095707) (lf 15369609413) (lf 15906726117) (lf 13893025846)) (node (lf 88255274414894044026257412) (lf 647239) (lf 7986798679) (lf 88255274414894044026257412))) (node (node (lf 9740205143287027277828) (lf 12953460881) (lf 123709890863261) (lf 3178801)) (node (lf 10256632915856673923090) (lf 35738356211743) (lf 61029808365639) (lf 109961363914776)) (node (lf 53330676293661) (lf 3837319124235667931144) (lf 17114718439) (lf 1597519)) (node (lf 6912598055) (lf 14027399313) (lf 2056427) (lf 6912598055))) (node (node (lf 1216014783430770704) (lf 1466515) (lf 1008928926708908190) (lf 3244363)) (node (lf 396334361072533512) (lf 140200686117039) (lf 57731273498697) (lf 10469687324)) (node (lf 123705863938193) (lf 745551) (lf 1153052362329948336) (lf 15034081376)) (node (lf 57177826181156) (lf 52232641470535) (lf 141304358756543) (lf 57177826181156)))) (node (node (node (lf 1597587) (lf 3288719399) (lf 14564270233) (lf 3326211)) (node (lf 14027202705) (lf 135802505339063) (lf 1859683) (lf 3244399)) (node (lf 990879889489084556) (lf 1728707) (lf 16040960235) (lf 109963242962996)) (node (lf 6778298403) (lf 7315497029) (lf 1859795) (lf 6778298403))) (node (node (lf 1122439) (lf 4362477615) (lf 53332555816989) (lf 3277077)) (node (lf 29139004465157) (lf 1581229) (lf 486445941139456036) (lf 1695879)) (node (lf 1318945) (lf 1630279) (lf 15906676909) (lf 126456051843126)) (node (lf 99517413499013) (lf 1695943) (lf 17114783927) (lf 99517413499013))) (node (node (lf 900799099506311300) (lf 3557187619) (lf 69825498701915) (lf 3244351)) (node (lf 100615582834835) (lf 69823216672815) (lf 4353900032388126785574) (lf 123155503644696)) (node (lf 53330676293649) (lf 119310502125765) (lf 16040960233) (lf 15436636262)) (node (lf 100617059360931) (lf 6107619411) (lf 999532) (lf 100617059360931))) (node (node (lf 1695889) (lf 3557179412) (lf 53332690051105) (lf 3178833)) (node (lf 972878685320454294) (lf 17114325151) (lf 7047274569) (lf 139648446742556)) (node (lf 123708011454617) (lf 1695949) (lf 974947) (lf 15436734566)) (node (lf 1400875) (lf 4353854988144777773126) (lf 9445881521099733975230) (lf 1400875)))) (node (node (node (lf 872488965) (lf 4228243495) (lf 6376104027) (lf 3178765)) (node (lf 3422724115) (lf 9076626847213796245654) (lf 7181492323) (lf 3252619)) (node (lf 4228112411) (lf 55530236715013) (lf 1941613) (lf 123157382692916)) (node (lf 3020201989) (lf 14832771277) (lf 2023543) (lf 3020201989))) (node (node (lf 1122313) (lf 4362477585) (lf 6510321693) (lf 3277079)) (node (lf 1237015) (lf 1417373) (lf 128108474179749) (lf 15436144742)) (node (lf 35736342749209) (lf 1468229559387799623) (lf 1957999) (lf 12885549120)) (node (lf 810742502000967812) (lf 53331750395977) (lf 1040507) (lf 810742502000967812))) (node (node (lf 95118293082253) (lf 12282405043) (lf 69825364451415) (lf 3178821)) (node (lf 819742003734659206) (lf 11732696719070564040734) (lf 9076870068535266394310) (lf 94568469331996)) (node (lf 88521357631641) (lf 8560262142083443769540) (lf 17248936169) (lf 13422477384)) (node (lf 1035923583015338118) (lf 14698569875) (lf 2089087) (lf 1035923583015338118))) (node (node (lf 927837191354318982) (lf 12416622757) (lf 436900846807679008) (lf 3244381)) (node (lf 1270064574955225115) (lf 35738356162593) (lf 860233) (lf 13087637548)) (node (lf 1335331) (lf 1794255) (lf 1007667) (lf 15301640278)) (node (lf 129204227498147) (lf 1777753) (lf 17249067233) (lf 129204227498147))))) (node (node (node (node (lf 1106053) (lf 26941055082509) (lf 48934106505241) (lf 3162371)) (node (lf 3288604689) (lf 34638307581975) (lf 141302345474257) (lf 3277151)) (node (lf 14698127515) (lf 12953575609) (lf 128108541542600) (lf 123156845821996)) (node (lf 12013838499) (lf 1053962173398220994) (lf 2056439) (lf 139653010145376))) (node (node (lf 2483134469) (lf 11745452199) (lf 16846151899) (lf 3244303)) (node (lf 945853788618670227) (lf 106115288719513) (lf 15772475619) (lf 11543830572)) (node (lf 12819112095) (lf 15369576645) (lf 7315693613) (lf 13087719478)) (node (lf 29140078338053) (lf 8707854109071898083468) (lf 8523800679) (lf 29140078338053))) (node (node (lf 40133852274697) (lf 106114751766673) (lf 14832853149) (lf 3326245)) (node (lf 47832447000599) (lf 105565197271196) (lf 1062977070777794724) (lf 100065759117336)) (node (lf 53328528777241) (lf 48933166964805) (lf 16040943847) (lf 126456722931776)) (node (lf 3691307043) (lf 15101206733) (lf 17114816747) (lf 3691307043))) (node (node (lf 647185) (lf 12282388643) (lf 140202833862875) (lf 3342663)) (node (lf 396334361072549908) (lf 106115691372719) (lf 9076870067985174806694) (lf 109961632350236)) (node (lf 88521223381137) (lf 8560262142083443753096) (lf 1153052362330144976) (lf 704591)) (node (lf 3288653833) (lf 14497235140) (lf 572024230804963390) (lf 3288653833)))) (node (node (node (lf 1204359) (lf 486415151055323148) (lf 5973286937) (lf 3252619)) (node (lf 10805715081) (lf 531454995955236886) (lf 9445746397716005126304) (lf 3195245)) (node (lf 51129505521685) (lf 9445602264933327044768) (lf 8255283307) (lf 100067638165556)) (node (lf 1351717) (lf 7315529805) (lf 2056419) (lf 1351717))) (node (node (lf 11074084997) (lf 1450033) (lf 9224371956933029675162) (lf 3178773)) (node (lf 15944596496389) (lf 105565532881048) (lf 59930162520101) (lf 1597575)) (node (lf 14966579355) (lf 13758931077) (lf 15906726061) (lf 12214517814)) (node (lf 99517413499043) (lf 778319) (lf 7986798647) (lf 99517413499043))) (node (node (lf 110511187370117) (lf 864788446912544912) (lf 14832738461) (lf 3244337)) (node (lf 10256777031044749778962) (lf 69823350956087) (lf 61029808136231) (lf 10201194520)) (node (lf 35736342700049) (lf 3837319128084159971336) (lf 16040911023) (lf 1597526)) (node (lf 6912663591) (lf 15101206673) (lf 2056411) (lf 6912663591))) (node (node (lf 1187975) (lf 1482805) (lf 1144036915530023070) (lf 3260747)) (node (lf 119309428007063) (lf 140200686117023) (lf 7047274597) (lf 123155772080156)) (node (lf 123708011454621) (lf 876623) (lf 1153052362061512880) (lf 15301640271)) (node (lf 57177155076104) (lf 52232641470487) (lf 140203773386943) (lf 57177155076104)))) (node (node (node (lf 1597603) (lf 4228259887) (lf 123709622395033) (lf 3350935)) (node (lf 7674638256168252833928) (lf 7010591510958326464662) (lf 6913040483) (lf 3285391)) (node (lf 2214846487) (lf 1859779) (lf 16846266603) (lf 12080242740)) (node (lf 29140078338083) (lf 7315628109) (lf 1859763) (lf 29140078338083))) (node (node (lf 1237127) (lf 4362477613) (lf 6241869853) (lf 3326229)) (node (lf 10182728842672787832836) (lf 1581213) (lf 468429893160960036) (lf 1106006)) (node (lf 18144022470681) (lf 56630687899719) (lf 15906480301) (lf 139650191573046)) (node (lf 125906229502117) (lf 1827023) (lf 16577781943) (lf 125906229502117))) (node (node (lf 900803497552822404) (lf 3557187603) (lf 69825498701911) (lf 3277119)) (node (lf 100615985504407) (lf 69823216672799) (lf 4353927054535982366758) (lf 125354526933016)) (node (lf 87045020344130017658339344) (lf 114912455614601) (lf 17248936173) (lf 17047249022)) (node (lf 127005875298467) (lf 5839151123) (lf 999516) (lf 127005875298467))) (node (node (lf 1302663) (lf 29140413874196) (lf 53332555735073) (lf 3211601)) (node (lf 972878684850667656) (lf 140200551833775) (lf 7047258185) (lf 98967589650476)) (node (lf 123708011454609) (lf 1679555) (lf 974899) (lf 17046683727)) (node (lf 96218878664867) (lf 4353854988144777773078) (lf 9445881521099197104318) (lf 96218878664867)))) (node (node (node (lf 1409359877) (lf 7449468967) (lf 6241869907) (lf 3195149)) (node (lf 5570207763) (lf 9076653869361651826838) (lf 6913024035) (lf 3187075)) (node (lf 4228112407) (lf 1459208065542299652) (lf 7315742821) (lf 125356405981236)) (node (lf 6778363941) (lf 15906513101) (lf 1040503) (lf 6778363941))) (node (node (lf 1677795333) (lf 11215908654132681342992) (lf 6241755165) (lf 3326231)) (node (lf 30238247673875) (lf 12953493677) (lf 1062977070778040516) (lf 17046757502)) (node (lf 53328528793625) (lf 927851487757353094) (lf 69826438324327) (lf 13893107776)) (node (lf 1026919682631049378) (lf 53331750395921) (lf 1007723) (lf 1026919682631049378))) (node (node (lf 112711552835717) (lf 1482931) (lf 69825364418591) (lf 3227973)) (node (lf 1253401) (lf 12953575607) (lf 9076870068535266394278) (lf 98966515908636)) (node (lf 123705863954589) (lf 7969930299079227113608) (lf 16040927441) (lf 123158724870216)) (node (lf 1035927981531652230) (lf 14564352197) (lf 69827243663423) (lf 1035927981531652230))) (node (node (lf 1187857) (lf 101167217918116) (lf 436899747296051232) (lf 3277149)) (node (lf 1270064574955216914) (lf 4362584112) (lf 15638257893) (lf 109962706092076)) (node (lf 2617548835) (lf 1925327) (lf 811091) (lf 15435874390)) (node (lf 15772000427) (lf 53332287348809) (lf 17249067201) (lf 15772000427))))) (node (node (node (node (lf 1204357) (lf 59926672416805) (lf 5973401625) (lf 3187075)) (node (lf 5436088337) (lf 279253416822489110) (lf 9445746397716005191888) (lf 3318163)) (node (lf 14698111123) (lf 12953526433) (lf 1925227) (lf 125355869110316)) (node (lf 11476983971) (lf 1679437) (lf 2023651) (lf 126459138850916))) (node (node (lf 2483200005) (lf 16040452267) (lf 14967070875) (lf 3260687)) (node (lf 15944596496403) (lf 106115288703129) (lf 15504007331) (lf 12080701492)) (node (lf 14966595743) (lf 13490495621) (lf 7315497005) (lf 109963377180726)) (node (lf 55528894341157) (lf 1695823) (lf 8523800663) (lf 55528894341157))) (node (node (lf 4899086345) (lf 12953460909) (lf 15101305037) (lf 3211559)) (node (lf 47832446984211) (lf 1564735) (lf 1892455) (lf 105563317338136)) (node (lf 35736342732817) (lf 40136939708425) (lf 17114718443) (lf 139650862661696)) (node (lf 6912532515) (lf 14027432081) (lf 17114816731) (lf 6912532515))) (node (node (lf 647199) (lf 12282388627) (lf 123710025195679) (lf 3162443)) (node (lf 396330512580509704) (lf 106115691372703) (lf 1908841) (lf 10469629980)) (node (lf 106113677893785) (lf 647245) (lf 1153052362330144944) (lf 1695830)) (node (lf 3288637449) (lf 14765670596) (lf 572024230268092478) (lf 3288637449)))) (node (node (node (lf 1335431) (lf 11879686309) (lf 15101272265) (lf 3260675)) (node (lf 14026940553) (lf 531458844581478422) (lf 9445746397715736690848) (lf 3244397)) (node (lf 414348759850500116) (lf 1614019) (lf 7449960547) (lf 105565196386356)) (node (lf 3020202019) (lf 5436448781) (lf 2056403) (lf 3020202019))) (node (node (lf 13221568645) (lf 3288719405) (lf 1810525) (lf 3195157)) (node (lf 29139004497941) (lf 1126004372394033306) (lf 59930162274341) (lf 13422878792)) (node (lf 12819095703) (lf 15369543813) (lf 130307900350637) (lf 123157516910646)) (node (lf 125905692565667) (lf 909391) (lf 7986667575) (lf 125905692565667))) (node (node (lf 110511187435657) (lf 1466419) (lf 1826911) (lf 3309873)) (node (lf 10256777044239291973655) (lf 69823350956079) (lf 4353927054535982596166) (lf 13892780056)) (node (lf 53328528744465) (lf 3837319128084159954952) (lf 17114718383) (lf 15033983072)) (node (lf 56628540203047) (lf 8265082710607389065360) (lf 8255283293) (lf 56628540203047))) (node (node (lf 1302673) (lf 29140480991253) (lf 1843297) (lf 3293515)) (node (lf 828750302635278472) (lf 17114325175) (lf 7047274569) (lf 125354795368476)) (node (lf 106113677861009) (lf 876635) (lf 1153051262549885104) (lf 15302516836)) (node (lf 57177826181128) (lf 47834326425623) (lf 9445881521099734106334) (lf 57177826181128)))) (node (node (node (lf 873787397950718084) (lf 7449485359) (lf 123159866572952) (lf 3211529)) (node (lf 1204243) (lf 9076653869361651925158) (lf 7181475939) (lf 3309935)) (node (lf 4228128799) (lf 1613893) (lf 16040943787) (lf 13893009460)) (node (lf 55528894275619) (lf 7315496973) (lf 1728691) (lf 55528894275619))) (node (node (lf 1368199) (lf 3288702993) (lf 6510321741) (lf 3211543)) (node (lf 10182836931262867980292) (lf 1482925) (lf 486445941139210276) (lf 15033491552)) (node (lf 35736342749213) (lf 1468220762757857351) (lf 130307497500845) (lf 13087801408)) (node (lf 125905692565637) (lf 1958095) (lf 139654554501302) (lf 125905692565637))) (node (node (lf 9887797112474236461060) (lf 3691405347) (lf 53332690001951) (lf 3326271)) (node (lf 100615985488019) (lf 11732417495893667069982) (lf 131407277777063) (lf 126454038577176)) (node (lf 87046200935750735069642768) (lf 128107668906183) (lf 16040960209) (lf 13422420040)) (node (lf 127005875364007) (lf 1794259) (lf 8188166236) (lf 127005875364007))) (node (node (lf 1433759) (lf 29140413874196) (lf 436900847076180048) (lf 3244369)) (node (lf 7969822190145161576584) (lf 140200551833759) (lf 860261) (lf 100067101294636)) (node (lf 7084274890716363292816) (lf 1794253) (lf 1007715) (lf 17047347326)) (node (lf 129204361732267) (lf 4353827965996922093590) (lf 9445881518900173848766) (lf 129204361732267)))) (node (node (node (lf 2483101701) (lf 7449600047) (lf 8255152219) (lf 3326221)) (node (lf 3422740499) (lf 9076653868811560468630) (lf 15504023779) (lf 3219847)) (node (lf 6375596055) (lf 1459221259950268420) (lf 59930565189677) (lf 126455917625396)) (node (lf 3557072901) (lf 14832738501) (lf 974951) (lf 3557072901))) (node (node (lf 40133852209157) (lf 106114751783085) (lf 12839366271999406604316) (lf 3277083)) (node (lf 47830433718291) (lf 12953493661) (lf 1062977070778040484) (lf 85772107743256)) (node (lf 53330676293663) (lf 1035941177349128326) (lf 69826438291503) (lf 12885606464)) (node (lf 1026915284114751620) (lf 53331750363153) (lf 1007707) (lf 1026915284114751620))) (node (node (lf 918828892453707908) (lf 12148170915) (lf 105784551419033653416149022) (lf 3342661)) (node (lf 18143619768341) (lf 12953575599) (lf 8781695141208057757862) (lf 100066027552796)) (node (lf 106113677910169) (lf 8560226109437932765320) (lf 16040927409) (lf 125357748158536)) (node (lf 3288653861) (lf 14832787653) (lf 69826438225983) (lf 3288653861))) (node (node (lf 2214731785) (lf 1499191) (lf 123710025212113) (lf 3342685)) (node (lf 87421711769747) (lf 4362584096) (lf 128108608659657) (lf 11543371820)) (node (lf 6644080675) (lf 1794243) (lf 811059) (lf 17046683734)) (node (lf 15771984035) (lf 6510288983) (lf 141304358772929) (lf 15771984035))))) (node (node (node (node (lf 1335429) (lf 216197523944275980) (lf 6510288969) (lf 3195139)) (node (lf 5436219409) (lf 531458844581576742) (lf 8302034753247350751392) (lf 3342687)) (node (lf 981871590655615122) (lf 12953460897) (lf 7449976939) (lf 126455380754476)) (node (lf 15235113123) (lf 5436448837) (lf 2023635) (lf 139653278580836))) (node (node (lf 4630683653) (lf 12819226791) (lf 14698569883) (lf 3293455)) (node (lf 29138736029715) (lf 105565532897460) (lf 15772442787) (lf 12214919222)) (node (lf 10671579287) (lf 125907571875973) (lf 13429720636300764741676) (lf 12214460470)) (node (lf 55528894275589) (lf 663631) (lf 8523800631) (lf 55528894275589))) (node (node (lf 4899151881) (lf 11879686289) (lf 15101304989) (lf 3227943)) (node (lf 47832447049751) (lf 35738356211759) (lf 61029942616135) (lf 13087473688)) (node (lf 53328528777233) (lf 3837319128084159971396) (lf 16040943791) (lf 13423370312)) (node (lf 3691372583) (lf 15101206729) (lf 2089211) (lf 3691372583))) (node (node (lf 647215) (lf 1466531) (lf 140202833862815) (lf 3195211)) (node (lf 396334361072549896) (lf 140200686117047) (lf 7047274597) (lf 13892812828)) (node (lf 123705863938201) (lf 745549) (lf 1071986469257216176) (lf 15033172047)) (node (lf 26390829498376) (lf 14765719748) (lf 572022031244836926) (lf 26390829498376)))) (node (node (node (lf 1335443) (lf 1433647) (lf 15101272217) (lf 3285391)) (node (lf 11879587985) (lf 101717107957927) (lf 9445746396616225063072) (lf 3211631)) (node (lf 414348759850500108) (lf 1630403) (lf 8255299691) (lf 13087703092)) (node (lf 3557072931) (lf 6241755205) (lf 2056371) (lf 3557072931))) (node (node (lf 13221798021) (lf 35737416622125) (lf 6510321755) (lf 3227925)) (node (lf 29138736029701) (lf 1581237) (lf 486445941139456068) (lf 1105999)) (node (lf 14966841503) (lf 8412634141899923931268) (lf 15906676941) (lf 125356540198966)) (node (lf 125906229436579) (lf 1712335) (lf 17114783975) (lf 125906229436579))) (node (node (lf 684626317392527492) (lf 3691421747) (lf 53332690034775) (lf 3211583)) (node (lf 10256777044239291965458) (lf 69823350956063) (lf 4353927054535982596134) (lf 10201251864)) (node (lf 53330676293657) (lf 114912455614661) (lf 140203773485287) (lf 15302418532)) (node (lf 10847144912193109418018) (lf 1728595) (lf 8188166236) (lf 10847144912193109418018))) (node (node (lf 1433745) (lf 3557179428) (lf 53332690051153) (lf 3342667)) (node (lf 972865490711134344) (lf 17114325167) (lf 860263) (lf 126454307012636)) (node (lf 123705863905425) (lf 1486246157188972620) (lf 1007735) (lf 15435874383)) (node (lf 57177826164744) (lf 52232641372183) (lf 9445881521099734106302) (lf 57177826164744)))) (node (node (node (lf 1089541) (lf 4228243499) (lf 1794139) (lf 3227913)) (node (lf 1543675923) (lf 9076653869361651925142) (lf 6778806307) (lf 3342703)) (node (lf 6375612447) (lf 55530505183301) (lf 9224444023324234498218) (lf 12080300084)) (node (lf 3557138469) (lf 14027432133) (lf 1126035161941164210) (lf 3557138469))) (node (node (lf 1630343) (lf 35737416605713) (lf 53332555702301) (lf 3227927)) (node (lf 10182836931263069331460) (lf 1482909) (lf 128108474425509) (lf 15301927012)) (node (lf 53328528793629) (lf 1468229558850879559) (lf 1067481769849749676) (lf 109964048269376)) (node (lf 125906229436549) (lf 1712209) (lf 2056315) (lf 125906229436549))) (node (node (lf 9887797121270329483268) (lf 3691405331) (lf 69825498701855) (lf 3350935)) (node (lf 711652314142883974) (lf 11732696719620923834398) (lf 135805726941351) (lf 139648178307096)) (node (lf 87046201075363972919820304) (lf 128107668906181) (lf 16040960177) (lf 13893173320)) (node (lf 819750800901554310) (lf 1728659) (lf 884828) (lf 819750800901554310))) (node (node (lf 1695919) (lf 3557064724) (lf 436900847076180000) (lf 3342673)) (node (lf 972878685320454280) (lf 1581121) (lf 7047258185) (lf 105564659515436)) (node (lf 8265006124671624773776) (lf 1925325) (lf 1007699) (lf 15033172054)) (node (lf 11611234467) (lf 4353854988144777674774) (lf 9408965512754617893054) (lf 11611234467)))) (node (node (node (lf 4630585349) (lf 11879702695) (lf 14967087323) (lf 3162383)) (node (lf 3025491222364862709779) (lf 106115288719541) (lf 15772459235) (lf 10201653272)) (node (lf 6375858207) (lf 13758963909) (lf 7315742765) (lf 139650057355316)) (node (lf 6778429477) (lf 15906480325) (lf 974935) (lf 6778429477))) (node (node (lf 4899020805) (lf 11879702701) (lf 15101305051) (lf 3178785)) (node (lf 30238650343447) (lf 12953428125) (lf 1044961022799544484) (lf 94568200896536)) (node (lf 18143888220177) (lf 1646665) (lf 13503516619794991923246) (lf 123158187999296)) (node (lf 1026919682631049348) (lf 12396576851988690042896) (lf 8523833451) (lf 1026919682631049348))) (node (node (lf 253969) (lf 12148170899) (lf 105785658228184424664121374) (lf 3211591)) (node (lf 13745439023113) (lf 12953575583) (lf 9076843046387410583718) (lf 105563585773596)) (node (lf 123705863954585) (lf 8560262138234951729288) (lf 16040730801) (lf 126457259802696)) (node (lf 2617548809) (lf 120960776290500) (lf 572024230805094494) (lf 2617548809))) (node (node (lf 3288473609) (lf 34638307680279) (lf 123710025179345) (lf 3211615)) (node (lf 10537361555) (lf 35738289045536) (lf 15638257865) (lf 13892943916)) (node (lf 11208532131) (lf 1925315) (lf 679987) (lf 125359358771296)) (node (lf 1053937981860438178) (lf 53332287348761) (lf 17248821441) (lf 1053937981860438178))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e2e39583fd0e59 0x1b3a3c6c32307bd 0x1d6a3c7c3fd0812 0x1d623c8c7770802) (w 0x1e443c9c3fd080e 0x10c422784768f23 0xfcc2bf82888863 0x31c22a82c90f2b)) (q (w 0x133c2be82868f2f 0xdfc00a47998396 0x5a40ad807886ff 0x1e6e0d9850282b7) (w 0x184600086130c21 0x17423cec22b05f5 0x1a64334479f8a32 0x1e86000836f0c12))) (q (q (w 0x18223d1c24f04e1 0x1882304c0010c16 0x403486070d3a 0x1400781bc8c17) (w 0x1e9e0cd84b08f4b 0xf642cb47a98926 0x1eb60a482fc8f57 0xbf23d7c3cb0915)) (q (w 0x67c13747b1829e 0x1e662d587988f67 0x1ed629881b30979 0xf823dbc1cb050d) (w 0x69413747b9885a 0x1ef60cb826e8f77 0x11da3dfc18b04dd 0x184c31447c18872)))) (q (q (q (w 0x18a6331861380d2 0x1f0e28c842d0bad 0x16ac267857d0515 0x1f1e01c80e68f8b) (w 0xf823e4c4ef0ebd 0x10143ac47cb87ae 0x1f3e0e584ce8f9b 0x177a094c1290855)) (q (w 0x50418047d1889a 0x1f5622984768fa7 0x12fa3ebc44707c1 0xf8a3ecc59107b6) (w 0x4b406b47db862a 0x199a3eec2950532 0x1a41b786210d3a 0x1f8609581068fbf))) (q (q (w 0x1dfa3f1c5010e35 0x28a3f2c74102e2 0x16441ef47e787ae 0x1fae19184bb0fd3) (w 0x1fb624984e70965 0x3ba3f7c59107c5 0xf541f047f182e2 0xebc1d883608fe7)) (q (w 0x1fd6091807886c3 0x162414d42218442 0xb7e16f80788537 0x1fde2d0824f050d) (w 0x1fe617385b10bdd 0x12fa3fdc24f04e5 0xf5c1f147fd8646 0x16e429185d08fff))))) (q (q (q (q (w 0x200e2e382ac9003 0xa5a402c49d0975 0xbac03c480785b6 0x104c247480985d2) (w 0x16441f0480b878e 0x203e1768296901b 0xb7a408c4530bc5 0xbc403c42dd85ba)) (q (w 0x199c1b742df85de 0x205625084bc9027 0x12ea07fc0ff0fcd 0x10b41f248178646) (w 0x206e2bc85d29033 0x20760b281670e7d 0x207e2b985790bc5 0x17962f3856f0bc9))) (q (q (w 0x179e1a48081068d 0x2086283850d095d 0x12c2411c5b90ba1 0x19941b748258926) (w 0xf2c24646058c0a 0x9241208078904f 0x20ae2c585ee9053 0x20b6025832506bd)) (q (w 0x20be294849f0975 0xbf2418c2cb05f5 0x5c424748338262 0x128c26c48358bfe) (w 0x13f425f48378a86 0xf9241cc49d0646 0xca41ef483b87aa 0x180c34d862a907b)))) (q (q (q (w 0x194a41fc0010166 0xb64420c6250d26 0x1c0df484380d2 0x13c40f540078376) (w 0x49c08341bb8396 0x41e2cb82ad07aa 0x6fe27581cb03d1 0x211625885750ba1)) (q (w 0x12c23dbc5ab0f6d 0x12fa423c5d50aea 0x72c2684849864e 0xdbc307866a9097) (w 0x7ba335c67b0c1f 0xca4260484d8332 0x21462ce8788909f 0xa52429c04701d1))) (q (q (w 0x50417e4855858a 0x19a6334836e90af 0x7ba42cc4fb0979 0x524180485b8466) (w 0x217e119830090bb 0x1a2430c4930999 0x8f403c46218c42 0xccc268423d8486)) (q (w 0x30c2d682888487 0x21960cf87fa90c7 0x219e05f80bb0c15 0x1e82434c24f04dd) (w 0x1752435c4990936 0x16541f1486d8af2 0x89c3fa486f84f6 0xd2a3fac299052e)))))) (q (q (q (q (q (w 0x10341f34871877a 0x161c1ef4873888e 0x21de127828a90eb 0x174a337c66f06dd) (w 0x152426c48798872 0x1a6430b487b8b5e 0x21f606180e48c2f 0xfc232dc6990cb5)) (q (w 0x180c000487f8af6 0x16e42f146038d36 0xf4422783f09103 0x221628a81fe9107) (w 0x21ea443c81b04e1 0x16e42e94889893a 0x223628084ba9117 0x1ef2447c8690e59))) (q (q (w 0x206c13748919036 0x15aa44ac42d1127 0x17ca44bc3b5075e 0x1e22f9c5f50b06) (w 0x21a22fac2f305ea 0xc3c1ac4899832e 0x13e43e4489b861a 0x227615986dc8f93)) (q (w 0xb8e17282e300f1 0x214244fc0b907e5 0x14441c148518b36 0x14462b5856d0742) (w 0x222a450c0d101d9 0x62c43448a3885a 0x229e12787b2914b 0x22a62a2852b0ad1)))) (q (q (q (w 0x22ae27f85490ad5 0x15a2288c89b0a21 0x93c3db489b8a66 0x22be0cf8704915b) (w 0x20ae2a4882b10f5 0xfd2458c3ef09a1 0x1a4c31248b38506 0x210642080688c4b)) (q (w 0xe407748b585ae 0x22e629c8564916f 0x18fe30f869b0c7d 0x1a245dc06902a6) (w 0x14642b4463f8c7e 0x116c22c87de917b 0x230617085f2917f 0x15a2461c5310985))) (q (q (w 0x1b4a1ccc3990742 0x15142f748c5833e 0x16442c68516918f 0x232e2c782969193) (w 0x1a3a466c42d0ba5 0xdbc29f86670d3a 0x233e0fc81888ccf 0x2346123823f00f1)) (q (w 0x199434d86890a4d 0x16e42e7466586de 0x234e2be84b08d13 0x88246ac4a10311) (w 0x14e4267408f811e 0x235e0e581ea8443 0x246cc4870ed1 0x161426046078c0e))))) (q (q (q (q (w 0x2376061828a91b7 0x1822420c84105a9 0x237e1298251033a 0x16c4470c5c70bed) (w 0x1896312806891c7 0xfca472c5ff0dd5 0x124c26748e78186 0xb9c2fd830a91d3)) (q (w 0xecc1d788d891d7 0x896112888491b3 0xcea029c03100a5 0xc3c19e433b861e) (w 0x11a61d98468867b 0xcba235c3b308d5 0xd40eb432f861a 0x76601a81d883af))) (q (q (w 0x3620edc03503b5 0xcc06b40d98066 0xf361d783cc81af 0x142027c031009d) (w 0xbb447140518062 0xf061d383c0910b 0x117222fc3ab08bd 0xeac230445d8756)) (q (w 0x14fe1d6853e88c3 0x15021dfc3a7077d 0x139c4124541875a 0x20b6208882c904b) (w 0x199a3d4c4eb0f51 0x16b43cb4667875a 0x144644b85108f2f 0x1a2000c60d0001)))) (q (q (q (w 0x187c034460d8c46 0x1a631380688c3f 0x187a1b7c66d06dd 0x1a7430d461f8d36) (w 0x188e34e862c8c37 0x181a313c69d0d15 0x1a7440946078d3a 0x198634c86608c5b)) (q (w 0x18da317c6990c5d 0x1a6432346378d32 0x634980008c8f 0xdba034c68500d1) (w 0x195c30e436f8d0a 0x18ce32b86328c3b 0x190a31dc6570c75 0x195c32a46438cae))) (q (q (w 0xc4e18980148cab 0x52186c30d0029 0xc4400a437386e6 0xc3e18780148623) (w 0x521bec37d0029 0x1d1c00a46578e92 0x1a1637c80148cdb 0x52345c7530029)) (q (w 0x1b8400a46938e9e 0x1a6e3a880148d33 0x5234ec74b0029 0x1cd400a46e18e1e) (w 0x1c3e39180148df3 0x52363c6c70029 0x441c140158e9a 0x2600483828023))))))) (q (q (q (q (q (q (w 0xe0a009c0130705 0xea419a43838d56 0xcde1d48336866b 0xcea19cc3a90671) (w 0xec419e433b8762 0xc3e01b830e867b 0xe0a32bc6af0cad 0x1ab433643838d62)) (q (w 0x1a1635186848cdb 0x1a4a345c6bb0d15 0x1a8434c46938d6e 0x1a6e35c869a8d33) (w 0x1b8234ec6b30d39 0x1aa437c46a18d4a 0x1ac6353870e8d57 0x52363c69f0d8d))) (q (q (w 0xc341f240158d6a 0x1b862ca82670d6b 0x1382082c10506f9 0xa2226ec4dd0b0a) (w 0x67c37646f9849e 0x1c8e2ca83e48e1f 0x19a239ac58d07c5 0x1744219843b0b76)) (q (w 0x9a43f347478bae 0xe841cf83e48e93 0x9441298608873f 0x9a4133837c8e97) (w 0x98417688028e9b 0x1d4624f85968e9f 0x1d4e20484070d91 0x200e200840b0d9d)))) (q (q (q (w 0x1f3640187cd0d91 0x200e36b840b0ec1 0x2364409c3fd0ec9 0xff43be48d987f2) (w 0x172c21548e38f06 0x1ddc20286d091db 0x101434e48ef8f1e 0x101c3b448f18d8e)) (q (w 0x204c3b448f38eae 0x1da420486cc9027 0x20c309868691eb 0x174c08b841908ba) (w 0x16e444082fd05f6 0xf2c2fc848e91ef 0x23ee2c683e091f3 0x43247ec4f50efd))) (q (q (w 0x7ba47fc4390292 0x18a419c49018336 0x6340f546298752 0x4434c49038386) (w 0x8cc17d49058026 0x440098684920f 0x1a434a853e9213 0x4400486aa9217)) (q (w 0x24350490d8026 0x2422487c0130022 0x53407449098012 0x115c3ef49118082) (w 0x124c268445188a2 0x16ac0e584eb1227 0x18343308336922b 0x20462d28810922f))))) (q (q (q (q (w 0x1ac248cc22703b1 0x1ca400980090022 0x53c0a086ea9237 0x247e0c5827a923b) (w 0x243a490c25903de 0x1814338490f8e2a 0xb3c3064923877e 0x65c13b4925859a)) (q (w 0xcc429c84d8924f 0x22be0cb88ae9253 0x1dc2482c0091209 0x1cec486492b89c6) (w 0x12440e084da921b 0x12ea496c4b103d2 0x2232497c32109fa 0x70447443218642))) (q (q (w 0x24c61df8478911b 0x24ce1d683ab0bbd 0x178a0abc63f02ad 0xbfa49ac115022e) (w 0x7ba49bc2390296 0x11e249cc03b0052 0x165a49dc3a70756 0x7aa49ec3110626)) (q (w 0x6cc3bf493f808e 0x740f649418e06 0x46c071494383d2 0x12c24a3c13b128b) (w 0x1d2c33441918322 0xb4c16886209293 0x25362d0870a9297 0x122a4a7c14f0601)))) (q (q (q (w 0x8d40f749518786 0x255611987d292a7 0x96414f82e7052d 0x5ec0f649578b62) (w 0x4e417e495983de 0x257625084c092b7 0x7a24afc14b0c19 0x21320c6c18d0386)) (q (w 0x125c0c8484d8076 0x258606f81ea8323 0x258e1d383ab08e9 0x10f24b2c0470695) (w 0x5f42c0466b8cd6 0x25a6023834892cf 0x25ae09d80bf01cd 0x25b63bf85f90f0d))) (q (q (w 0x25be37582c10e05 0x8e44b8c14b0601 0x25d604180e892e7 0x181a326c64d0475) (w 0x74c26d4977831e 0x13fc4bcc5b3094a 0x8c416682fa92f7 0x25fe119894e92fb)) (q (w 0x18224c0c28303d9 0x17b224bc669092e 0x13424c1c5450b86 0x85433349858af6) (w 0x86c10a81e8930f 0x262e20c88809313 0x1ed24c6c4950f4d 0x14e42ef47b5893a)))))) (q (q (q (q (q (w 0x264616285f2931f 0x158a4c9c88b0f0d 0x97c2cb434f869e 0x6dc34243d987b2) (w 0x1c0c15f86ea932b 0x26660d988c2932f 0x1e9a4cdc22903ad 0x24a42ef47a78a46)) (q (w 0x177a494c5a507e2 0x13324cec5a508a6 0x12ec2b184910a72 0xd241a58315076e) (w 0x267e27883330b52 0x268616585a70bc5 0x16c446349a38b72 0x26962e485f905da))) (q (q (w 0x269e19187ef097d 0x91e12383c51135 0x1eda1e2c5ab1095 0xf1627883c50afa) (w 0x181a425c0c30519 0x182a44dc25504ae 0xc324d4c0c1017a 0x6224d5c26304ca)) (q (w 0xf4c3d049ad83fa 0xa8414c49af87a2 0x14744c649b184b2 0x26362bc85e08a3b) (w 0x2ae01d80ab01d1 0x26ce39a839d11f5 0x26d622283c3091d 0x26de20785950fad)))) (q (q (q (w 0x201a42ac1c110a9 0xb2c144480784c2 0x6140ff49b9849e 0x26f60d382729377) (w 0xcd24ddc2231375 0x17ba4dfc6070cbe 0x32a4e0c2270452 0xa1c000811b0c72)) (q (w 0x4f417e49c38516 0xc324e3c2c9138b 0x10441f149c9865a 0x27362ca83e09397) (w 0x21bc12f825d1391 0xccc1e249c984f6 0x273e1c587de878b 0x13324e8c14f05fd))) (q (q (w 0xcc41fb49d38666 0x275e0cf882493ab 0xffc431857f07e5 0x128c2cb49d98186) (w 0x27762bd84cc93b7 0x1d2a4efc5c10fbd 0x16fc4ef49e18632 0x16cc0e9829c93bf)) (q (w 0x115442149e384c6 0x9c41f49e588a6 0x27a631b80c893cf 0x1f024f5c0970191) (w 0x237c13849ed8286 0xc541f248df84ee 0xb3416787de93df 0x27ce19183e693e3))))) (q (q (q (q (w 0x9ba4fac51b0cd1 0x29c13849f791a6 0x188430686070e96 0x27ee06b829c93f3) (w 0x9dc13780af0e95 0x27fe056827693fb 0x12ba4c4c9890a81 0x113c3ef4a018aea)) (q (w 0x5441804a0388aa 0x5443ef4a058472 0xc044e382c7140f 0x7741374a0985f6) (w 0x10bc3344a0b850e 0x174c2e88393141b 0x28462de85d2941f 0x161c1f14a13885e))) (q (q (w 0x285e28387a0942b 0xbea50cca111411 0x39a505c24f1416 0x30c07349819302) (w 0x28762bf83f49437 0x1384252822703ad 0x13862a4882b10f6 0xa2a415c89b0c41)) (q (w 0x100c19983f50afe 0x174a50fc5ab0186 0x10b44f74a218f72 0x71c0e1860a93df) (w 0x289633f845e9447 0x9ba513c13b01cd 0x29c3034a29832a 0x147c2e84a2b815e)))) (q (q (q (w 0x15e44314a2d8b76 0x28c64c283f0945f 0x28ce040807d08f1 0x16bc2f6812f0bdd) (w 0x10d45044a358a92 0x149450c4a37885e 0x28dc2e985d70b76 0x28042e84a19945a)) (q (w 0x222627d8888946f 0x130200fc01f0639 0x15dc1f94a398922 0x1ed627d87b49477) (w 0x12ca51ec1950c11 0x9c251fc26f0afa 0x15f43d94a418152 0x85410884ce9487))) (q (q (w 0x291e163860c948b 0x1832323c6470c19 0x11ec23b8087023e 0x4840794a498426) (w 0x47c23c40f781ee 0x180c32c831a8243 0x29362a287f89497 0x293e13785790ba1)) (q (w 0x6960d28a518a46 0x1744219843b13e9 0x15e4128881b0c12 0x9dc13780a90162) (w 0x28462198a1093eb 0x294e21c80ad110d 0x125a52ac44d0f81 0x93c3dd4495892a)))))))) (q (q (q (q (q (q (q (w 0x16ec28d85d0892f 0x94c05382728f77 0x15d42ef4273833e 0xccc2d28453099a) (w 0xa4e14d829294af 0x21e214dc6e71209 0x74c14c46e78b72 0x150c271490584c6)) (q (w 0x17142f84a598946 0xf40744a5b88c6 0x10441f3403d815e 0x136c1aa84e294bb) (w 0x35e09380d686ab 0x49e1da83b30bd9 0x252c31084570bc5 0x113444f44578b4e))) (q (q (w 0x29862a685ee94bf 0x14f42f04a6385d2 0x35a532c5a3059a 0x26141fa40a18142) (w 0x26162c883e481af 0x11ea050c0a10e9d 0x9ea533c1430872 0xd414c425f84be)) (q (w 0xe741974a698066 0x17ba1cec3e307c2 0x177a535c5c705da 0x15dc1f84a6d8b72) (w 0x1e82537c4531022 0x283a18bc3170632 0x124c1214a718f76 0xef423c424389d2)))) (q (q (q (w 0xef40a8847a94e7 0x13a6274891294eb 0x1f7219dc0370675 0x161425e47dd94d2) (w 0x27764ee83f49227 0x1a2a53bc5870fad 0x29e63ba80130022 0x29ee18c81a70965)) (q (w 0x182e022803f0c15 0x25da53ec1cb143d 0x25de138826f0162 0xf8a53fc395021d) (w 0x6c41f4a818646 0x2a1604580509507 0x150207bc0f701b1 0x143e2c084cf0a1e))) (q (q (w 0x20ae020803b1055 0x29e2543c18503b1 0xcf253cc7750012 0x1bfc484433d806e) (w 0x29de2078a769213 0x24ba190c52f0641 0x99c4d6492f893a 0x216624e8858935b)) (q (w 0x1b82531c5fb14c5 0x29a43fa46e184d2 0x2a2637287de8feb 0x1382545c7730fbd) (w 0x16a44ee44e18b5e 0x11461d5845093bb 0x22fa4a3c409128d 0x16b442548bf8756))))) (q (q (q (q (w 0x27662d689d89097 0x280a3cac5ad0f29 0xeac4f24a038756 0x29be2d28a6e93cb) (w 0x1372524c93b1491 0x1372546c3b1076a 0x26b2547c035006e 0x10443f749ad894e)) (q (w 0x2a4e40b8a918646 0x12ea54ac7ef0975 0x40c4764a978b22 0x14ac2a185168207) (w 0x169c4dc4a9983f6 0x2a6e0e5828a9373 0x240254ec24f0b56 0x207c3db44f789ee))) (q (q (w 0xce606183389203 0xa5a0aac63f02a9 0x63c304463f8546 0x10d42eb4a9f833a) (w 0x1e9a551c5211543 0x18e40674aa589d6 0x14a425e4aa78c4a 0x231e2e188c69553)) (q (w 0x39a555c0690d29 0x2abe0a68aad8082 0x2ac62f1821d0bbd 0x2a5a559c5191045) (w 0xe6c2b24ab58a02 0xcb4391439b8ad6 0x181c32281ce956f 0x2aee058874a9573)))) (q (q (q (w 0x2abc0728a2b0c41 0x15ec2ee83f09457 0x10043db84d109a6 0x13c40e583330b5a) (w 0x21c60228870957b 0x4a55fc56f0ba1 0x93c4314ac18a6a 0x2b062968ac09587)) (q (w 0x213a562c5b91021 0x282a427c1ad0a6a 0xe3c3334ac78b42 0x15f42b882869593) (w 0xa342b982848ae3 0x1e140cf871c850b 0x2b2e4118774851b 0x171c093c5af024d))) (q (q (w 0x2b2a566c8230eea 0x2b3e1da83b3110a 0x2ee12b80bb0515 0x23061d983b51181) (w 0xb1417d4ad19596 0xb142f9877495a7 0xecc1da82fb1046 0x238616288e095ab)) (q (w 0xa2a56bc2370fbd 0xb9c2f94ad9812e 0x16e4442877495b7 0x230256ec3b3076a) (w 0x67c0f548c18bf6 0x2b86119883095bf 0x2b8e41188c10ee9 0x174456e8a190e51)))))) (q (q (q (q (q (w 0x8cc1d285f90ed2 0x1cec12588971596 0x1c429886ff15c6 0x14da44bc51900ee) (w 0x1c5229bc37b06e2 0x2b8e412819f056a 0x2a342528acf03ad 0x1dd4571877110f6)) (q (w 0xec403b85371566 0x225e44b876d0a32 0x2a361d983b515b5 0x1dc2567c59f0ec9) (w 0x158428c8acd15c6 0x14de29b876d112e 0x1cea566c23315a9 0x14c437f8acd15a2))) (q (q (w 0x146444b85610a6e 0x225e15e829a8a6f 0x222c21c82b30535 0xdc42fd8775159b) (w 0x2b463b4837906f6 0xde41bd83711599 0x2b4454687750ed2 0x122c4518774959b)) (q (w 0x2b342ff8171151a 0x122a566c3af0766 0xecc445842d060e 0x17fc5468775075e) (w 0x14dc1da85ff0ad2 0x10143b24a8d875e 0x10bc21a894895a3 0xe9444887bd145a)))) (q (q (q (w 0xed42fd8ada9293 0x27b444b4ad58766 0x2b441bc837b06e2 0x225e56a877508a6) (w 0x210256dc0af04ed 0x24461d28911128e 0x18b2420c3a51081 0x13fc33987710a76)) (q (w 0x10d40238757077e 0x11dc23c80e7085e 0xe94420813b0182 0x2a7c0f7413b88a6) (w 0xb5423c8651010e 0x4ec02f8041029a 0x2444053845309ca 0x2b745628a6d1562))) (q (q (w 0x1dd422988970e2a 0x1da43b2859f15aa 0x2b343668ad1151a 0x1c5209dc73b04fa) (w 0x13940f48197055e 0x210612286ff0456 0x28ac331833910e1 0x2bc4b586111446)) (q (w 0x70c1d2804704e6 0x9ce43281c70396 0x15ec1e98a7b107d 0x2044229828307e6) (w 0x67c4fa82730eca 0x23cc157871510ca 0x13ec27f876d0eae 0xe940e181cb0ee2))))) (q (q (q (q (w 0x23043ba85b90b42 0x4ec394846d09ca 0x188c05942738e76 0xfc022809708ae) (w 0x2b7c0cf89f50516 0x16e41d2824f10ca 0x13ec27f876d0eae 0xce606d84e50b42)) (q (w 0x16041f6c3ed09a1 0x1d5c280876d0926 0xa2c19c8771157a 0xb441578715049e) (w 0x16e427285a11022 0x1d9439d88c10eea 0x39219cc13b0e52 0x20ac44d81eb004a))) (q (q (w 0x2abc16882d308ae 0x115e1d2828b050a 0x23d422b80c30ec9 0x16e413983390d9a) (w 0x1cec27288c10eea 0x11b409d87290b42 0x1dc40e5884084e7 0x2b2a19cc72909f6)) (q (w 0x66c0df8771024e 0x1ca419c876d0a46 0x91437f822b0bfe 0x7040e5892a824f) (w 0x160c2c583b1076a 0x15a439481271082 0x4ec13987690bfe 0x1cec29b83af076a)))) (q (q (q (w 0x2174160829a824f 0xdec1b8824b0277 0xbdc1bc807700e2 0x72c14240778456) (w 0x180403b856884e7 0x14dc1d783b50bb2 0x1de236812705ee 0x12e40178357065d)) (q (w 0x1db2197c3e507c2 0x1dc43ef88890a42 0xbec3db81510462 0x271c1d883a505fa) (w 0x115e0a886128673 0x143c1f7869708ee 0x15d42bb828b09a2 0x143e1d285d31036))) (q (q (w 0x10e4311c2b70535 0x1d9440981cb0a1e 0x171c2fb85af0ee2 0xdc41da82c5058e) (w 0x11b41bc837b0766 0x21064e385a10eea 0xbec11982b50dfd 0x49c39480771082)) (q (w 0x1dc3ba888509ca 0x2b4a03bc3b3076a 0x17e42b485f30456 0x14dc1d783b3076a) (w 0x1b343e986229083 0xc040988487081e 0xdec1d783b306e2 0x141c45f462386f2))))))) (q (q (q (q (q (q (w 0xe942f185e111ee 0x1dc2432c5d30726 0x140427d875713a6 0x1424283851b0eda) (w 0x11742ef489789ca 0x28443ef8507112e 0x184c34382c10536 0x8e437f8865059e)) (q (w 0xdec1b886230466 0x10b43b483a506f2 0x2b742e885d30726 0x1da4420877512fa) (w 0x188e03b8127159e 0x106449a80830fbd 0xbf428382150726 0x178c2f088231116))) (q (q (w 0x1dd42dc82cb1062 0x188c39483a51082 0x49c03b8769159e 0x2104445877480ef) (w 0x204c0e5850e8c47 0x17dc2d787710eca 0x271c19c82c5058e 0x16ec56e87750e52)) (q (w 0x222c40d85b70b7a 0xecc1da85d70ba6 0xce627286230ed2 0xce619c856f0ba5) (w 0x1d92287c74b04dd 0xae414d4623912e 0xdc43b484390ee3 0x49c19c837906f6)))) (q (q (q (w 0x2a40ca87a09027 0x1d9444b866b0cca 0x1172432c393074a 0x225c2f085df059e) (w 0x1a0422ec6690a0e 0xe94432826f0e96 0x1dc2432c3930b72 0xdec1b888651422)) (q (w 0x208c236820106f2 0x18223b8c8410eea 0x1172432c74b1452 0x117634085b9074a) (w 0x11741b6819f0a4d 0x9c413b874b0d1a 0xe4c23682010ee2 0x117642087751046))) (q (q (w 0x2bc074801d04ed 0x4c40b386cd15a2 0x14fc0a58aaa8ee3 0x1b343ab8333007a) (w 0x2364207840d07e2 0xb3c3b28771090e 0xa6c4408ab10bbe 0xdb420d8a110832)) (q (w 0xdec1d783b306e2 0x2b3c21683a506f2 0x188c335403d8b72 0xf40ce82770162) (w 0x1dd4411839308ba 0x204c2368acf1082 0x1dc38a83a50672 0xb3c305403d824e))))) (q (q (q (q (w 0x94412982fb03de 0x25f40cb87bd0466 0x1dd43b685010eae 0x13941d28841034a) (w 0x117601f81ee8673 0x1d5c0cb82331292 0x13940d2876d0a02 0xf437f83390ed2)) (q (w 0xf609380770e2a 0x1de02486170c19 0x1802093c0870fbd 0xdc409d4339910a) (w 0x4ee115837906f6 0xecc1da83090671 0xecc1da88e08673 0x1db40c5891286e3))) (q (q (w 0xbec1b888a710d2 0x1cec09d876886e3 0x18041b88715048a 0x1ca411582450e76) (w 0xed42b385630672 0x4ee01e8537075e 0x1da411583a51431 0x1ee444543718dfe)) (q (w 0xc26184873a86f3 0xce4394813b06e2 0x14dc01e85630ace 0x9ea09dc3b5075e) (w 0xdc612c83398542 0xc042168131090d 0xdee1d783b31116 0x103c3ba873b0456)))) (q (q (q (w 0x159c09d85ff0bf2 0xebc29b803d0ac6 0xccc29f413b876a 0x1d943ab85df07e2) (w 0x10341b6841b0832 0x19f434b846d087a 0xe4c0a089350c26 0xc044be882312e6)) (q (w 0x8ac1d2837b1116 0x1cec567813b0d9a 0x17e43ba85b90bfe 0xed401e85670ac6) (w 0x13a1bdc537075e 0x1d5c1b08359005a 0x1c41bd83f90816 0x1b341d7803d0762))) (q (q (w 0x8ac4a740718276 0x1c43b486cd0612 0x14dc01e85630ace 0xf609d83b5075e) (w 0x75a038c0b907ed 0xf5c188413b830a 0x73a0c2c1af036e 0x2aec13b43098c8e)) (q (w 0xdee062860686c3 0xfc21d2c43b0bad 0x2bc30843af8666 0x107c40643b1814e) (w 0x11dc1c484788767 0x128c2e48a98876b 0x108e21185968a6f 0x182e24e8531102d)))))) (q (q (q (q (q (w 0x1e20adc03d02b5 0xf416e4079807a 0x188e01e882885bb 0x2342323c03d0fe9) (w 0xf4404467d807a 0xb7e01e82de8d9b 0x23a2fac03d0be9 0xf4171408f807a)) (q (w 0x4e01e801285c7 0x4211ec03d0479 0xf40044011807a 0xf601e8ac08013) (w 0x5237fca4905f9 0xf74260471584d2 0x16a437747298b22 0x152426d473b8dd2))) (q (q (w 0x8ac1db856c8eaf 0x1da60bf81d68ecb 0xa4a3b6c3150699 0x27e23b8c1c1058a) (w 0x46c07347758426 0xcc01a82928feb 0x204e2a680789013 0x165a414c32507cd)) (q (w 0xcb41f2484184c2 0x19b6009866c912f 0x2162460c5c71081 0x9bc55f818b0a32) (w 0x236627f887a91a3 0x158a468c57311a1 0x1de2470c54909fe 0x98440748f38f66)))) (q (q (q (w 0x23d605686d8901f 0x4400980090d35 0x17ec2a487f891ef 0x44009830c9223) (w 0xcb419483831257 0x25261df8474928f 0x1d724b5c0090371 0x1a7250cc4f909ea)) (q (w 0x28a600480110026 0x12fa515c5cb128d 0x98414e4a8d928e 0xe3c1a34a9985da) (w 0x2afe2e187509577 0x1dea560c53914d5 0x261a565c59d0b3e 0x11a42fb4acd8a0e))) (q (q (w 0x2b460268078959f 0x14e456ac44d0be5 0x1d444a34add858a 0x2b8e0e984de8ea3) (w 0x122572c5c5128d 0x2442b24ae7802e 0x4400986928123 0x58c03c4ae98012)) (q (w 0x2bb600886c695d7 0x5760b6815d00f1 0x5b619681b50981 0xd1a577c0450695) (w 0x23444794af1876e 0x2bb2468c59f0ae6 0x2b2a479c0090026 0x129457148d191a2))))) (q (q (q (q (w 0x2b8e01f874a9597 0x3fe13080d101fd 0x1832081c3d50205 0xc0416781510a1e) (w 0x65c119897d05f6 0x2ac433385de95db 0x3b4015805095e7 0x2412076c06d0246)) (q (w 0x141c57949058b66 0x114c4ce842f086a 0x2bd62dc888b1046 0x11c45794af78e02) (w 0x222c516842f086a 0x8cc3de83010af2 0x2bde15c84c515ee 0x10bc21a8ae30cd1))) (q (q (w 0x8cc0cb87bd03de 0x1c2427c8891145a 0xae457b87730ec2 0x54455887de95c7) (w 0x10d4238851f027a 0x222c2e8885f085e 0x1c4c38f86f30b72 0x217a571c2b915c6)) (q (w 0xd841374af78292 0x10d4283866686c3 0x208c374899d085e 0x25f437385b91116) (w 0x8c44214af9898a 0x217417e811f14ea 0x1bc40a487c10872 0xfe457c87730ec2)))) (q (q (q (w 0x1c7c37386da94eb 0x9f45718a7495f3 0x245e1d4891694eb 0x27ac064809d04e1) (w 0x271616789c495c7 0x130253ac41114e9 0x67c18a877f093a 0x2140f7834d0316)) (q (w 0x14640aa8239008a 0x1d9c2dc8823126a 0x1e0c4be875b09f2 0xae43814afb8212) (w 0x36c57d885f15fb 0x29061298a4095f7 0x183257fca9f06c1 0x2492580c135028a))) (q (q (w 0xc0417e8b038472 0x290457f8b059602 0x25f457d8b078dd6 0x1c643c187670822) (w 0x138a53ac3f914ea 0x67c0e08741093a 0x20c02281ef03da 0xfcc04b8a9e95f7)) (q (w 0x15dc320827104de 0x18455881530af2 0x2bec29c8a6c82a7 0x54e0a988ba8c83) (w 0x54c0898a3b1269 0x13e422987390c82 0x19062dc874482a7 0x9bc0ce818f107d))))))))) (q (q (q (q (q (q (q (q (w 0x28ee2bf83d304e2 0x18e431285b91561 0x19044084afb95c6 0x28ec1f98afb0236) (w 0x114c0a98479077a 0x104419d873d0e6e 0x16cc13e80db0212 0x1d1438683f90e72)) (q (w 0x27aa0a9ca750e7e 0x9c44bb83f30c6a 0x190652085790aee 0x18320a3c14714e5) (w 0x290457f86411562 0x25de37386de8c83 0x29d43a2873f02a6 0x27ae2dc85e082a7))) (q (q (w 0x9ea539c2b702a5 0x52436c40ed81da 0x29d617d82fd0466 0xa5c1628b09856a) (w 0x54c15082590b66 0x28b45444b0b94e6 0x10e421a842f0db2 0x75403c807b1116)) (q (w 0x27144be82c5052a 0x9645348b09056a 0x2c2c06982a10b66 0x273a03dca7302a6) (w 0x8e411889cf8b76 0x174c2eb847b08aa 0x10c421c87c10602 0x1bc40a4877307f2)))) (q (q (q (w 0x1ee539807b0efa 0x7a415a82330e05 0x62c2d989b10382 0x10c612c82a104f6) (w 0x19bc09a81450c25 0x29a65088a2d10be 0x2c260d581b10029 0x10c40688a690e06)) (q (w 0x104413d875b09f2 0x17442e9897d0726 0x1d9c15082590b72 0x1ec375878302a6) (w 0x29cc4bb407b94e6 0x1ee03d873f0e8a 0x248a0a9c03115a1 0xbfc1da84790472))) (q (q (w 0x29ce11b83008863 0x10c411883330ccd 0x10c61d482ff076a 0x2b463798af70db5) (w 0x2c2e3748af70e01 0x1bec37e81470c81 0x2a0a0a3c4530db2 0x9dc0f7825104a6)) (q (w 0x65c3de885d0c83 0x2c2c56881470466 0x2c0a0a3ca75059e 0x290442e82fd15fe) (w 0x1c5c3b186e90292 0x2a0e19986e294eb 0x7244214ad18dde 0x217c0f4813d02a2))))) (q (q (q (q (w 0x13bc1198907032e 0x2c2e03e81549607 0x217c4be82cf03de 0x2c361198907032e) (w 0x36c20887c9028d 0x281c42f414787f2 0xeba587ca2d140f 0x1bec588c4531476)) (q (w 0x10bc21a8b0f0e02 0x2c4e4e2897d1116 0x8cc0cb845d15d9 0x1176589875f0e0e) (w 0x67c11c8a3303dd 0x29b429d86650fbe 0x104415c845c95db 0x36c1fc807b0212))) (q (q (w 0x295e52b875488bb 0x11741d6876f0ec6 0x117603d84110f92 0xbec589c21d09a5) (w 0x18e431282310392 0xfd4438845515c6 0x10443b0833307e2 0x1e243be84ef1476)) (q (w 0x9f406d845d0ee6 0x11761fc810900f6 0x283c58ac63715c5 0xf4c4f48924962f) (w 0xccc1f8887107ee 0x2b1416784110e22 0x1c74277871708a6 0x36c22e87130e3e)))) (q (q (q (w 0x117603d83f904fa 0x10d42178aed0ddd 0x2714373888b1046 0x1dba4f4c45312fa) (w 0x8044f483ad14ae 0x10443e48a75028e 0x2bfc37f414787f2 0x1bfe21c885d1482)) (q (w 0x51c37889e98292 0x9f422e8af907f2 0x8e40aa414780f6 0x2bf222ec2fb05fa) (w 0x36c0848a57961a 0x1e0c3c084ef0ece 0x1d9c2dc8a65160e 0x51c38c87830f02))) (q (q (w 0x21445d414780f6 0x2ac423b8475126a 0x1cf4588873694eb 0x1cfc3a186e70822) (w 0x36c0a3870d0e8a 0x2a1a0a3c07b07f2 0x11c417e4a878446 0x1ba4160870095f3)) (q (w 0x10d42178439161e 0x16e4532888b138a 0x1ec0a387630ef6 0x10bc43887de95fb) (w 0x222c199853b086a 0x1bbc37286e314da 0x5243e04b0788a6 0x10443e482b7160e)))))) (q (q (q (q (q (w 0x114c1fc897d138a 0x2bf60a3807b15fa 0x22e42664b078eee 0x25043cd820d0926) (w 0x10ec28c8a690e06 0x1bac199888b1046 0x104415b827b0eb6 0x2c1c30085b914ca)) (q (w 0x51c150825909de 0x2bf43b3807b0f02 0x1e6e48c89b0841b 0x1cfc0a382b712ed) (w 0x8c44f2420d841a 0x52442e87c105fa 0xccc43882b70de2 0x13bc208877d0ec2))) (q (q (w 0x1e0c0a383f904fa 0x1ec10687890e8a 0x51e0ac8aea80f7 0xd22106c3110d69) (w 0x1dc426846b58666 0xfc42bb857b0bc6 0x22e640087848ee3 0xbec041822f02a9)) (q (w 0x20043bf491985fa 0x2bae0bd84d093cb 0xfd257ec86b107e 0x1832583c3d3012e) (w 0x4c445b4b118472 0xe4c2178aec916f 0x16e444585d108a6 0x25f427786fd0e02)))) (q (q (q (w 0x22dc0f74b19938a 0x22de119819710be 0x1ec15c84ef1632 0x2c7615c87009637) (w 0x13bc45b8b1b07fa 0xff45764b1b80f6 0xe4c21786e908a6 0x1b942dc85d11116)) (q (w 0x2c6c4be89c50dce 0x22de277807b116e 0x8cc0cb86410f79 0x190415c8b188c83) (w 0x2bb608484ef01b6 0x2bb41fe86411639 0x2bb627780db0212 0x114c1fe8a3b07e5))) (q (q (w 0x2e457686e70dd2 0x11e245bc0db116e 0x5441808aed810e 0x29b44e2853b0fbe) (w 0x222c21a842f14ca 0x2c662dc845307fa 0x22de45b87130e2e 0x2a4a58dc3911495)) (q (w 0x281c3324b1f8a02 0x222c2e88435085e 0x281e4e2897d0b72 0x11e41fb8333077d) (w 0xb5402f89350236 0x181430786710ca6 0x29d429d8435085e 0xff4562899d1562))))) (q (q (q (q (w 0x9f406d873d08a6 0x17e37385b90e72 0x3cc078808b0c8d 0x1b9c3728b188117) (w 0x191e37386e885ab 0xb5645b82b705aa 0x194e191850106b1 0x17a45bc4931549)) (q (w 0x25f4582405f85aa 0x2a965208afe85ab 0x295c37542d585aa 0x13bc3b380db05aa) (w 0x29a415a870294af 0x1bac2e8888b0726 0x1c642dc8a65056e 0x17c39f876714ae))) (q (q (w 0xe4c5878b1c80bf 0x222c4e2897d085e 0x295e37487631046 0x28ec2838b1707e5) (w 0x16e44118a6d138a 0x295c02f8af494cb 0x4243234a578dce 0x2ac651981ec8c8f)) (q (w 0x16e437b8a2d15e5 0x10bc21a8af58572 0x1cf422983fd14ea 0x1ce406d81090b72) (w 0x2c1608d83f295ff 0x295c02f8aff12ed 0x23f44f9875a80bf 0xae43818b0d09f2)))) (q (q (q (w 0xb5444586eb085a 0x1ec38c876701b6 0x5252bc05f0e7e 0xf5c01787030356) (w 0x10ec1f083e714d2 0x25f444586eb085a 0xa8413d8767056e 0x17c39f8a5704b2)) (q (w 0x207c137405f80f6 0x1dc6038877094af 0x1dc257fc03101e5 0x3d23b8c4ed0666) (w 0x34434540f59066 0x2c3e2db85d2961b 0x58c312820f00f1 0x2b8c077863902b2))) (q (q (w 0xfc41fa84550172 0x1ec06d81091476 0x9f43c187730d76 0x46c1fb415980be) (w 0x8c4306845502c7 0x52418082fd154a 0xccc43881590de2 0x1dcc3b084070efa)) (q (w 0x1d143c1878909de 0x94c4f3415980be 0x83e137827704a2 0x2c0c4f3c2b90e11) (w 0x1d143c187730f12 0x24c2571c05f04fa 0x19d4306843708aa 0x2a9450282311492))))))) (q (q (q (q (q (q (w 0x1bc40a4830105fa 0x56419f843795c6 0x17c3a287830ee6 0x9c57e826e82b3) (w 0x221c40d83f5012e 0x4241f3842d1476 0x1dcc277807b01b6 0xc5402f87831106)) (q (w 0x183423781629477 0xbf455282311492 0x28ec37881490602 0x21c41a4834b0772) (w 0x1e0c27787730666 0xe421b805f0e8a 0x1e24471877d02b2 0x17c3a287830ee6))) (q (q (w 0x36c32089e682b3 0x1d8427c81090e8a 0x1f0c549416380be 0x2c6a21bc4fd13e6) (w 0x12c41288253004e 0x290c13782770966 0x1e1c27a819f08df 0x1ec0b1833f086e)) (q (w 0x10e4524407b80be 0x238c37f4163954a 0x1bc221bc7830292 0x1d140ac843700f6) (w 0x1ee02f871f00be 0x8cc0acc2b50e11 0x1e0c15b86f110ba 0x17e02f874500f6)))) (q (q (q (w 0x1ee31282391285 0x10de2c085db099d 0x17942df83ad1215 0x70426e45db9342) (w 0x20c57646418a72 0x18e403d86068dff 0x47429e80cb0c6a 0x9cc3cc825504ae)) (q (w 0xb2c0e587b71202 0x9cc2b888b080f7 0x32e0e584ef1202 0x266a31cc08502a9) (w 0x22c626f84d902fe 0x268a471c3930969 0x251c1f2490188a6 0xfcc4e28afa9217))) (q (q (w 0x1c2c2298a649337 0xfe406d87270e56 0xb2c50587169347 0x176c0a8843093cf) (w 0x24044f34151838e 0x54414344319346 0x207c2f285bf0b82 0x5463cb881114de)) (q (w 0x114c16583f90196 0x42415b84309203 0x229c3a0443180be 0x93c55e8af49347) (w 0x16e453a842f086a 0x36c39c84530212 0xadc38649e78e6e 0x1c8439e89e71477))))) (q (q (q (q (w 0x10441fc805f0862 0x1c0c16087188863 0x1cfc16589071416 0x10c602f84310e5a) (w 0xbfa22bc13d08ad 0x542532c239028a 0x1b8c1658453078a 0x5461fc86dd0dd2)) (q (w 0x52439584530f81 0xf144808646878b 0x10c4208815107f2 0x72c121415180be) (w 0x10c40a88976878b 0xa1c10d85da82a3 0x1e5440f85e5018e 0x176e39682cb0196))) (q (q (w 0x222c17d83931599 0x11642dc88230bc2 0xb2c0658a650bb6 0x1cb439f86eb0eee) (w 0x17c1fc843102a2 0x10c610d828682a3 0x176e0d781b70d35 0x282a323c1cb11d1)) (q (w 0x9a43d548e98596 0x222c57c89a08f57 0x266a480c5b90596 0x1e2c50283cf08a6) (w 0x36c39383790e56 0xde60a8805f11d2 0x199c34b83bb0c25 0xadc36e43bb8a7e)))) (q (q (q (w 0x240438585b910f2 0x20fa1bcc05f06f2 0xc8c4d146678042 0xf9c51d83fd13ce) (w 0x114c1fe8a75085a 0x36c08485b90e7a 0xde4390873902a2 0x5461bc897700be)) (q (w 0xfec27883331461 0x13bc065807a86f3 0x23a4396407b8596 0x1a5e0a8873f00be) (w 0x222c3dd8393130d 0x25bc50885d105f6 0x1c0c3da877f0bc2 0x1ec3c085b90596))) (q (q (w 0xb2c48380db0ece 0x1cb439f86970e32 0x9ba03dc05f02a2 0x20fa0a8c74b0326) (w 0x218234bc1930346 0x80c02b478b89ce 0x43408780b1071a 0x187c31e861901f6)) (q (w 0x292404383610c4a 0x13cc41040fb88f6 0x80e2c38a20821b 0xe361808aa51621) (w 0xf8a022c0451445 0x6161918839030a 0xa2c0e588590f11 0x183428c8609012e)))))) (q (q (q (q (q (w 0x175c0c5818f033a 0x282c4e38869058e 0x93c3b98887140a 0x14242e846198f06) (w 0x20fc2dd809b0b02 0xb1c0c7819d1516 0x281450589c710d2 0x10d421c824f04e2)) (q (w 0x20863c180db085e 0x208430c88a70f0d 0x28b456b8a088c33 0x17244854821938e) (w 0x1cca430c58d0b96 0x1ec3a2805f0c32 0x282411788208c33 0x16f415a87090a4a))) (q (q (w 0x1dcc2e985d70b76 0x1c7c02f87330f06 0x17e03d87450c32 0x17c21c82b70de1) (w 0x1ec3c186190e3e 0x18661c788e280bf 0x238e03f801d13f1 0x23a60cf81970cc9)) (q (w 0x2b5a480ca3301cd 0x864267490b945a 0x114433b894892df 0x71c41544518c26) (w 0x19de28d85ce838f 0x252602384f903dd 0x188240ac1af1029 0x8bc48549778296)))) (q (q (q (w 0xccc2ee84d29217 0x28a4cdc77109da 0x117207ec0d501fa 0x25f422ec2fd022e) (w 0x279e02381ec9347 0x15924afc13912bd 0x243364a0b8456 0x4e44bb466d8022)) (q (w 0x14d4296890e92ef 0x268e4d185e29463 0xa22537c5b30529 0x514180489b9136) (w 0x2a2e129827094eb 0x2b2a09dc2230275 0x16c440742238b66 0x2a662d88a98901f))) (q (q (w 0x213a37cc8d10df1 0x13ec305484f8942 0x23062d888c08c17 0x3f2121c5a90485) (w 0x234443b40fd84ca 0xf162d683c484cb 0x18e2323c4eb0c8d 0x3045134639874e)) (q (w 0xde62d4837890ef 0x32a076c12d01d9 0xeb41dd40cb8b4a 0xeee4b18450825b) (w 0x191a07dc21301f5 0xffc43b44518b56 0x24d42bc82888b4b 0x54c1ad42898226))))) (q (q (q (q (w 0x24009893c82a7 0x169c4c688628b57 0x191e29084ae8b4f 0x21de27684e70eb9) (w 0x174a4c6c1b704f5 0x8a40ed4a278876 0x76e0fe89ad0a2e 0x2b2e1f383d5128d)) (q (w 0x11256bc57f04dd 0x251c1ef4045807e 0x2b8e2c685c90b96 0xc32576c1930f41) (w 0x12ec111802f805e 0x2bd624e84fb10b2 0xf9a53ac23914e9 0x127c5544af9865a))) (q (q (w 0x169c32082849553 0xf441f846418186 0x27c257ec41915f7 0xf441f94b038a42) (w 0x2c5e2c383e09623 0x237a50eca1d10c5 0x2c664fe8a9f014e 0x133250ec0c31439)) (q (w 0x165a58dc5070932 0x14bc25d4b1d8b96 0x187c33883c09643 0x149428f866e9647) (w 0x2c9e1c9866a964b 0x2ca6411888b145a 0x2b32595c42f1649 0x208c44583930832)))) (q (q (q (w 0x2cb60c58276959b 0x2cbe15b82b50db1 0x2cbc36d82b90de5 0x13c01589a69663) (w 0xc8c1af8359011a 0x13e22989d88057 0x28fa046c3ff0fa9 0xc3634359833e)) (q (w 0x544304435f8016 0xffe0d1827682a3 0x24ca0e7c333039d 0x14842eb47d58b72) (w 0x2cce29285d69267 0x17ba28ac5151375 0x8c02a4225844a 0x1f82011c20b0412))) (q (q (w 0x53c49d420b884a 0x242c4b887de8fc3 0x119c4094971945a 0x204e2fc85f10bde) (w 0x251259ac7630fbd 0x15242fb4945822a 0x8e10b8022966f 0x4ae095842508d1)) (q (w 0xe0e1c180110b55 0x15141c1844912a1 0x11043d744498bda 0xbb414a44418892) (w 0xb7c0ad84408893 0x171c2f685f10a9a 0x110658c860c82b7 0x28723d7c2b90e0d)))))))) (q (q (q (q (q (q (q (w 0x17d440949518b5a 0xb7c53048138b62 0x69c51e4a1d80f2 0x64e0c98868947b) (w 0x298613880a702a1 0x15e4334842f0ba5 0x298259cc26f13fa 0x16f45074a618e96)) (q (w 0x2b441fb4b3b8cd2 0x2c864a38b2095a3 0x2cf605c844d07ed 0xe0a59fc0ad0f45) (w 0x1ba25a0c59507aa 0x8943a74ad195a2 0x2bb2112c5b10b8e 0x2ce405780a7085e))) (q (q (w 0x47c4a283b508ee 0x1ec45168843029e 0x53c1808237045e 0x8bc17d4aed8812) (w 0x117c1f94b39858e 0xfca5a1c5770b7a 0x174459283d10832 0x184c3418b430ba6)) (q (w 0xeac1fb46258c4a 0x27f2312c6250752 0xab2341ca610346 0x61e00781870416) (w 0x256a105c14b14e5 0x2aac2a0495b8592 0xe3c2574a61875a 0x2aae08a87f494e7)))) (q (q (q (w 0xa525a1c19f03dd 0x13425a2c259053e 0x2d1e2cf833309da 0x2d260b7815d00bd) (w 0x60e0bf81830529 0xc324edc5c313b5 0xc3a07ec07301fa 0x2d2e41c81af036e)) (q (w 0x1b525a6c41f07c9 0x28b43824b4f8812 0x148c4224b518f76 0x2d5627a8b538336) (w 0x241a5abc1af0621 0x11c35a4b59858a 0x2afc572859696b7 0x6dc5ab4ae587ca))) (q (q (w 0x2bfe0198afe96af 0x174207bc0f701e5 0x16e453a8a111606 0x16ec08f81269607) (w 0x27b423d893b0716 0x84c50885d70ba6 0x53c2048439129e 0x175c4e785d2824f)) (q (w 0x11dc08f893b08f6 0xa724e7c14f0812 0x16c42f7858f00e2 0x2d7e5168a0e96bb) (w 0x177c2f2821313bd 0xfc4063891696c3 0x16bc3ab4b6387e6 0x2d9615c86bc8eaf))))) (q (q (q (q (w 0x19a24c2c9850981 0x2d9e51685d7086a 0x174c1c98b1b0cc9 0x4545854b1b8ba2) (w 0x11262d8844896d3 0x1afc4008a2d140d 0x1b2c16a86bd0572 0x29be1308a6e940f)) (q (w 0xbec22e81dd14ad 0x217c5b481ee94af 0xae435f81970466 0x295e52b86bd0d96) (w 0x1b2c0e484ef05aa 0x25f452b4b6b940e 0x23ca52bca070d96 0x14a4297878d07aa))) (q (q (w 0x1b2424e8817081a 0x139427a84f90da6 0x1b4435e844714ae 0xb545b586d5140e) (w 0x11c41804a078d96 0x166c516890b15e6 0x10bc21a85b9138a 0x2dae16086bc94af)) (q (w 0x6125b6c45307ed 0x2b3417d4b6f8d3e 0x16e42cd88810bc2 0x2c0a5b8c4c5159b) (w 0x1f345b786d30f76 0x2dc65b883f90d96 0x1b4c16088010d7d 0x2dc435e87cd16de)))) (q (q (q (w 0x27cc3e64b6f87f2 0xae435f81a50da6 0x2dc65b786c107f2 0x1b2c5b882d50d79) (w 0x16e44668b6f0d82 0x2dc61e4856a96df 0x14233bc5bb0ced 0x3c407981b702de)) (q (w 0x17245154b7384f6 0x2dd615b86de9457 0x25444ee8add07ed 0x8744154add8186) (w 0x279e27889e696ef 0x29aa5bcc8cd07c9 0x14b44864a6b8a92 0x2cb42604b7b8a6a))) (q (q (w 0x167c38b4b2d8646 0xc7c4954b7d91a2 0x2dbc36a431f864a 0x26bc18b86469257) (w 0xd2a323c3d307a2 0x18841dc8607007e 0x1602438c8710fbe 0xae437b49af8836)) (q (w 0x67c527852316df 0x2b062d88ac096ff 0x21a42be8721099a 0x1d0c19988d104de) (w 0x1cdc39e833b1112 0x207422385f91016 0x263c28b481d88da 0x251c0fe888b0832)))))) (q (q (q (q (q (w 0x2be41f3880d0d56 0x146420780ff11f6 0x21a441184170e42 0x16e415c86f71652) (w 0x42439c881d0e8a 0x1d04236844711a2 0x104c4f9481d96fe 0x207427c8737088e)) (q (w 0x2dba40ecb7f0e82 0x2076362881d032e 0x2ca2053c0a71515 0x2aac3a2888b1316) (w 0x8440e089f90892 0x11c4a481eb046a 0xaac46887390816 0x21a4390826b01b6))) (q (q (w 0x262e0cb826f049a 0x262a439c32310e5 0x1bdc439873709f2 0x2dfc3a081090572) (w 0x9ba4c5c81d08da 0x2b6a545c18f04a2 0x2074545898b033a 0x8440e7873c903b)) (q (w 0x13e41a481eb03de 0x9c3628b1f0e6e 0x191428c80af0036 0x94c31685d10f42) (w 0x9dc516857904a2 0x10d4217886904de 0x1cfc0cb87391122 0x73c1fe873c839f)))) (q (q (q (w 0x1cfc5bf87410dee 0x276a0e7c2b9103a 0x73c51d46458b5e 0x8740628870839f) (w 0x126c24c85710516 0x220c26984550afa 0x72c1998379168e 0x2a9a2b8c4f90b3e)) (q (w 0x205a314c6290396 0xccc56e481d8a02 0x27f2438c59d09da 0x8142934883947a) (w 0x257c21e830106da 0x1dbc58c86790d1a 0x262e1c981090952 0x257c18082370f5d))) (q (q (w 0xb343b789fd124a 0x11b444588231316 0x1dea4c5cacd059a 0xb5437749db880a) (w 0x3a24c5c76f1316 0xb34128827711c6 0x215c1388301059e 0x1bba471c141015a)) (q (w 0x148c38389f50572 0x1dbc38e828d149e 0x1c1a146c2b50f0a 0x1e1427a828d16a6) (w 0x45410c8b0a851b 0x28ee17d81e903de 0x2b6e2e98b2b0ba1 0x11d24aec03d12b9))))) (q (q (q (q (w 0x221fdc3fb077a 0x174a56ec5290a5e 0x16dc2c6835913de 0x21824f7c78509ea) (w 0x27bc2db85d3085a 0x1e0402f8b4e93df 0x6ac34d485190a2 0x1e6c14b41b18362)) (q (w 0xa8412c800f01a2 0x2d542ed87848f37 0x1eb20d8c1b10e0e 0x176e36a8127824e) (w 0x176a595c25904f5 0xadc3778b2b0542 0x1b543cd869a8bb7 0xa3409381b7035e))) (q (q (w 0x1d0c15b86ef0bb6 0x1bba2edc7890b62 0x1b540938b4f856e 0x176c2ec859b00be) (w 0x1c1a2edc74308da 0x84c1678971056a 0xbf450888230726 0x1bbc0a0888b0602)) (q (w 0x1d0c3c4876f056e 0xa840d8827a92e3 0x6c612c89710daa 0x161c2078a8116e5) (w 0x176c3c082590f36 0x6c436a80d10542 0x5045a741b1851a 0x1d0c15a870710be)))) (q (q (q (w 0x10fc4a341b18362 0x25c655f83e107c6 0x764114839907c9 0xa740bc894711ee) (w 0x17e405c89a914b6 0x39c1158231058a 0x2ac023830105fa 0x1b543af877b0282)) (q (w 0x25c41fc840f081a 0x29d42d8876f157e 0x13042a289468453 0xb142fc85310bde) (w 0x50442f82fd0e0e 0x2d5c13d82a10daa 0x16442c683d507ae 0x1e0412c86b90452))) (q (q (w 0xadc37785b10bb6 0x6c614687430362 0x6c2114c523146d 0xa7c59541b1855e) (w 0x25c609f8aac8bb7 0x28de21685190d11 0x211e291819b108d 0x2ab62de842f0b9d)) (q (w 0x149455fcb3914d1 0x1c1c0d887310ede 0x2cae1578743056a 0x2cac2eb843b157d) (w 0x1cc43b782b50e0e 0x2d3c15787430362 0x2cae0e088d48363 0x65c0d888690e39))))))) (q (q (q (q (q (q (w 0x2d3e3d781b10e3a 0x10e45208a1101f5 0x2dbe1fe877a81f7 0x1c74377814901f6) (w 0x21743d6876f0362 0x3ee4e38b4f0dde 0x46c03f801d0ee9 0x38c07482fd0602)) (q (w 0x9c41288277029e 0x5245b78162803b 0x6c438e885d0f5a 0x65c3d741638dde) (w 0x216a3bac1b10e3a 0x6943c28b1f0f92 0x174428c82b90e0e 0x94c41f801b0af2))) (q (q (w 0x9bc128810901b6 0x6c438e877504ee 0x2bb43d7416382c6 0x1b540d8871d0ede) (w 0x1b5400e80ad0dde 0x1c743b78b6f02c6 0x1eba07dc0fb0362 0x238c377888b14ae)) (q (w 0x234402f86d50ede 0x11b417b85d910a2 0x3ee07d81b10e3a 0x1c1a0b1c57910f1) (w 0x21463de87af8562 0x1d0c0d8871d02c6 0x10444d3416381f6 0xffe05783fe90b7)))) (q (q (q (w 0x1bba471c68316bd 0x3ec3a181630566 0x58e43687bc81f7 0x9d2436ca3d0cd1) (w 0x9d618e80270052 0x221a52bc07d0695 0x9440d387a10866 0x1484053827104ee)) (q (w 0x1eba576c0ad0a36 0x1bbc0568277032e 0x6c438e86d50566 0x7944ed80e88f5f) (w 0x2b40a082770602 0x276e0d8871d0daa 0x1dec3e68a5f02b5 0x15fc43985b1101e))) (q (q (w 0x21a41378731049a 0x17e446886b90eea 0x1bbc36a898b0f12 0xa343d7874313b6) (w 0x6c438e80fb0f02 0xa36056892682b7 0x6c40ad87af0555 0x1b560b7882682b7)) (q (w 0xb7c3bacacd0f11 0x103c36a86b9058a 0x1ebe07d878102b6 0x3ec3c085f90ee9) (w 0x1f2c34d4775858a 0x3ec3c0840f15f2 0x26d41c1469b82b6 0x204c4d28a5b02de))))) (q (q (q (q (w 0xb52409c40f04c2 0x209e0d8871d0ede 0x209c3c485b11025 0x56c07d87810d72) (w 0x6c438e89ef0dde 0x17e441387889027 0x1bbc07d87811026 0x29d41648a469027)) (q (w 0x21a45208a9f158e 0x1cc40d8871d0ede 0x23da398c6ef1026 0x22a42f584630732) (w 0x19f41e586d511f2 0x1e040ad816f0d72 0x4bc3c482df01f6 0x1dd420787af104e))) (q (q (w 0x56c07d87810d72 0xbdc0d882c30dde 0x1b5615c812f8e62 0x202a377ca3b0601) (w 0x1dbc37787c9088e 0x4bc0b3810901b6 0x3ec3c085f902b6 0x6c438e81970466)) (q (w 0x1bbc36a87068ddf 0x58e29181628dab 0x14e42ef84591651 0x16ac29481fd1192) (w 0xf843e5877b07aa 0x1dbc35c869b0652 0x29dc2dc810911a2 0x103c47d83e7136e)))) (q (q (q (w 0x1e2422382b90e0e 0x56c0d8871d0daa 0x22e409780fb0f02 0x1b543c482b90e0e) (w 0x103c3c0412f825e 0x214234dc15b01f6 0x10b40d8871d1036 0x227a36ac12f0e86)) (q (w 0x1dec1e780ef0802 0x1e1457c83e100a2 0xf2c1f3831506b2 0x1224226875f106a) (w 0x1b5440587c90d36 0x4bc3a181710bfe 0x23440ad80fb0f02 0x1a6207dc1b10e3a))) (q (q (w 0x2c4f6812f8566 0x114c1fe800d0006 0xcc01a8a990d76 0x253a0adc6a70d66) (w 0x14ec21789230dfe 0x29b40468479076a 0x53c22983fd0d5e 0x3400580030d56)) (q (w 0x166420a833f02b6 0x2a6435d85b301f6 0x2c00a8033006a 0x1a9c359800d0006) (w 0x10b4046415b81b6 0xa7c35583e1029e 0x161c00680030016 0xae434241b18d66)))))) (q (q (q (q (q (w 0x6c435288e308f3 0x56c2dc89ed0d32 0x114c1fe88090d5e 0x34001800b002a) (w 0xcc01a8a990d76 0x17a0adc6a70d66 0x2a640ad869f0546 0x20242cc8033006a)) (q (w 0x29dc34c415b8d4e 0xa8435586a505aa 0xc005869f0546 0x2a6435d86af001a) (w 0x6c64048033006a 0x1a1234dc0db0555 0x50436ac85f056a 0x34001800b0d32))) (q (q (w 0x1ab418a8b5a8ddf 0x111c3eb840d07ca 0x1aac34d84ef0dde 0x161c00680030016) (w 0x101440485b301f6 0xacc34dc6b30362 0x1ab2377c15b0d4e 0x19a4206853b13a6)) (q (w 0x10b421d857d07c2 0x222c46f82711422 0x1a6405684ef0d5e 0x1a6c14f86a50dde) (w 0x2c404815b0362 0x2a6435d800d0006 0x16642c38033006a 0x1a9c35985b301f6)))) (q (q (q (w 0xcc20780f482b7 0x14ec59340f58062 0x178c2f0882308b2 0x1acc2cc86af1116) (w 0x6c6084846d0b72 0x1666006885706bd 0x2c0d8869901ea 0x3d607d800d0006)) (q (w 0x1aac07a8ac50029 0x56c16282db0522 0xc00585b30d66 0xd454c86bb001a) (w 0x208a07ac6a70066 0x1abc084888b164e 0x14ec2f184591022 0xb142dc859b0bc2))) (q (q (w 0x2a6435d8261053a 0x1a645668033006a 0x1aac35982c50b32 0xc130829d05b6) (w 0x2a6435d800d0016 0x268a0adc033006a 0x26c423686a505aa 0x16e40ad80db00be)) (q (w 0x1aac2cd82c50d5e 0xc130829d05b6 0x2a6435d800d0016 0x1a9c07a8033006a) (w 0x56e21689f281eb 0xfe401880330fe1 0xa461538afe8363 0x6c407a83f904fa))))) (q (q (q (q (w 0x1aac09886d48363 0x6c40778aff054a 0x34018803307f2 0x2c47880030016) (w 0x1aca0d8c00d0006 0x2c0d8801507fa 0xfca0d8c00d0006 0x5941534599812e)) (q (w 0xcc0778aff04fa 0x5da0b2c0f50062 0x1cc0358165060a 0xc401980ef15fe) (w 0xb0442f86a282cb 0xa9409886ab02ee 0x2c0b28aff01de 0xc400680030066))) (q (q (w 0xf82035c07300d6 0x38c23883f3079e 0x10b407a85a10186 0x1a2c2fd85f082cb) (w 0xf841e783f308a6 0x10b400680030016 0xb1c4108478860b 0x10bc18286990d56)) (q (w 0xb143578439086a 0x1acc061807308d2 0x1ac1af85a10362 0xc005801501ea) (w 0xc1621687f3001a 0x2d223cc42d11f5 0x6c00086310872 0x95412b847101ce)))) (q (w 0x30c43189d91586 0x2c00a86b301ea 0xc12000c00d0006 0x59423c8001162e) (w 0x2c00a842d0d66 0x34035835f0006 0x18362 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,123159798931549),(3,125356406571173),(4,128657491853445),(8,128657491853459),(9,128657491853475),(10,1008895386771816544),(14,29319698103928238987485204),(15,1459221259950268425),(17,5435953191799048394387106935570448),(21,8560320693276646097048),(23,887299847174111366),(30,1067479020399337635),(34,23576746954839452496838665),(39,4685909891718998056985),(40,109960827576452),(41,109961364447364),(47,1144037463540572278),(52,1824000733125787664),(53,123159799079047),(56,5571448186699267104838),(59,193140408490507962174721302532),(60,95668115996806),(61,9371954901324368175222),(69,74356907728502485467472022),(70,4685909894469454659609),(71,105015240040582),(72,9445804952208547651729),(80,1148518521703170199),(83,3556974611),(85,396334361341009925),(93,531454995149824019),(101,572013783363862583),(107,292185285143085369019565654038),(108,100066162565266),(118,60453338465729464969191577),(122,1105974),(123,7969822202239789449352),(125,1884262),(126,63475874371180876157657220),(127,100615851286675),(129,122060556427421),(130,986377389238960260),(131,5071211535723565385790823821664402),(134,499958389288804420),(144,3579064711051554848799),(147,53330676260889),(148,75566055071195379099230367),(149,15034212507),(150,274854729019146898384798203934),(151,869283798323331100),(157,12215214247),(163,783714856385847430),(168,1787958192144269316),(169,534852968530387177594783252633),(170,237708063293524588113074257936),(171,237708063957665923211175624720),(172,139650124464172),(173,125908578541661),(174,869290396399902854),(177,55531511652397),(182,1062975421308838021),(193,9076653869361651818659),(194,8523427205129226854534),(195,75566239552130970010542236),(198,468404601037889571),(200,59380608049187),(201,30240126902307),(210,6778429485),(216,1106009),(221,463910897484857352),(223,463926290647744548),(227,23576082854038400443555849),(231,12886188096),(235,100067236438178),(236,126455515504802),(237,619041354937053067385683345571),(257,16577659002),(261,35737148006417),(262,990880988262350980),(263,310777513762848792),(272,8818075149170713051174),(273,1044962120432017571),(274,77380661150598405110907034),(276,57181383196717),(286,869292046472691846),(289,463926292795432998),(291,1153052360249286801),(303,101167217803411),(306,30240126844950),(313,56629010030614),(314,11953940561512599298098),(322,34088551759894),(324,4686004453566807547935),(326,29140078272537),(328,7969858231038620409991),(329,855785096552431766),(333,1053962173263609884),(362,572000037992046621),(366,106115691053190),(367,140200551514246),(369,869299743725060230),(388,252563344060155608334577418256),(390,887298196832829572),(391,109412279795844),(392,950348591616016516),(393,1022406185653944452),(395,262473817026211141840735059986),(399,1053962173062619270),(400,125909249663177),(407,1049459673550913701),(410,179226167279687),(411,179227241021511),(412,824258249557835929),(413,1638599),(414,1884359),(423,77380034168492421826535621),(426,74357719596934553291792550),(428,57181383196725),(431,89070643503128),(432,218256615178269),(439,1824016129241759820),(440,100617461989529),(441,923326993851793540),(444,3800466180030908145702),(445,14499532685342140456964),(446,986377388634980484),(447,1058434982672908420),(449,9224480051020600803506),(454,23576451797930922314285085),(460,1153052361323290800),(461,1153052362061488304),(462,1026939476390772868),(463,15906521293),(466,7248388125),(471,35667112131297494145056841),(472,1842001386934575125),(473,124809536823512),(474,436900846807654432),(477,21103644608691702721597055422102224912),(479,1513254010118275088),(480,1513262256791060496),(482,463926292795433015),(486,1008921229187940496),(492,9224480046622621212819),(502,292185285143130405016711774231),(509,3579091739247999787025),(511,29140078239749),(529,9076816020391130185906),(536,4353931535042644164655),(539,2576158204948905274243567503949862),(544,2877930791569721597968),(548,1148519072331612326),(552,60480052568119),(555,15089873544343584096289),(558,237713202408993703785947955224),(559,12913288357932669026334),(560,12913288357382577635358),(564,123160269373598),(565,139652943790238),(567,468429891416006692),(586,30529029805962833669799940),(587,55529028624429),(622,1071984270166769830),(624,9445881511203122495670),(628,4353895527687310065702),(635,454903697760428040),(647,218256615178244),(648,633895425966095133300089233584),(650,131403183644839),(654,58830852235309),(667,15772475565),(671,1648378493627318318),(672,1648386740300103726),(696,31133418919791602101198903),(716,35666780062882019517046803),(722,436896994691325960),(723,4685968438514153873433),(725,619044377214654560520776073350),(749,106115154485412),(754,69826371108926),(755,3837319124235667931153),(761,1153061708313116862),(762,1148522920622030982),(769,213857293451268),(770,1751958535203831884),(771,216056316706820),(772,218255339962372),(773,127008962584749),(774,1783468336479453200),(775,1806001730732277836),(776,224852409729028),(777,1842015131635269648),(779,3252489),(780,468429892825489444),(781,3219725),(782,3350797),(783,1751943139087859728),(784,1765453937969971216),(785,106114751643782),(786,20937734495656743016110180746888658960),(787,3219821),(788,1744480366020302750053676689276944),(790,1769972933713313868),(791,3252501),(793,3350805),(795,3252503),(796,29017208250474767954706456),(797,3350807),(799,74356059205296692592320662),(800,574474000999981850562608422937),(801,3350821),(802,1148547113099608242),(803,17614380564842424918034218487638147076),(806,14905257468874591666192),(809,1031443075883933894),(810,3350847),(811,89070240825423),(813,3252549),(816,3252551),(818,32947139744651717431099436),(819,1254504710997364850701),(820,1783483732595425356),(821,32040076413534073967443996),(822,1053962173263970376),(823,1837526928123871308),(827,7181475932),(830,97318390186118),(833,218256615251993),(834,774708206148550700),(836,8523710556),(837,1144003375592931454),(841,1026909785281298532),(843,16019927483509051410784274),(844,729668911339962396),(846,89070240825430),(848,810737003167514676),(853,864780198695960640),(856,819744202422255670),(858,31435871735624143573909512),(867,729666712316706840),(870,1148524020670529670),(874,6678451018095699435552),(880,120958292639876),(883,8523620381),(892,34088551882774),(895,436900846807425041),(903,1026906480504512540),(906,1008904733694394464),(913,14765555891),(916,1062975420973605028),(922,16846094532),(925,126454307151900),(931,217710550695965),(932,10335994003),(933,218256615301124),(934,120408536825988),(935,140200014856346),(936,75566940555442764048277682),(937,109961364119641),(939,1148545463832297638),(946,1153051262548844593),(948,100067236438181),(950,7268485587786690797576),(952,3732416491514034475475223639154761),(965,531485236082286662),(966,1031445275444134089),(967,10201342041),(968,15034024025),(969,13422567513),(970,3468384250457521315862),(971,3579064714899979952159),(972,495453140528119863),(973,9076834012796856508563),(974,11878801470),(975,1941626),(976,32039854985043495507607556),(977,3691421716),(978,125355869642899),(979,57181383442477),(980,59380540940333),(981,1126035161941237907),(982,53330676531229),(984,53330676531225),(985,6778429490),(986,127008962420909),(987,56629010030642),(988,14497235037),(989,876645),(990,3557179437),(991,11073396786),(992,436900846807285789),(993,1941725),(994,4058752127205888016406),(995,617041529609068566),(996,15436677225),(997,14765719699),(998,13423018073),(999,4353927054535982596151),(1000,1004372544080232558),(1001,35737349365785),(1002,8523792463),(1004,1044961022195687588),(1005,14497235013),(1006,74355727132375418844414098),(1007,32039854985043496313012240),(1008,436897547668693017),(1009,1049449226176331828),(1010,8412440461270913384512),(1011,97866870866067),(1012,124809335472324),(1013,8707908163813305417929),(1014,56631627382820),(1015,15235481796),(1016,8302007716801951219848),(1017,14765744344),(1018,3246910701343672049672),(1019,34088551882790),(1020,9445881521099196866743),(1021,30240126828564),(1022,1044961022799585444),(1023,14497120403),(1024,8523653165),(1025,1144024266716463193),(1026,1062977070912282820),(1027,1107991623554752662),(1030,15235514584),(1031,140200082071702),(1032,572024229395619902),(1034,1062977070777671843),(1035,1062977070778040521),(1036,14094467165),(1037,753715),(1038,129757741859017),(1039,69825297104947),(1040,240187571330339487295050465325),(1041,1040492),(1042,59380540940324),(1044,120960776216709),(1045,23576082854042248734253065),(1046,1044945627757355141),(1047,129208187396292),(1048,69823350890544),(1049,10805059646),(1051,1108014716520554694),(1052,127008962584740),(1053,14765744324),(1054,1031445275444134093),(1055,1254504710997364850692),(1056,1126035161941164215),(1057,38084041293692784118841360),(1058,59380608049188),(1059,57181383393325),(1060,8560320698774203957381),(1061,391847256132993049),(1062,468400752545701893),(1063,125907840114851),(1065,396356901530705940),(1066,9076626847213795401767),(1067,35738288889881),(1068,129757876101284),(1069,1044961021121560729),(1070,53330676416541),(1071,4362444832),(1072,16846201052),(1073,391847256133091353),(1074,1787984580960206852),(1075,193135270555792614949463916548),(1076,3691421732),(1077,31133492715770148257153028),(1078,262473817026211143488928784402),(1079,972885284001063076),(1080,633902372935540777143270563865),(1082,135804451750084),(1083,125357748199527),(1084,8188076061),(1085,1148545463832297670),(1086,3247018800378709966856),(1087,4353877509441516658758),(1088,69826907979838),(1089,1787984580960264210),(1090,140203706269879),(1091,6174449684),(1092,140203236565190),(1093,1040476),(1094,6161744005855139651685),(1095,1008906378532003876),(1096,6174449709),(1097,6174449700),(1098,14831493156),(1099,125908847050885),(1100,3691421741),(1101,14499672300780288917508),(1102,106115086336028),(1104,6789226065828122878088),(1105,1810559),(1106,11073413173),(1107,6778445877),(1109,9445881510651823202480),(1110,56629010030645),(1111,125355868725285),(1112,74357498236005667501949093),(1113,292180448849484069200078495783),(1114,38084041298201331548536848),(1115,6913040429),(1117,193137990638882247014594314256),(1118,1153052360450637933),(1119,38387305910397901178519568),(1120,140202900865207),(1121,1044961020786090148),(1122,1026904281481256984),(1123,1153061708850094270),(1124,1071986469458567338),(1125,9261373514976482222230),(1126,1810554),(1127,71032730632416633300484259),(1128,974901),(1129,486445941139071012),(1130,8449410519962276364451),(1131,468430989786644488),(1132,1148544913740734662),(1133,1112518865702125732),(1134,4353823444802960932889),(1136,9445881513402145833161),(1137,4501442446033496154137),(1138,1157531217576067100),(1139,35666780062882019517325337),(1140,32947139699609123953221669),(1141,9408708773487305949344),(1142,999920078253867162),(1143,15033630809),(1145,1053962173263577112),(1146,6346382552037966684181),(1149,16846127320),(1150,125359358812256),(1151,436884899929210900),(1152,29319919509874975954878481),(1153,468404600836481032),(1154,1040432681274597526),(1155,4362584109),(1156,1053962173263740972),(1157,27203708975713964217704478),(1158,1053962173263904832),(1159,1053962173263806516),(1160,1148555359436677303),(1161,1112518865903722660),(1162,56631627399223),(1163,3763460089245669244944),(1164,237708063994631475549702422552),(1165,1053962173263822902),(1166,1008892082800304153),(1167,101167217917989),(1168,6789226077369705824264),(1169,32039854998555396720361488),(1170,14610393306415957008400),(1171,3557138452),(1172,40878466961410817424006821977403351122),(1173,5608382211641445982232),(1174,4990062092083231185158362884341796),(1175,1062976521022054601),(1176,831925026319285443900576366608),(1177,6778749005),(1178,572024230804463647),(1179,35738288857105),(1180,468412297619120133),(1181,53332220174368),(1182,75566940325728392431321220),(1183,468414495971377177),(1184,8264956587270854148140),(1185,57177826181125),(1186,396351403905458196),(1187,128658230165701),(1188,40135395934233),(1189,14462819353826146312208),(1190,100067638698036),(1191,53330676416537),(1192,3247018808627530489881),(1193,468399102674214920),(1194,35737148039193),(1195,1148524020133961878),(1196,57177826156552),(1197,35737819144217),(1198,8449590678241492107427),(1199,14610172622886114959385),(1200,3837093923910314024981),(1201,53332488683599),(1202,3837319128084159971353),(1203,4501537023824492797987),(1204,3837319124235667931161),(1205,70730204146705235658973346),(1206,1157550457016320096),(1207,35667370430758769427734575),(1208,396332711805108241),(1209,4362280977),(1210,3246847647099859902472),(1211,14462598670296438546457),(1212,1071984270166646947),(1213,1071983718397567139),(1214,8523358255),(1215,53330676391961),(1216,257518126863928096678197010440),(1217,1153061708850094302),(1218,1062975420906373284),(1219,4095654622005155168305),(1220,13503584176538450198564),(1222,1031425481885761669),(1223,1076430138118160478),(1224,1153061708313116735),(1225,139653278367836),(1226,69217681669002059599462444),(1227,1008912425845882908),(1228,1044961020786155693),(1229,30575955898482970423066009903496159270),(1230,572024230268117079),(1231,5192881236359516938373645793304584),(1232,572024229194113079),(1235,1044961022128496804),(1236,215425142586392244015402713092),(1237,887309743919513732),(1238,129203757678755),(1239,4501537032623471943730),(1241,16846094541),(1244,571992890495377430),(1245,128654404575399),(1246,454892702778163205),(1247,3173164278886158188548),(1248,9445881521099733590183),(1249,2393537275542229060697059556999172),(1250,69825498456095),(1251,53330676473887),(1252,8449581664445704470662),(1253,115462211403929),(1254,14765719731),(1255,240188176235921611682650202128),(1256,436884902143983641),(1257,35667370430758769427931209),(1258,7342335617775384059926),(1259,59380540940341),(1262,33249297426088779860983830),(1263,38387933023129164310626320),(1264,14647169698224553762867),(1265,1040435979809480854),(1266,1026943868866396205),(1267,463910897015111705),(1268,436897546729070621),(1269,69826908110910),(1270,436900846807261209),(1272,314468809833471633321965903888),(1273,125908847100105),(1274,454906446874968093),(1275,486445941139087396),(1276,193134666092882810383789850628),(1277,609123930057148853117605052562),(1278,218256615178265),(1279,29139474292761),(1280,554002134774620228),(1281,32040113316027771239383056),(1282,6510092305),(1283,5608382191298064736280),(1284,262472608100391528860559532080),(1285,1153052362330144817),(1286,14610298741271021862988),(1287,1783492529762345038),(1288,745501),(1289,794715),(1290,16577659076),(1291,274855635270704175494994214916),(1292,15302459497),(1293,3247018800379179769864),(1294,77380661420849016429740166),(1295,3800421132487614578713),(1296,14497235066),(1297,23576082799990256307404804),(1298,14462814860124271362078),(1299,8187912221),(1300,128657491853398),(1301,16846201029),(1302,876589),(1303,553990587083579417),(1304,8744788135111843749940),(1305,436900846807162889),(1306,1153061709118496927),(1307,15906611327),(1308,1062975419295498339),(1309,2109608306843768292510721451982872),(1310,1787984580960362514),(1311,468429891147571236),(1312,3557007379),(1313,6778806325),(1314,4353900032388126613551),(1316,119687235224578136406892576),(1317,2804229396312455528452),(1318,9445881521098995540151),(1319,7248191524),(1320,55528894341156),(1321,53329870954521),(1322,1004356049123409949),(1323,31435318297265438485389329),(1324,1108014716453175462),(1326,120959769542809),(1327,8227927965295285297234),(1328,4649079464410648657936),(1329,1148555360443310255),(1330,35738288889873),(1331,436897547735506969),(1332,2878034384807585488925),(1333,1153061708850061495),(1334,69826908110942),(1335,1040435979876753574),(1336,1783492529426800718),(1337,3984965149814424313933),(1338,4362313745),(1340,1144042962843959422),(1341,3837377684774920298501),(1342,463918595274367001),(1343,4021804581567745728538),(1344,125908578615497),(1345,7379400247656378327068),(1346,109961968427140),(1347,15436439719),(1348,386269332112014665571836854288),(1349,434211),(1350,8634121187518869880996),(1351,130857454854279),(1352,125909316739225),(1353,1062977070777835673),(1354,1062977070777958596),(1355,1062977070777917636),(1356,140200014823574),(1357,531481384569946134),(1358,56628540252182),(1359,218256615186450),(1360,7248552013),(1361,6778789965),(1362,26642653213),(1363,212949262803023434589264822288),(1364,129208187396260),(1365,396351403905458184),(1366,7248552027),(1367,436897544044462097),(1368,31435650401717404901359633),(1369,1941631),(1370,1062975420302434500),(1371,125908846796933),(1372,30829600855720030204215300),(1373,31435502800738821360656454),(1374,4685936913317500477490),(1375,2878034384808189468701),(1376,140754602614895),(1377,391847256133115929),(1378,69825498636350),(1379,35738289102901),(1380,33551602663467881345884206),(1381,1053968221651796179),(1382,69825834000446),(1383,631424986976139918658319663262),(1384,569512870118171285348694589462),(1385,12818325552),(1386,1153061708312854623),(1387,5570469924),(1388,4353679326865300561939),(1389,1837535724686655533),(1390,130307497607301),(1391,468429890140815368),(1392,69823350890541),(1393,138004079018200),(1394,77078097829965449234366642),(1395,9740479889253112872969),(1396,1053967671761666148),(1397,35667149065323534627414051),(1398,4021845114515557163033),(1399,3837319128084159971345),(1400,7711207445555250249796),(1401,314473646569893875051563532364),(1402,71335146784458353721622662),(1403,53330676391965),(1404,125908847100037),(1405,4353854989794112364614),(1406,4353850486194484994118),(1408,14610172622886114959389),(1409,38387305937414550402359325),(1410,35666780062882019517390879),(1411,4353827965996116385811),(1412,8264956591673263145056),(1413,237708063293524588113074257929),(1414,76773541783527192697798782),(1415,2056284),(1416,4353854989794112364566),(1417,35667149065308140994945062),(1418,14646958018044333588503),(1419,16577691864),(1420,26642653209),(1421,2474746156930646931135429555568684),(1422,1108009767845642418),(1423,129757741654169),(1424,8634121187518869881037),(1425,29017208394613596604317712),(1426,1837528577391312941),(1428,4685905389769711788060),(1429,8449410519962142138407),(1430,8707894651363879460884),(1431,12147064860),(1432,3490021404),(1433,6174646317),(1434,32039855021072293331976208),(1435,9408965512754148131006),(1436,35737819275309),(1437,1783483733065187404),(1438,8227927965295285297222),(1439,30240126771225),(1440,1126035162478043340),(1441,468429890140897288),(1442,9076667383459068944550),(1443,463924643527991334),(1444,76773209737630265895862390),(1445,8523427196882755428498),(1446,122610245058756),(1448,15302230123),(1449,6980149293),(1450,827437),(1451,8449559144797226287238),(1452,12818325549),(1454,348491517697090588978451510142279854252102),(1456,2576158206761961872196892472098832),(1457,19608181976366408559500213862661472272),(1458,95117956579352),(1459,14610307748470075277357),(1460,237708063920772435063622270985),(1461,815246650510639128),(1462,38387748641263419956707350),(1464,9445804950007443751057),(1466,105565263495196),(1467,274846265099374385602981208073),(1468,14094467194),(1469,8744788135112649056320),(1470,1474679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2471332,get4 s2471332 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2471332 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd0408684fb0d6d 0x1ae40968917151e 0xf444ce85390996 0x11d41f9814d0aee) (w 0x114c5b682d3011a 0x30c127828b0432 0x3d42d081b11586 0x138c1d98468811b)) (q (w 0x1cc01b80350bee 0x2b0c16285490b5e 0x1a94046868b01ea 0xd7c00086a9055e) (w 0xc005801500d6 0x2bc4de408d801a 0x30c1278a9a821b 0x1a9404680fb01ea))) (q (q (w 0x3d42d086a9055e 0x236006806b06be 0x59607a82c7139d 0x226c17f82110c41) (w 0x113c0408165050a 0x39c23b847b0036 0x2340a7879701c6 0x2c00a86af0186)) (q (w 0x34035835f0006 0x407a85a10362 0x60008b0f0d66 0x15fc07d84cb0515) (w 0x2db429c83f306aa 0x171c35d899d08a6 0xd42c585830b6e 0x245a01ac0f50186)))) (q (q (q (w 0xa2c4ce84cb155e 0xb44169857f0aee 0x114c0278b6d07e6 0x1ae19f80f50186) (w 0x2a3c23483571699 0x15242d780730bee 0x1ce16280010d72 0x2064128029095d)) (q (w 0x1ca046c14d1201 0xd4035868b0396 0xc00580150002 0x30c14583cf001a) (w 0x16840d8857f10c6 0x2ddc3e2407381ea 0x3d42d086af0516 0x13bc1f984550396))) (q (q (w 0xc005801500e6 0x6c40618001082a 0x341af80f50b42 0x1ae42d78b3682cb) (w 0x1ac34582c502ca 0x1cc1f9844d006a 0xd7c0618001082a 0x5407a85a10362)) (q (w 0xd600680030016 0xa1407a86af038d 0xfcc22a803510c6 0x30c000841500e6) (w 0x3d42d081b106be 0x34001800b002a 0x3d440d8862806b 0xa2c10c88b482cb))))) (q (q (q (q (w 0x168435781651036 0x53422a80f50186 0xd4073814f08e2 0x1ac061807307e6) (w 0x541af8001082a 0x2c07a85a10362 0x235a01ac00d0006 0xd4359406b808e)) (q (w 0xc00586d4806b 0xadc34c4073801a 0x5435580730292 0xabc00680030016) (w 0x1ae444486b682cb 0xdc3578571114e 0xc00586e70d16 0x5407a81b1001a))) (q (q (w 0x1ab400680030016 0x401a86b30822 0x1a2a0e3c1650d4a 0x25c1f984531112) (w 0x1ae435b883f0136 0x71c2b888a7031e 0x1abc138826f004a 0xc0058015006e)) (q (w 0x104435680db001a 0x93c00080350d66 0x16840d881650d4a 0x42c073400181ea) (w 0xde15786a8806b 0x82c17e82cb0c49 0x1a6435181411672 0x30c15b82b512b6)))) (q (q (q (w 0x11b400680030016 0x6c401b86b30002 0x1ca0b2c0f50b42 0xcc07780370262) (w 0x59434f840f0062 0x103c3f840378002 0xc401980ad0d3e 0x3d41278271025e)) (q (w 0x3400080370d4a 0xc635480030016 0x103c13e82f70521 0x1a6413880ad0d3e) (w 0xc4001800b001a 0x3d401b86a5049e 0x1ef435140018002 0x415c80f5049e))) (q (q (w 0x16d2000c0370d4a 0x13ec07d4003898a 0x36262833c8017 0x3ea018c49d01f5) (w 0x135c07d40338946 0x1ce2a480fa806f 0x3ea07ac4d901f5 0x136c07d412f89be)) (q (w 0x6c626e80fa82cb 0x7620e3c4e301f5 0x13fc07d41d9898a 0x95627e80fa8417) (w 0x140a148c5b301f5 0x16bc07d42ff898a 0xcf625280fa860b 0x3ea1a0c54301f5)))))) (q (q (q (q (q (w 0x135407d43558a9e 0xd7e2a580fa86af 0x3ea0e9c1d301f5 0x20e407d41d583aa) (w 0x113e43d80fa8767 0x1f2223cc8ab01f5 0x24b407d449d898a 0x12964bc80fa8947)) (q (w 0x3ea26ac97b01f5 0x24a407d44d7925e 0x136e44480fa89b3 0x3ea26eca3501f5) (w 0x278c07d44df90b2 0x138627080fa89c7 0x3ea27dc7b501f5 0x14dc07d44fd94b2))) (q (q (w 0x140e30580fa89ff 0x3ea29bc4c5150d 0x244407d42238446 0x152646c80fa8a87) (w 0x3ea2a5c8e101f5 0x131439d454f900a 0x16ce48280fa8b5f 0x3ea2dac8b101f5)) (q (w 0x2bd407d4185830a 0x76e26281da8c17 0x3ea312c64101f5 0x13145684631906e) (w 0x1a6e3ab80fa8c83 0x3ea34fcb4b01f5 0x29ac07d46458c8a 0x3ee53780fa8d47)))) (q (q (q (w 0x238a262c4c50f35 0x2b545ae46a58b72 0x222c216820c8d4f 0x206c54d46a98002) (w 0x16ac182869d0186 0x83421685c704b6 0xdf418888c10d62 0x4189837f06e6)) (q (w 0x1304453869286e7 0x21a42eb818b0a32 0x1ac42d083730d42 0xc3410688c1085a) (w 0x434583110626 0x65c52743138d52 0xdf621c85d686e7 0x1d1c0d180a902a1))) (q (q (w 0x75a1bfc8690f46 0x14641be4693843e 0x1e600080788d53 0x188a16ec00105b9) (w 0x433e46238002 0x1ab600086cc8cfb 0x17d216fc00105bd 0x404745f58002)) (q (w 0xb8e00082e2811f 0xc32188c0010621 0x4370430d8002 0x8f6000823c8d5f) (w 0x412359c0010e99 0x449e41058002 0x1ae600089c88d6f 0x57235dc0011355))))) (q (q (q (q (w 0x4106415d8002 0x6160008184841b 0x16aa305c0010c15 0x450e45ab8002) (w 0xbe000802e8d9b 0xc7a0a3c001028d 0x45ab431f8002 0x60008b488dab)) (q (w 0xf7a370c3cf07c9 0x245c1e7833f082a 0xb4c1fb83f3011a 0x11b402780c305a2) (w 0x1fc03b404f88a6 0x46c0df8adf0426 0x93c468828b115a 0x2f407240778396))) (q (q (w 0xc040cb8a3a837f 0x1c1e13387148ddf 0x185238ac0d30525 0x12602480550c36) (w 0xbf202ac2a311d5 0xcec0974615826a 0xa4413185968c37 0x1cc2f6471d867a)) (q (w 0x1cee48e885e8e63 0x1d0e15082591319 0x1f62262c5b10989 0x3c23a6c3d70daa) (w 0x1cc2f7475781a6 0x1f641f2475f860a 0x1a6a3b7c323134e 0x1c0a3bac00b0062)))) (q (q (q (w 0x8742a0477b9132 0x79e10c81e68f03 0x1a0c13b895f01c2 0x1d9c1198301120e) (w 0xacc3754785832e 0x1cfc0cb8277015a 0x1e1638186d10f0a 0x65c3c4ca510efd)) (q (w 0x1e6e0e084488f2f 0x13423d7c2610891 0x9bc126857d0f36 0x1ddc199819711a2) (w 0x1cb4381875b09da 0x4d4306479b8ef6 0x217c53a81e90432 0x65c3778907154a))) (q (q (w 0x1d9c151873f0466 0x13b43cd87b581b6 0x1dec39687030eb6 0x1ed40c1479b8f0a) (w 0xf240dc84ef0bea 0x1404329882d10b6 0x16c43c2826b0e06 0x343cd877b0e5a)) (q (w 0x1c0c20881a50efe 0x203a2fac79b0f0a 0x232c2a1479b8f6a 0x150e2d882a305ce) (w 0x1341a9824b0acd 0x7fc0a3852901de 0x17dc09582ad0586 0x2c25285b104d6))))))) (q (q (q (q (q (q (w 0x150c19d841103aa 0x1cc26d880f051e 0x1dec39687850eea 0x1cb42e382ed0bea) (w 0x23f43cd404d8ef6 0x1cb43c28703009a 0x10441b1404d8ef6 0xc9c0ea80790792)) (q (w 0x54025820b0eea 0x344069807309aa 0x51e29189f68097 0x12e0cb804b0f11) (w 0x13e426d81470efd 0x65c025875b0676 0x1cb438185f5009a 0x1e82025c7850ef6))) (q (q (w 0x136400a8459002e 0x94c28f85250446 0x1744005857f04a2 0x1dfc018819704de) (w 0x1d9c3c8833b1002 0x13614887770b72 0xc44118519102d 0x1e5c068804d04aa)) (q (w 0x174428c8a92809b 0x9d42f341478a02 0x19a445f865b03ff 0x14f4411857f0a4a) (w 0x11644ee83f50a76 0x1e4427683330ee2 0x20043bf81470eb6 0x1d9c05c8777009a)))) (q (q (q (w 0x13615185b911a2 0x14f42bf81ff117d 0xccc46889dd07ea 0x7fc52080c883ff) (w 0x2c9431d845b1652 0x208c29286690cb6 0x1dc422c84ed145a 0x23443b387770f22)) (q (w 0x1d6c39682a301b6 0x3263c188d100be 0x3241518291100d 0x1e0c468805f009a) (w 0x51a026c4a90e5a 0x12c02687830b72 0x136381877b0f0a 0x2792064c41101e1))) (q (q (w 0x1c0c0258783009a 0x12c15787188097 0x14541c08ace809b 0x20543bf41479376) (w 0x1c6438181d9116e 0x15642a680730096 0x4ac2f885f70aa6 0xbb406981470e9e)) (q (w 0x1c6415085c7101e 0xa52095c5b10096 0x1c0c2d8812b16b2 0x13439f82590542) (w 0x17a095c04b0e32 0x13409587830b36 0x12c15b87188257 0x7fe21d8b32828f))))) (q (q (q (q (w 0x1cb43818767157e 0xabc39f412b8256 0x51c375812b0497 0x1da2025c04b0e32) (w 0x10440c2412b843e 0x9d6280876e843f 0x2b32147c5010ff9 0x51c39d42ad8596)) (q (w 0x1cfc02586d10e06 0xc440e404b809a 0x15e457685d0809b 0x12a0a3c0ad04e2) (w 0x34440743278572 0x1ddc3c886b486a7 0x12a1b1c75b09da 0xcc409743c98562))) (q (q (w 0x17742f9878289b3 0x15fc29c83f3089a 0x9cc14587c5058a 0x13ac3bb88ef0186) (w 0x1cb436881cb0b3a 0x9c03b45158efe 0x67c27587ed0ff6 0x1de06d833f0ece)) (q (w 0x1c642a1c2b50095 0x1cb428a80770aa7 0x67c4fa40778efe 0x92c38c89970a2b) (w 0x8043b3805f05ee 0x22541f3424b8096 0x17760cf87ed062a 0x9642628b0904f5)))) (q (q (q (w 0x92c2ee87190542 0x17d62ce804b0822 0xc9c37581470aa5 0x1dc2fa86d10ece) (w 0xd1448a40778efe 0x2b0412541478376 0x11c1a286d1099a 0x12cc0a3872d0b3a)) (q (w 0x1c640cf84eb0926 0x1dfc03b875b0a86 0x13341998776828f 0x7bc11585650a72) (w 0x67c4eb8519028e 0x167417f85430e32 0x1d6c3bf849309d6 0x2b4375407780ee))) (q (q (w 0x1b4402582b904ee 0x230c38c818b1522 0x1404191881d1332 0x27720a3c04b0a62) (w 0x15a459185390182 0x7ac1158211010e 0x11c19984ef1292 0x1fbc26041bb876e)) (q (w 0xe1c18a81bb0316 0x1054023834b0692 0x12c29887670da2 0x51c3ad83330f22) (w 0x9c20ddc07709de 0x6a43018253160e 0x19745a38643038a 0x130418e84910cb2)))))) (q (q (q (q (q (w 0xd241c383150052 0x14c425482010696 0x1d6c19987910096 0x16a403b84ef028e) (w 0x17c17885f28353 0xedc2b482450cfa 0xebc18a844d068e 0x12442bd85390982)) (q (w 0x12c2988b4709a6 0x51c3ad83330f22 0x6ec2d4807709de 0x92c0ef81a88497) (w 0x17c17a86a68353 0x12c122867d0aba 0x1a1c344845e80bf 0x184c1b3838b0712))) (q (q (w 0x15ec1d7811d1646 0x16a419984cd13ba 0x158c02f856883bf 0x1d9c1db81df0a72) (w 0xccc3c8804b0a62 0x16a427781470eb6 0x7240e081bb00ee 0x1ea02fc1cb0e5a)) (q (w 0xa7414c87830606 0xfd422680b90bda 0x1d6c1998791075e 0x6ec2d48077028e) (w 0x1ee0e5872d0382 0x15fc13783390e31 0x164c266853900f6 0x130446d84910b16)))) (q (q (q (w 0x1d6c199804b0a62 0x16a403b84ef028e 0x92c0e5872d0376 0x179c02f407b8352) (w 0x92c03d8315068e 0x51c3ad83330f22 0x2c6a02fc07709de 0x1bac3c185b91422)) (q (w 0x1cb406883271532 0x8043b381c10396 0x9ba03dc4ef0096 0x5403d8b470afa) (w 0x25040da81ad0e32 0xccc0dd805f0316 0x8042d481470eb6 0x1ddc03b84a90096))) (q (q (w 0x17e15a8718802b 0x20c325895f0475 0xfcc0f28ad680ef 0x11040608aab023e) (w 0x1ee1188239080a 0x20fc21d8433142d 0x206c00d85d1099e 0x15e42be825104a6)) (q (w 0x7940f1826f04ee 0x1dfa060c4ef0b3a 0x17741f387910646 0x47c21680eb07e6) (w 0x1cb454c84490236 0x210c126857f1036 0x7ac13788690382 0x1ddc277859d0ece))))) (q (q (q (q (w 0xc5451c40eb8bb2 0x2c7c3ad8363168e 0x7740cf877f0a62 0x1b4406080eb0316) (w 0xbf411c823100f6 0x1d9c39f86010602 0x1ddc00a859d0096 0x1244147875a802b)) (q (w 0x1dfc26984cf0666 0xbec0c5819f043a 0x2c0411881c903d2 0x5419386eb154a) (w 0x16743b383c90e7e 0x12c02f877709de 0x165c148888e802b 0x62c27d87190062))) (q (q (w 0x2c2a7802f07ae 0x5429884df035a 0x2c2a78a2b0096 0x1ee02580150a62) (w 0x14c426f81b50e0d 0x5603d804b002a 0x12c3b3851500bd 0x1baa00ac0150efe)) (q (w 0x5602580150572 0xcc40e38559025d 0x12e25983490922 0x242a02fc86d0cc9) (w 0x222c2178435138a 0x30624f8b2c80f7 0x3ae1dc843508f5 0x280a0a3c19f149d)))) (q (q (q (w 0x6a623d8477010e 0x174c10985bd139d 0x53c3d88a050602 0x292421a8a0c8377) (w 0xeb426641dd9276 0x10041d741df8752 0xa6620589648497 0xa7646884ef03bd)) (q (w 0xfc2181c4090fc1 0xc9e1d583a907fa 0xce63aa824b0ec5 0x15f424887bf051d) (w 0xce414e84930ed6 0xeac468829d0af6 0xa760858270851f 0xce61f8857b03bd))) (q (q (w 0x1dca14cc4f90531 0x206423a43638faa 0x1d8c1f883cf074e 0x4400486568793) (w 0x103400a44b38026 0x5ae0b58014881b 0x52275c5fd0029 0x17fc00a440f881e)) (q (w 0x5a60b480148a87 0x520b3c1670029 0x17e400a4447888e 0x111622280148aa7) (w 0x521e1c3c30029 0x119400a446388c6 0x119e233801488cb 0x5223ec47d0029)))))))) (q (q (q (q (q (q (q (w 0xf2c00a43c7878e 0x120624080148797 0x5223fc47f0029 0x104c00a44838906) (w 0x5c60b880148827 0x5221fc43f0029 0x57c00a416182c2 0x5ce0b9801482bf)) (q (w 0x520b7c16f0029 0x121400a448f891e 0x12262448014890b 0x52245c48b0029) (w 0x123400a4487890e 0x11a62368468802b 0x10521e6c46d0799 0x11b40bb441588da))) (q (q (w 0x11b6236860082ef 0x40a000c06f0001 0xbb411241038886 0xebe2d483ae844b) (w 0x1aa246c3751641 0x16a4125406b89e2 0xa2608a828889e3 0x18a22aec5af0c81)) (q (w 0x100c43845af8752 0x17d62d68b628bbb 0x266a2fbc5a30ee1 0x5c424745f98b46) (w 0xd7c2b545fd8826 0xce22ffc0790c46 0xce62d483ab0752 0xd8a300c40d0309)))) (q (q (q (w 0xce2314c59f09b6 0x2592314c62909da 0xcec314876b09e6 0x10343b186cb0eaa) (w 0xea41d383f9081e 0xd1c1e787da8c53 0xeac1d483a707e2 0x18a4279863b8802)) (q (w 0xf0c22284848c83 0x18c3208b348c87 0xda41b2806700ca 0x19063aa876b06d6) (w 0x1904325c59f1669 0xd94033806500c6 0xd8a320c36b06d2 0x23c3b185f30b3e))) (q (q (w 0x10fc25985110682 0x82c1e38485002a 0x23e31486430c82 0x139c249859d03bd) (w 0x1f52047c76b011e 0x10fc25943638b36 0xc8c2808485105e 0x23c3148643078e)) (q (w 0x144621f83e0811f 0x100419c464187aa 0x260c18284ed0ec6 0xd8c3b986410966) (w 0x23c3aa86290c86 0x194031864a811f 0xdac1b4836500ce 0x100419c84da8c97))))) (q (q (q (q (w 0x1f543b987630676 0xce627c833f0c96 0x196620f842107bd 0x12cc22287e90641) (w 0xc8c280882f0cb2 0xce43aa44b3881a 0x1c9a19cc08f0966 0x2e4061877312ae)) (q (w 0xeac1d483f70faa 0x124c0ef44b3880a 0x1bf40cd84a283bf 0x1cc115867d0a32) (w 0x82c23c854b060a 0x1f543b9846703be 0x192c19c876b078e 0x18ec3aa408f811e))) (q (q (w 0x18a43b1864b011e 0x23e19c876b09ea 0x23c1b185530ee5 0x13b419d84da811f) (w 0x1dcc1a383230eaa 0xc8c3aa84070faa 0x23c1d483a7062a 0xeac1d483c88673)) (q (w 0xff459a4363811e 0x19c03280630793 0x23c1b5836906ca 0xce4251c36308f3) (w 0x152e4b1808e8673 0x77a314c42d14b9 0x10241b141df89ce 0x18a42a5463b811e)))) (q (q (q (w 0x11e623c863b0d96 0x1d8c1f083cf064d 0x1d54216854906a2 0x29b41a384750ee6) (w 0xeb41d483a703be 0xce43b5808f0756 0x1dac27a84a3062a 0xda404783c90672)) (q (w 0x18c033806506ca 0x10b44b1432786d6 0xd4604784110f96 0x1b9408080710fcd) (w 0xc7c1a886cb14a6 0xa3c19e80330cae 0xc9c2c983ab0752 0xc94047876307fa))) (q (q (w 0x12cc39c407188f2 0x195c1a886cb0606 0x1c438981df067a 0x1d8c1fe8479064a) (w 0xc9c19c876b011e 0xd8c18a834680e3 0x1c43aa840709e6 0xea41d383390ed6)) (q (w 0x21e45444071811e 0x15bc4688713056e 0x19c032806300e2 0x23c1b5836906ca) (w 0x54233862280c7 0x109c214859680cb 0x1c6210842280cf 0x23e2be828109a1)))))) (q (q (q (q (q (w 0x6e20efc01312d5 0x123a002c005001e 0x5fc0ec41b98786 0xa3e03188428503) (w 0x21aa181c06310cd 0x18c3a3432580c6 0xce6031860c864f 0x187a1a8c0630cd1)) (q (w 0x18c034436380c6 0xd96031862080d3 0x19ba1b4c0630c25 0x18c316436b80c6) (w 0xea6031860e874f 0xdba1d5c0630c09 0x18c335436f80c6 0xf260318664875b))) (q (q (w 0x252a210c0630fbd 0x18c492442380c6 0x55e0318156884f 0x22d2214c0631351) (w 0x18c504447980c6 0x12ce03189f88947 0x283a268c0631445 0x18c4fa454980c6)) (q (w 0xc5e03183168a97 0x20aa2b7c06314e1 0x18c0aa460580c6 0x18360318b0082ab) (w 0x115a307c0631175 0x18c24a445780c6 0xb5603182d4892b 0x29a2309c06313bd)))) (q (q (q (w 0x18c48c461f80c6 0xe36031838c8c43 0x2082314c063154d 0x18c474462d80c6) (w 0x192e031890a8c77 0x117232bc0631615 0x18c4af445d80c6 0x199603189768cb3)) (q (w 0x27c2022c0630089 0x18c591466980c6 0x19be0318b288cd7 0x2c92343c0630f41) (w 0x18c58146a780c6 0x1b2e03189228d6b 0x2d82368c06316d1 0x18c58d46e580c6))) (q (q (w 0x1bf60318b668dd7 0x191a184c0630611 0x18c2b8464780c6 0x76031801c8ae3) (w 0x1a921bfc06306fd 0x18c22046a580c6 0x1c0e0318ada8883 0x1da377c0630ddd)) (q (w 0x18c28a407780c6 0x17e031805e8a2b 0x2cea03dc06300f5 0x1f40ab406380c6) (w 0x1c4e0e48a028e0f 0x246a38cc7cb01ed 0x2642393c445087e 0x8ac33e82fb08ce))))) (q (q (q (q (w 0x8e4210472d8aa6 0xbf420c81170e73 0xd4239dc88105f6 0xc6e18d873f8cb6) (w 0x165a398c3050e61 0x29e23a3c2590522 0x1e323a7c445087e 0x2a323aac3d5087e)) (q (w 0x5842ff475b9552 0x77a2ffc54302e6 0x18042818321105e 0xc419187550766) (w 0x140c0802e8ec7 0x14a42e4851709fe 0xc41a08aa9105e 0x1dae3dd86b48ecf))) (q (q (w 0x1dbe1c985070791 0x9c23b8c6910a7d 0x12ac12985810136 0x2bba3b9c8d1147a) (w 0x1bc1e647778666 0x8b411a830280df 0x1ac4f389030332 0x520ccc1cb008e)) (q (w 0xb1c210477b8796 0x1eb44e38a110cee 0x5cc03c477f8872 0x19f42b4416182c2) (w 0x1e162cd88808f07 0x72c27780c30f89 0x1e463b588568f13 0xbd617a84670be1)))) (q (q (q (w 0x1e5e20084530bed 0x11a23cdc2331291 0x153a3d0c73109ba 0x1cc26d800b069e) (w 0x1cc62318730869f 0x29841b2837b0f89 0x63451682c900fa 0x241c59c81ed1286)) (q (w 0x8cc27781cb0602 0x1ed63538aa086f7 0xe5e25d83970ac5 0x274a1adc3c706b5) (w 0xb2430247bf89da 0xbea302c2850516 0x281419c8231058e 0x68c0a847c9938e))) (q (q (w 0xa401382768fab 0x1f6610d8a608faf 0x20fa3edc4470de1 0x6a23efc333160e) (w 0x1efa0d4c5d30b76 0x17443f0c5090a0e 0x290402f47e98b76 0x1fc6290851b1422)) (q (w 0x2a41c783171495 0x16f413884af0bae 0x17442bc85750b76 0x59c209848e8ffb) (w 0x24c03c4805878e 0x67405787fa9013 0x28fc4f080629017 0x204e527851b04de))))))) (q (q (q (q (q (q (w 0x1c1e071870701c9 0x2b1a3b6c76d07c9 0x114c37f48198596 0x150c0b8830a9043) (w 0x114c4108ab0904f 0x20b628385d09057 0x1a54309899d0a7e 0x20ac3078069076a)) (q (w 0x13e422980c30506 0xb4416983fd0ae2 0x68437643b58596 0x8ee11d800b03de) (w 0x8ec005851d0dd9 0x134432486950a7e 0x8ee022836300d2 0xe3c014882d0d0d))) (q (q (w 0x20841fd834d03de 0x14e40d8823b077a 0x26740e081c3008a 0x15dc1e983d10516) (w 0xb441da83f30afe 0x114c2d082cb05a6 0xcec1fe857109f2 0x2b241a64029867e)) (q (w 0x11409684750477 0x31c06282870436 0x179440f85c10b7e 0x15c401488110f2a) (w 0x114c1fe85a109f2 0xcdc33087708053 0x17942bb85bf07e2 0xcde22983fd1022)))) (q (q (q (w 0x8ea1dac08508e9 0x6c427283371466 0x11d40e085390662 0x15dc1f884cb025a) (w 0x31c40f82870436 0x17042f285bf0f2a 0x114c2d083fd1022 0xe3c022834c8477)) (q (w 0x11d411d85f50c26 0x132c0d8812d09ca 0xfc40e0821b0662 0x17042df8539050e) (w 0x207c06380c50aee 0x16843ca88110bca 0x2672063c45307fa 0x10da096c5750992))) (q (q (w 0x4b41f8423b87da 0xa2a096c4530af6 0x9fc1f9423b8476 0xc425e427f8afe) (w 0xa0c4ea81b0866f 0xed423b42838382 0x297402786c0876b 0x13e19183fd0b42)) (q (w 0x13bc096827f0475 0x114c1fe85a10396 0x28dc40b43d1818e 0xf440188255009e) (w 0xed429083ba809f 0x1c321ddc6770d12 0x10e436d82cb0566 0xb4c22983fd0776))))) (q (q (q (q (w 0x13c38d80c705a2 0x2c44210404f867e 0x141c30783b90186 0x1a2423b83b508ea) (w 0xb2c22983fd0b42 0xeee06382d105a6 0xb44169882d0841 0x2c14143d18b72)) (q (w 0x13e427b882b0e36 0x208415c86f3157a 0x114c13f83d11466 0x10d421786db0a72) (w 0x267406386e70776 0x1c442d083fd0b72 0xabc5ba404f809e 0x73e0e786de8507))) (q (q (w 0xa637382b70051 0x4b426384cb0475 0x9fc16882d3122e 0xe2c344412d88a6) (w 0x19c423a8029077e 0x13c16883b506c6 0x31c16983fd08a6 0x4b41fb40298872)) (q (w 0x23622980c3011a 0xb2c02780290505 0xadc35e4029818e 0xf3c20a87b8809f) (w 0x2341f9833f0776 0x29b437380c70186 0x2362d083fd08a6 0xb2c36282b30d79)))) (q (q (q (w 0x23604680c70dce 0x4b61da860f08ed 0x18cc059809b0b31 0x208c012850706d6) (w 0xfca04dc26f04e2 0x26a062c3d3018a 0x1b9c0968435085e 0x93c04680db14da)) (q (w 0xb2c16982d10052 0x16841fe8453018e 0x31e12a87628137 0x16e4005820301e9) (w 0x31c19d80310a72 0x158a096c09b081e 0x1da44894363878e 0xed601881b101ea))) (q (q (w 0x4b41ddc8a70dd9 0x104c1e38652825b 0x124c37186ed07a3 0x72c3db823b157a) (w 0x1684096800d09de 0x177a096c24f0136 0x133c3e2857507de 0x168427781cb09a6)) (q (w 0x1d9c21f829a8477 0x150c00586430912 0xb2c22686df02e2 0x9ac2d085e10bbe) (w 0x103c1dd812d0476 0x521f6c5750136 0x1141a583b711ca 0xfa41f5817104ca)))))) (q (q (q (q (q (w 0x160422686df07a6 0xfb42ef82cb05a6 0x100427c85b90bc2 0xeec11d80c70dc6) (w 0x93c04d85a1081e 0x20c0aa4045825a 0xbf42f0853d0512 0x16841658acd1062)) (q (w 0x36c04d82830b72 0x39a022c0450db6 0x11c116823502ae 0x140401540c79292) (w 0xa142658acc825b 0xa0c16589510b4e 0x11435e80c3080a 0x17441c8831c82af))) (q (q (w 0x1b8c1a685b90477 0x1bb407383b3010a 0x229c02081cb03c2 0x5ec1d8865d0966) (w 0x1c1c05782650316 0x26e437c82d305a2 0x1af404d80c3080a 0x9bc0ab86db008a)) (q (w 0x1160ab86db049e 0x55e20683c7091d 0x1ff20f0c44d0911 0x2be418842858fe2) (w 0x103c0bc83e10f96 0xc9c21684390c12 0x18341c642898bae 0x2a9456382c70592)))) (q (q (q (w 0x8dc117833885a3 0xeee1eb831085a7 0x152c0d381950509 0x5bc0af8078832b) (w 0x28b40d1868682bf 0xe2c1a341a784ee 0x10344f942858722 0x204c3b9854887a7)) (q (w 0x13cc21a85d10a36 0x167406b43e98ba6 0xfb62ba84ce87d7 0xfc606b87d913b9) (w 0xb8a1fdc21b0a81 0x5c441385430ef6 0xb961728714885f 0xb8c21bc3cb091d))) (q (q (w 0x103a23bc46b083e 0x103c1f344c78dce 0x132e1d38a248993 0xa422a5c31515e1) (w 0xa0614982970502 0xa8412c80c901d9 0x9ea064c12301a6 0xa8412c80c90502)) (q (w 0x22a064c0d300ea 0x5da045c2a104b2 0xc541ad40018002 0x86417d40ed8fda) (w 0x1e1c5aa87088247 0x96413d81af0356 0x2c3414941778542 0x7a43c381c10e86))))) (q (q (q (q (w 0x1d820d5c2a116a6 0x13e42778787043e 0xb140d5421f89ea 0x10820d5c233120e) (w 0x6ac0ac42818a42 0x9ec0bb821f0316 0x71a0acc2a104b2 0x1cc10581778676)) (q (w 0x6bc34241ab8d36 0x10aa10fc7430366 0xcc28b429380ce 0x150c0b0830a86b7) (w 0x286050880e8b33 0x166435685eb0ef5 0x169e2a1854d02c2 0x59c20784470911))) (q (q (w 0x13bc0c287048b7f 0xfc343418589ea 0xf9c18a87ec8b83 0x15417286228bcb) (w 0x156151815d03b2 0x1d7a2fac79d0ad1 0x25f439d460f8aa6 0x6f2309c88b0ed6)) (q (w 0x7040bf81eb15ce 0x185c30987090892 0x2d44422852106a2 0x284453a818b0e0a) (w 0xc8c3ff821e837b 0x167c0c28b31037a 0xa84208827b0e02 0xcfc379825901b6)))) (q (q (q (w 0x18040068652830b 0x3b20dec3c7081a 0x1a8c01c81e5001a 0xa3c2d885531556) (w 0x6f438287910e12 0x1f4c118823910ae 0x49c206827d080a 0x61435f86f30e02)) (q (w 0x2652076cb310dee 0xf1c2424185835e 0x174c30c8612843f 0x9ec0c584f30b72) (w 0x964380859f16a2 0x1bcc59884a90542 0x2cbc26387ca8c2f 0x1c140c2888b085a))) (q (q (w 0x964150827b0c2e 0x115c52a44c78de6 0x14841b588850aa6 0x211450880730ebe) (w 0x90c0f4823116a2 0x6140e084f90e0a 0xbb41a985c70892 0x131c38482b70db2)) (q (w 0x9ec380818b0802 0x1bec37982590542 0x27721a9c6f701da 0x2aac14744c78666) (w 0x185e10980470472 0x1b640a0830110ae 0x1bdc379827d056e 0x1bec1a986bf0816))))))))) (q (q (q (q (q (q (q (q (w 0xadc36c461981da 0xa62324c8570c87 0x19ac372862907de 0x39c21d876f014a) (w 0x208c4b9830110a6 0x5040938a111116 0x2cc4023840b0b36 0x1bcc32482cd059e)) (q (w 0xb343b58642859b 0x1864379864904fa 0x1bec1a986bf0dee 0x28ac25d40ed81da) (w 0x87410a82fa859b 0xd4e2e3860e842b 0x48a10ac2150a81 0x48e24984cf148a))) (q (q (w 0x1dc25987f505f9 0x2524128874b0462 0x9bc3eb840b008e 0x67c1ac897308de) (w 0x186607686f709ea 0x9441298515107d 0xd6413782770fae 0x186407684f5033e)) (q (w 0x2c64118807686b3 0x28203bc2fd05f6 0x16c435180a18a6e 0x482224c2610892) (w 0x185c2208435077e 0x53c4a78a490462 0x1c2422485530812 0x25cc58c8675084e)))) (q (q (q (w 0x36c155827d00ee 0x1de37b80ed04d6 0x1f841998afd0791 0x1c1428c83930c16) (w 0x100407688d106b2 0x6740c787de8243 0x1c24138826f09b6 0x4842e888230af2)) (q (w 0x3fc380833b0802 0x1dc38286bf0db2 0x3b4468833f06b2 0x48408482c28243) (w 0x2422090c0ed04d6 0x20bc3f783d5091a 0x140419184110f1a 0xefc09086fa877f))) (q (q (w 0x1afc1ac8705085a 0xccc142412180ee 0x137c38084010893 0x9bc28c83c90316) (w 0x206c2eb85bb0b7a 0xd6438284f90ba6 0x2422076c12101da 0x2c7c1f1852f07aa)) (q (w 0x14041918411105e 0x1dc35f80ed0df6 0x89203bc3590e0a 0x98415988c1030e) (w 0x16c417385fb0be2 0x17142f8842507aa 0x16c403b82e70bf6 0x1c043df86fa81db))))) (q (q (q (q (w 0x1d7c0b0844502ae 0x145436c41218bf6 0x2932112c0770566 0x1afa1acc5fb0b86) (w 0x61c090805514a6 0x1d7c2f888d10922 0x14e42d88a6305ce 0x1b6413085fb0ff2)) (q (w 0x1c0202ac0770566 0x230437d83cf09e2 0x1d7c2978055103a 0xb9c2fd85f1089a) (w 0x1c142e385b100ee 0x1dc1ac8909044a 0xa2435f405581da 0x9c405880ad0152))) (q (q (w 0x1302076c5d10af2 0x6044a389090a5e 0x208c384412183fa 0x134382418780aa) (w 0x13e427a84ef0df6 0x1419d860a8513 0xd66135804d09be 0xa141e4845915f5)) (q (w 0x109620083330fc2 0xe461c8838b0699 0x234437d84250e01 0xa2625485190512) (w 0x14041918a9716f1 0x14642dc83590512 0xa2411287048513 0x1560c380550e12)))) (q (q (q (w 0x1dc02a82af0de5 0x1de27c893e80ab 0x1f3a0c3c62706c9 0x121a112c5a109de) (w 0x95c56c4289889a 0x6c01281ea84af 0x16ec2de835086b3 0x75e4e081d686cb)) (q (w 0x20fc22680c50e01 0x1bd42d080db0b7e 0x1c02062c10900aa 0x1dd44574425968e) (w 0x1bd43fb81c10a6f 0x2b9445745bf80aa 0x1d7c2c5858f0b1a 0x154c18285bf058a))) (q (q (w 0x1c042ee86be8b7f 0x186602a86f5081e 0x168438085dd0fbd 0x1092313c0550dea) (w 0x94313817b02fa 0x10344f988ae82f7 0x1774380417d888e 0x5f40bd86fa884b)) (q (w 0x42422385530b7e 0x126428384ce82f7 0x3ac1b280630ba2 0x99441f860901ba) (w 0x1684137802504ae 0x63c0e584ed049e 0x93c137817b0212 0x5f637d80550dea)))))) (q (q (q (q (q (w 0x16dc57283e90e09 0x1d7c2c5858f0b1a 0x14dc0e087f7058a 0x9bc0bd817d060a) (w 0x1bec02a86f5049e 0x141e200870082fb 0x1fa429bc2850791 0x13b419980ed1422)) (q (w 0x12a438085070b42 0x2422076c0550dea 0x1fcc2c383290c62 0x1b9c20783e107ce) (w 0x3b400584db0e12 0x312076c33f0676 0x150c342802502f2 0x1bdc57c87cb04de))) (q (q (w 0x26c1388819081e 0x9602a86f5049e 0x21a43d1857102f5 0x1b64012870909b6) (w 0xcec380850701da 0x9602a86f5067e 0x1d6c29481db0015 0x1a140c283291212)) (q (w 0x23ec40683e70fe6 0x26c2078af90f96 0x76a062c0550dea 0x61419489090a52) (w 0x20341f387f30d0a 0x3b602a8af90f96 0x61602a85710de9 0x171c0768571081d)))) (q (q (q (w 0x1c2426d80550dea 0xcec2838701018a 0x113427840c5867e 0x9406286f281db) (w 0x57c21b8078804b 0xf1426e81ab1382 0x23ec1f0880d0b0e 0x15437a840f0aa6)) (q (w 0x28143bf40c58e02 0x24241c284379662 0x158409d88c909bb 0x1bd42c8844f0356) (w 0xc14039870500aa 0x1372227c5fb0dee 0x96c382844f0c8a 0x15437a85fb0dee))) (q (q (w 0x148421b444f8de6 0x165c18a8491095e 0x96c22783d507ca 0x1bd42fd86f70b8e) (w 0x1bcc382833b00aa 0x14841be444f860a 0xa9437b8b31086e 0x15437a86f304f6)) (q (w 0xdd41ea832e886f 0xf940bf802e865f 0x1e842c5858d0356 0xcbe18287a5065e) (w 0x163c12e81d70355 0x138419784370b26 0xc14379870500aa 0x3141e2833b089e))))) (q (q (q (q (w 0x1c0419f80550dea 0x316012870509e6 0xedc0b7804b091d 0xbc1a6805102fe) (w 0x9ec01c802d0316 0xc542c387cb0e32 0xcfc1f0859507ce 0xab437b402d881e)) (q (w 0x26c1e2802d054a 0x1bd437980c50e12 0x13cc380850700aa 0x1c1445380250e0a) (w 0x9602a86f5004a 0xb6012833f0829 0x41425086af15c9 0x17141ea84630856))) (q (q (w 0x12c53e83048097 0x1afc3f9802d0e02 0xcb402a86f5004a 0x17443b785de805b) (w 0x414476844d0ba6 0x16e451585970942 0x12a402a86f50b42 0xb438486b3082e)) (q (w 0xa025c32d07aa 0x2cfc379400380aa 0x31602a86f5055e 0xb2c37b82b30db2) (w 0x2c380833b0c4a 0xb4384804b0006 0x9435f833f128e 0x12fa001c0550dea)))) (q (q (q (w 0x215a016c0310016 0x1bd406286f70596 0x12e01286bf00aa 0x2cc415988190ded) (w 0x15437a804b0db2 0x3160848b308097 0x16841fa833309b5 0x30c19f833b0e12)) (q (w 0x5be02a86f50e02 0x1afc1f28507079e 0xe0258003004a 0x15437a82cb0c91) (w 0x2cfc2de83ac8097 0x1bd45a885d10bae 0xe3c50041ab80aa 0x1afc0d585d10bae))) (q (q (w 0x106c2e941ab8e0a 0x12ac02f83650b02 0x434053826f10ca 0x13cc0d585210a36) (w 0x1afc2d080030e0a 0x1bd4379824f004a 0x11c35f405f80aa 0x504597410d804a)) (q (w 0x75e15786f68357 0x30c08680e70356 0x141c02a86f50e02 0x17e01286bf00be) (w 0x19dc2e7852106d5 0x1eec5088280821b 0x10c20d5ca750bae 0x10343aa425d858e))))))) (q (q (q (q (q (q (w 0x10fc00186fb04f7 0x10b40dd42818702 0xc8c54986bf07ca 0x6ee1ea82810a02) (w 0x16ec0a480eb0791 0x110c2e985d70db2 0x1bec2838003085a 0x105c1c084a90376)) (q (w 0x2a0437d41bb8502 0xa041ea83f9080e 0x1afc4738700865f 0x1bec08183bf089a) (w 0x10b421c80030db2 0xcbc2e885d70aee 0xe0414081bb0a32 0x40e02a86f50b42))) (q (q (w 0x39c0e582c70c09 0x30c29784d704e6 0x20bc35f8909029e 0x16840818501077e) (w 0x15437a87010646 0x175c2dd83c88377 0x112c36c8a1110f2 0x14044178909070a)) (q (w 0x12a419181bb085a 0x9bc59841bb8206 0xa0624f84c10316 0x1c04197c4ed0891) (w 0xf7434282690c8a 0x145c0908281065a 0x24240a48545093e 0x16f41e4838501d6)))) (q (q (q (w 0x146428587090b6e 0x175c445881b0ba6 0x6ec37d81030952 0x2c645984121885a) (w 0x49c0a780eb00c6 0xc01285050d7e 0x4860dd86fb0242 0x48609083fd0e01)) (q (w 0x48422285291211 0x242424f881d0206 0x40e0908103088a 0xcbc26d41bb877e) (w 0x175c1e487010676 0x222c2dd85bd0e12 0x141c012842d0ba6 0x6ee25481bb0df6))) (q (q (w 0x484206810307cd 0x20640b741038646 0x141c35f83cf018a 0x40c37d80550dea) (w 0x29f4322416f8376 0x1bec00188190e12 0x1bd435f87010206 0xf9419686af00aa)) (q (w 0x6ec090844702de 0x10943af4003818a 0xb2c38485c70aa6 0xc36c8857058a) (w 0x6ec35f81030df6 0xe02a86f50242 0x1bd42a983c50ebd 0x10b401240c580aa))))) (q (q (q (q (w 0x12e025888b0d7e 0x10b4081c2310355 0xbf435f8135004a 0x31416282fb0c92) (w 0x654379804b0e12 0x12e001870509e6 0x1eb407582c70351 0x12c21c814910ba)) (q (w 0x12e02a86f50a0e 0x1c1416482c70355 0x31602a86f50006 0xbec17e81350205) (w 0x3160018705018a 0x154c22688810e11 0xbf40988157090e 0xf1c206842d0b42))) (q (q (w 0x40e02a86f50872 0x4c41808b510e71 0xb1c384855302ae 0x10cc08182cb0592) (w 0x31421684390876 0x1bec02a86f50006 0x12e36c87010096 0x1bec18f840d07bd)) (q (w 0x242404d844500be 0x17242e385cb0e12 0x15437a804b0b1a 0x229c379404b8e02) (w 0x12c0018705056e 0x121a001c0550dea 0x2012025c48f0bd2 0x22bc434405f8aa6)))) (q (q (q (w 0xd42062c0550dea 0x222c3b984ab135e 0x208c28d852104de 0x1bd412785a10b72) (w 0xacc36c410380aa 0x1bec01286bf015a 0x62c21689850646 0x1e8c28c826f1116)) (q (w 0x1bdc08187051046 0x15437a824f0006 0x141c0c287008207 0x15ec32341218df6) (w 0x17bc16288ac82df 0x1bdc2fd80550dea 0x2cf407741858006 0xd241db8039002a))) (q (q (w 0x28540c240ef868e 0xccc07785c3062a 0x151435f870102e2 0x10fc36c8909015a) (w 0x48430c817b088a 0x13b413785a10f46 0x1bd412786fb0a0e 0x40c38485fb00aa)) (q (w 0x1afa077c0030dee 0x3bc012817d11ea 0x1c2400186f70bf6 0x1bec28387a30206) (w 0x1d7a077c0550dea 0x1bdc2fd85b705c2 0x1c2407788cd0006 0x5f436c40ef8206)))))) (q (q (q (q (q (w 0x9435f8271015a 0x1bec28385fb01de 0x1bd412780030dee 0x96081870900aa) (w 0x140413a87c30985 0x62c01280c50646 0x15437a824f04de 0x1560618a9c804b)) (q (w 0x94379800303ad 0x212c13f828a8007 0x3161eb80d8804b 0x1c5a06cc41507cd) (w 0x3be38580298052 0x3ca046c08d0d9d 0xf32078c0f1150a 0x68c13740918122))) (q (q (w 0x1bf42e881510af2 0x40e10e896e81e7 0xfd2027c04f0d81 0x109c2a0409d813a) (w 0x21407341218d22 0xc72021c0430696 0x18741b5417b8e7e 0xac4001405780ae)) (q (w 0x616122800282fb 0x3c20d1c4990e25 0x230c00141a98172 0x166c22d85e28357) (w 0x75e20287168377 0x18b4122c4351665 0x12a13aca131672 0xf2c09886c1081e)))) (q (q (q (w 0xb1416f82fd10c6 0x1c6c27987108097 0xa060af801484ff 0xb7e1e385530909) (w 0xbf418082c90c95 0xe0609a843c865f 0x20c436d805f0e3d 0xe04210864b028a)) (q (w 0x19ec19786650d82 0x28b413a83a70752 0x17e216870d1672 0x148c38d87e30fd5) (w 0x10b420e85d10a32 0x12c1bd875e8703 0x1c3438b82750aa6 0x17442bc85b70e3e))) (q (q (w 0x17c21d85250cde 0x9d4206842d0702 0xdec1a7404b8e1a 0x1464291871b0aa6) (w 0x12c44585d70e3e 0x12e386871704ea 0x15d42bb88b3168d 0x17e19984010b42)) (q (w 0xcbc1a7c08514ad 0x174457e85250842 0x13b4199805f0ba6 0x1c7c2e385530ebe) (w 0x2ce416282cb0592 0x1c4420085a1145a 0x1c3438b82750096 0x1a9c1d2836a8097))))) (q (q (q (q (w 0x28b431083691422 0x241a197c2fb046e 0x2c12025c70d0096 0x84c011438188aa) (w 0x19541c082d700c2 0x15dc21a836b0c3a 0x2ab451685d10bae 0x1862ce83ec8047)) (q (w 0x19627583c700c9 0x82400c83950091 0x6c13b4019840e 0x16f43da84a28093) (w 0x12428742098e06 0x4f450281970672 0x62024c2330602 0x85c0cb81e909f2))) (q (q (w 0x281417d885d0432 0x660248233129e 0x281417d8899051d 0x1261198301027a) (w 0xc3a104ca2d0411 0x85e00980090022 0xf5c1ea83a10b55 0xc3e54089f30b2a)) (q (w 0x6c20d6c1ad0005 0x188a1c0c3410676 0x17fc2b6848b08ca 0x14c40443858a86) (w 0x123c245840f08ca 0xd7c2ab855502c2 0xcec15981b100ba 0x225c21f854306ea)))) (q (q (q (w 0x6c613d843f07aa 0x1c7a1bac3c70bf9 0x11140084395855e 0xd2c00f83468743) (w 0xa061e38280803f 0x243a1a5c59d0f15 0x14c400143a5887e 0x134c0d184cc877f)) (q (w 0xf7c55a87cc8347 0xc8c3e643cd87f2 0x222c28c842d079a 0x184a1e6c5b90ba2) (w 0xf7628d85210b36 0x12bc46286c116d6 0xc24984ef0fda 0x13a21efc6d3116e))) (q (q (w 0x1b04503846f0686 0xf7425686bd0582 0x22dc00184ef0b36 0x24ac1e683df0da6) (w 0x1e321a1c5b90ba2 0x13e43b643cd881a 0x174c21683cd0d92 0x18e440086d30b72)) (q (w 0x149430f86d1059e 0x241c4be885f1046 0xebc36443dd8686 0x2074367833b0c16) (w 0x106c1ee859107ae 0x25f430f866f0832 0x149428c85b90ba6 0xd0c40086d31046)))))))) (q (q (q (q (q (q (w 0xcbc09a845c8687 0xb2c4d08b3905fa 0xd0e2dc83430d86 0xc16a82b50d81) (w 0xd0c0018b650686 0x1c0c22b83008687 0x1ee4be85b900f6 0x166c17c84710bc5)) (q (w 0xae615c800287bb 0xd0c43c86bd00f6 0x95442443438b72 0x6cc0014255836e) (w 0xf7e2cf86ce8367 0xe5a123c2470005 0x1b121cbc00b0a5e 0x21e435e43438686))) (q (q (w 0xfb61128575057a 0x4b220ec2571385 0xccc3674425881a 0xcc41f684250d92) (w 0x168422886d309a6 0x13a1f6c1cb09de 0x174400183930c3e 0x15d416382b50ba6)) (q (w 0x9ac27782250f32 0x20fa027c3ed0d8a 0x20fa1f6c35904ae 0x25c11283590936) (w 0x72c2778a9d04e2 0x13c3608425849e 0xc9c51383c88857 0x2a9450885750932)))) (q (q (q (w 0x1b0412782250f7a 0x13e215804f0952 0x13e02784510da5 0xd644c082130605) (w 0x26fa06fc0df01ba 0x1de2215c9e71286 0x13bc22887c50186 0x1932218c04f0396)) (q (w 0x197411d443780d2 0x214c1a683590c22 0x20e0238083010e 0x37c21b82f910a5) (w 0x72c27781990106 0x25d2041c213017e 0x181c1b4803b06b2 0x20c19a865f0cc6))) (q (q (w 0x72c2158213017e 0x4b43e6403b89de 0x126c198803b07f2 0x89426987990aea) (w 0x13bc2d080bb0f8a 0x13c21884a90396 0x108201dc04f0f12 0x284c2e98a050726)) (q (w 0x1f1408d82c70ba2 0x89424c85750396 0xacc14186da809f 0x8942ba8879039e) (w 0x95c54f85488107 0x168404187a304de 0x12642ba857d0396 0x13bc3cc804f044a))))) (q (q (q (q (w 0x20e2778798809f 0xa9443786d507c5 0x37e4ae8002817f 0x1c44096c33309a5) (w 0x57c0dc41998e2e 0x95e15887408477 0x174c212810b0719 0xec06d8271058e)) (q (w 0x15d412b82f9849e 0x22b411284510236 0x104c1e3865304ca 0x95e027803b0396) (w 0x20c164806105f1 0x1cda030c4ef0396 0x72c09680610562 0x18612b85a109de))) (q (q (w 0x18603088990005 0x95e1e385010ad9 0x9bc3d1819d0839 0x89424d82b1849e) (w 0xec06d81cb0b42 0x187a030c00d00c2 0x174c0f686570726 0x13bc119885f0ba2)) (q (w 0xad615a800285f3 0xabc39e82c705f2 0x46c112857501b6 0xec02787990f8a) (w 0xa17cc4ef0396 0xbe438b42bb8576 0x22f42ea42f980c2 0xf1c2a180650b4e)))) (q (q (q (w 0x104c1ba842d1326 0x89422885750eba 0x72c17c812d054a 0xec0b885a109de) (w 0x1c6a032c04f0a86 0x196030806508a2 0xabc0ccc3d10331 0x72c27785a100ca)) (q (w 0x184006804f0076 0x13bc2d0819880cb 0x34027803b0396 0x13c0de419980c2) (w 0xdec15a404f8332 0x1cdc04182258596 0x168427781cb025a 0x19417c8199009e))) (q (q (w 0x1c6c1128740809f 0x194027808308a2 0xc3a027c06105f2 0x130450a87350a5a) (w 0x186191826f0316 0x93c158818f04dd 0x1af406186e880cb 0x6660eb86c08107)) (q (w 0x2ca112c30d07c5 0x8743fb40b38c66 0x129c46742b18436 0x146454b83cc85f3) (w 0xc8c4458823085a 0x69e12881a686b3 0xdee292815106c9 0x1dc0f682050ba1)))))) (q (q (q (q (q (w 0x1044a94205808e 0x9741648a60871b 0xb0a12ec04f0f6e 0xb0400142c38402) (w 0xafe15f80028583 0xa0dac1b50005 0x14ac00143cd8a66 0x1e100800687a3)) (q (w 0xa20ec5350005 0x7dc001405b80b6 0x1096296800283ef 0xa0fcc1f90005) (w 0x80402e41fb83f6 0x8fe11f800280bb 0xa0f9c1f30005 0x16400141f583ea))) (q (q (w 0x10ae33e800280b3 0xa11ec23d0005 0xf40014431909e 0xbe617c8002807b) (w 0x1e9221bcb7b0005 0x140c00144498402 0x114627d8002889f 0x12238c4ff0005)) (q (w 0x8040ef40058402 0x128e396800283bf 0xa0b6c16d0005 0x28c400144ab8f06) (w 0x6c610081b0895b 0x97a001c0610005 0xf425e40618892 0x2418986c6807b)))) (q (q (q (w 0x7e428b42018022 0x4c10041f9894e 0x2aac4b985ae8403 0x19941a282fd01ce) (w 0x1efc091834b099e 0x20fc23782150816 0x1d2c0ca86070d22 0x9bc3eb82510132)) (q (w 0x124c0d287ed04ee 0x26646884e70f76 0x7ba091c2b30de1 0xbc25d41958032) (w 0x209c23b842e84bf 0xc4e0b887570c46 0x2a52104c4570411 0x4040884345877e))) (q (q (w 0x15bc55183648203 0x102e127889c8223 0x10be05388830221 0x9da224c4050ef9) (w 0x14bc26b4457833e 0x9ec4178a79001a 0xf1c28083230ca6 0x69415c4477881a)) (q (w 0x115c05684d78de2 0x1bc222bc4770f0e 0x112442980ad0572 0x217c22bc4570ec2) (w 0x115e493845689bb 0x1d1422b80ad0245 0x65c0be412389ba 0x152226ec27708af))))) (q (q (q (q (w 0x3cc516815106f6 0x1374057817d01e7 0x185c49844e1814e 0x19d43e48435023e) (w 0x8e458c89cf0672 0x1d1418087b10462 0x48c2248a1309c2 0x28b40a881dc8247)) (q (w 0xb065aa82c082a3 0x112609182b50e3d 0x1d12274c5db0e65 0x1c7c224885f055e) (w 0x29407141238246 0x25243b040e3817a 0x112626f804d0316 0x1372279c11d08c1))) (q (q (w 0x111c37884fb815a 0x140e0a087da89ff 0x2c22483411415 0x1d941a644498a52) (w 0x20bc0c583151292 0x11c24f85290eb6 0x24c171450789f2 0xa7c1f1830b0902)) (q (w 0x17402983bb0e66 0x6dc0d784b900d6 0x111c06d818b0366 0xea029c761088a) (w 0xedc39985690a72 0x130418a834d0bb6 0x127c294813100a6 0x141c22484f9008e)))) (q (q (q (w 0x11dc3b080db1006 0x13fc38f843f0e9e 0x48c28187450a86 0x72c0c584e88077) (w 0xec11589e703de 0x1d8402384f90892 0x1c7c2a184770e9e 0x48c281874509fe)) (q (w 0x14e04283c08077 0x1344399829f1241 0xdc038405d83da 0x188c35981b10ad6) (w 0x122c1c28465077e 0xc54196834d076e 0x123453c83d507ca 0x29f400580310892))) (w 0x150c02384f90efa 0x1d8401d81230262 0xde06d84771006 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,628931574336877928096916750433),(1,69219342074146860957057068),(2,98967120666669),(3,125356406513709),(4,128657491853445),(5,15638241382),(6,1630311),(8,128657491853459),(9,128657491853475),(10,9445732883617782431840),(12,436884901539979273),(14,3579064702804546494484),(15,802216581217981573987859767366),(17,20937734525370024079131586439827267612),(18,292182262275129489041381335062),(20,810717758425063476),(21,8560320693276646097048),(22,125907236061286),(23,108312969625746),(24,15369789542),(25,15772442726),(26,28110772063615235758661640),(27,76775239023578715326439449),(29,9371977435263611437081),(30,70126147164367624667947052),(33,31435318265738588806365201),(34,702631366697082908),(36,4649016391476346994733),(37,864790088193048621),(38,129757741654118),(39,7382818871),(40,109960827576452),(41,1513262256791060513),(42,463918594066391065),(43,32039854976018702858821636),(44,86321394720812),(45,112709405286444),(46,345758956088499920558917000589052987113476),(47,4538362960727824130103),(48,1026921882258137133),(49,217710416633932),(50,4353818941203534888984),(51,1108009767845380251),(52,222654191878160),(55,941364485729673313),(57,17114718310),(59,40134724845593),(60,11678236816),(61,69825498456109),(64,3984965150914137309189),(65,702645108444725271),(69,9076770962402073321622),(70,684616968858689560),(71,35667149065308140458106903),(72,633897239908289924001361887329),(76,4649043432866125881380),(77,69825498636343),(78,35666558697446785790926867),(80,9408668240539829862503),(83,3556974611),(85,396334361341009925),(89,15089562766279528562692),(93,531454995149824019),(95,69218973049189004762882194),(96,8707921674610911125524),(98,116010691838103),(99,15952520982222702030991458998543392790),(100,100617461948569),(101,572013783363862583),(107,292185285143085369019565654038),(108,990901882338869345),(111,8449590678240888119340),(113,3247018787734594723859),(117,436897547534540832),(118,1004359347591594057),(119,819754096751550516),(120,7969894260933339037828),(121,3579073703406194540548),(122,9076870068534930620518),(123,7969822202239789449352),(125,855785096552431718),(126,63475874371180876157657220),(127,100615851286675),(128,8117553768722064367756),(129,4353900032388126728239),(130,120407396147332),(131,5071211535723565385790823821664402),(134,1837535724955205722),(136,26575937633),(144,119687751796449950673780752),(145,139646432706585),(147,53330676260889),(148,75566055071195379099230367),(149,100067437764773),(150,35667370430758768689618982),(151,9076843043636752203878),(157,12215214247),(163,7248584757),(168,1967611628043663492554611235110916),(169,534852968530387177594783252633),(170,29015916919841163728584720),(171,1153042464376094816),(172,9371770247692332023873),(173,125908578541661),(174,106114550341785),(175,95668317397088),(176,106114550341728),(177,55531511652397),(178,9076870068534930358374),(179,88521223381088),(180,88521223315552),(181,106113677893728),(182,1062975421308510252),(183,262474724126444760328699133956),(184,106113677860960),(185,106113677795424),(187,9076870065234650644582),(189,3911160153072286081028),(190,1581100),(193,9076653869361651818659),(194,12953460780),(195,200663959322640),(198,468404601037889571),(200,59380608049187),(201,30240126902307),(202,31435650271093774254186532),(204,98966247776308),(209,19608344260406572399388202315152932880),(210,6778429485),(211,27203635085147181099941906),(212,7969894260933338890263),(213,1044961020786016300),(214,125905155678252),(218,125905155432492),(220,9445723876418326364256),(221,572024228724326431),(222,125907571744864),(223,3247018783885699997704),(227,9076870065234516426854),(231,12885426204),(233,100616522457190),(234,100617059360870),(235,98962019614745),(236,95668720124007),(237,619041354937035028796710084711),(238,119687567288489461315674144),(239,8634058123377103904813),(240,9445723876415305941087),(243,283753167957819400),(249,96218744381484),(250,129204361715756),(251,11476951084),(252,9224444023324233981996),(253,15771983916),(255,5167751197),(256,128657491853464),(257,16577659002),(258,4501473968481571749913),(260,29318849450108710600155169),(261,15638012006),(262,120957151887492),(263,310777513762848792),(266,1648386740300103745),(267,128657491853511),(271,9445732885817342894176),(272,8818075149170713051174),(273,1044943977483362406),(274,972892979105775748),(276,57181383196717),(285,77379369995618930515976288),(286,106114751643692),(287,11879702572),(289,463926292795432998),(290,6510190637),(291,1153052360249057324),(293,4353895523839958990921),(298,8449626709787826757734),(299,9445795941158921568352),(302,311996557122768110961096540176),(303,71335183677961893095686290),(306,30240126844950),(313,56629010030614),(314,53330676473901),(317,125908779868256),(319,1026930678283706420),(320,77379443782593026330927200),(321,12147228700),(322,4021858630813608386630),(324,8117540284311662231647),(326,29140078272537),(327,4648863263041232551952),(328,16577388646),(329,619044376919524678538777739442),(332,43985364631577),(333,1053962173263609884),(334,418863905759305757),(342,69825834000439),(344,61026586763311),(346,1482796),(348,1286188),(349,12953493548),(351,12953296940),(352,12147990629),(353,105565197140013),(358,1130533264413204706),(360,35737819324445),(361,1783461189855322142),(362,69823350874141),(366,12953575568),(367,9408839397669923790944),(370,7121271975399778410649),(378,77380661420849018107584608),(380,8670771446647633502252),(383,128108407095399),(385,16624427273292065200537604),(386,17114783846),(388,30829600855720030204313616),(390,108312768168068),(391,75566940591480358435487945),(392,116009349562500),(393,633902074873522965438906179680),(395,32040260867454665727688722),(397,3911115109379162546180),(399,128657491828933),(400,125909249663177),(402,3800475185030400983044),(403,26575994909),(407,29016618026729151119212568),(410,179226167279687),(411,1062977070777532518),(412,217706389553168),(413,1638599),(414,15235047526),(416,16040943718),(417,105563317854232),(418,1044961022128455724),(421,60480052568134),(423,3837319124235667644433),(424,217710416576588),(425,140200484061280),(426,140203773485158),(427,131407277252710),(428,1044961021121257568),(429,9224444023324234039398),(431,16040452198),(432,218256615178269),(433,9445804952208547586144),(434,26576117836),(436,224853215133712),(437,224307486343244),(439,222658218901580),(440,100617461989529),(441,7248191533),(442,9445723868171183792224),(444,3800466180030908145702),(445,4538389963632011264004),(446,7248551965),(447,486418999882915869),(448,1058473469204021350),(449,9224480051020600803506),(450,584377824357790933357278576736),(454,468399102674280465),(456,4021858630813608386568),(458,139650929770548),(459,9445804948359854268518),(460,1153052361323290800),(461,1153052362061488304),(462,1026939476390772868),(463,15906521293),(464,1053963823470501984),(466,8634071634175985451060),(467,216061149134924),(468,220459195646028),(469,213862125879372),(470,3911142140323983622172),(471,3800452665933491224649),(472,1842001386934575125),(473,125907571605606),(474,589330793883518957353056976998),(477,14161297540),(479,15906676780),(481,14027432032),(482,463926292795433015),(483,14027399264),(484,4021867644610805334060),(485,14026940512),(486,15906480172),(488,15906725932),(489,125908846977120),(492,9224480046622621212819),(494,38387896215218756935622689),(495,10201522200),(500,549494686386561077),(501,31435871735624143372337174),(502,292185283371972728822203351061),(504,171521921191283753743001431220664599232528),(509,1648386740300103719),(511,29140078239749),(517,869294787197820956),(518,14564270176),(519,14563876960),(521,119310501748832),(522,119310434631777),(526,130307497500716),(528,3911115109377417396240),(529,1765480877145907216),(530,130307900350508),(531,1783495275789672464),(532,26295833830209098598187012),(533,11879563308),(535,55531847196697),(536,125907840032812),(539,8744788135112648163372),(543,14832853088),(544,238716071031545872),(546,14832738400),(547,14832345184),(551,125907571097644),(552,125906228920364),(555,12952444965),(558,29017724844893168734535704),(559,12913288357932669026334),(560,12913288357382577635358),(561,140202699612256),(562,122610244640864),(563,140202699120736),(564,122610177523809),(565,139652943790238),(566,141304291393633),(567,468429891416006692),(568,15771418668),(571,1144040212923400288),(572,4648867771588662247440),(574,122610379268192),(575,122610110832736),(577,141302076940384),(578,9445732885817342951520),(579,8191345279406278180960),(580,9445732885817342558304),(581,9445732885816805687392),(582,1053969871523299533),(583,9445723876418527690848),(586,3726688208735562776580),(587,55529028624429),(590,13422633063),(593,9408911431616407543852),(594,1071984266945257574),(597,9445804952206936621100),(598,8744788135111842758700),(601,16019964363487499526471684),(610,9408663735839751299175),(611,33249297426088779861008406),(612,120959433646176),(613,38085074460002242498494494),(618,1071967224515027046),(619,1143983581363085340),(620,9076843043634604195911),(621,140203102093414),(622,12952444948),(623,129757741351014),(624,869248060436684825),(625,855784545454309478),(629,141304358510688),(632,463922444504809545),(633,12913288357382577635351),(635,454903697760428040),(637,106106429087769),(638,1108014714238320742),(648,120411020476512),(650,6778429469),(654,58830852235309),(667,2211045121522121640995979331682348),(671,1648378493627318318),(672,1648386740300103726),(673,17248559200),(677,7711626289117695385670),(679,1062977070777794662),(681,17249067104),(686,60452046828804900686888982),(696,3800466176732373262391),(716,7121298997547969658976),(722,436896994691325960),(729,828762947690086502),(730,74357498213472275128426598),(736,32039854976034646985424905),(754,990910672190349348),(755,3837319124235667931153),(761,1153061708313116862),(762,9445804952206935859262),(763,455617247499204227614418591817),(764,3732416491513481005595168644522022),(768,1031434827733975136),(769,213857293451268),(771,216056316706820),(772,218255339962372),(773,8707894635969509474406),(774,1783461189653897245),(775,1148555356684468320),(776,224852409729028),(778,35738288906269),(779,311987488961464754492037013529),(781,9076843043636886421606),(783,342309308895436829),(785,12953460894),(791,3252501),(792,1108014716520284262),(795,3252503),(797,4021867639112307482661),(799,74356059205296692592320662),(800,14698610784),(805,3320756242576816054302),(809,1031443075883933894),(810,3350847),(812,1783461189653897241),(813,3252549),(819,1254504710997364850701),(820,38387305887873854989656080),(822,1053962173263970376),(823,572009935274352668),(827,7181475932),(833,218256615251993),(835,3911115109376611991556),(836,8523710556),(837,1144003375592931454),(841,100067437764770),(843,16019927483509051410784274),(844,729668911339962396),(846,89070240825430),(847,8449514118697630974054),(848,810737003167514676),(849,1153061708849668198),(850,572010482547138585),(851,224307687669805),(852,15905595421),(853,864780198695960640),(856,819744202422255670),(858,4685950431812427178013),(859,9224480020230516654212),(860,1031443074273157284),(861,108314177724548),(869,3911115112128210075664),(870,9445881521099733450896),(874,1031440325292630162),(880,14765555795),(883,8523620381),(885,302093036734698111710867800108),(887,257520544789345295033002328088),(895,436900846807425041),(903,1026906480504512540),(910,1126015367845797990),(913,14765555891),(915,1053963821054165046),(916,1062975420973605028),(920,9445881521097921052768),(922,16846094532),(929,1031424932129742981),(931,9224389965831564861542),(932,10335994003),(933,218256615301124),(934,1044961022195687605),(936,75566940555442764048277682),(937,109961364119641),(939,7969822202790015131801),(941,1044961022799724708),(947,1058473471150293094),(948,100067236438181),(951,4095668131704727093292),(953,14647264293610085326885),(955,31435871735624144043712529),(960,1648386740300103743),(962,8523595838),(966,1031445275444134089),(967,10201342041),(969,13422567513),(971,55617339782617703767531593),(973,328798509946142745),(975,1941626),(977,3691421716),(979,57181383442477),(980,59380540940333),(981,1126035161941237907),(982,53330676531229),(983,140200082071718),(984,53330676531225),(985,6778429490),(987,56629010030642),(989,876645),(990,3557179437),(991,4353927053985891147849),(992,436900846807285789),(993,1941725),(995,617041529609068566),(997,14765719699),(998,13423018073),(1000,1004372544080232558),(1001,35737349365785),(1002,1787958192144424978),(1006,74355727132375418844414098),(1008,4353922552585622577225),(1010,8412440461270913384512),(1011,97866870866067),(1012,531483586814730313),(1015,15235481796),(1017,14765744344),(1021,30240126828564),(1023,14497120403),(1024,8523653165),(1025,1144024266716463193),(1027,1107991623554752662),(1029,30240126738437),(1030,15235514584),(1032,572024229395619902),(1034,1062977070777671843),(1036,69823350890549),(1037,753715),(1038,129757741859017),(1041,1040492),(1042,59380540940324),(1043,7121298997547969486944),(1044,120960776216709),(1047,129208187396292),(1048,69823350890544),(1049,10805059646),(1053,14765744324),(1054,1031445275444134093),(1055,1254504710997364850692),(1056,1126035161941164215),(1059,57181383393325),(1062,468400752545701893),(1065,396356901530705940),(1066,9076626847213795401767),(1067,35738288889881),(1069,1044961021121560729),(1070,53330676416541),(1071,4362444832),(1072,16846201052),(1073,391847256133091353),(1076,3691421732),(1079,972885284001063076),(1082,135804451750084),(1083,125357748199527),(1084,8188076061),(1086,3247018800378709966856),(1087,4353877509441516658758),(1088,69826907979838),(1091,6174449684),(1093,1040476),(1094,6161744005855139651685),(1096,6174449709),(1097,6174449700),(1100,3691421741),(1104,6789226065828122878088),(1105,1810559),(1106,11073413173),(1107,6778445877),(1110,56629010030645),(1115,6913040429),(1119,38387305910397901178519568),(1120,140202900865207),(1123,1153061708850094270),(1128,974901),(1129,486445941139071012),(1130,8449410519962276364451),(1134,4353823444802960932889),(1142,999920078253867162),(1145,1053962173263577112),(1149,16846127320),(1151,436884899929210900),(1155,4362584109),(1158,1053962173263904832),(1159,1053962173263806516),(1165,1053962173263822902),(1167,101167217917989),(1171,3557138452),(1177,6778749005),(1178,572024230804463647),(1179,35738288857105),(1180,468412297619120133),(1186,396351403905458196),(1187,128658230165701),(1190,100067638698036),(1191,53330676416537),(1192,3247018808627530489881),(1194,35737148039193),(1196,57177826156552),(1197,35737819144217),(1200,3837093923910314024981),(1203,4501537023824492797987),(1204,3837319124235667931161),(1206,1157550457016320096),(1208,396332711805108241),(1209,4362280977),(1214,8523358255),(1215,53330676391961),(1219,4095654622005155168305),(1220,13503584176538450198564),(1223,1076430138118160478),(1230,572024230268117079),(1231,5192881236359516938373645793304584),(1238,129203757678755),(1241,16846094541),(1251,53330676473887),(1253,115462211403929),(1254,14765719731),(1256,436884902143983641),(1268,436897546729070621),(1269,69826908110910),(1270,436900846807261209),(1273,125908847100105),(1275,486445941139087396),(1277,609123930057148853117605052562),(1278,218256615178265),(1279,29139474292761),(1282,6510092305),(1288,745501),(1289,794715),(1290,16577659076),(1292,15302459497),(1293,3247018800379179769864),(1295,3800421132487614578713),(1296,14497235066),(1299,8187912221),(1300,128657491853398),(1301,16846201029),(1302,876589),(1303,553990587083579417),(1310,1787984580960362514),(1311,468429891147571236),(1312,3557007379),(1313,6778806325),(1314,4353900032388126613551),(1316,119687235224578136406892576),(1319,7248191524),(1321,53329870954521),(1327,8227927965295285297234),(1328,4649079464410648657936),(1330,35738288889873),(1331,436897547735506969),(1337,3984965149814424313933),(1338,4362313745),(1341,3837377684774920298501),(1342,463918595274367001),(1343,4021804581567745728538),(1344,125908578615497),(1345,7379400247656378327068),(1349,434211),(1352,125909316739225),(1358,56628540252182),(1359,218256615186450),(1361,6778789965),(1362,26642653213),(1364,129208187396260),(1365,396351403905458184),(1367,436897544044462097),(1369,1941631),(1371,125908846796933),(1372,30829600855720030204215300),(1373,31435502800738821360656454),(1374,4685936913317500477490),(1377,391847256133115929),(1378,69825498636350),(1379,35738289102901),(1381,1053968221651796179),(1382,69825834000446),(1385,12818325552),(1390,130307497607301),(1392,69823350890541),(1393,138004079018200),(1396,1053967671761666148),(1397,35667149065323534627414051),(1401,314473646569893875051563532364),(1403,53330676391965),(1404,125908847100037),(1406,4353850486194484994118),(1411,4353827965996116385811),(1417,35667149065308140994945062),(1418,14646958018044333588503),(1419,16577691864),(1420,26642653209),(1422,1108009767845642418),(1423,129757741654169),(1429,8449410519962142138407),(1431,12147064860),(1432,3490021404),(1436,35737819275309),(1439,30240126771225),(1440,1126035162478043340),(1441,468429890140897288),(1442,9076667383459068944550),(1443,463924643527991334),(1449,6980149293),(1450,827437),(1452,12818325549),(1464,9445804950007443751057),(1470,1474679)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2471332 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x63c25982c7158d 0xadc38f88691016 0x4e40a086f10e8a 0x48c01b87450296) (w 0x7b41198058806f 0x251c0e080790202 0xd7c34583bb01fa 0x3d41118631025e)) (q (w 0xccc00580310522 0x11dc3b084f90efa 0xc541a48331065a 0x16623b876109f2) (w 0x131a035c1ad01bd 0x8641848a610852 0x241c51681ed109a 0x11c0bc806b0466))) (q (q (w 0x62c3cd407189f2 0x1a2c56e84c102da 0x16441ea83d700e2 0x11c02c877d07ca) (w 0x52c09c81410de2 0x1d8401d81230262 0x1ccc06d84771006 0x45c1f94037806e)) (q (w 0x65c06e857f018e 0x1c7c15f84dd0f7a 0x1df42cf8109057a 0x36c40180370e8a) (w 0xee09184770ec2 0x8b419c8aa50729 0x2940df40598e8a 0x164426805c80e3)))) (q (q (q (w 0x1c409f81330576 0x13e43be803b0de2 0x11c09180370e8a 0x36c23b88030ec2) (w 0x17427d871e80bb 0xdc3a2803b0de2 0x135c160871e806f 0xee3c381410de2)) (q (w 0xdc01d82b30e89 0x16427b405d8246 0x1d8402387450576 0x1bc4099813f02ae) (w 0x150c3c3813100ba 0x48c01b803b0e8a 0x13d442382ba80b3 0xdc01d87450f0e))) (q (q (w 0x16602c842d0246 0x67c4fb852302f9 0xec3a280590e3e 0x48c01b878709ea) (w 0xee50984e0806f 0x1c7c0a182bd0de1 0x48c0a787450076 0x294c3864037806e)) (q (w 0x1bc2b3403b839e 0x16ec31d826e80b3 0x1762e9881b0bae 0x1943c0850d168d) (w 0x13c0e588ad0d22 0xdd2032c59d153e 0x474265406f8a86 0x13c3c087b6810b))))) (q (q (q (q (w 0xbd2052c68f0127 0xa8445040c78b62 0x1bc402286e881bf 0x82430740fd860a) (w 0x20c459c86f10b8e 0x241c162885f0466 0x96c48f81e88203 0x1a642e583d8823b)) (q (w 0xc8412a85290536 0x1bb43718031009a 0x74c08e84f509f2 0x1b7414882950382) (w 0x8cc48382c50202 0x47615a86df04b6 0x1bb207ec0fd0db9 0x208c400851909be))) (q (q (w 0x9e44bf83530de2 0x1b7415086bd058a 0x47436f89070202 0x1a5429f85de8203) (w 0xb3c33480690832 0x16e42cd897d1116 0x40608082b480d3 0x1c3c08ec3bf09bd)) (q (w 0x74c36e88690247 0x99c19e81f70312 0x199a097c1010db6 0x7c4155820701b6) (w 0x1b740e9818901f6 0x241c44c8253058a 0x65c49387bd0466 0x99c19e8179025e)))) (q (q (q (w 0x3ee36f81010db6 0xa440ef85cb020d 0xb1436e848d09c6 0x241c44c800b0ece) (w 0x99c19e800f000e 0x60436f81010db6 0xaac3ee400781f6 0x29ec148883f01b6)) (q (w 0x11bc52182530dba 0x9bc434827709ea 0x5fc00381ad0dda 0x5e400780fb0316) (w 0x1e08086db04ce 0x6c12980e1107d 0x249c3de885f03de 0x48c36d400f832e))) (q (q (w 0x3f200dc18b0202 0x5b41dd40fb8522 0x10b443085190b2e 0x9342bc881b0ba2) (w 0x3ec003803104de 0x3f608086db0036 0x1d2c1d181110785 0xa6c00b832b00b6)) (q (w 0x206c21683d50776 0x5e2bc85d10a32 0xf9418a84f5147d 0x206c2168471002e) (w 0x1b6c00d800704de 0x5e07e86ed0202 0x2c26f83d704bd 0x146401888610b2e)))))) (q (q (q (q (q (w 0x206c2e886ed085a 0x15e412680fb034a 0x1c0cb86db04de 0x1e08086db002e) (w 0xcba00bca8b001d 0x6e11782d30d06 0x16e0aa86830671 0xc0400e80af02a1)) (q (w 0x29c0a7840905fa 0x3f6277800681f7 0x1b7c00bc233002d 0x92c37140fd81fa) (w 0x167437481bd0203 0x19bc20c841b020f 0x3f436d80071116 0xeb41c48aba8247))) (q (q (w 0x2141fa412f95fa 0x16f42928107010b 0x4bc2e985d70aee 0x1b8c54184ed0802) (w 0x28b42ce86e9037a 0x3f436d80070246 0x37c0648000820f 0x2d44a24001898a)) (q (w 0x182430183390c56 0x10241c689d1109a 0xe404a80010d7a 0x7bc34c81c9038a) (w 0x62c0d781b703d2 0x3f436d81070b3a 0x1b7c119800709de 0xdc44bf86bc8003)))) (q (q (q (w 0x1b6c36f81070002 0x28b4530400181fa 0xbec4e382cb058e 0x1c119804f140a) (w 0x436e86df020e 0x1e8c0e583ec8003 0xfb44b983028073 0x2a74163818f033a)) (q (w 0x1e8c43481cb158e 0x117205ac4ef0b3a 0x1e1449a83dd0882 0xbec17e85b91116) (w 0x37e09c84408193 0x3f619c8b1507e1 0x3f408981170ab9 0x1ba454184010fd2))) (q (q (w 0x37c35e8b1f0dc6 0x8c411c83bf0192 0x42ce82fd05f6 0x1b7c00380b509de) (w 0x47c08d855c8193 0x3f637186e90802 0x16e44458afd0dd5 0x2a0c20080fd051e)) (q (w 0x167458f86e30dd2 0x1eba07ec3bf0952 0x2c6421386f10142 0x1b7c00386bd0556) (w 0x4b437440a184d6 0x3f4371821d0432 0x13bc2ce80a1163e 0x1b7c00380b50dba))))) (q (q (q (q (w 0x28600083bf0192 0x1ba45418401069d 0xc0435e8b1f0dc6 0xefc050823912e6) (w 0x1b7c00384ef0002 0x2a0c20083f48143 0x1b6a05ac59d0dc6 0x600080a1056a)) (q (w 0x17843c284190edd 0x9da050c8230b72 0x1ba2064c0010e1e 0x1604136846f09e2) (w 0x16f42e984190836 0x1c24984e70b3a 0x3f606480010dda 0x1eec29083ad00b9))) (q (q (w 0x1b6c07e80010dda 0x175c1c783ac820f 0x139c07e8107095e 0x1b6c3dd80070926) (w 0x1ba207ec0010dda 0x15dc04b833f016a 0x12bc2e88a3d0636 0x124c27384b10102)) (q (w 0x1bb43dd80c9000e 0x1dcc23740818002 0x139c04085cd07d2 0x2a8c5098111000e) (w 0x1eca040c0010dda 0x1b6c07e80811036 0x1ba2040c0010dda 0x154c2ce81570202)))) (q (q (q (w 0x20615a8080812f 0x20400085230dd9 0x1bb43d48006816b 0x605a80810002) (w 0x272a003c15b1121 0x1d0c43781af0776 0xa8c20880070db6 0x1b52003c3230002)) (q (w 0xbdc141408187ae 0x3ca064c001016b 0x1b6c07ec0a707fe 0x284c00386bd0192) (w 0x10443ff80be800f 0x86416b40bf8646 0xa2c1f98655023e 0x206c2bb86a710c6))) (q (q (w 0x13a080c5d30bae 0x146402682730f02 0x17440118a2e820f 0x10d41b78695020e) (w 0x2fc35e80830202 0x1b7402288990db6 0x28b400082f7000e 0x15c426d40079426)) (q (w 0x1efa011c0450de2 0xde2022c1a310fe 0x15042f9821b089a 0x7c1de80450a72) (w 0x17ec26d84ed1506 0x12a400086f105ce 0x288200fc33b0dc6 0xebc15183cf082a))))))) (q (q (q (q (q (q (w 0x16e42298af30bee 0x1a5401186dd003e 0x14941a8836f0cb6 0x1b8c5168a130002) (w 0x1efa00fc0070676 0x1a5426d8b4707f6 0x1bc42ba843506de 0x7c41185d10bae)) (q (w 0x284c00386e30676 0x1ba2003c6e9145a 0x2003c00707fa 0x1ba2003c00702fa) (w 0xb841a9401f8b3e 0x8e00f80070002 0x2c2a78767128d 0x3240be866f082e))) (q (q (w 0x8c37888230a32 0x8e00f80070002 0x13c4371850106b1 0x5f433784190836) (w 0x1c000888b0dd2 0x1b8a022c023003e 0x25c278830704ae 0x10b41d684190836)) (q (w 0x1494448800109d6 0x28b436d80230a32 0x1c02286f10dd2 0x5f436d8373003e) (w 0x417b82830002 0x7e222848a800f 0x40d282af0db5 0x40be80070dda)))) (q (q (q (w 0x1e400817c8003 0xad2011c0370dad 0x5ac000404596aa 0x14403680c48107) (w 0x1b65a982b480a3 0x97204bc2b70001 0x7fc30f40bf8b42 0xabc3a282b51672)) (q (w 0x56401140c5812e 0xabc3a280c50e66 0x32621d8a7e818b 0x1c740d68b2b099d) (w 0x1a2c56584f903ee 0x2be457187cb0ec2 0x1c7c468840f08ee 0x98401b86d7018a))) (q (q (w 0x1dbc28285090203 0x1741a8842d0872 0x217c17e81190192 0x14543c3860d0672) (w 0x29d455283271422 0x40202ec0c50e3e 0xd44493857d0a0a 0x10b421d810b053a)) (q (w 0x326062871f154a 0x15d408e84ef0205 0x224c2e9818b032e 0xbec180821d0192) (w 0x234402e823110ba 0x1c7c50885150f0e 0x115c449405d818a 0x1d14062871f0193))))) (q (q (q (q (w 0x103c189410180ba 0xa8c08084390a86 0xdc36b805d0e8a 0xacc00040378e66) (w 0x40601b874500bb 0x146427c8b1f0ec1 0x9443c385d1001e 0x8cc3de81a50af2)) (q (w 0x31438f8101006e 0x40615c8000801f 0x67c27a820f147d 0x7440f988d4820f) (w 0xdc00781008223 0x2b4000400f8046 0x44e2238000806f 0x47401c8a4100c9))) (q (q (w 0x226406d88d109f2 0x93c137818f0316 0x1c7c00788a70f0e 0x2a440014039818a) (w 0x93c01c87610822 0x3c45387871132 0x992001c0c50e3e 0x63c0e187fb12c2)) (q (w 0xe0018022801f 0xf82011c2bf0001 0x59c00040398776 0x316398800280cb) (w 0xbf442b8135065d 0x188c41341179672 0xc8c13d806a8247 0x4b6167864a80d7)))) (q (q (q (w 0xc0450881ff0c95 0x216a08bc1170592 0x35a040ca810102 0x23444a640d78666) (w 0x12e025870a8267 0x4fe18684470991 0x1c6a0a8c40f0475 0x119409441598f52)) (q (w 0xf2c0b4848e8253 0x59e0fa851682b7 0x16441eb816d0d39 0x2baa035c78d00d6) (w 0x111441e41698936 0x5e606d87cc82d7 0xc841ea882f1451 0x110c00041818646))) (q (q (w 0x63e2dc899c8313 0x6761ea82611639 0x20d1c07b165d 0x13520d8c2b905aa) (w 0x16e407f813f131e 0x4223840d1052 0x149428f806881ff 0x1dbc4114069959a)) (q (w 0x1b9c0e7413f9426 0x6f637380b48367 0x1720dfc79f09bd 0x4ec28b41c38dce) (w 0x4ac02c87688277 0x160c094859880b3 0x28a094c5b50552 0x1aec30580d500ce)))))) (q (q (q (q (q (w 0x103c19d81290522 0x157c03c84650912 0xf5421f83850796 0xd7c1a08161128e) (w 0x153c19683370062 0x10940b640a38a86 0x4a6006835c81ab 0x7461ea840f0a21)) (q (w 0x1c6a048c0910ac5 0x108c2f041f19132 0x7ce1d38235130e 0x1d0444c82af0e35) (w 0x7b20fac00315c2 0x13bc03eca6100fa 0x17641a9804f0396 0x2ce451682c50592))) (q (q (w 0x7d4119885f05f6 0x25cc25941f584ea 0x2bc4be8785059e 0x11c410041f784ee) (w 0x1cc25185690786 0x7dc00180990aa6 0x2b41d684170832 0x1464290819f04ee)) (q (w 0x15e4128881b0ba2 0x1ecc3dd81a501b6 0x16440b54099885e 0x194c4178217091a) (w 0x103419183c70a02 0x217c15c416b84f6 0x1b820fbc0ad0002 0x113423183f3128e)))) (q (q (q (w 0x154c2d888c70be2 0x109c16380030e4a 0x1d64430868300b6 0x4223816b11a2) (w 0x37409c814b015a 0x13b400b41ff858a 0x36c0b587cd03fe 0x6c17d4017815a)) (q (w 0x208a00bc139002e 0x5c26d800300d2 0x7dc0a5816b0676 0x27f42138acc802f) (w 0x47426d818b0006 0xd9c1b685268037 0x1d64276839080d3 0xe4c2e9857707e6))) (q (q (w 0xd9421e85d283ff 0x19e4034845f03fe 0xd32034c68d0d02 0xe241f9875909da) (w 0x16f41b2845f071e 0x1a42e885d70aee 0x264340865912fa 0x4e446880db0f9a)) (q (w 0x37400b801b1632 0xcec0fb814b01c2 0x259a00bc0ad02d6 0x1a342e986090836) (w 0x6e1e485270b7a 0xd6a034c5530005 0x109c17e40dd83f6 0x25f44b98b190cb2))))) (q (q (q (q (w 0x215c09c805a81c3 0x166c2e982fd0142 0xb3c220405b8b72 0x2a8c02b405b80b6) (w 0x43c0108a110f76 0x65c0ca402191fe 0x28611986ee80af 0x1a1a087c3770919)) (q (w 0xb7a054c0b10152 0x1de20cac43f08c6 0x109410041f7880a 0x6540fb81ff883a) (w 0x65604c83f902f2 0x7de20280990ef1 0x410080ad0181 0x1ac13d8447088a))) (q (q (w 0x10141fc819503ee 0x384001406b82f2 0x9ac17b82c28183 0x79407441958212) (w 0x294c035830104ee 0x6540a080ad01b6 0x3a6080806b8182 0x31c0ad85b10d99)) (q (w 0xc4b6872f0b8e 0x52c32c84271672 0x434184470602 0x8cc17d80e900d6) (w 0x4bc2e940c781d2 0x21dc3df83330aea 0xb14561872e82b7 0x56c18283530d46)))) (q (q (q (w 0x1d740358553042a 0x1a445168779081a 0x31c1fc80e90d06 0x482063c5d911a2) (w 0xc0417e85df046e 0x222c33786590832 0x31c001897d0b72 0x3a40358683145a)) (q (w 0x26407480fb11a2 0x10240b5817880d7 0xdc443409980d6 0x1aa01bc42d088e) (w 0x302063c03707a6 0x118c00140c19182 0x70411081d281d3 0xeec0fe89ad0a2e))) (q (q (w 0xca4196866d09ca 0xf9c1f087f3097a 0xdc0358ae3101a 0x1c9413b818b0afa) (w 0x174428c80c70f46 0x3ee46882710af2 0x4862c883db0981 0x4143a48a5f11d9)) (q (w 0x16142508751061a 0x21841f280c1065a 0x1c942bf824d006e 0x48406387590f46) (w 0x15e42e8851901f6 0x26413b818b04e2 0x1ac00b806b11a2 0x1ac00b8853006f)))))))) (q (q (q (q (q (q (q (w 0x52c06f40c18132 0x13b42be8a450182 0x15e413b818b037e 0x2344035801704e2) (w 0x16c14740c1806e 0xbec0a581390206 0x6fc27680c10602 0x1e8c2bc857d0316)) (q (w 0xdc00b827104ee 0x5e468806b0952 0x84c22081e51555 0x5c04c894f0f62) (w 0xde00b894f0472 0x78c16c85a50669 0x1bac26780e10c2e 0x15f432888690426))) (q (q (w 0x29242bc85d10ede 0x3cc3d8894f13fa 0x198c03584a91426 0xdc13782510762) (w 0x5c0a7801d015e 0x16e4688099014e 0x6b4060c4150071 0x16c227811d036a)) (q (w 0xdc4fe8a49085a 0x3cc4a787b101b6 0x53c509801d015e 0x1ac00b8099014e) (w 0x292421680c0806f 0x62c0da81ad13fa 0x1ec406d844f023a 0x7405780f3129e)))) (q (q (q (w 0x264053814f1426 0xdc277806b002e 0x36c0ff816c802f 0x10140618024803b) (w 0x11f423f83e0804b 0x10fc00440378b0e 0x163447d839d1366 0x1ae15182e480b7)) (q (w 0x44204cc49f01a9 0x104404040a7835a 0x2be2e480dc8103 0x23a060c5cb0f55) (w 0x6b401e408f8ae6 0x31e2098280807b 0x1efa06ac031072d 0x2c3b340dd8b52))) (q (q (w 0x3862cf87e081bf 0x60206bc5a901ad 0x129c0ed40fb8b22 0x4462cd85de820b) (w 0x17da012c5ad0049 0x5c05041218802 0x4e620085f88143 0xa0a5c5c70005)) (q (w 0x170c001415b8b62 0x6d62e280028303 0xa0edc3050005 0xbb400141e38bf6) (w 0x7de2f5800283cb 0xa039c0730005 0x153400141fd8a8a 0x8261738002840f))))) (q (q (q (q (w 0xa107c2e10005 0xba4001421385e6 0x86e1758002842b 0xa110c2f10005) (w 0xd54001422385de 0x8be2758002845b 0xa11ac4670005 0x17bc00142378be6)) (q (w 0x8ee2f880028473 0x11aa001c5ed0005 0x1764236424b8bb2 0x6225800084ab) (w 0x1ca084c10902e9 0x124c06e417585fe 0x15b212bc53900e6 0x103423f856902ea))) (q (q (w 0x976103823882eb 0x5da12fc3d10955 0x21f20bbc033045a 0x44c1f342658806) (w 0x9e60f2823884db 0xd22140c1890fe5 0x242141c3330806 0x312048c00b103a)) (q (w 0xdf40e7428b9046 0x14bc294890d0516 0xa2e28c81470e82 0x27da14dc8230369) (w 0x14bc0cb874109ea 0x146414d890d079a 0x73a145c28b0a26 0xf8214dc5b710f2)))) (q (q (q (w 0xb3214ec40f0226 0xa7428a87410016 0xa2c14d858d0b16 0xace28a87408537) (w 0x1e4486822709f9 0xf1c1e583c30676 0x2443738072844f 0x246018800b021e)) (q (w 0x31411a82270ac5 0x76c03980030472 0x6b43e586aa844f 0x28b4207816d023a) (w 0x174c216843b06a2 0x16e40188aa51422 0x2c0488227056f 0xa6c0e785150e82))) (q (q (w 0x37c48640918516 0x2c135810f03a2 0xadc3a042278062 0x41c3a0428b8a2a) (w 0x1a406d828b044e 0x1a42dc879f0122 0x1aa40e741078122 0xcec07a4227820e)) (q (w 0x2c018804d0517 0x76c03982270566 0x24408381cf04aa 0x1b1452981ce8123) (w 0x101439e41078122 0x44c4f942278d8a 0x103413d8437051a 0x51c3a081070d8a)))))) (q (q (q (q (q (w 0x186a083c0910a32 0x1c840e082910016 0x1b140cb889900ee 0x95639b80310122) (w 0x14640a38741077e 0x3043a84107820e 0xa4435583bb1456 0x1c8412685b30982)) (q (w 0x1e8c13880b90316 0x30601880e504ee 0x5b406080ad0201 0x1cdc02382550062) (w 0xaac0838227009a 0x30604886c504d6 0x1dc53d82111571 0x2a2c2be82531686))) (q (q (w 0x1b141378047114e 0x1d040cf84f50122 0x13d40cf846f0182 0xd8a048c0c10e82) (w 0x82c5b840c18416 0x41e10b80f481cb 0x76c2c581b50302 0x56c104823a828f)) (q (w 0x85e01887468423 0x2ba2113c15b0005 0x89a12ac1b50302 0x76c083422780d2) (w 0x41e0348147018a 0x85610d821500f1 0x89213dc40f0d71 0x2400980110622)))) (q (q (q (w 0x209a004c43f081e 0x56c13c4225854a 0x21604284f084f3 0x15541e58215046d) (w 0xa6e0348171002a 0xace0da81810cd9 0x8e215bc43f0cd9 0x1d02109c15b0426)) (q (w 0x159a0fac72f03ea 0xae63e185650906 0xaf6151806b0245 0x15a420f824b03ed) (w 0x8e20fbc7c3002a 0xc2a125c07303c6 0x71a124c24903c6 0x76c11681810276))) (q (q (w 0x1cf400b87168277 0x9fc1148b30857f 0x1c8c38d840d062a 0x1ec40898ab707c2) (w 0xb0600b859510ae 0x1bfc03f8a1b08c1 0x2a8c1d384210cfe 0x62455b407f8f76)) (q (w 0x253c03f871b003a 0x164c0a781271426 0x75c4ad82f70096 0x98438582c70596) (w 0x1ca03fc0170582 0x8e40ebc539009e 0xb142c7858900d2 0x98438582cb00fe))))) (q (q (q (q (w 0x1a8203fc0170582 0x5c03f826904ce 0x5a40f5407f84b6 0x33c3048333038a) (w 0x8540a3824a819f 0x8e20b4c1db00e6 0x520f5c20902b6 0x121a00ac1710a86)) (q (w 0x5438688a31066 0x1c441e385e3089a 0x20442ce83f90802 0x1484539810c84cf) (w 0x116c22c88bf06d2 0x121c03286c0821b 0x10344518a65126e 0x20c071868684d3))) (q (q (w 0x6841c786c10262 0x12bc344806f0916 0x14643e18191104a 0x1c342a181850ad2) (w 0x124c27783c704d2 0x14ec29c871b116e 0x16020d0c59d13d6 0xc6418b816f013a)) (q (w 0xccc12185e7038a 0x116408681a10e22 0x178c29d853d089a 0x2044277859d13d6) (w 0x66204ec71b0926 0x27604e810d84ce 0x1dda0b7c16b0e21 0x122c45f8711076e)))) (q (q (q (w 0x208c216839300de 0x13bc0b885431116 0xccc375406f889a 0x13bc48385e308b2) (w 0x1bc386816f0b3a 0x27ac2f1853b0a7a 0x274254859d158a 0x2f4067406f821a)) (q (w 0x21c02186351272 0xe1c45f83a706a2 0xccc14c80470506 0x14f422c816b0e22) (w 0x2b144f585e30a76 0x13bc2ce81bb0196 0x1bc360810d013a 0x150c451848880df))) (q (q (w 0x122c1e582dc813b 0x166c1628881089a 0x3540a38238817b 0x9fc276807303b6) (w 0xfda065c71109ca 0x33e38586c10186 0x103c247854b10e9 0x76c19980cf02e2)) (q (w 0x2df4226823903d6 0x33e11b87170802 0x243c1e1839f0ad1 0x3a4067858d0302) (w 0x43611b82350c46 0x5be1e883cd121d 0x82c2b4851902b2 0x434388816b078e))))))) (q (q (q (q (q (q (w 0x8dc11a862301d2 0x1c440c080ce821b 0x15ac1cd83c7121e 0x3a411a8623021a) (w 0x37438b40cf846e 0x1c29c81690926 0x1c442ad83cb0e36 0x21c49c4007878e)) (q (w 0xa0c1c3817b0842 0x126410c80470532 0xd2c26684d313d6 0xccc088845b08b2) (w 0x1c442dc859b09da 0x15540518006810f 0x5841d2848b0ab6 0x1b04043835f0682))) (q (q (w 0x14e42a1840d081e 0xe9424440078e2e 0x150c1af834102c2 0xe9410f8086821b) (w 0x5840b885470d82 0x150c003810d013a 0x166c3e887170a72 0x122003c5390b72)) (q (w 0x241c119801903ce 0x2ba412380788033 0x31410982350093 0x1a414884710006) (w 0x15a411f8150813b 0x174c1e183cd085a 0x1a404e85b704aa 0x2760d880170da6)))) (q (q (q (w 0x31411082230091 0x1a40a584710472 0x27439782ad03b6 0x27642f82b48093) (w 0xa5a086c0970292 0x9e2088c15b03ca 0xb142fa415983fa 0x686001823908fa)) (q (w 0x7f40d0815b03e9 0xad43e182f712da 0x111412a843f15d2 0x686216888b021a) (w 0x103c0178b170305 0x1b9c1b882a10992 0x25c150806116b2 0xad417b81f50342))) (q (q (w 0x6c43e986d28363 0x6c615a80970466 0x103a0ddc0d10221 0x2b4c0c141e790ba) (w 0x1840f383e7005e 0x7d40ad82a106e2 0xad404b82f70466 0x272030c1b10342)) (q (w 0x25c03086d30282 0xe6c1e5816880c3 0x237204ec0730ad6 0xabc3a041838b42) (w 0x1f0c2b4406180c2 0x8d409141a18916 0x123a0d8c1e3046e 0x3a410841e783ee))))) (q (q (q (q (w 0x7de107823a83eb 0x2ba210cc20f0471 0x4fc2e9421f81d2 0x8e209fc5b9031e) (w 0x1840f8418f842a 0x2720f8c72f0202 0x2264397409d845e 0x1d02110c0610e36)) (q (w 0x8fe030871b1032 0x6e4074815915d1 0x103c47d896d0912 0x5c36980650226) (w 0x7c4030871b0e82 0x1c6c0cb801900ba 0x1d020acc10100c2 0x35a0acc15900ba))) (q (q (w 0x44414a80b90382 0x35e0ad826103ca 0x13bc1e3828901fd 0x19420780a11432) (w 0x1d0400b81130da6 0x18438d810111a2 0x3fe02e815903e2 0x564080807b0e81)) (q (w 0x1cba07fc05d01fe 0x3fc030871b05a2 0x1cc02441118e82 0x14da024c0610e36) (w 0x1de420080e10666 0x2a941938a110092 0x1c6c07f875d1432 0xc7c0a9415980c2)))) (q (q (q (w 0x81c0fe823501d2 0x52c0f282790476 0x54e1e3841302b6 0x5c3698049001a) (w 0x564030871b12da 0x31e11a80c68093 0xc04493810b1125 0x654024410b8466)) (q (w 0x18438d87410222 0x11f4001404981fe 0xe643e182550ad2 0xf2c12a818e8223) (w 0x8bc088848f0372 0x15ac01b829a8223 0x4440ed82ff0aca 0x1f9420781d7030a))) (q (q (w 0x1cbc024822f05ee 0x3fc59f86d30f7a 0x1cbc030871b049e 0xf3410f84848223) (w 0x6142b487c307a2 0x75c1e38899045e 0x1c6c3978111081a 0x122088c04900c2)) (q (w 0x34c403415982fa 0x1b4a0c7c2a30246 0x5640c78195851a 0x124088815b0412) (w 0x12607f80610e36 0x124397817d047d 0x5f43a041118442 0x1c6c07f804905aa)))))) (q (q (q (q (q (w 0xb6c091415980c2 0xa8c3f2840f0eae 0x12416a87410222 0x654030871b01fe) (w 0x3fc030871b02b2 0xd443ea83608093 0x16ec1dc80a88223 0x284c545888708f6)) (q (w 0x10e43ae840710f2 0x1c6c02480ff0292 0xe2c365415980c2 0x284c2e9847b0b76) (w 0x10e41be83fd140a 0xcfc3bc81958292 0x3fc024874102b2 0x4de09b846082b3))) (q (q (w 0x124064c4390191 0x564030871b01fe 0x3941cd81688093 0x175a030c1e30416) (w 0xee413780f30036 0x11ec2bc85bb0162 0x284c52085d3110e 0x52421c88d1080e)) (q (w 0x52c111825c8037 0x3fe0fe821281cb 0x5da0acc14b04f1 0x39403c416983b6) (w 0x12241e58235006e 0x40201bc069091e 0x79a0bbc04916aa 0x57c11a847d0856)))) (q (q (q (w 0x56c07f82270472 0x6040fe88a70e42 0x11140b1840f121a 0x1a4386842d087e) (w 0x3fc0cf85e481ff 0x1b1207fc40f0e1a 0x67c04880ff13fe 0x1d406340ff8e1a)) (q (w 0xf14019813a818f 0x1c8439e87370676 0x30445b825e8067 0x7f401983c7018e) (w 0x243e181fd02b2 0xad2019c049088a 0x132418a84f50452 0x5dc07f80330092))) (q (q (w 0x97a019c0690092 0x3060fe823508fa 0x5dc02482b501fd 0x97c1238200818f) (w 0x13d442380c681ff 0x64418b413b8092 0x148c28e8071096a 0x1cdc06380470336)) (q (w 0x1cf4202813b0866 0x13d401986c502ee 0xf341d140c78092 0x3fc0fe8201063e) (w 0x49408480e90112 0x1212044c157078e 0x12543d38089081a 0x55c09880e30156))))) (q (q (q (q (w 0x10ec21980c7078e 0x1cf409d8405085a 0x5dc01986c509ea 0x22019c0690092) (w 0x13c0ed4009888a 0xb14163823914c2 0x29d418082fb026a 0x243c22281508113)) (q (w 0x76c062847101ca 0xb2417e40c58296 0x13c53080c7826a 0x52c0448231018a) (w 0x29d45a981d7114e 0x1c2a044c4f50f76 0x95c51440e38a2a 0xdc222843f056e))) (q (q (w 0x340a981fd0092 0x564072807302be 0x103c04480e302b6 0xcc0bb80690092) (w 0x22621d8932806f 0xde0248045006d 0x1b0421082c710ad 0x29d44538a110f76)) (q (w 0x1ca063c0c70112 0x56414a8539111a 0x38c0ad81e504c2 0xaac063806916fa) (w 0x5dc27a806d09ea 0xce01980370092 0x7da01bca110151 0x100c01a406d8296)))) (q (q (q (w 0x23ea01ac0c304ca 0x31e20781810012 0x38e104815b031d 0x97c0d080e9121d) (w 0x3960eb83cb048e 0x39207fc3cb03cd 0x85411e8173114e 0xe92072c22f0436)) (q (w 0x33c11b84450182 0x394453822f03ae 0x306024803309ea 0x8bc10d80ff0429) (w 0x11140dc40e582e2 0xcc15d80c081ff 0x60411682388183 0x103c072410983b6))) (q (q (w 0x4ee1078032824b 0x39610d862301c9 0x33c3e1847d0ad1 0x6c411a82a50c46) (w 0x8bc24b81d7046e 0x54602484f50066 0x5d20a9c8b70091 0x23cc2c6805b073e)) (q (w 0x76c084824b00c2 0x8d431180e902a6 0x75c019822f046e 0x16e060813b02a2) (w 0xca060c1fd0e4d 0x98c31f413b82fa 0x1ae069806b03b2 0x34e019840f01c9))))))))) (q (q (q (q (q (q (q (q (w 0x6c411a855f0029 0x103c15282250246 0x34c0d280e30e16 0xcc09d805b0092) (w 0x8dc45b8072802b 0xc2c311823501a7 0x22dc0ea40e5845e 0xa7c5a280e502c2)) (q (w 0x56c10481a50d82 0xcc02480150d86 0x8ea00ac13b00b6 0x1d6202dc1db0296) (w 0x71c0e080770306 0x18411c833b0b16 0x75c3d488d303b6 0x66c27a8523045e))) (q (q (w 0x70403b40e5841e 0xcec392858b038e 0x76c03980610472 0x8d431180e50f52) (w 0x83c0cd8523045e 0x16a030c0490066 0x184069405b8f52 0xcc024822f041e)) (q (w 0x34e3e180ce80c3 0xf2c14f856913ee 0x71c0ea80790b32 0x92c105858b0676) (w 0x188c3d4809d00e6 0x13d4291822f046a 0x124019820f0336 0x5409d806102b6)))) (q (q (q (w 0xcc117820f00b6 0x56024813b0a46 0x145438688470569 0x5402484f50872) (w 0x16e28a870c8067 0x2ca019c033039d 0x206c013836b0872 0x9dc51f8a1304a6)) (q (w 0x293c28d85210f66 0x82013c4f5033e 0x2a8c11884210232 0x284433b8301140a) (w 0x2cc421c81490f5a 0x54024802716aa 0x11402440218066 0x7a442a82fa804f))) (q (q (w 0x5dc0938014808b 0x2ba00ac0210066 0x5c3854021845a 0xc5406c40338d86) (w 0x924035807880c3 0xa8c104815b02ba 0x11a204ec20700d7 0x52c10c40af836a)) (q (w 0x2ce0ed81e300e6 0x8da06cc153002a 0x27403a81eb015e 0x5f400a406b80d6) (w 0x148c411801581b2 0x44c0ab40758092 0x5f204ec5430106 0x94405440af80ea))))) (q (q (q (q (w 0x39602980aa81b3 0x5421086b50c29 0x25f453a8a110092 0x16c41180890a36) (w 0x2bc00a8049004e 0x23ca00ac0750202 0x52013c0010312 0x14641da40498952)) (q (w 0x208c19d80070482 0x27404180bd0616 0x2cc01481130a86 0x1c2c018800b021e) (w 0x1e06d82a9002a 0xefc0c280a30ac9 0x540b585430016 0x222c01a871680b7))) (q (q (w 0x1b9c0b58711008e 0x1d600a870b0166 0x1a01ac0351115 0x114400a400780ea) (w 0xd6023803480eb 0x1c2a003c2af000d 0x802044c70d055a 0x7fc35080210862)) (q (w 0x165c1eb83d5003a 0x1fc04481db0296 0x36c018870d0096 0xd439e401d802a) (w 0x1c82010c2ad0e6e 0x1b9c300802112aa 0x1c00e8075012e 0x18c40834021802a)))) (q (q (q (w 0xc4005810f00e6 0x137a01ac01503b6 0x175c1eb85190daa 0x21e42db825b0b2e) (w 0x1fe00a80310872 0x43c0398aa9020d 0x22600a80310016 0x43c0398169020d)) (q (w 0x62c03b81c10016 0x180401887370112 0x255400a81db00fe 0x740108097056a) (w 0xf541494007800e 0x760da80e9087e 0x165c19d83d70d3d 0x1cc087814701ea))) (q (q (w 0x540ed80310016 0x1c2c014805a8043 0x12b40da830e80ff 0x76c0268411084a) (w 0x6044874089802a 0x1fc059409d836a 0xcec005863080ff 0x27cc2c38329121e)) (q (w 0x44c14e826d0c82 0x2bca057c015081e 0x28442a1842d03c2 0x208c292851f1116) (w 0xa42078171015e 0x1fc099870b0b72 0xab438640298166 0x43c02c816480ff)))))) (q (q (q (q (q (w 0x2c1df8073023a 0x22400a81db0062 0x1a406240598096 0xa4025807f00b2) (w 0xa600386c10e16 0x1702025c08d0d85 0xbc0c681ef012a 0x12ec40a81f30316)) (q (w 0x54018800b066e 0x28b450885190a4a 0x1b2427c80b50ba2 0x1b0c1ef804b0c02) (w 0xa2025c0150b72 0x228c01c4059837a 0x9ec20781b7035e 0x1d402582a500b2))) (q (q (w 0x2cc00a8029000e 0xd0c12d80208097 0x54228802880b3 0x1fe57081b280eb) (w 0x1fe03f807b0e41 0xe041a086930571 0x6dc0d780390012 0x103c018800b0eb6)) (q (w 0x1fc00a81d10c02 0x1c025805900ea 0x20414540098052 0x76c018800b00e6) (w 0x12c02c8009002a 0x1362003c0070052 0xc5403b83490382 0x153c0c5804709f2)))) (q (q (q (w 0x113c1df811d0e22 0x2c0cc86c10062 0x6740ef4009802a 0xa4419183b3105e) (w 0x540058031021e 0xe040ce890e8053 0x1c4427c82050382 0xa442dc80090052)) (q (w 0x2c018810f0d82 0x6d40fa4039802a 0x19c008404b845e 0x1aec31880d10fce) (w 0x12ec19d816d0c16 0x2c087844f077e 0x16600a82910062 0xcea004c2910011))) (q (q (w 0x2c03980f50052 0xe400a82910062 0x1c02c80098012 0x67406f81de8053) (w 0x43c411851909be 0x5414880310016 0x1044417830e8073 0x540058323009a)) (q (w 0x27407a80678676 0xc4005810f00e6 0xa401c80150522 0x52004c0070012) (w 0xefc00a40298646 0x1d624f80148073 0x5203bc4a10029 0x130c00a407f896e))))) (q (q (q (q (w 0x22626080148103 0x52046c4bd0029 0xcb400a40958976 0x2be2978014813b) (w 0x149a05ac0490639 0x140400a40bd8092 0x36e0d78014818b 0x52083c1b70029)) (q (w 0x14a400a4119897e 0x4ce0d580148247 0x5209dc0490791 0x10c400a4151933e) (w 0x55e4a3801482a7 0x520aec7290029 0x2be400a4163963e 0xae015801482cb))) (q (q (w 0x1baa0b4c7510029 0x1b5400a41738092 0x5de430801482eb 0x520c1c60b0029) (w 0x2c00a418d89be 0xc601880148017 0x520c7c81d0029 0x20bc00a41918e86)) (q (w 0x67e3a680148337 0x5206fc0df0029 0x1243b741a18eb6 0x5ee024817a834b) (w 0x52026c04d0029 0x2a0400a402d805a 0x6be18780148357 0x520d6c1ad0029)))) (q (q (q (w 0x35400a403d807a 0x5b60b6801481ab 0x520d8ca910029 0xd1400a40a7814e) (w 0x47608e8014836b 0x52051c0a30029 0x5ac00a40fb81f6 0x26604c801482d7)) (q (w 0x52087c10f0029 0x12409f41b7837e 0x6e024801a827f 0x46200ac2170029) (w 0x5da024c09d020e 0x1241dd80151146 0x68200ac0310016 0xa4401880db033a))) (q (q (w 0x96401080150016 0x362003c0070012 0x1ef2004c2771422 0x14640c640158816) (w 0x2413740219046 0x5441185250a3e 0x1c0be80210316 0xd0c00b80908013)) (q (w 0x1cf2024c0070012 0x1c004809b1032 0x1ec09f872a8137 0x26e004809b0e42) (w 0x1f2a06cc2ad0121 0x5fc09586b10572 0x66c1c08341013a 0x2c087816b1236))))))) (q (q (q (q (q (q (w 0x840e8840f0062 0x1c004809b01b2 0x52c2cb40098092 0x12650980fc8043) (w 0x26e00388990239 0x2ce01980b30e41 0x24003826b0136 0x5ac19d80348137)) (q (w 0x26c45280b2806b 0x26e003826b0012 0x132059c4f912d1 0xa0400840d99566) (w 0x2c08786310306 0x105419d82910062 0x1c52980d90136 0x4600386a50072))) (q (q (w 0x2c08780df11e5 0xa440188011033a 0x46003826b0136 0x24402dc26b00b5) (w 0x36600380170022 0x2542528005005d 0xc400580a3036e 0x16e4017c04d04d6)) (q (w 0x36400b80911566 0x28e00880070136 0xba02dc05b0685 0x16e402d85d10a32) (w 0x26c00880a30686 0xbe40094011800e 0xeec0a981d3035a 0xa44130802107aa)))) (q (q (q (w 0x2102009c03102da 0x2d0404d82910062 0x440a5809b0522 0x4400983cd07a2) (w 0x12400340138136 0xd5c4fd40218026 0x163410881eb046a 0x9bc222824d07ca)) (q (w 0x2240c5800503be 0x9ac1488031012a 0x824117810902ae 0xbe04d80110096) (w 0xba016c1df0059 0x4240ab802d015e 0x440258209045e 0x1c010826b0136))) (q (q (w 0x1c00b80910026 0x92c06a81468043 0x8240f180730016 0x65c00c402d8522) (w 0xb436280350033 0x4404d80210026 0x140c14011800e 0x9ac026833b031a)) (q (w 0x16400840059566 0x1400340138012 0x1222002c0090026 0x19a003c0e9087e) (w 0x2c08780f5028e 0x76c008803100e6 0x1440784005800a 0x260b283e101ee))))) (q (q (q (q (w 0x2e15082590375 0xdc404580d102e9 0x2641e683828023 0x16341ea83bb02da) (w 0x161c1f287230b22 0x87423c401387ca 0x94557827308aa 0x1c5c0e5804f0186)) (q (w 0x86002870b0d82 0x8402488990d85 0x243c03a818e8043 0x4c000818902de) (w 0x14640c740018052 0x77429d82d68027 0x1040a6864f03da 0x46c18186070c12))) (q (q (w 0x22b454e80bb0562 0x202c00781cb009e 0x3e002859d09de 0x66c39a8a15035d) (w 0x314014841102c6 0x30c3e38128804b 0x299c38b870b076e 0x14014814314a6)) (q (w 0x62c28c8080805b 0x1b04127826f0bae 0xa421c802d0d86 0x842016c0c50f1e) (w 0x1134229814b03c6 0xbe52989ed0e2e 0x224c0c580c50265 0xb401786c11122)))) (q (q (q (w 0x17401484390f1e 0x3140da402d855e 0x10e400985d6805f 0x4e016805d0362) (w 0xb62088029005d 0x9c2009c01302d5 0xc92017ca41034e 0x6b40464031813e)) (q (w 0x1e5c38b403580ee 0x372020c0050e22 0x13600283af0af6 0x78c4f6844d00d9) (w 0xbdc01040518d82 0x5f400987530386 0x221c05880f28043 0x14421c8a131482))) (q (q (w 0x5f4010815b00ba 0x860e180130ea6 0x206c29283a70149 0x5f45098a2d0bae) (w 0x1402e870b0872 0x1460e1805d0192 0x1410481e300d5 0x860e1802100a2)) (q (w 0x146361828d0815 0x94402cc03700b9 0x9bc13b851f0a4a 0x5f402dc19706e6) (w 0x14e404340678e2e 0x4c01c81850ad2 0x19ba035c0050a86 0xedc035888b15fa)))))) (q (q (q (q (q (w 0xccc36080210532 0x19c3e6859d0e22 0x14a039c0050026 0x1a1c1d380ab0ce6) (w 0x2bf40398071145a 0x1ac102888b038a 0xa6405983b7070e 0x1c443608333008e)) (q (w 0x13bc2dc859d0042 0x1400980670f9a 0xfbc4b8833880a7 0x1b240818aa508b6) (w 0x38428489eb0bbe 0xe4c09d8173034a 0x8c41185d31422 0x1f3427785b90b3a))) (q (q (w 0x14029801300ce 0x2d1a011c05300b6 0x72c38b8abd0afa 0x1400987110e16) (w 0xb140e082bc80a7 0xa8c38b806f0272 0x4c38885b900a6 0x147c02c4053800a)) (q (w 0x9dc12888230a4a 0x5f4029819704de 0x372011c0230042 0x15f4029c1590a72) (w 0x1c5a02cc0ad04e2 0x1c44360870b14fa 0x1443de405b800a 0x4c02d817d1132)))) (q (q (q (w 0x584226801e80a3 0x7f4103804d121e 0xa641db85690a72 0x5bc0c287170666) (w 0x140098711045e 0x14e4226804c803f 0x8bc08980cf0916 0x1c5c04180130e22)) (q (w 0x1c5c1998299076e 0x8401187cd09de 0x1436080130e22 0x56c117806c80cf) (w 0x14e4069856880d7 0x8bc035844d009a 0x1ae00987110412 0x2564308865d0169))) (q (q (w 0xe1c035822b109a 0x1c41418299076e 0x7c03387170666 0x13bc38886c1008e) (w 0x12c10480130f9a 0x14011802100a2 0x14e406e86ce803f 0x1ef4364857d02b2)) (q (w 0x1740be8005051a 0x8c1178051003e 0x8da00fc0130042 0x2d1c162857b01da) (w 0x10041f5808f050e 0x14276859d0666 0x72c0eb87170097 0x1c2c0098711045e))))) (q (q (q (q (w 0x1d40b34051800a 0x59a02ec2b30cda 0x28a4033c0750302 0xf0c03c805d0096) (w 0x8d401c84ab0796 0x13c29c823701d2 0x1e202ec0050396 0xf2c1e1891b00ce)) (q (w 0x8dc2b480e9046a 0x30424440678072 0x1004026406b881e 0x14e4035844d0e56) (w 0x174392818500ce 0x1760098171045e 0x17410d823d0249 0x19e028889900bb))) (q (q (w 0x37434885051311 0x1c2be8aa51236 0x143de840f01fe 0x1c940cb872b002a) (w 0x4c24e805d00ce 0x140288171045e 0x38c010801f0046 0xabc0108023003e)) (q (w 0x73408f8478800f 0x287c4a883f70086 0x19c407240138186 0x28b450883ab02f6) (w 0x5c39b4015870e 0x1c3200fc0070e22 0x1c2048721001e 0x3c00b80ee801f)))) (q (q (q (w 0x1c32007c0070686 0x1c002872100aa 0xcc16589508043 0x7c15f83330042) (w 0xd0c007816b02f2 0x1c32007c007000a 0x8603d80070092 0x2011c0070075)) (q (w 0x10401c80c5006a 0xaac0118017024e 0x1c00783430042 0x860b980048003) (w 0x8400ac0150cdd 0x484141829908b2 0x16e402382bf0666 0x5e42d1801f09da))) (q (q (w 0xaac003800502d6 0x1c00783430002 0x3e00381b28003 0x400781270345) (w 0x2007c0070686 0x2bf400a401f856a 0x1cf419982830532 0x13b4023801f1116)) (q (w 0x5ac0bc85a30e6e 0x1c0028343001e 0x28440968300801f 0x149404b814110ae) (w 0xd0c000801f1046 0x8a000c007001e 0x3e00386c5056a 0x13bc00082ab01ad)))))))) (q (q (q (q (q (q (w 0x1b1453e8721002b 0x1cf415a8005000e 0x3c0b581790e6e 0x73a007c0070d8a) (w 0x62c1c6401f800e 0x31401486cb0102 0x13cc0734021867e 0x8439b80470506)) (q (w 0x27b41d3817b0cfe 0x175c2dd85190a4a 0x21e4509847b0156 0x13bc0a184090872) (w 0x1b1400f8007000a 0x3e0038001001e 0xccc276859d0025 0x1c00a4013800a))) (q (q (w 0x15440014015800a 0x13c40ba844d0112 0xf3c2c683d7033e 0x541f283e70b22) (w 0xccc08980b3062a 0x1cf4009872102b6 0x1a40b581790e6e 0x1400086c5001e)) (q (w 0x1640024003800e 0x2242488052802b 0xe8200fc0050002 0xeec2cb83e50302) (w 0x36c083801d0d56 0x1a40a8801f00fe 0x9640ad873d02f2 0x5ac39b8001008e)))) (q (q (q (w 0x7600280070d8a 0x2bc091883b0401 0x2cc18a801d0f86 0x1c8400180150e1a) (w 0x1cdc39e83330026 0x3c034816b02f2 0x1400386c50002 0x7f40c082268007)) (q (w 0x6c0ca86ce801f 0x40400181270d82 0xaac06b805a8027 0x1a406587110e2e) (w 0xb14009800102d6 0x40400b819910ae 0x5600380050006 0x2a941b28285064d))) (q (q (w 0x1b3c1998a1102e6 0x5ac3e686c909da 0x1b0408080130b3a 0xa009c005002a) (w 0x1b0200ac01312fe 0xc00080150032 0x149404240158026 0x174c2eb85770b7a)) (q (w 0x13b438b8333025e 0x6640b58a2d0e22 0x4c00a859d0002 0x2c1c34b4019800a) (w 0x4bc40d888704de 0x13b43678333145a 0x5c0b587cd0d92 0x4c2ce80030032))))) (q (q (q (q (w 0x4a00ac005002a 0x5e00a800312aa 0x221c2eb80b106f5 0x44200cca410ba6) (w 0x284451680190876 0x5400b86c11482 0x5659780138026 0x5e001814f10be)) (q (w 0x66c0cf802707c9 0xa4062800d0056 0xc2006c0050026 0x15f42bd80cd016e) (w 0x40c199803f01f2 0xd3431786370c7a 0x18c1d48421068e 0x4c135843508e6))) (q (q (w 0x660028003027a 0x142ba8103051d 0x10b403080188037 0x241c09e801b0ba6) (w 0x28b442f8a0504ea 0x1d4c3648a1309da 0xc2ce8001001a 0x360028017002a)) (q (w 0x2bdc00ac2b50025 0x4a006c003001a 0x255400a4013812e 0x552009c0030026) (w 0x15d408a834f0206 0x4bc2e9885f120e 0xccc276859d145a 0x540b586c90d9e)))) (q (q (q (w 0x14009800d0006 0x108402f8a26802f 0x2ce409a8145065e 0x145088a2d022e) (w 0x132c10e804c8033 0x6c2e9843b0c3e 0x217c4838a75026a 0x1b3c00b8a110032)) (q (w 0x28b40b586c909da 0x342ce8001002a 0x600280030026 0x34000816b0f99) (w 0x2743f7816c8003 0x360b483e28007 0x3ac23a8333026d 0xd9434083b9050a))) (q (q (w 0x21e455285d71426 0x1c3439b84390dce 0x1c00284ef039e 0x1c444f481008027) (w 0x56000802d0026 0x40c08f81870179 0x1f0407585750b76 0x21e417e8a7506fa)) (q (w 0x4c00a81010292 0x142ce84ef005a 0x8cc02b40138002 0xccc0e48b12802b) (w 0x5438887170842 0x28145098a2d027a 0x73c42f8907048a 0x142ce84ef004a)))))) (q (q (q (w 0x1c3200ac001000e 0x5457b84391122 0x3ea009c0070026 0xff43c981ab018a) (w 0x12009c01307f2 0x36c35540158126 0x1c840c883710016 0x14941b78695002a)) (q (w 0x28b450986e71036 0x73c21c82b50bae 0x4340098001000e 0x64c01b400b8026) (w 0xdfc3d1851f0a4a 0x44c1eb80088027 0x4005840f053a 0x103c3e58008802b))) (q (q (w 0x6a2004c0010016 0x103c0098a9d0006 0x413e80150016 0xa9c00487c3000a) (w 0x2c0b5870d04fa 0x2a40174003800e 0x1164032843b02e6 0x3c24385b91116)) (q (w 0x141427883b7089a 0xc540ab83cf068e 0x167420783e707c2 0xccc200800b03a2) (w 0x7c001000a 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,152),(1,12080119863),(2,102),(3,193),(4,120959702335670),(5,97),(6,9224480042224373612722),(7,66497672055557777206452258),(8,9076770977795370557593),(13,311998068722768989516642631696),(30,1044959372994961452),(34,609122116668419397082740555812),(37,77380033673016739631652902),(39,7382818871),(52,17248010336),(58,1925347),(62,2555858464789203186591459415695390),(80,3837355148633499344924),(83,824256600089059372),(95,38085074491510944866648080),(99,137998977974368),(120,7969894260933339037828),(127,1153040265621274720),(130,75566571647563093324882023),(133,292763115857412125),(137,14831845404),(145,1941739),(171,15705260229),(172,140753461764222),(173,16577388670),(174,129757204865188),(175,95668317397088),(178,14765719685),(181,1646688),(186,116010624786578),(232,14698094688),(235,16040050743),(252,9224444023324233981996),(253,15771983916),(254,16040943742),(257,16577659002),(262,120957151887492),(284,9445859000902036734078),(346,1482796),(423,3837319124235667644433),(440,100617461989529),(519,14563876960),(546,14832738400),(579,8191345279406278180960),(583,9445723876418527690848),(612,120959433646176),(632,463922444504809545),(859,9224480020230516654212),(993,1941725),(997,14765719699),(1030,15235514584),(1037,753715),(1041,1040492),(1071,4362444832),(1093,1040476),(1097,6174449700),(1105,1810559),(1149,16846127320),(1158,1053962173263904832),(1159,1053962173263806516),(1165,1053962173263822902),(1254,14765719731),(1302,876589),(1338,4362313745),(1349,434211),(1419,16577691864),(1436,35737819275309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2471332 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x243403481fd02b1 0x3c21684451116 0xc390873d1516 0x744277816b0e6e) (w 0x4003800b0e1a 0x217c0534003800a 0x121c153813102be 0xd1c05c83b701e2)) (q (w 0x1004199844d07ea 0x1674388871709e2 0x27340b584ef0006 0xc543e58165041a) (w 0x103c1f083cf07ce 0x1400380010016 0x1c1538008801f 0x15642ad848e8013))) (q (q (w 0x29c01e81f902be 0x4091800b081e 0x13bc08580a08027 0x4c00ac005032e) (w 0x8340ab800f0012 0x23ec1f389cd101a 0xc20787cb02ca 0x4005816b03a2)) (q (w 0x2fc0ac870a8013 0x1a40fe8a751036 0xc48788a30a0a 0x1114089842d03a2) (w 0x3e00080050016 0x1d40fe81fb0a2d 0x16dc0ae83e302ae 0x5444985d30316)))) (q (q (q (w 0x744001840f1146 0x3c00587c3085a 0xad4001c0090002 0x1adc00881048013) (w 0xf844e6815702ea 0x2c5c3e5816511f6 0x222c28c842d0992 0xc0e8840f1046)) (q (w 0x3e00080050016 0x140e581d70095 0x56c008800c8027 0x1cf4009872104b2) (w 0x103c0078069018e 0x5ac39b800303a2 0x1e00380010016 0x13c0e58b3900f9))) (q (q (w 0x8cc27782fb022a 0x6c101400d800a 0xccc0fe834f0472 0x3fc395891b0802) (w 0x103c0b580690e4a 0x31c27781d10b3a 0x45416281310016 0x112005c0050002)) (q (w 0x9641b8815b0316 0x28b4006800b0542 0x13bc001885f05f6 0x2400280010466) (w 0x7001e 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3898 := (m.pairC 2 1 13 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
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
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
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
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3963 := (m.pairC 13 0 26 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3967 := (m.pairC 13 0 32 1 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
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
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4088 := (m.pairC 32 1 42 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4102 := (m.pairC 32 1 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  intro h3 h20 h28 h30 h33 h56 h58 h60 h62 h64 h74 h84 h93 h94 h106 h107 h120 h122 h126 h188
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u33 := negOk (f:=f) (i:=33) (fun eq => h33 ((cell (p:=z) (x:=32) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u106 Z2117 106)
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
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u171 := (R Z3716 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2471332 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u33 33),Z1076,(R u60 Z2231 60),(R (R Z3313 u124 124) u126 126)⟩,⟨(R u7 Z341 7),Z1355,Z2472,Z3753⟩,⟨Z632,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u120 Z2685 120),(R Z4009 u107 107)⟩,⟨(R u65 Z843 65),(R u101 Z1901 101),(R (R (R u57 Z2929 57) u58 58) u185 185),Z4148⟩⟩,⟨⟨(R u1 Z40 1),(R u71 Z1163 71),(R u101 Z2313 101),Z3384⟩,⟨(R u65 Z424 65),Z1423,(R u121 Z2523 121),Z3898⟩,⟨(R u71 Z736 71),Z1750,(R u62 Z2770 62),Z4035⟩,⟨(R u20 Z880 20),(R u101 Z1939 101),(R u60 (R u57 Z3003 57) 60),(R u20 Z880 20)⟩⟩,⟨⟨(R u20 Z158 20),(R u120 Z1217 120),Z2359,Z3471⟩,⟨Z500,(R u94 Z1543 94),(R Z2592 u122 122),Z3942⟩,⟨Z770,Z1819,(R Z2830 u56 56),Z4073⟩,⟨Z917,(R Z2035 u56 56),(R u57 Z3117 57),Z917⟩⟩,⟨⟨(R u7 Z305 7),(R u121 (R u93 Z1274 93) 121),Z2408,Z3645⟩,⟨Z557,(R u93 Z1583 93),Z2645,Z3967⟩,⟨Z794,Z1869,(R u120 Z2896 120),Z4113⟩,⟨(R u20 Z974 20),(R (R u106 (R Z2166 u74 74) 106) u122 122),(R (R Z3233 u64 64) u191 191),(R u20 Z974 20)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z1098 u30 30) u150 150),(R u60 Z2242 60),Z3321⟩,⟨(R u71 Z362 71),(R (R Z1364 u28 28) u155 155),Z2484,Z3810⟩,⟨Z652,(R u94 Z1647 94),(R u37 Z2706 37),Z4016⟩,⟨Z859,(R u37 Z1907 37),(R u121 Z2938 121),Z4161⟩⟩,⟨⟨(R u1 Z45 1),(R u71 Z1174 71),(R u101 Z2322 101),Z3390⟩,⟨Z446,(R (R Z1444 u84 84) u124 124),Z2541,Z3910⟩,⟨(R u71 Z745 71),(R u106 Z1755 106),(R u120 Z2780 120),Z4040⟩,⟨Z889,(R u37 (R u7 Z1971 7) 37),(R u57 Z3013 57),Z889⟩⟩,⟨⟨(R Z163 u3 3),(R u120 Z1228 120),Z2370,Z3545⟩,⟨(R Z514 u3 3),Z1559,Z2606,Z3948⟩,⟨Z774,(R Z1842 u164 164),(R u120 Z2837 120),Z4083⟩,⟨(R u20 Z924 20),(R u120 Z2056 120),(R u121 (R u93 Z3149 93) 121),(R u20 Z924 20)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R u121 (R u93 Z1280 93) 121),(R Z2430 u107 107),Z3665⟩,⟨(R (R Z572 u28 28) u140 140),Z1588,Z2650,(R Z3972 u107 107)⟩,⟨Z799,(R u37 Z1879 37),(R u120 Z2909 120),Z4119⟩,⟨(R (R (R u20 Z992 20) u28 28) u148 148),Z2181,Z3247,(R (R (R u20 Z992 20) u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1135 7),(R u106 Z2264 106),Z3327⟩,⟨(R u71 Z370 71),Z1374,Z2488,Z3821⟩,⟨(R Z700 u74 74),(R u101 (R u65 Z1703 65) 101),(R u101 Z2729 101),Z4022⟩,⟨(R u20 Z868 20),(R u37 Z1911 37),(R u121 Z2942 121),(R u20 Z868 20)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u20 Z1187 20),Z2333,Z3417⟩,⟨Z457,(R u94 (R u93 Z1528 93) 94),(R (R Z2563 u58 58) u178 178),Z3920⟩,⟨Z758,Z1765,(R u120 Z2792 120),Z4045⟩,⟨Z907,(R u101 (R u71 Z1997 71) 101),(R u121 Z3038 121),Z907⟩⟩,⟨⟨(R Z190 u84 84),(R u57 Z1244 57),Z2385,Z3609⟩,⟨Z522,Z1571,(R Z2618 u179 179),Z3953⟩,⟨Z778,Z1846,(R u120 Z2886 120),Z4094⟩,⟨Z954,(R u57 Z2076 57),(R (R (R u62 (R (R Z3180 u30 30) u58 58) 62) u64 64) u190 190),Z954⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2439,Z3689⟩,⟨(R Z595 u74 74),(R u93 Z1595 93),(R u20 Z2657 20),Z3979⟩,⟨Z803,(R u101 Z1889 101),(R u57 Z2920 57),Z4123⟩,⟨Z1023,(R Z2191 u171 171),Z3260,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1146 7),(R u37 Z2278 37),Z3372⟩,⟨(R u1 Z395 1),Z1391,(R u57 Z2499 57),Z3854⟩,⟨(R u7 Z719 7),Z1728,Z2753,Z4027⟩,⟨(R u20 Z876 20),(R u101 Z1933 101),Z2999,(R u20 Z876 20)⟩⟩,⟨⟨Z141,(R u20 Z1199 20),(R u62 Z2345 62),Z3427⟩,⟨Z493,(R u94 (R u93 Z1534 93) 94),Z2583,Z3930⟩,⟨Z764,(R (R Z1791 u3 3) u33 33),Z2806,Z4068⟩,⟨(R Z911 u84 84),Z2022,(R u62 (R u57 Z3106 57) 62),(R Z911 u84 84)⟩⟩,⟨⟨Z287,(R u121 Z1265 121),Z2394,Z3632⟩,⟨(R Z545 u107 107),(R Z1579 u29 29),Z2641,Z3961⟩,⟨Z785,Z1865,(R u120 Z2890 120),(R Z4106 u107 107)⟩,⟨(R Z966 u84 84),(R u121 Z2109 121),Z3211,(R Z966 u84 84)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u94 Z1325 94),(R (R Z2460 u64 64) u176 176),Z3745⟩,⟨(R (R Z623 u5 5) u29 29),Z1614,(R u60 (R u20 Z2667 20) 60),Z4004⟩,⟨Z811,(R u101 Z1895 101),(R u57 Z2925 57),(R Z4141 u107 107)⟩,⟨Z1056,Z2223,(R u120 Z3298 120),Z1056⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1088,Z2232,Z3317⟩,⟨(R u7 Z342 7),Z1358,Z2475,Z3754⟩,⟨(R u93 Z635 93),(R u94 Z1633 94),(R (R Z2697 u84 84) u124 124),Z4010⟩,⟨(R u65 Z845 65),(R u101 (R Z1904 u69 69) 101),(R u121 Z2935 121),Z4152⟩⟩,⟨⟨(R u1 Z41 1),(R u71 Z1167 71),(R u101 Z2316 101),Z3385⟩,⟨(R Z436 u74 74),Z1426,(R u121 Z2525 121),Z3902⟩,⟨(R u71 Z739 71),(R u106 Z1752 106),(R u62 Z2771 62),Z4037⟩,⟨Z881,Z1957,(R u57 Z3010 57),Z881⟩⟩,⟨⟨Z159,Z1222,(R u106 Z2362 106),Z3496⟩,⟨Z503,(R (R u94 Z1552 94) u126 126),(R Z2593 u122 122),Z3943⟩,⟨Z771,Z1820,(R u120 Z2833 120),Z4074⟩,⟨(R u20 Z919 20),(R u120 Z2051 120),(R u121 Z3142 121),(R u20 Z919 20)⟩⟩,⟨⟨(R u7 Z306 7),(R u121 Z1276 121),Z2411,Z3651⟩,⟨(R (R Z569 u28 28) u140 140),Z1584,Z2646,Z3968⟩,⟨Z795,Z1870,(R u120 Z2906 120),(R Z4116 u107 107)⟩,⟨(R u20 Z976 20),(R (R u106 (R Z2167 u74 74) 106) u122 122),(R (R Z3234 u64 64) u191 191),(R u20 Z976 20)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1100 u30 30) u150 150),(R u60 Z2243 60),Z3322⟩,⟨(R u71 Z365 71),(R (R Z1365 u28 28) u155 155),Z2485,Z3811⟩,⟨Z665,Z1657,(R u37 Z2708 37),Z4017⟩,⟨Z864,(R u37 Z1908 37),(R u121 Z2939 121),Z864⟩⟩,⟨⟨(R u65 Z64 65),Z1182,Z2325,Z3412⟩,⟨Z451,(R (R Z1446 u84 84) u124 124),Z2548,Z3914⟩,⟨(R u71 Z746 71),(R u106 Z1756 106),(R u120 Z2783 120),(R Z4042 u107 107)⟩,⟨Z895,(R u37 (R u7 Z1973 7) 37),(R u57 Z3014 57),Z895⟩⟩,⟨⟨Z182,(R Z1229 u84 84),(R u106 Z2373 106),Z3547⟩,⟨(R Z515 u3 3),Z1560,Z2613,Z3949⟩,⟨Z775,(R Z1843 u164 164),(R u120 Z2839 120),(R Z4088 u107 107)⟩,⟨(R u20 Z926 20),(R u120 Z2057 120),(R u121 (R u93 Z3150 93) 121),(R u20 Z926 20)⟩⟩,⟨⟨(R u71 Z319 71),Z1288,(R Z2434 u107 107),Z3666⟩,⟨Z582,Z1589,(R u20 Z2651 20),Z3973⟩,⟨Z800,(R u37 Z1880 37),(R u120 Z2910 120),Z4120⟩,⟨(R (R (R u20 Z994 20) u28 28) u148 148),Z2183,Z3257,(R (R (R u20 Z994 20) u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1137 7),Z2267,Z3328⟩,⟨Z386,Z1388,(R u57 Z2490 57),Z3823⟩,⟨(R u7 Z710 7),(R u101 (R u65 Z1704 65) 101),(R u101 Z2734 101),Z4023⟩,⟨Z869,(R u37 Z1913 37),(R u121 Z2943 121),Z869⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u20 Z1193 20),(R u62 Z2339 62),Z3420⟩,⟨(R Z462 u42 42),(R u94 (R u93 Z1529 93) 94),(R (R Z2565 u58 58) u178 178),(R Z3924 u107 107)⟩,⟨Z759,Z1773,(R u120 Z2795 120),Z4049⟩,⟨Z908,(R u101 (R u71 Z1999 71) 101),(R u121 Z3040 121),Z908⟩⟩,⟨⟨(R Z191 u84 84),(R u57 Z1245 57),Z2388,Z3610⟩,⟨Z525,Z1572,(R Z2619 u179 179),Z3954⟩,⟨Z779,Z1851,(R u120 Z2887 120),Z4102⟩,⟨Z958,(R u57 Z2080 57),(R (R (R u62 (R (R Z3181 u30 30) u58 58) 62) u64 64) u190 190),Z958⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z1312 u28 28) u58 58) u154 154),Z2450,Z3690⟩,⟨(R Z596 u74 74),Z1597,(R u60 Z2661 60),Z3999⟩,⟨Z804,(R u101 Z1890 101),(R u57 Z2922 57),Z4130⟩,⟨Z1050,(R Z2193 u171 171),Z3261,Z1050⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1148 7),(R u37 Z2281 37),Z3373⟩,⟨(R u1 Z396 1),Z1392,(R u57 Z2503 57),Z3866⟩,⟨(R u7 Z722 7),(R (R Z1734 u33 33) u42 42),(R u62 Z2758 62),Z4028⟩,⟨(R u20 Z877 20),(R u101 Z1934 101),(R u60 (R u57 Z3000 57) 60),(R u20 Z877 20)⟩⟩,⟨⟨(R u20 Z155 20),(R Z1206 u56 56),(R u62 Z2349 62),Z3430⟩,⟨Z496,(R u94 Z1537 94),(R Z2588 u122 122),Z3938⟩,⟨Z765,(R Z1813 u107 107),Z2817,Z4069⟩,⟨(R Z912 u84 84),Z2026,(R u62 (R u57 Z3110 57) 62),(R Z912 u84 84)⟩⟩,⟨⟨Z292,(R u121 (R u93 Z1268 93) 121),Z2401,Z3635⟩,⟨Z546,(R u93 Z1580 93),Z2642,Z3962⟩,⟨Z788,Z1866,(R u120 Z2891 120),Z4107⟩,⟨(R Z968 u84 84),(R u106 Z2145 106),Z3226,(R Z968 u84 84)⟩⟩,⟨⟨Z334,(R (R Z1338 u74 74) u122 122),(R (R Z2461 u64 64) u176 176),Z3746⟩,⟨(R (R Z625 u5 5) u29 29),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u120 Z2674 120),Z4005⟩,⟨(R u1 Z814 1),(R u101 Z1896 101),(R u57 Z2926 57),(R Z4142 u107 107)⟩,⟨(R u93 Z1058 93),Z2228,(R u120 Z3299 120),(R u93 Z1058 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1089,(R u60 Z2233 60),Z3318⟩,⟨(R u7 Z343 7),(R (R Z1362 u28 28) u155 155),Z2482,Z3756⟩,⟨(R u93 Z644 93),(R u94 Z1644 94),Z2700,Z4011⟩,⟨(R u65 Z849 65),Z1905,(R u121 Z2936 121),Z4153⟩⟩,⟨⟨(R u1 Z43 1),(R u71 Z1171 71),(R u101 Z2317 101),Z3386⟩,⟨Z441,Z1432,(R u121 Z2529 121),Z3904⟩,⟨(R u71 Z740 71),(R u106 Z1753 106),(R u62 Z2773 62),Z4038⟩,⟨Z882,Z1958,(R u57 Z3011 57),Z882⟩⟩,⟨⟨(R u20 Z160 20),(R u120 Z1223 120),(R u106 Z2366 106),Z3500⟩,⟨Z509,Z1553,Z2594,Z3945⟩,⟨Z772,Z1822,(R u120 Z2834 120),Z4078⟩,⟨(R u20 Z921 20),(R u120 Z2053 120),(R u121 Z3143 121),(R u20 Z921 20)⟩⟩,⟨⟨(R u7 Z315 7),(R u121 Z1277 121),Z2412,Z3661⟩,⟨(R (R Z570 u28 28) u140 140),Z1585,Z2647,Z3969⟩,⟨Z796,(R u37 Z1873 37),(R u120 Z2907 120),(R Z4117 u107 107)⟩,⟨(R u20 Z982 20),(R (R u106 (R Z2168 u74 74) 106) u122 122),(R (R Z3235 u64 64) u191 191),(R u20 Z982 20)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u94 Z1113 94),(R u106 Z2260 106),Z3323⟩,⟨(R u71 Z367 71),(R (R Z1366 u28 28) u155 155),Z2486,Z3813⟩,⟨(R (R Z675 u30 30) u142 142),(R u101 (R u65 Z1692 65) 101),(R u37 Z2712 37),Z4019⟩,⟨(R u20 Z865 20),(R u37 Z1909 37),(R u121 Z2940 121),(R u20 Z865 20)⟩⟩,⟨⟨(R u65 Z65 65),(R u20 Z1183 20),Z2329,Z3413⟩,⟨Z452,(R u93 Z1499 93),Z2560,Z3916⟩,⟨(R u71 Z748 71),(R u106 Z1758 106),Z2786,Z4043⟩,⟨Z897,(R u37 (R u7 Z1974 7) 37),(R u57 Z3015 57),Z897⟩⟩,⟨⟨Z185,Z1235,Z2382,Z3550⟩,⟨(R Z518 u3 3),Z1562,(R Z2615 u179 179),Z3950⟩,⟨Z776,(R Z1844 u164 164),(R u120 Z2841 120),Z4090⟩,⟨Z935,Z2059,(R u62 Z3166 62),Z935⟩⟩,⟨⟨(R u71 Z320 71),Z1296,Z2435,Z3668⟩,⟨(R Z593 u74 74),(R u93 Z1592 93),(R u60 Z2655 60),Z3974⟩,⟨Z801,(R u37 Z1885 37),(R u120 Z2911 120),Z4121⟩,⟨(R (R (R u20 Z995 20) u28 28) u148 148),Z2185,Z3258,(R (R (R u20 Z995 20) u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1139 7),(R (R Z2274 u107 107) u124 124),Z3352⟩,⟨Z387,Z1389,(R u57 Z2493 57),Z3824⟩,⟨(R u7 Z713 7),Z1712,(R u101 Z2742 101),Z4024⟩,⟨Z873,(R u37 Z1915 37),(R u121 Z2944 121),Z873⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u20 Z1194 20),(R u62 Z2343 62),Z3424⟩,⟨(R Z465 u42 42),(R u94 (R u93 Z1531 93) 94),(R (R Z2567 u58 58) u178 178),Z3926⟩,⟨Z761,(R (R Z1787 u3 3) u33 33),Z2798,Z4066⟩,⟨Z909,(R u101 (R u71 Z2000 71) 101),(R (R Z3050 u107 107) u124 124),Z909⟩⟩,⟨⟨(R Z269 u5 5),(R u57 Z1250 57),Z2389,Z3612⟩,⟨Z531,(R Z1574 u29 29),Z2627,Z3955⟩,⟨Z780,Z1852,(R u120 Z2888 120),Z4103⟩,⟨Z961,(R u121 (R u106 Z2096 106) 121),(R (R u62 (R (R Z3183 u30 30) u58 58) 62) u190 190),Z961⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R Z2456 u64 64) u176 176),Z3691⟩,⟨Z597,Z1598,(R u60 (R u20 Z2662 20) 60),Z4000⟩,⟨Z805,(R u101 Z1891 101),(R u57 Z2923 57),Z4131⟩,⟨Z1053,(R Z2194 u171 171),Z3262,Z1053⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1149 7),(R u37 Z2284 37),Z3380⟩,⟨(R u1 Z401 1),Z1393,(R u121 Z2516 121),Z3868⟩,⟨(R u7 Z723 7),(R (R Z1737 u33 33) u42 42),Z2760,Z4029⟩,⟨(R u20 Z878 20),(R u101 Z1936 101),(R u60 (R u57 Z3001 57) 60),(R u20 Z878 20)⟩⟩,⟨⟨Z156,Z1210,(R Z2351 u42 42),Z3446⟩,⟨Z497,(R u94 Z1538 94),(R Z2589 u122 122),Z3939⟩,⟨Z768,(R Z1817 u107 107),Z2824,(R Z4071 u107 107)⟩,⟨(R Z913 u84 84),Z2029,(R u62 (R u57 Z3111 57) 62),(R Z913 u84 84)⟩⟩,⟨⟨(R Z298 u69 69),(R u121 Z1270 121),Z2404,Z3641⟩,⟨Z547,(R u93 Z1581 93),Z2643,Z3963⟩,⟨Z790,Z1867,(R u120 Z2892 120),Z4108⟩,⟨(R u20 Z971 20),(R u106 Z2148 106),Z3231,(R u20 Z971 20)⟩⟩,⟨⟨(R u7 Z339 7),Z1341,Z2463,Z3749⟩,⟨Z626,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2676,Z4006⟩,⟨(R u1 Z821 1),(R u101 Z1898 101),(R u57 Z2927 57),(R Z4146 u107 107)⟩,⟨(R u93 Z1067 93),(R u60 Z2229 60),Z3300,(R u93 Z1067 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1097 u30 30) u150 150),(R u60 Z2240 60),Z3319⟩,⟨(R u7 Z344 7),(R (R Z1363 u28 28) u155 155),Z2483,Z3757⟩,⟨(R Z647 u69 69),(R u94 Z1646 94),(R u37 Z2703 37),Z4012⟩,⟨(R u65 Z856 65),(R u37 Z1906 37),(R u121 Z2937 121),Z4157⟩⟩,⟨⟨(R u1 Z44 1),(R u71 Z1172 71),(R u101 Z2320 101),Z3388⟩,⟨Z443,(R (R Z1442 u84 84) u124 124),(R u121 Z2532 121),Z3906⟩,⟨(R u71 Z742 71),Z1754,(R Z2776 u56 56),Z4039⟩,⟨Z884,(R u37 (R u7 Z1962 7) 37),(R u57 Z3012 57),Z884⟩⟩,⟨⟨(R u20 Z161 20),(R u120 Z1224 120),(R u106 Z2368 106),Z3501⟩,⟨Z512,Z1558,Z2600,Z3947⟩,⟨Z773,(R Z1839 u164 164),(R u120 Z2836 120),Z4080⟩,⟨(R u20 Z922 20),(R u120 Z2054 120),(R u121 (R u93 Z3144 93) 121),(R u20 Z922 20)⟩⟩,⟨⟨(R u7 Z316 7),(R u121 (R u93 Z1279 93) 121),Z2418,Z3663⟩,⟨(R (R Z571 u28 28) u140 140),Z1586,(R u60 Z2649 60),Z3970⟩,⟨Z797,(R u37 Z1875 37),(R u120 Z2908 120),Z4118⟩,⟨(R (R (R u20 Z991 20) u28 28) u148 148),(R (R u106 (R Z2169 u74 74) 106) u122 122),(R (R Z3236 u64 64) u191 191),(R (R (R u20 Z991 20) u28 28) u148 148)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1129,(R u106 Z2262 106),Z3324⟩,⟨(R u71 Z368 71),Z1369,Z2487,Z3820⟩,⟨(R (R Z676 u30 30) u142 142),(R u101 (R u65 Z1698 65) 101),(R u37 Z2714 37),Z4021⟩,⟨(R u20 Z866 20),(R u37 Z1910 37),(R u121 Z2941 121),(R u20 Z866 20)⟩⟩,⟨⟨(R u65 Z71 65),Z1184,(R u62 Z2332 62),Z3415⟩,⟨Z454,(R u94 (R u93 Z1527 93) 94),(R (R Z2562 u58 58) u178 178),Z3919⟩,⟨(R u71 Z751 71),Z1761,(R u120 Z2791 120),Z4044⟩,⟨Z899,(R u101 (R u71 Z1988 71) 101),(R u121 Z3036 121),Z899⟩⟩,⟨⟨(R Z188 u84 84),(R u57 Z1239 57),Z2383,Z3608⟩,⟨(R Z519 u3 3),Z1563,(R Z2616 u179 179),(R Z3952 u107 107)⟩,⟨Z777,Z1845,Z2843,Z4092⟩,⟨(R Z943 u3 3),Z2064,(R (R (R u62 (R Z3179 u58 58) 62) u64 64) u190 190),(R Z943 u3 3)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z2437,Z3670⟩,⟨(R Z594 u74 74),(R u93 Z1594 93),(R u60 (R u20 Z2656 20) 60),Z3975⟩,⟨Z802,(R u37 (R (R Z1888 u5 5) u33 33) 37),(R u57 Z2919 57),Z4122⟩,⟨(R (R (R u20 Z996 20) u28 28) u148 148),Z2188,Z3259,(R (R (R u20 Z996 20) u28 28) u148 148)⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1143 7),Z2276,Z3353⟩,⟨(R u1 Z389 1),Z1390,(R u57 Z2497 57),Z3825⟩,⟨(R u7 Z714 7),Z1724,Z2748,(R Z4026 u107 107)⟩,⟨(R u20 Z875 20),(R u101 Z1932 101),(R (R u121 Z2945 121) u122 122),(R u20 Z875 20)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1196,Z2344,Z3425⟩,⟨(R Z466 u42 42),(R u94 (R u93 Z1532 93) 94),Z2571,Z3928⟩,⟨Z762,(R (R Z1788 u3 3) u33 33),(R Z2804 u126 126),Z4067⟩,⟨Z910,Z2011,Z3105,Z910⟩⟩,⟨⟨(R Z270 u5 5),(R u57 Z1251 57),Z2392,Z3613⟩,⟨(R Z541 u107 107),(R Z1577 u29 29),Z2638,Z3959⟩,⟨Z782,Z1858,(R u120 Z2889 120),Z4104⟩,⟨(R Z964 u84 84),(R u121 (R u106 Z2100 106) 121),(R (R (R u62 (R (R Z3184 u30 30) u58 58) 62) u64 64) u190 190),(R Z964 u84 84)⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z2458 u64 64) u176 176),Z3696⟩,⟨(R Z598 u74 74),Z1606,(R u20 Z2663 20),Z4002⟩,⟨Z808,(R u101 Z1892 101),(R u57 Z2924 57),(R Z4140 u107 107)⟩,⟨(R u93 Z1054 93),(R Z2195 u171 171),Z3263,(R u93 Z1054 93)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u71 Z1161 71),(R u101 Z2304 101),Z3382⟩,⟨(R Z410 u137 137),Z1421,(R u121 Z2519 121),Z3896⟩,⟨(R u7 Z725 7),(R u106 Z1749 106),(R u62 Z2762 62),Z4033⟩,⟨(R u20 Z879 20),(R u101 Z1937 101),(R u60 (R u57 Z3002 57) 60),(R u20 Z879 20)⟩⟩,⟨⟨(R u20 Z157 20),(R u120 Z1212 120),(R u106 Z2356 106),Z3469⟩,⟨Z499,(R u94 Z1540 94),(R Z2591 u122 122),Z3941⟩,⟨Z769,Z1818,(R Z2829 u56 56),Z4072⟩,⟨(R Z916 u84 84),(R Z2034 u56 56),(R u57 Z3116 57),(R Z916 u84 84)⟩⟩,⟨⟨(R u7 Z304 7),(R u121 Z1271 121),Z2406,Z3644⟩,⟨Z548,(R u93 Z1582 93),Z2644,Z3965⟩,⟨Z791,Z1868,(R u120 Z2895 120),Z4109⟩,⟨(R u20 Z973 20),(R (R u106 Z2164 106) u122 122),(R (R Z3232 u64 64) u191 191),(R u20 Z973 20)⟩⟩,⟨⟨(R u7 Z340 7),Z1353,Z2466,Z3752⟩,⟨(R u93 Z631 93),(R (R (R Z1631 u28 28) u64 64) u160 160),(R u120 Z2679 120),Z4007⟩,⟨(R u65 Z840 65),(R u101 Z1899 101),(R u57 Z2928 57),Z4147⟩,⟨(R Z1072 u69 69),Z2230,(R u120 Z3310 120),(R Z1072 u69 69)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
