import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s2478513 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (lf 24741763391493) (lf 55531042086981) (lf 139104127590605)) (node (node (lf 9887797121270329483268) (lf 13087506460) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1400875) (lf 663569) (lf 141304224653533)) (node (node (lf 99516071190661) (lf 12482895930) (lf 99516071190661) (lf 99516071190661)) (lf 797232803100295312) (lf 68725718556749) (lf 3522845)) (node (lf 6375596059) (lf 16980123829) (lf 1062977070778040484) (lf 3440973))) (node (node (node (lf 4630585349) (lf 12080701492) (lf 4630585349) (lf 4630585349)) (lf 95119098552453) (lf 1477224662940811272) (lf 131407076245678)) (node (node (lf 2214731789) (lf 11274936360) (lf 2214731789) (lf 2214731789)) (lf 59926672416781) (lf 1531274456545771588) (lf 141303956119745)) (node (node (lf 100615582834835) (lf 16644571200) (lf 100615582834835) (lf 100615582834835)) (lf 12550856883) (lf 8265136760400524181660) (lf 3457321)) (node (lf 53328528793629) (lf 35738356211759) (lf 1071984270166769830) (lf 3293535))) (node (node (node (lf 1105927) (lf 15301640199) (lf 1105927) (lf 1105927)) (lf 56628540203047) (lf 1053962173398220994) (lf 811059)) (node (node (lf 3422724115) (lf 123156845821996) (lf 3422724115) (lf 3422724115)) (lf 7449600047) (lf 2039961) (lf 3482023)) (node (node (lf 1261025489527668744) (lf 14228774996) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 11437260579116744491030) (lf 1585320401457348640) (lf 3408183)) (node (lf 87046201075363972919820304) (lf 106115691372703) (lf 136355080093924) (lf 3539301))) (node (node (node (lf 2751602697) (lf 13087473688) (lf 2751602697) (lf 2751602697)) (lf 26940786647049) (lf 1695823) (lf 16980599003)) (node (node (lf 29139004497941) (lf 16644472884) (lf 29139004497941) (lf 29139004497941)) (lf 35737416605737) (lf 14698569883) (lf 3211543)) (node (node (lf 981886983952629915) (lf 125359358771296) (lf 981886983952629915) (lf 981886983952629915)) (lf 1414162721943142426) (lf 15504007331) (lf 3522881)) (node (lf 2885984291) (lf 1153027620231053472) (lf 7315742765) (lf 3539313)))) (node (node (node (node (lf 1204357) (lf 3473791) (lf 1204357) (lf 1204357)) (lf 29140078338053) (lf 125908377182341) (lf 1067481769849749676)) (node (node (lf 385055) (lf 123155772080156) (lf 385055) (lf 385055)) (lf 58827831861283) (lf 6107603027) (lf 7986864223)) (node (node (lf 117108525670533) (lf 125356808634426) (lf 117108525670533) (lf 117108525670533)) (lf 3959857203) (lf 105181121517887267174711324) (lf 3277089)) (node (lf 86441664369572614550798358) (lf 12148121757) (lf 1892455) (lf 3342675))) (node (node (node (lf 2483200005) (lf 12483354682) (lf 2483200005) (lf 2483200005)) (lf 125905424130181) (lf 1477237857751433224) (lf 7449944113)) (node (node (lf 5435957257) (lf 125355600674856) (lf 5435957257) (lf 5435957257)) (lf 11068532859376786243596) (lf 1531274456545656852) (lf 3187075)) (node (node (lf 12282159251) (lf 14227767363) (lf 12282159251) (lf 12282159251)) (lf 12550824083) (lf 6510338139) (lf 3309867)) (node (lf 18143888220177) (lf 34638576148527) (lf 7047274597) (lf 3408225))) (node (node (node (lf 581639) (lf 2031623) (lf 581639) (lf 581639)) (lf 100616656707747) (lf 5436448781) (lf 2056403)) (node (node (lf 14161191059) (lf 138550008840236) (lf 14161191059) (lf 14161191059)) (lf 12819226795) (lf 16711950489) (lf 3547567)) (node (node (lf 10805780631) (lf 15302516836) (lf 10805780631) (lf 10805780631)) (lf 11437512784544503480342) (lf 15101304993) (lf 3522871)) (node (lf 123708011454623) (lf 35738356162593) (lf 7315742763) (lf 3539303))) (node (node (node (lf 92919001325701) (lf 123155503644696) (lf 92919001325701) (lf 92919001325701)) (lf 10920940888539839889416) (lf 909391) (lf 1135045110511911098)) (node (node (lf 46732801155093) (lf 12214362166) (lf 46732801155093) (lf 46732801155093)) (lf 4362477613) (lf 53332555817045) (lf 3375385)) (node (node (lf 51129237020685) (lf 126459138850916) (lf 51129237020685) (lf 51129237020685)) (lf 12953542837) (lf 59930162274341) (lf 3342663)) (node (lf 11208532131) (lf 811075) (lf 8389501029) (lf 3539315)))) (node (node (node (node (lf 1335431) (lf 10201653272) (lf 1335431) (lf 1335431)) (lf 88253503491431971867082756) (lf 1035941177349128326) (lf 7449960551)) (node (node (lf 1433745) (lf 138548935098396) (lf 1433745) (lf 1433745)) (lf 837765199746654370) (lf 14698586323) (lf 210014640652382)) (node (node (lf 7822122132367603810436) (lf 12885450816) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 3691405347) (lf 139103053766813) (lf 3309861)) (node (lf 12819095707) (lf 864793395117523100) (lf 108203214782563847118798886) (lf 3473749))) (node (node (node (lf 9463472261) (lf 1597575) (lf 9463472261) (lf 9463472261)) (lf 6641602578041397330052) (lf 1679555) (lf 1657385143260479536)) (node (node (lf 82209907429036952849055752) (lf 98967589650476) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 3288719403) (lf 1728711) (lf 3260675)) (node (node (lf 13745439023113) (lf 15301640259) (lf 13745439023113) (lf 13745439023113)) (lf 169328347856932) (lf 15101321435) (lf 3178801)) (node (lf 53328528777233) (lf 4228341791) (lf 860261) (lf 3514795))) (node (node (node (lf 1630343) (lf 85772107743256) (lf 1630343) (lf 1630343)) (lf 127005875314855) (lf 100344827939109294114897932) (lf 1728691)) (node (node (lf 1220629) (lf 12080144436) (lf 1220629) (lf 1220629)) (lf 8781505959783715651750) (lf 6241869907) (lf 3162383)) (node (node (lf 32437673631771) (lf 2031823) (lf 32437673631771) (lf 32437673631771)) (lf 104465887019174) (lf 6778806307) (lf 3522875)) (node (lf 123708011454621) (lf 1441187619047604256) (lf 15906726115) (lf 3457387))) (node (node (node (lf 1155085) (lf 138548666662936) (lf 1155085) (lf 1155085)) (lf 128104447402149) (lf 1958095) (lf 25502392412)) (node (node (lf 86321931657363) (lf 123157516910646) (lf 86321931657363) (lf 86321931657363)) (lf 3288670225) (lf 51133398294557) (lf 3490073)) (node (node (lf 10478164982626875768844) (lf 138553901154406) (lf 10478164982626875768844) (lf 10478164982626875768844)) (lf 12550840493) (lf 13134550210374361710628) (lf 3457353)) (node (lf 1351717) (lf 1859779) (lf 8389500973) (lf 3219847)))) (node (node (node (node (lf 873787397950718084) (lf 11275395112) (lf 873787397950718084) (lf 873787397950718084)) (lf 125905424130211) (lf 7047094341) (lf 909359)) (node (node (lf 1695903) (lf 102265856147496) (lf 1695903) (lf 1695903)) (lf 59926672416811) (lf 14698569875) (lf 1720439936224313406)) (node (node (lf 30238247673875) (lf 116561118134336) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 139103053717709) (lf 3309863)) (node (lf 8191210140627843104918) (lf 35738356244535) (lf 131407143526599) (lf 3178845))) (node (node (node (lf 10000375941) (lf 14227767303) (lf 10000375941) (lf 10000375941)) (lf 56627600613411) (lf 1925327) (lf 974947)) (node (node (lf 7674638256168252833928) (lf 11543273516) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 3154468903) (lf 2040021) (lf 3350935)) (node (node (lf 10330320810210796666888) (lf 2031811) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 169328347742228) (lf 53332690051105) (lf 3473717)) (node (lf 53330676293657) (lf 106115691405495) (lf 136904835916005) (lf 3391845))) (node (node (node (lf 1677795333) (lf 100065759117336) (lf 1677795333) (lf 1677795333)) (lf 6715398561535624495238) (lf 13758931085) (lf 7986798647)) (node (node (lf 29139004465171) (lf 116560312827956) (lf 29139004465171) (lf 29139004465171)) (lf 3288719405) (lf 12765570287955625000986) (lf 3293455)) (node (node (lf 10404369013426501148690) (lf 125358553464916) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 855784546461073558) (lf 15504023779) (lf 3408193)) (node (lf 8265006124671624773784) (lf 141300197744817) (lf 9224444023324234498218) (lf 3441009))) (node (node (node (lf 24740957888517) (lf 100066027552796) (lf 24740957888517) (lf 24740957888517)) (lf 1044931881915957412) (lf 6510223437) (lf 141304224768237)) (node (node (lf 117108525670547) (lf 138550679928886) (lf 117108525670547) (lf 117108525670547)) (lf 106114751783081) (lf 53332555767837) (lf 3277083)) (node (lf 4228128799) (lf 16980074669) (lf 125909316706469) (lf 3195211)) (node (lf 29140078338083) (lf 5167947781) (lf 59930162339885) (lf 3441021))))) (node (node (node (node (node (lf 286739) (lf 3383707) (lf 286739) (lf 286739)) (lf 55528357437477) (lf 46734412128261) (lf 139104127590573)) (node (node (lf 9887797121271134789636) (lf 10469629980) (lf 9887797121271134789636) (lf 9887797121271134789636)) (lf 32438747504683) (lf 6510223377) (lf 17249050861)) (node (node (lf 117108257235077) (lf 13893058618) (lf 117108257235077) (lf 117108257235077)) (lf 864788446912544912) (lf 51132995575837) (lf 3522847)) (node (lf 4228112407) (lf 12953428125) (lf 1044961022799544484) (lf 3490125))) (node (node (node (lf 1409392645) (lf 12214255623) (lf 1409392645) (lf 1409392645)) (lf 125905692598437) (lf 12101532530699875680264) (lf 7449976937)) (node (node (lf 5435957261) (lf 13892911144) (lf 5435957261) (lf 5435957261)) (lf 59926403915789) (lf 1531274456545771540) (lf 141304157634784)) (node (node (lf 100615985504407) (lf 138551351017536) (lf 100615985504407) (lf 100615985504407)) (lf 12282388643) (lf 9298167940976811344028) (lf 3506473)) (node (lf 35736342749209) (lf 4362592311) (lf 1071983720075411622) (lf 3318163))) (node (node (node (lf 73735) (lf 15301927012) (lf 73735) (lf 73735)) (lf 88858040197222780681601030) (lf 1679437) (lf 679987)) (node (node (lf 1812127763) (lf 125355869110316) (lf 1812127763) (lf 1812127763)) (lf 11879702695) (lf 16711950549) (lf 3490053)) (node (node (lf 84122774184073) (lf 15033172047) (lf 84122774184073) (lf 84122774184073)) (lf 11437512784544503578662) (lf 1585320401457250336) (lf 3424567)) (node (lf 88521357631641) (lf 105015911309487) (lf 136355080093864) (lf 3359079))) (node (node (node (lf 2751668233) (lf 10201194520) (lf 2751668233) (lf 2751668233)) (lf 10920688686960707141640) (lf 663631) (lf 16980598971)) (node (node (lf 46731190542357) (lf 138550545711156) (lf 46731190542357) (lf 46731190542357)) (lf 26941055115281) (lf 16846119067) (lf 3227927)) (node (node (lf 981886983952621714) (lf 126458870415456) (lf 981886983952621714) (lf 981886983952621714)) (lf 11584834533905444192282) (lf 15772442787) (lf 3547567)) (node (lf 2886000675) (lf 565315) (lf 68726792478821) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1335429) (lf 1335429)) (lf 55528894341157) (lf 954875284410613892) (lf 1135037413930401964)) (node (node (lf 9961593105864873607174) (lf 125354795368476) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 10994520702001000833058) (lf 5704933395) (lf 7986864191)) (node (node (lf 117110136348821) (lf 126456320278586) (lf 117110136348821) (lf 117110136348821)) (lf 3557187619) (lf 139103322218715) (lf 3326241)) (node (lf 10805829783) (lf 16980025517) (lf 61029808365607) (lf 3375445))) (node (node (node (lf 4630683653) (lf 12885426183) (lf 4630683653) (lf 4630683653)) (lf 125906229502117) (lf 745549) (lf 7449747505)) (node (node (lf 3288604689) (lf 126455112319016) (lf 3288604689) (lf 3288604689)) (lf 11879686315) (lf 14832804037) (lf 3195139)) (node (node (lf 12282224791) (lf 14228676692) (lf 12282224791) (lf 12282224791)) (lf 6863008549520194945170) (lf 6510338079) (lf 3391789)) (node (lf 35736342732825) (lf 34638576148511) (lf 860263) (lf 3440993))) (node (node (node (lf 1122439) (lf 2031751) (lf 1122439) (lf 1122439)) (lf 127004935774371) (lf 5167947789) (lf 2056371)) (node (node (lf 10403111059) (lf 100067638165556) (lf 10403111059) (lf 10403111059)) (lf 12819226791) (lf 136354475966616) (lf 3383707)) (node (node (lf 10268876937) (lf 15435874383) (lf 10268876937) (lf 10268876937)) (lf 105015642841255) (lf 1859683) (lf 3359035)) (node (lf 88521223381137) (lf 1441187619047604256) (lf 7449960491) (lf 3359083))) (node (node (node (lf 92919001391241) (lf 125354526933016) (lf 92919001391241) (lf 92919001391241)) (lf 10920940892388331929608) (lf 1712335) (lf 2072701)) (node (node (lf 29139004465157) (lf 13087719478) (lf 29139004465157) (lf 29139004465157)) (lf 3288702993) (lf 68725987057755) (lf 3408153)) (node (node (lf 10477894764999764770828) (lf 16644866148) (lf 10477894764999764770828) (lf 10477894764999764770828)) (lf 12953542829) (lf 13134568226422340206660) (lf 3375433)) (node (lf 12013838499) (lf 1614019) (lf 7315693645) (lf 3252619)))) (node (node (node (node (lf 1335443) (lf 10469212167) (lf 1335443) (lf 1335443)) (lf 88255274378863047984037892) (lf 5436399685) (lf 909419)) (node (node (lf 1695889) (lf 94569274638376) (lf 1695889) (lf 1695889)) (lf 1053944579064430763) (lf 14295916691) (lf 210014640652350)) (node (node (lf 7822230220957885309074) (lf 13087801408) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 3691405331) (lf 139103322218709) (lf 3211559)) (node (lf 14966579355) (lf 1135012671697289372) (lf 108203214755541699262988326) (lf 3490133))) (node (node (node (lf 10000343173) (lf 1695751) (lf 10000343173) (lf 10000343173)) (lf 1368103) (lf 1794253) (lf 1657385143260282928)) (node (node (lf 10805715081) (lf 100067101294636) (lf 10805715081) (lf 10805715081)) (lf 3288719399) (lf 1630359) (lf 3285391)) (node (node (lf 18143619768329) (lf 15302418532) (lf 18143619768329) (lf 18143619768329)) (lf 169328347856916) (lf 15101321375) (lf 3375413)) (node (lf 53330676293661) (lf 4228309039) (lf 7047258153) (lf 3539297))) (node (node (node (lf 1122313) (lf 92369177608216) (lf 1122313) (lf 1122313)) (lf 100617059360931) (lf 14027432133) (lf 137454121795762)) (node (node (lf 15944596496403) (lf 13087703092) (lf 15944596496403) (lf 15944596496403)) (lf 1450033) (lf 6241869851) (lf 3211535)) (node (node (lf 32437539397651) (lf 16912449615) (lf 32437539397651) (lf 32437539397651)) (lf 104465887019158) (lf 7181492323) (lf 3277119)) (node (lf 106113677861009) (lf 1441187619047604256) (lf 15906726059) (lf 3285391))) (node (node (node (lf 24740152582149) (lf 92369446043676) (lf 24740152582149) (lf 24740152582149)) (lf 128104984289447) (lf 1712209) (lf 208915598770268)) (node (node (lf 99516071190675) (lf 125356540198966) (lf 99516071190675) (lf 99516071190675)) (lf 4362477585) (lf 68725718605853) (lf 3522841)) (node (node (lf 8117288054694580748428) (lf 16913465468) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12550840477) (lf 13134568226422339960868) (lf 3490121)) (node (lf 24741763391523) (lf 1613893) (lf 7315497005) (lf 3375485)))) (node (node (node (node (lf 1089541) (lf 11543085063) (lf 1089541) (lf 1089541)) (lf 125905692565667) (lf 5436383241) (lf 7449960551)) (node (node (lf 1695919) (lf 105564391079976) (lf 1695919) (lf 1695919)) (lf 24741897609229) (lf 1744981) (lf 141304224751841)) (node (node (lf 30238650343447) (lf 123158187999296) (lf 30238650343447) (lf 30238650343447)) (lf 12550840499) (lf 121510330736797) (lf 3375401)) (node (lf 1318945) (lf 35738356244527) (lf 1071984270166999238) (lf 3211615))) (node (node (node (lf 11074183301) (lf 14228185172) (lf 11074183301) (lf 11074183301)) (lf 30239724216359) (lf 1794243) (lf 974931)) (node (node (lf 1204243) (lf 13087637548) (lf 1204243) (lf 1204243)) (lf 7449468971) (lf 1745049) (lf 3424517)) (node (node (lf 1261025489527685140) (lf 16912449603) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 99517749035156) (lf 53332689952801) (lf 3506485)) (node (lf 53330676293649) (lf 106115691405487) (lf 128108608659625) (lf 3424613))) (node (node (node (lf 2751537157) (lf 102264782405656) (lf 2751537157) (lf 2751537157)) (lf 8486285992611741450374) (lf 15906611405) (lf 17249018089)) (node (node (lf 46731190509587) (lf 123157382692916) (lf 46731190509587) (lf 46731190509587)) (lf 35737416622121) (lf 14967070931) (lf 3326223)) (node (node (lf 102815008792731) (lf 126458065109076) (lf 102815008792731) (lf 102815008792731)) (lf 1531963) (lf 15772459235) (lf 3440961)) (node (lf 8265006124671490523280) (lf 141300197744801) (lf 1941613) (lf 3457393))) (node (node (node (lf 42334217674757) (lf 102265050841116) (lf 42334217674757) (lf 42334217674757)) (lf 1044928033423917192) (lf 5436448785) (lf 17249050875)) (node (node (lf 117110136283283) (lf 105565599039546) (lf 117110136283283) (lf 117110136283283)) (lf 106114751766697) (lf 68725987057741) (lf 3326235)) (node (lf 6375612447) (lf 16980074653) (lf 130307766132901) (lf 3244363)) (node (lf 55528357404707) (lf 6778691653) (lf 68726792233005) (lf 3473789))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3408255) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 29139809902597) (lf 125908377247941) (lf 130307497500845)) (node (node (lf 253969) (lf 13892812828) (lf 253969) (lf 253969)) (lf 32438613270563) (lf 123159329751244) (lf 17249050845)) (node (node (lf 117110136316053) (lf 116560715481146) (lf 117110136316053) (lf 117110136316053)) (lf 1466419) (lf 68725718556701) (lf 3178785)) (node (lf 6375596055) (lf 16980123821) (lf 1062975421309026468) (lf 3227987))) (node (node (node (lf 2483134469) (lf 12214919222) (lf 2483134469) (lf 2483134469)) (lf 99517145063557) (lf 1477237857080344584) (lf 7449976913)) (node (node (lf 2214731785) (lf 116559507521576) (lf 2214731785) (lf 2214731785)) (lf 11068262641749675245580) (lf 1531270608053633044) (lf 141304157438144)) (node (node (lf 10671562903) (lf 1695811) (lf 10671562903) (lf 10671562903)) (lf 12282388627) (lf 9298167940976408625308) (lf 3522857)) (node (lf 53328528793625) (lf 4362592303) (lf 1908841) (lf 3342687))) (node (node (node (lf 188423) (lf 15435874311) (lf 188423) (lf 188423)) (lf 88859811084653856798556166) (lf 5436448837) (lf 1666396739890462770)) (node (node (lf 5570256915) (lf 126455380754476) (lf 5570256915) (lf 5570256915)) (lf 12819243183) (lf 15101239449) (lf 3514795)) (node (node (lf 10268893333) (lf 15034081376) (lf 10268893333) (lf 10268893333)) (lf 11437512784544503578646) (lf 1585320401323032608) (lf 3473719)) (node (lf 106113677910173) (lf 864796144299262110) (lf 1925227) (lf 3408231))) (node (node (node (lf 84122371432581) (lf 13892780056) (lf 84122371432581) (lf 84122371432581)) (lf 10920940892388331929636) (lf 647239) (lf 16846250171)) (node (node (lf 29138736029701) (lf 102266795671606) (lf 29138736029701) (lf 29138736029701)) (lf 3288703017) (lf 9224371956933029675162) (lf 3277079)) (node (node (lf 1286173) (lf 16644833376) (lf 1286173) (lf 1286173)) (lf 12819325099) (lf 1876069) (lf 3211591)) (node (lf 3422871587) (lf 581699) (lf 59930565189677) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 3539327) (lf 1597573) (lf 1597573)) (lf 55528357404677) (lf 1630279) (lf 1135037413527748780)) (node (node (lf 1187975) (lf 126454307012636) (lf 1187975) (lf 1187975)) (lf 10994736874783114616866) (lf 12470404363979179180050) (lf 7986733119)) (node (node (lf 117110136283269) (lf 16644522042) (lf 117110136283269) (lf 117110136283269)) (lf 3557187603) (lf 139103053766869) (lf 3457315)) (node (lf 12819112095) (lf 16980025501) (lf 61029808136231) (lf 3391829))) (node (node (node (lf 4630814725) (lf 12886007872) (lf 4630814725) (lf 4630814725)) (lf 125905692565637) (lf 12175328519692063703106) (lf 7315529777)) (node (node (lf 5436088337) (lf 16644374568) (lf 5436088337) (lf 5436088337)) (lf 15906218155) (lf 14295802005) (lf 3227907)) (node (node (lf 1253401) (lf 15033172035) (lf 1253401) (lf 1253401)) (lf 1482805) (lf 6376087583) (lf 3457325)) (node (lf 53328528777241) (lf 4228341815) (lf 7047274537) (lf 3473761))) (node (node (node (lf 1237127) (lf 16912449543) (lf 1237127) (lf 1237127)) (lf 100617059377319) (lf 7315628109) (lf 1859795)) (node (node (lf 12013756563) (lf 102266661453876) (lf 12013756563) (lf 12013756563)) (lf 16040452263) (lf 1794139) (lf 3178765)) (node (node (lf 720660063086346376) (lf 15436734566) (lf 720660063086346376) (lf 720660063086346376)) (lf 100617327796375) (lf 6913040483) (lf 3391803)) (node (lf 106113677893785) (lf 175926223028272) (lf 13355938164705535475754) (lf 3391851))) (node (node (node (lf 684626317392527492) (lf 126454038577176) (lf 684626317392527492) (lf 684626317392527492)) (lf 10920940892388331913224) (lf 1695943) (lf 208915598770268)) (node (node (lf 46732801187861) (lf 13893025846) (lf 46732801187861) (lf 46732801187861)) (lf 35737416572945) (lf 53332555816989) (lf 3424537)) (node (node (lf 10478164982626875818004) (lf 138553766936676) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 12953542813) (lf 13134568226422340206628) (lf 3408201)) (node (lf 11476983971) (lf 1630403) (lf 7315693613) (lf 3449251)))) (node (node (node (node (lf 1597587) (lf 10470088732) (lf 1597587) (lf 1597587)) (lf 95119098552483) (lf 4765294601) (lf 909415)) (node (node (lf 1302663) (lf 98967321215016) (lf 1302663) (lf 1302663)) (lf 1417261) (lf 1794259) (lf 210014640521278)) (node (node (lf 7822230220957885309060) (lf 12885549120) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3959840803) (lf 123709890928797) (lf 3227943)) (node (lf 12819095703) (lf 1135009372759752860) (lf 108203214782563847118569510) (lf 3539285))) (node (node (node (lf 11074084997) (lf 1105999) (lf 11074084997) (lf 11074084997)) (lf 25841275035683) (lf 1925325) (lf 1657385142991847472)) (node (node (lf 11879456905) (lf 102266124582956) (lf 11879456905) (lf 11879456905)) (lf 4228259887) (lf 122059885166742) (lf 3293443)) (node (node (lf 18143619751945) (lf 15435874371) (lf 18143619751945) (lf 18143619751945)) (lf 1387137825643986964) (lf 1008928926708908190) (lf 3391797)) (node (lf 35736342700049) (lf 4228309023) (lf 7047258153) (lf 3342691))) (node (node (node (lf 1140924421) (lf 94568200896536) (lf 1140924421) (lf 1140924421)) (lf 127005875298467) (lf 15906513101) (lf 974951)) (node (node (lf 29138736029715) (lf 12080242740) (lf 29138736029715) (lf 29138736029715)) (lf 26941189365801) (lf 6376087635) (lf 3244303)) (node (node (lf 50031738724379) (lf 16913129596) (lf 50031738724379) (lf 50031738724379)) (lf 100617260679318) (lf 6913024035) (lf 3350935)) (node (lf 123708011454609) (lf 175926222913568) (lf 16040943843) (lf 3375473))) (node (node (node (lf 24740957921293) (lf 94568469331996) (lf 24740957921293) (lf 24740957921293)) (lf 128104447385737) (lf 6510223437) (lf 208915598770268)) (node (node (lf 117108257235091) (lf 126456051843126) (lf 117108257235091) (lf 117108257235091)) (lf 91880723694654925561987088) (lf 53332555767885) (lf 3195163)) (node (lf 2214846491) (lf 16980074677) (lf 130307766132963) (lf 3539273)) (node (lf 29139809902627) (lf 5704884293) (lf 68726792429645) (lf 3391869)))) (node (node (node (node (lf 1409359877) (lf 11543830572) (lf 1409359877) (lf 1409359877)) (lf 125906229436579) (lf 7046995977) (lf 7449927727)) (node (node (lf 927837191354318982) (lf 11274838056) (lf 927837191354318982) (lf 927837191354318982)) (lf 59926403964965) (lf 51132995624981) (lf 141304224751809)) (node (node (lf 10256524826167014998022) (lf 125357211287616) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12148170915) (lf 139103053717661) (lf 3408169)) (node (lf 18144022470681) (lf 35738356244511) (lf 1071984270166999206) (lf 3244383))) (node (node (node (lf 13221666949) (lf 15033171975) (lf 13221666949) (lf 13221666949)) (lf 56628540153895) (lf 1925315) (lf 974899)) (node (node (lf 1543675923) (lf 13892943916) (lf 1543675923) (lf 1543675923)) (lf 4228243495) (lf 2040033) (lf 3449251)) (node (node (lf 1261021641035644936) (lf 16913031292) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 1499191) (lf 53332555735073) (lf 3522869)) (node (lf 87045020344130017658339344) (lf 106115691405471) (lf 136904835915945) (lf 3457381))) (node (node (node (lf 22541666230281) (lf 105563317338136) (lf 22541666230281) (lf 22541666230281)) (lf 8486322024707295297670) (lf 15906480269) (lf 17181909224)) (node (node (lf 46732801122323) (lf 125356405981236) (lf 46732801122323) (lf 46732801122323)) (lf 3288719401) (lf 16846151899) (lf 3457297)) (node (node (lf 837756402579759250) (lf 16644735060) (lf 837756402579759250) (lf 837756402579759250)) (lf 1414164371814629418) (lf 15369789603) (lf 3473729)) (node (lf 1335331) (lf 17248559281) (lf 7315742821) (lf 3482023))) (node (node (node (lf 42334217805837) (lf 105563585773596) (lf 42334217805837) (lf 42334217805837)) (lf 1044931881915957384) (lf 794705) (lf 139105067180253)) (node (node (lf 86321931657349) (lf 12482797626) (lf 86321931657349) (lf 86321931657349)) (lf 97318390276241) (lf 53332555702301) (lf 3391773)) (node (lf 2080595991) (lf 12953493677) (lf 128108474179749) (lf 3260747)) (node (lf 55528894275619) (lf 5704818693) (lf 139104127639781) (lf 3506557))))) (node (node (node (node (node (lf 1106053) (lf 3441023) (lf 1106053) (lf 1106053)) (lf 55528894308389) (lf 125907840311429) (lf 1135037413930598572)) (node (node (lf 385041) (lf 116558702215196) (lf 385041) (lf 385041)) (lf 58827831877675) (lf 1728595) (lf 1153060609606910172)) (node (node (lf 99516339626117) (lf 123157785346106) (lf 99516339626117) (lf 99516339626117)) (lf 3691421747) (lf 68725718491165) (lf 3211553)) (node (lf 6375858207) (lf 16980123805) (lf 1062977070777794724) (lf 3277139))) (node (node (node (lf 4630618117) (lf 12482723847) (lf 4630618117) (lf 4630618117)) (lf 125906229469349) (lf 1477237857751449608) (lf 7449976881)) (node (node (lf 3288473609) (lf 123156577386536) (lf 3288473609) (lf 3288473609)) (lf 11068532859376786292772) (lf 12544200348022960848916) (lf 3162371)) (node (node (lf 12282175639) (lf 1695939) (lf 12282175639) (lf 12282175639)) (lf 12550824099) (lf 1826911) (lf 3195179)) (node (lf 53330676293663) (lf 4362592287) (lf 7047274597) (lf 3375457))) (node (node (node (lf 319495) (lf 15436144742) (lf 319495) (lf 319495)) (lf 88859811120685952352403462) (lf 6241787981) (lf 2056419)) (node (node (lf 10134659219) (lf 16644407340) (lf 10134659219) (lf 10134659219)) (lf 16040468655) (lf 16711852185) (lf 3522821)) (node (node (lf 88520954929289) (lf 15301640271) (lf 88520954929289) (lf 88520954929289)) (lf 11437512780695877238806) (lf 17248821469) (lf 3506487)) (node (lf 106113677910169) (lf 1581121) (lf 7449976939) (lf 3457383))) (node (node (node (lf 92918464454789) (lf 116558433779736) (lf 92918464454789) (lf 92918464454789)) (lf 89464347790445215167578120) (lf 778319) (lf 16846119099)) (node (node (lf 46730922074117) (lf 105565330604086) (lf 46730922074117) (lf 46730922074117)) (lf 35737416605713) (lf 1810525) (lf 3326231)) (node (node (lf 51129505521685) (lf 138553498501216) (lf 51129505521685) (lf 51129505521685)) (lf 9224227823600260169882) (lf 57731139018789) (lf 3227975)) (node (lf 87650737709102135901454371) (lf 680003) (lf 68726792478765) (lf 3473779)))) (node (node (node (node (lf 1204359) (lf 10200743943) (lf 1204359) (lf 1204359)) (lf 55528894275589) (lf 12027736546106338197510) (lf 1957999)) (node (node (lf 1302673) (lf 16644276252) (lf 1302673) (lf 1302673)) (lf 129204227498147) (lf 1745107) (lf 7449862207)) (node (node (lf 6641530511650192507012) (lf 138550948364346) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 3959873587) (lf 121510733455517) (lf 3178789)) (node (lf 10671579287) (lf 16979959965) (lf 108203214782563847118798918) (lf 3424597))) (node (node (node (lf 78582687194285503361908741) (lf 1105987) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (lf 125906229436549) (lf 1695949) (lf 1657385143260479568)) (node (node (lf 5436219409) (lf 138549740404776) (lf 5436219409) (lf 5436219409)) (lf 11611185293) (lf 990909030104334484) (lf 3252619)) (node (node (lf 18143619768341) (lf 15033983072) (lf 18143619768341) (lf 18143619768341)) (lf 1387137825643986964) (lf 12913153249393756454942) (lf 3522861)) (node (lf 35736342732817) (lf 4228341807) (lf 7047274537) (lf 3490145))) (node (node (node (lf 1368199) (lf 16912539772) (lf 1368199) (lf 1368199)) (lf 127005338443943) (lf 7315496973) (lf 1859763)) (node (node (lf 7748434236364146507923) (lf 105565196386356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16040583343) (lf 6376104027) (lf 3195149)) (node (node (lf 1269787) (lf 2031695) (lf 1269787) (lf 1269787)) (lf 105015642742935) (lf 7181475939) (lf 3440955)) (node (lf 106113677893777) (lf 175926223028256) (lf 16040960235) (lf 3441003))) (node (node (node (lf 756683911430455428) (lf 16644243480) (lf 756683911430455428) (lf 756683911430455428)) (lf 92919941079177) (lf 1827023) (lf 25502392428)) (node (node (lf 46732801122309) (lf 116560447045686) (lf 46732801122309) (lf 46732801122309)) (lf 4362477609) (lf 68725718605909) (lf 3473689)) (node (node (lf 10478164980977407000588) (lf 16644882534) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 16980123835) (lf 107598382910851810972958756) (lf 3424585)) (node (lf 8338730055520019054755) (lf 1728707) (lf 8389501005) (lf 3187075)))) (node (node (node (node (lf 1597603) (lf 11274616839) (lf 1597603) (lf 1597603)) (lf 99517145063587) (lf 5436399625) (lf 7449927727)) (node (node (lf 1433735) (lf 100066832859176) (lf 1433735) (lf 1433735)) (lf 26941055131685) (lf 1728659) (lf 210014103650366)) (node (node (lf 1237015) (lf 13893107776) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 139103322218701) (lf 3260711)) (node (lf 14966841503) (lf 1564735) (lf 128108608413863) (lf 3359067))) (node (node (node (lf 13221568645) (lf 1695879) (lf 13221568645) (lf 13221568645)) (lf 30239321546787) (lf 1794255) (lf 1657384043480219696)) (node (node (lf 11879587985) (lf 105564659515436) (lf 11879587985) (lf 11879587985)) (lf 7449485359) (lf 1843413) (lf 3326211)) (node (node (lf 10330320810210796666888) (lf 2031683) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 1387137825643986964) (lf 1843297) (lf 3424565)) (node (lf 53328528744465) (lf 96111964126363120197550110) (lf 860201) (lf 3375461))) (node (node (node (lf 22541666164741) (lf 98966247473176) (lf 22541666164741) (lf 22541666164741)) (lf 127005875364007) (lf 15906480325) (lf 974903)) (node (node (lf 46730922074131) (lf 13893009460) (lf 46730922074131) (lf 46730922074131)) (lf 35737416622125) (lf 6376087579) (lf 3260687)) (node (node (lf 10404368998033204142098) (lf 123159530176596) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 104465886920854) (lf 106993846205060452603936802) (lf 3375425)) (node (lf 8264866511433774596240) (lf 17248559295) (lf 16846250155) (lf 3408241))) (node (node (node (lf 42334217707533) (lf 98966515908636) (lf 42334217707533) (lf 42334217707533)) (lf 792726454291169416) (lf 663629) (lf 208915598770268)) (node (node (lf 99516339626131) (lf 16644489270) (lf 99516339626131) (lf 99516339626131)) (lf 97318524526761) (lf 68725987057749) (lf 3244315)) (node (lf 2214846487) (lf 12550774941) (lf 130307497681061) (lf 3162443)) (node (lf 55528088969251) (lf 6778626117) (lf 68726792429613) (lf 3416479)))) (node (node (node (node (lf 2483101701) (lf 12080021511) (lf 2483101701) (lf 2483101701)) (lf 99517413531813) (lf 1477237857751449668) (lf 131407344681134)) (node (node (lf 1187857) (lf 13087604776) (lf 1187857) (lf 1187857)) (lf 26941055082509) (lf 51132995510293) (lf 141304224555201)) (node (node (lf 10256632915856606773254) (lf 126456722931776) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12148170899) (lf 139103053652125) (lf 3424553)) (node (lf 35736342749213) (lf 4362592315) (lf 1044962122311188646) (lf 3277151))) (node (node (node (lf 13221798021) (lf 15033491552) (lf 13221798021) (lf 13221798021)) (lf 56628540137507) (lf 1925339) (lf 811091)) (node (node (lf 1812111379) (lf 116559775957036) (lf 1812111379) (lf 1812111379)) (lf 7449468967) (lf 1843353) (lf 3457285)) (node (node (lf 1261025489527685128) (lf 14227767375) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 34638307581975) (lf 1585320401457348688) (lf 3359031)) (node (lf 87046200935750735069642768) (lf 106115691372719) (lf 136904835899561) (lf 3506533))) (node (node (node (lf 1677860873) (lf 10201096216) (lf 1677860873) (lf 1677860873)) (lf 1384489) (lf 8707854109071898083468) (lf 16980599019)) (node (node (lf 15944596496389) (lf 126455917625396) (lf 15944596496389) (lf 15944596496389)) (lf 4362477615) (lf 14967070875) (lf 3490065)) (node (node (lf 981871590655615122) (lf 138552693194836) (lf 981871590655615122) (lf 981871590655615122)) (lf 1414164371814629402) (lf 15772475619) (lf 3506497)) (node (lf 2617548835) (lf 17248559265) (lf 8389501035) (lf 3506545))) (node (node (node (lf 9887797112474236461060) (lf 10469531676) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 1044931881915941000) (lf 6510223377) (lf 16980599021)) (node (node (lf 99516339658901) (lf 13087752250) (lf 99516339658901) (lf 99516339658901)) (lf 106114751733905) (lf 68725987057693) (lf 3490077)) (node (lf 4228112411) (lf 12953493661) (lf 1062977070778040516) (lf 3342667)) (node (lf 29140078370853) (lf 6778560517) (lf 130307900350637) (lf 3539325))))))
set_option maxRecDepth 524288 in
private def p2478513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ec2514b31806a0532597c47d0c6d14962ac859a8a4714942198522965b18f431d8b2292fb1cdc19948299052027239bc73712fa19c2595c309066d2ca63f786a700092c7e0708b1e964f267c3f94b25933e1c6a591c333137e128a590c48f095d1dfe27f8670885b1dfc2164b1f86661cd409b4b1d81d22c5a58dc2070b6609b258cc13f154e0f5258bc1410e6a0cca58ac307068d2c4e28684e4962311fc2134a2986aa0d4c1658a28961f125c0674b0d960a299c3384b0b8c9a168a584c39706b11ef63de856c960f154c2aa8986960b13dc2514b03860e0cc2580c11b0232264257fc23306a92b2e1fd8aca95fb0cd457dc64309452be629384b4944b2a3c390ca250e412bde33a8af594ce128a579c66f15e327b431b47318b7e160a17ac2f50e62022a577c7bd0ad528ee0d685448f7b28ec3de46ed8dda1fb4516c7ab15b11bc651686f095db17a433746f38fda1bb2364c6c90de51b4e369808a95d7260c3b64ae98e6a0502573c54d0b1d2b963ad874315311b06360872095c709441a849978c96004c063899706aa0b2c1a94995932a09b238fc7ed0e3d116622c858495c3038c55e4adf84da0f4c4cac9950e3d2b7623e81b908520f4c56dc9950edd2b6623e854495af04a41aa477b8ef610b256ac1ab079d2b4e5098abe95a306e4177806304da2b3e0a089c38e421f74377478d93861e32566c7b90e392b2e2a6856a956b197c323859b156a167a564c3fb0b6215ca563c1b902752b160768ac389f22afa560c5710c7e129255fc3fb09512af60d68ab895770fcc2544ab980c6050255bc12706a52ad6166861e956716ec2c04ab181d212920a3c14704ed2abe3008580955b09241a8477d880a1612359c42d0d661df2555c23b07520d0a554c7b10de12a9e4ca86ec8d7b1cdc35e8aa58ff219d2551c309136d2a7e5448229153d2a8618c8354953f09ec2c0858308ae00dc2054a9d8b6e11f42134a9b824e0d5254cc659047a0d0a52fc3ad0cae297c3374a978b7609e254ac045008e0d1a503c63d140d2676183899c952708f42d78268952306e44fb866e951f03a419c4a8d83a60bfc1f04a8b8b7e08a413d4a89845210242c14a8782460272542c3a3079927064e0874a9003200440187328eef09442ce46a98d521ddc2164a8386120cc2540c54d0ad929fe3f886aa94fb0bcc53dc4830c6d29e6184833714ef26b4337497d8fda1fe20edc657074618542d6897c83b3076404781da94eb029c05283d294e7064c26f853494e303a41998643094929be2a686550b2129b631e869494d72384103896a858f0b34163827c94d3268c1e84a678ff21e3e3f6878e94cb195c1d683448ef3122427784a68dff185431746c58ef210b235cc6c50dfd0666113833a82b7056c0cc43bd8dce10b435c877e87770eec1de4a63860e0cda530ca5b14b221c252fc69514bb27743f94a5b89ee151252cc69d0cb9295e18283070612216442d8a5587720d4a529c24d0139263e2a6898e94a326fc2524a4f844609fa526ca1107a9292e30a8590949315642bf4a478c06160237ec7f70df929161ea8a4394220ce2520c5590b0528fe2fb866e947b17c4511c2a9144619ba51dc7dd0ff528e617d821f04fd28de124832306a928d63de86c10e720cda519c335131f263c2b843bd877a0272518c7bd0fba1e42517c24d077e0d5a516c7b10ff928ae1628a29831a0272513c2f9049a09f2512c6c10e711c06364870094471fec396c7dd0e59288617c809c943f18dc2b98a1d8fae1ee63fb87b8943713fc0b84a198a9a247a50bc6e1142b1fc437a472b8fee1caa509c54513e327c43c64a1193061d62507c6e1141b1fc4393492b92560062505c83b128202723ddc7ed0f7523fe47f88290031282646788e30d3a23822c5c58b0d251c5e3e98716940f27941e64a058d22280e4ee87a69403266438d49ff875a1a524fec13b0e7f1cfc40186e893f7022c21686d30fe21de2365c73f0d961d5c1e749f98b7219724fbc9a307a926761d1899d079927d63af87af8f621eba4f9c5410feb1fd44f8c7f70f5127be1d183ce93db26843eb49eb8eba27a636087db13a9279e4ee87d493cb272434949e387a627264e488008e931b243a449e18b7e16024efc4090b092776401880093b70c641a949d98cc6194a3e1c7c30b21275e2ac85bb0b39275630a863093a706ac1ea49d18ab216724e7c8070e871fb43a149cd863209441a8859f0b42157c167861e939706e41e949c990061d5a4e3c3330e7b1b2439e49c5827a1cd639a89c38fee1baa4e0c8030fe526fe3c9873a937b141433847e38fc619124ddc1f10b0126e63b486db81161ae436d49b783fe0cc24dac20b066126ce1f984a49363081c19849af861219d419989ad930a1fe23c9c6c50f2526ae1848332935306e44d249a793460f3a4d2c3cf0ce2268e3ac89a18fee1fd24cfc8030f8526761a1899b8eae2666401873e932f006412d80c706a926563f6875a932705c40b6807902a605444c8c00501161aac3f886d28d5f0014356c6af0d59263e39c898d8fba1ef24c5c30706651d86364876093131fdc3c64987800a10b435687eb0ef5261635e873693071fdc39a47318da21fbc3984981921224144bfc3fb094110f621e801892fb08f44bdc5910c820d0a4bcc2410c2e16424bbc47909fa15124bac2e90799) (ReplayFast.packedGroup 6 0x216c42b885110de234c5bec38110b9234e1cc82e1079a1d7c3d788d3125712f443443a9917624ac1d48b7c96ff08ec5bf4b918f3e12121d4cb91171e0ea44484b91971e0ea443b838110f92e3e47d890f08330e0446643a988322de4426893b12a6248c35089670b6e0ea220cc419109a24ec4a9865d0b4a0ea45b7c4bd12cd0ea603180e309f206b455e86e90dd61bbc3a586fd0d8205c45b780750751106625e8b8f1722018c0d684f901c6050437486eb0dde1bcc3a586fd13121b043d58171095215042a2807507c6119c1c0881f08312e460d684f901c620ac488891500c62af437486eb0dde1bcc3a586fd13121b043d581710952151403a841988322dbc1d4c993075222025c7c91b0702236a495c92b171b24f4447492b85c224f443d881310fe0e6403183cd0eae1d6c3a589dd0de612f444481b9125604fc06b80e702362e2e187865706ba0d7c34a828509ae1ab25c4c017002a1f325c3c69d0d36246a5c2c30f0dd21bac4cc874b0dfa0d0c4408171046e01d44c94b83850626425c0c05d00ae0c3c4cc874b068622045bfc23716012df64908973070223825bdc3fd09512de6071869d0d36246c27c8b77835a1bb455e4b75827a1ba44cc852e96e70b9431b4b718c6e0f9638f87d885ab018c38d876b16de109c21483e508ca0ff4580823b05aa09aa5b7c23703e609a24dcc4651372103a5b6c2e90c6d2dae07184f90a8a12a423183e316012c4e2dc855914cb160c2c084570815265e142835c927b038c0d5892b92560e6445a82e11273018c499c3d5125f2a9c0a0492b879e249e3ad86f31571234e27c81b315b122ee48288d910ce22944af895d11de221c45f88d3127e24a41cc8ad503560b843ab875b0ebe1d2c379871f110212f44ab8063157a04fc06f891311762c02489c07508fe1b42475c20304d9234e1c08918917708dc0f98262913f195c1a14881861e0a0c1ae486189fe06cc0b6483f914222744c8483b925a250c41e899090630b7c2ef89fa902b0c1c3f483331007260c3a0432786520c9c21d47f786160c3435747f188b6115c25747ef80ce02e236cc529085a1acc36c86b70aa21f8a3f6c5e911511fae32884ae8fd30c1c1a247e7860e0d0a3f2c0150fb51c3e1f584ae84272ca4357870f0ef617d410947dd801e265a00cc83f00311f4642787d08f9f20443e747cd90961f323e5c8250f951f1e41687c68f6320843d847db907624aa3d1c8150f451e8642187a08f2f20643cb4789903a1e223e9c66114c9110641b844087db01441f6441188da10423aac8370ea9103e23283e5081d11064188440802f005c220400d801a110200ac0150881006649780188fa324f400c47cf90c200623e6c93900311f2e47580188f8f244c00c47b191a600623d1c88100311e8649980188f2f227c00c4789917600623aac927003110ee21d801887db0fb400c43ef87de0062218c43100310fae1f5801887e30fc400c46b78eaa1ada385c7550e151bee3aa86fa8dcf1d54373408b8f46022a002c7a300091d9e3d187a08d631f4c358448d8fd6123238ac7eb0e291b8e3f586e28ec71fac3b346c58fe21b12355c7f10d551b3e3f886ce8d8f1fbc36341898ec60622017c763005d1c963b187248e5f1d8c39746bb8fda1aea3b7c7ed0edd1e063fb87808dbf1fdc36f474d8fee1d3236ac7b10da91b463d886d08d6b1ec435a47738f621dca381c7dd0e05079e3ee81e681631f7405846bf8fba1afa3c3c7dd0fb51e163ee87c68ee31f743b8470d90061c3226cc80309b119163f386448f071fa432247818fca19122e6c7cf0b991c363e585cc8e071f442e646df8f9a173226cc79709b112363c2848c8dbb1e2424646d98f0e1232228c78108a11b563c1845083cf1c340f341898e060622058c6dd01611b4636f80b081171b6404546c78da2022a361c6d5011500be363802e8d771aec01746bf8d7e00ba35ac6c3005d001635a80048d631ac400246b78d6e0012568c5b715a1265e00a8996960301145804a9f801a2a7a4cec65713392c1e1f48b0692f319644bc4a6589222c4a297c30f14c9091e02382468487011c1214245808e0912246c3e709191216233852e881f0124207411f808a047a08ec0450239102e1f5840a80df012c037406d809601b2235c46b0909096e027825a84b3013c12c425d809e097229ac46f0a69187e238861e8c4311c4310441187da1042539c46f14e52da630a854d0b212d9e11189088daf1b5c0454a7f800a29fc370497d8a0a25f25b2c30d0616081435746ab8d5600125b1c06704ed28ae3fc866e8ea31d8c3a8474b90061d2a05bc0b714552d862ae81ee96bf19042b64b5d82520d4a353c00504261a9c3f7870e8fc7200c3f147b582ae0d822abc0050aae1adc3aa87b48e4f03744c8428f851e07ba356c157000a1ab437b46f58fe21bd43938b5b82ae000c1464b5982560d4a57dcafb06652d5e3388b55935a0ce25a9caf50ce120a6481882896a3214c103886a8e0b1c140454b4f8ab2168a5a6c08b037a1c1636887ef0e092d2e111858696931854485497d81da25f236bc7d30dad2d1e10388c28f87200c3e14b45806e160a5a1c47108da1682529c35306a2048c5294b41849a0d4259fc397167b183c3494b3b822e0d5a59cc3c1077e027259bc20b03fe22a2510c2ff14412cd603580b89667)) (q (ReplayFast.packedGroup 6 0x2ae41c3887b03522c0403c832e810f021404383ad1242195c437894f12ba24dc1c288c705ca0e0447080e903fe2a8c40a87330e722e043608b32970b00345c446bb870e223a228c385118d0d8e04586d70e521be4146815706c5100e294852b13f5080602e81b7028101ee32b830f01c606b427c8b0b170a04ec5c0814080ef14bc08c807316fe080403d407385ca01740db848302821bbc058807700e6261a03dc52f02362dfc36d8057085a11e427a807b08061aec2284b7580c62cce2db826c961713e40d689b70cae1ba43c587a7166625dc2a085450e8614a440386930c2614ac24189fa85c72c2c25a42a3828204ec02e8b00810f021404382a3075a0b8c5ba432f87fa1afa171c30f05c60e1445f81ff065e1bac1c3888701c22af454ac4bd12ad0cbe4c1832f070e038444342e38cae0c3c1c28bcb0e66277434a846713321f9c11b852f023604643498a950e721cb4360873b0f5e1e4c554874b136e184c1c3835d06be135c5c584850f361e7c50a8a0d0dae055c14682e300ba01d40ff826d0c460aa25c5c6570d2a0c3c1af84d708ce14bc08d8119152a2ccc43a8157175e1be402b86d7036e2c72599c537035a2cca5bacb8b123203a448a89110cae2dd445b81ff15462054399873917021b0432e85a517bb0b941364b75897a2dd448d4b8b8d3a2e1c5c58b7512312e9e24584a296eb0c3c4db80e90cae018c2db847d16ea046c5d38a990fce247c1198bd9123a180c2dc85590b0216740f8860f066a20043494bd9840e0fec19a8aeb08512e9e031882b0e8a1d0c5d38771100e06dc54e86930c2a26e2151c3ad05460e045ec8bdb897a236a5ecc38111b22e541c38876979b005c00a800d0f610a8e5e682a317a312f448d42a3916e24645e88657122a2444415830f05ca26dc1514bd7802e005400687c697170c3c34e8b87123220ac4888915116e0b9432b89b717a20a8e5d38a990a5e0d0c08c823700c616dc23e8b8b17aa1b043c380b104da0a8c31b4bd588fa1eb437788090a8a2ae434984e909ea039c3098986974f1d143a3877115522e9a5e8c30f136e195c1728915122220ac0d281b70db62f4454c852f16fe26e409982010b6e2a741368bd38e4a1dd25e8c2e5122a24443a287430f0e201c34a86930a5214ec309842d0be62f3e2db8636979b0e2c5e4c385119d2e2e031852f02362dfc4dc80e717152e36507814096b71d043a1874d100e0d7c1ae86950d26135c2e58b5a971705045078a9c936f195c11d8619068622064e78692810f21741c083ad10ae0e1442a830f10ce26dc399874b10c6203c42f8881070e21440768087034213e449541a18e761ae4399874b02e201d44cb8992810f0e1442a830f136e24ac39989990e960e1442a888110c6203c0d881a10dae1b94187852f06be054c08e4085810a2574437890d07322e2c074808697170214437895d12e623845c5838d17192e2e042897313df0e2c47043a9820e03dc3e64085875202144af8871121e03a41cc8087971626aa042c307010a241442d8087116a2f2c17089830eb22a12043c307071e2f2c43d898303561d644f74085860e0e640438bc117922f2c41c8929127e22fc5cc81ff0eae0cbc4cc874b13ba03840728084978321545cc8759130626da043c307052a2f041c78bc91796221c070832f040a021a5e5c0e906652f261cc8b8a97830e641838867071e214407683331717260c3ac893d85de0f321d4c3a912be21c448788e3178223245c5893d11212e2e438839917321d5c4cc874b0eb61bcc4ee8953127621344af8165097a259c03181b9027e050408c8b8a810b14bc08c8084978f080c5e2c5ed15912e2e0738085971602145bf4bc19782257a5e1c06305de16dc56e4a4187e60fec4b685b9045629025e0c39910e20e245cb8890977f14dc3524a0f8ee21bba1d4c3a9071e283a5dec06304c52eee23c89fa9773045c25a4bb783720bbc5d6408787320c3c41c8929127e221c56a86570eae26643a589dd0a5e2dfc1a1835d0d2604640438237176b172c5d9c0050e520a32507ca0f07512ec61438986975f21fc5c543a987522ebc1c688cc975f2ebc1c68856975f0e641c688b111b22e643ad875f0de61dbc3d784bd11b606e45d24a1782ae285c08e4bab8eb61d7c0dc8baa975b0f4c3ad875f17571bcc5d4c76f174f1ebc5d2c0630b6e11f455c8ba38852127e24f854497432e6446081b905de0f4a5ccc2e107990ea619e83a8972b06b427c86ed15c1280654c8a0104c92dfe1d68657061e14bc5bf8342941f2e5414a8b9910b6214418783990cae0bbc542875713321d2c4ee852f06860d7c1ae8693047608dc0a981510b960a34507811c97332e644878b9f871623325cec017002a23fa5cccb9910ee0e2c4484b9b802e00543d14b9781c606ac5cb4b9981c606ac1cc8b97924e2b52599c0e3028204ec02b805d172e13e42a284a908c60f8c5bf8b3306852e5e496894316fe227a5cac8d90716257a45dc06315391f9600b87e4875322ec1d488951132225c43988af115a24e45c9c381113524e642980e3073206ac56a87590eb61d7c4c486f30f5e050425e88a709f2151420d84a8875322ec1d488c9116221544598939070222da49cc93d10e90ea645d83a9119623e442c887912720e04473493981c60b84469c1ab12710ea645d83a910e2) (ReplayFast.packedGroup 6 0xc245c3869d01d22fc45f985a50b72247c031847d0c2a18d43ea87e113ba1c943648b3b80ee09ac09e839704662cea5f8c3090d3a03a45f88bf3923a081c19a87390d82018c58d4bf1861203a45f8806316392de634e838f16f221f25f8c309170e1a74199873915a2247c5f7c5b708fa0cba568c7390f0e1ccc4ee85ad0c2a195431a853b0d212aee34d80e905de2df448381b905de03a455d8bef15a224225f7c5a50b72242c5f3c61517512aee07482ef03722fb45f389090c060e3c52283d510f607c43ac84f90b0e262455d4bed916a2fae0ff8a4497d30e941d386c297cf03a4568c20715a12b3e5678b1a96fb2df44d543bd81c613e41de8ae097931ee43b64bab8f2226342b8444f8f8215c21dec6eb13122afa043c08700e601ec5d5844f119e23345e488b10cba0b942d2838710ee038c46a88d1097a0ef446d444f975601ec1c5865d0b4a0e041c688b710fa0b9422788fa97cb1c943648bd4889f038c48a8911097a246c1dec1ad09f2018c23e85450f661eb438086c90f0e05b40b881390c6e18d4061815102aa113c08f85c707792eae03d82ef17562394466865d0b4a2f7c177838d07aa06ac43d4be383720f525d5cbab00f52f8630085fd179b235c5e64b5b8b4a2d6c5efc75b0de61c7c0318bd497b3080c2b64bd5863209b413581f104660cec1aa80d1022e04f25d5cbab073e2edc5ed4bab85de0e3425e8bc107aa1d6c3798bab11122f3e0718ab8978306e40d58888810f01ec043869d0d362f025d4c47d0c6a1f843ec87df0d922ea25e0c8fb120e12c60dc82ef17560f52043c69d00e601ec04388e7141212c434e891f0c2a16b45c3847d07160e3445b887d05ca06b427c8b0b961618d25cec319043a08bc3e3812917392ef607184f9094512c6258869d03e20e2c34188b71526080c48e44b1970e1a742db84b1123a0fec50f838b116d12c634e8319105a245c19fc559067e12c45d7c67b0ca52eb61cf89e393c601da043c08700f52e761a983550596096a549c5590b721602043c087073e0bbc34d83cd0eae2eac4ee807712c527264e483cc810f0bbc34d8087173a2a4c46d896104062e861c588c0973b0bbc5c7c0630b6e09b4360875d16b5021e2ac85b9010e07c43418580810f16e4177869b00c616dc13687230d821c7c3b9875d0fb2021c23e88db073e0e2c5d04a9383720e7c5d6439b8b36167c166861e80f7216c03d8a93073621741c288550cba07fc25e85a510d22e3c43583fb143f0b942f6847d143d2e3e32e85a5070a21540ff89f910da0b9423e83090c2a18d43f0873d066e03b41c3885097170fec2b84b898d6e2e0627484f508590e6e177839b16a22a0c5bec9830eb22d6e1cf83cc87370bbc1cd886d156b0e7c1e68727939201da1cdc2ef10c6203c42f85b9097a21a42db847d065e1d7439c83cd07aa2a0c4d5839b073a06ec0fa82050e4d2a4e184869d10ba0e7c17783cd17821d5c3ac89dd130601dc541886d03e22d44520c5590b72291a03dc85b10ae01ec42b8a9316fa19742d284bd10d211f455a886b13f229044364b0b8fbe1ebc2a24a41878e0e7c5204ab5956a2c2c31b8a1d15912a4e1728a929617080c5494ab58bda2a4e1c5885480f701ec42d4a4190ba0bbc43486150b5a01dc40489b78f0e11f431a43638c261b1219fc5b90ab20c6455a859f0b36194c12a82570c3e125c1f785cf045e1602043c559010d0cbe2ac87710f0e021e31b86350bb6183c2bf859b07e60216206841e80f71a7442e82ef073e0f343af87af0d3621a434e885d08fa0e3442884f90366151203bc6550c2a1a4a039c085010e257c438890f12e601cc03b807a847703a419a87390d82018c54980e9066a1cec39c8aa90ee61b0410080630b6e2ae41348a9d034a08ec4dc4077897a01dc4b342d58b6a0fec560407b9246238c03d82a381c60a8a03dc4bd00f6259a11bc4f5080501ee48783ad1246238c4a9893b109a08dc03d82a386fe224211bc3ad0cae238c187895312762134464832f153214bc1a18971023208dc4fc865d12da16940318a4108fa10a43b5876d0ee227744c48bd50d2a14e455f407392e6248c350896700ee28241bf807301c6224203bc95312762134151874100ee260c55142a381d20eb432b830f15320d0c4b8823300c616dc23e8bd912da15642dc859d0b3e183c2068693153a1dbc403407781d20c3c1d689b70cae1d043a389990e86260c3a6898915522c2c403833504021a5434981f5040a14ac294861305460d8c29c8ba680e7248c18783ad136e1a844b3865712a624ec426833f16b614bc1a18119046e16dc23e82d513ba1a5434985290c2601dc03985f308050b56374820105a92d6e1728953127621343a287470e861e1c554880704021a543498613080617cc23c8bce867f248c3508967075a195c187895312762134464832f153214bc1a18971023208dc0318a410b6e11f4214876b0eda1dc44ee898917aa1a5429c84a8865f0c3c1d689b70cae1d1c4cc874315522c2c40382010d2a14ac04586d70e521be45ad4087810a021c47d890510b60e145c788b5060e03a40ff83350e761ce455486c1065e0e1419f88b4966700345ce433f85ca2ccc19f8bbc9667018c09e432f870a22d40ff830701d20cd439c873b15521ccc4cc8385116a240447e8657068a0d0c11d823700c6))) (q (q (ReplayFast.packedGroup 6 0x30860d1839d079d30765ad8b6b0275303624484cf09452ebe24484e90a5213625bec48b14ff29fc08f4b6b830a30325adc17902f61a5249cc7050381224e23484670d211c5e1f383e90fc50d8e2958c0c867f18dc318847906c50b561d786190d2501ee609857308021b12039c0731132229445788ad00f61c5c44b885305aa0cfc49c8236867f06ac19f42d590a60b5444a4717913201ec44b889b07020eb432b88a5061e214c44a80e9070e21cc19988150e6626643a589dd06860d7434982bf03c61c5c07483330e761ebc3c984bd162e229c02c805f16d51c5e0d681a0846f195c1cc830f079e1d5c4cc874b13ba14bc1a1835d06be1da434a86930232046c15f81e309ae055c12287170df101ee44c807b112a22944298237172601ec44a865d0342229442981b9175e205c449423791322ebc11b4893912622a45be8b5a91270e7c2dc88ab0ed220343b08892975f038c19fc38d10e508de34e889b0d36229c23e81b9073e227440b88a1067e121c3218b7d11522ebc45585ab0ed21854406880b10121d843a887af0f0e0f441ae85430a8a08dc3174baf863215645d74b7d8c7e190c23e839f0372227440b88a107f616c45be8769101a201440587610ea226243dc87af07a20d7455f856b0a8608de17982df0b9208da5bec5b107f611f41cf81b9102e2df4449c3d105d20e2c4494b7d8c76190c3ab875b0e9627743b7835d06be1a543498429083e0aec0c0805f13710cfe32d869b114e11f434e889b073e205c5ad88a9067e22ac2d587690c2a203440288090ec226243c383d1094a18bc17483f30bb6224c1158586867f0c644518819067d2d6e23e839f07f616c4252878b0f2a1e444c489dd0ec21dc43d4876907a2107c2a182f305be2c2e29589b8931f17ac3bd407b914a214c03d82d511351da61cf807685ab0b540d0453b87f6263c19b407b80f6068625e88a680f70c2434e8385112603a444e8817114211f403d82d305b20f841c3839710e613e40d6854503421e9c19b874b052e0d7203dc3090d3a19741c2889308fa1694074807b0fc21cf419b8b3713f222ac30a8ad105470e1c439407b8c6e18d42f688a913f21854455407380e601ec151897285ab03a45bc42a391f2243c438895f0a762df432e82a312460bbc5ad42a392be2df443882a305ca1da2151c2a30cba169416a896d13f20dfc4b888910c2a2dbc568c1ad09f211f458542d595a22dbc2d282d496fb2df417282ef11920df44914bfd88fa2b4a5bec87116fa248c1cf8087810e0f325bec87105461a844b38b7d12da0dfc44881ad09f216dc23e85450f5a1e1c31a861512e216e41974b7d90e21a844b385b315a20b5603183fb08fa10a43b689890f720b52568c2030ed30df4464453b921e21c44af88e301d21da45be887117f61ccc4ee853b05a60f841cb807712e227e4568453b97f614ec5b74bfb86122f2a568cad112d91da6438895f11c603a4487876916fb2df4491476990e2257c35089670ed20b944648b9507062242568c30901d22fea3b4c6a112ce243c471830910e2257c07483330a7703a44a9884d0e661cec39c89dd15521dcc36087870402018c2db8ab9153a09ac568853b0ed2103a597c5b7165d01ee03d890d17fa307260fc65512dd3076437895d11c203a460e8b7d12413076437895d182e238418480e9070a0ccc60c88c69837185432a8690983307fc5ff4c1785ca114260ac5430c561a5a609c5dd0a9e15b2608c48909d2128a29dc1a50db60af430c86350a761a5a607c6130bba18c2606c3b10d292df61778b7c97fb2434437895d07020e34490888f17e30e7c5cb4bdf829e149c2724bcf8c2a01dc59dc9e70c61234e0d58bce80f701cc03d890510ce23bc46988d906122cec48c88d9070a22fc0ff82e517fe0cc259dc9051676219a5eaca1106612e3e1cf8b988fcb00343f24b3b91b20bbc59d88bf03fe2e3a59dc38f110e03840d58bf0957729044ac49bb85de2dd2469c90510ce234c1c588bf0cba16941c0838d05ca246444381ab17be0f52469c69d0d3624644ab81b9073e0bbc1e980878eb61bcc38f80630b6e2f5203dc07300f6021a461c5710f821efc39e8793066a190c558407b80f6234c0748bfd157626ec19c873b0e721e4c4c68b3b05ca230a59dc07b01d2234c5fe8abb1376303255dcabb17fa19742dc8b3b05a60b9445b88b5118a0c245e583e10e660e5c600c9dd00ed2cee32e85b90b4a03a460081ff116a22cc462830900c62f2c399873b0e72277455486c1167530365ba871d13060ce2605c30918132ffc5e54c07872e01da602c2e51801300e119811706b130065478bff8e721b045ba4bd7922e2f5a5fec385071e21f45ca8bd097f7081c5e5873b0e721e4c4c682d491870b544614bf9951e1cd455c4bf781d22fd64d589830eb22e6e1cf83ce968f00345cd49bb83fe2d1a469c8d313752fce02280430279234e2d282ef01d22fcc0318bf5071e234c43d49bb85de03a44dd8bf703562fcc484887b040e0e3c45a8a8f0bda1ce44c68ac897ef2fc44848207148926ee1778abb01d226ec0d58bf310f6018c2db838f17eb22d40ff8a8f0e4209b25f9c2ef01d22df25f6c1ff16e926ee5f88bed0c061a1c522864713752fc652689aa96f30e7c4d581b914220f3a55dc69d1576239c47d869d17e20b945bc88b697e3) (ReplayFast.packedGroup 6 0x242468dc223152534661d282df07a5345e3b88787083e18d416f89b89a2b11f429586150c32184c4dc840309ea0fd42a28cd9083d2b7623e81b905e6017c5d186350c2a1a3c48583d315ba1d741fd832f12112e8e3f087d90fbe1b243b787af174605024c7c5dd131d344e182835099e733cc3d94d11880626e41fb841e9a1f201440588090f721dcc3c38571085218d40f8805305a609da686c55f0ca52eee2418bba97f303a45fc4cf581c22af266bc03f08152e7e5d5841911f6335c17488b5173e33d4685c4b9120933d620c88fb097a241c0dc8cf5113219742df890908fa335c17488b507f631dc3d4854509f20e3c43d4cd799ae2eaa684cb491a0f16f432e4cd7897a241c23e8cf51132106447d81b919ae19742d285bd169218d266bc41919ae23ea682c9f507a5340e23e85b70c693406508833299ff1d7c67ec7af15b126c618389b099f71e1c5974cf599ea33e62d2865c99eb33d45d54cf79312128a67ac41911f60bbc25e89070372335c20c88fb097a241c0dc8cf505de0f543ac875b13061c7c3b78cf7121233e432e458d88fa018c31a832f04d62a742c6890a99f316e4485847d00c618d4135858d153933de2f688b507160e3c466887b040e038419c4cf59756106447d84bd120e06e4177847d19ae18da679c76107a9106620c8bab8982216a20cccf3113212e420c890495a71eec3ec86fe822b038c08a441994b216fc48483fb0b7a242c2a685a5097a241c20c8381119a0e1c1c2887b116a13e41058bab157d04560d684f915a5044e0898009022933ce25c8cf312091066074841899e733cc1c3887a99e712f45ca890699e30d1c39f813c99df2414263885a99db0b945ba4ceb81d22052674c72516e9230e07488c295cb0bbc1d18ae51509339e0dc82ef00c611f42db81410dde1bcc3c3875b0f5618d41e9868f0a8533964bc8b0099c709e413d80b500d933860d6813a99bf0e8c472499b9532266c1e94be78b5a0bbc0dc8be699bb16fc32e4cdb844a085c47f4cd98ee21eb266bccc707a9335648185fd0c022cca669c5590b3d26564ca83d48ce719cc4f6863299a3069c1e74ccf868e0d0c35881830dca0472666c9bf0665332e0dc8b1c99930f4431b8cc78f0e1d7257ac0e30a0a2bd44de4cc5934619ba661c3cf14222fea291c5470a4524be0728a4507aa007c4974cc1841e0cd265fc30707460d1265ec7570eb61d744cf86f30f0e163c0a084170c6931de4c1898914e1295618c835094a30c8452a48c3840e230c320863f0d9f294419a417f897a31da040c16d02e205fc04086cf0da5076e4cc899f03b5230e10388c297fb13e40d680e317f931de4b384f9035a038c63b88af197732ec56c4c778b7e31da65dc7b30d922ae263bcbfd12d9015e02b80df02812a1e59c835106a6095c54345e58bca31da65cc323064a0faa65bc31106261aaa65ac37f10f5279e34889e70c5d12c62588cb3897a241a658c66f13da18c2657c5e9040e29dc54744b18962241264fcc9f0bee32b64c687fb0cdd32ae33789ed0c5d32a62f48207194f19bc4d68330994b0c6409f8141022e03441aa8c8b046607c41314ca3895230441fa89fa98ff038c2828c7f1379328639b8bfa993f17dc5ec42cd8b3e166c16682588f1b1e3409e4c9d87f616d464dc56b0c7e128264cc35f0186325e1ae835f0b92055c37d842c98fb12242778c7d0ce132562f882e515e52816502853e992723041c18888992312f44b14c8f897a23025d2c5b70b122a4c2ed8ba4991b13dc63f866c99170c6419d49d385de274a644c9bd0fea321a62dc483036e296a5d2c06309ee11f433687ff0ff21fec3fe86c90ede1e1c3d78ba5153a18dc62d81a505ba26e20cec151033a05b2643c47d035a296a642c5e90b66018c1fd8c84961711f42db866d0ff21fec3fe876f0f0e1ebc54e86370c5e14fc16e82f10c2a2c2a642c4f708fa19b4214876f0ff126a627b89a899070c3c1d68a99139e01da4fbc9f70ce132064d08670975f05545d74c7f8ff21e3c2544c7d8ff21e3c2504c7b82620d1a63cc48b094931c66348c7098ef153c5ec439d82ee06142a04175873a05d41e74317862e122c3c0417582ea0d7a555c30f15550eae187811b075531d6119835098e71dec2a886ae8f6b190c24587b498e30b6c4fd81a3074e0f3a16dc2db074a0f32637c3ad0d2531b61b0835d02fe055a635c489094131a617681b507a9319e309869298cb0dfc1be887498c705f41af4c61911203dc083801898bf140462ec5ef0cd9316e17880ad0c6d316623184670a7d1f2e18f87ca98af0f9c1f184a083ef15440fb4c5580be0502629c1b50d85300e601813e98a309b40ef826a987330e42ce4c4f848e09aa601cc0304d50eae1d5834480f7304c03d85eb0d8931362f585dd0ad210b435b848b01ae1292625c5270d2931260dc83ce8fcb25043f24aff84d2045c57f4c4780ba06a40a04c4584661642621c11706a5310617282ef116d30fe1da83b30da530f63fb877a83ef07dc2b64c3b8362151261cc23303e2099219fc637067e120c3694c3783660f3a61ac717061e23a2619c4e90a8130c60228043027d30be1c0838d10f911162238445095130b61c5838d10e930ae1f783f10ca530a623184670a85309e23c84f50a7d30963558712981b12240aa84f1181a1362611cc0d0909)) (q (ReplayFast.packedGroup 6 0x3444934cdb85ca2bc2565cd39119a0334683890b0cba3374484807b121e17a42d284b9120a2b2c3df879307f60c6469880d1191609c456b8cda95d32ba419c4d4786720cc46a2c0e50fed350e36986c30d5635063fb80d5066534fe2f4820716361c744c18d3d8f7234ee5af83309a73342c03d890f098212f442d89071a6f13dc69a4af195e219da4c0c5e90aca126c27b8981154b1e3c5524d3581d219c43ff87f90e7a1e3c57d4d338bc61dea698c07b121e12a427b8cb291870fec4614d2f840e34b665685729a5716cc10382649a531c94177806317ca2c6c4664d27874a0e9c4fd4d258b5a185c31a4d238bbe19ba690c8310cdd347e30c861313f52d9619c8b6506652c3627b8b0c93e727cc3384d1b93ba1a5268bc73d066134562af861e99ef0f3c553813e99df00cc01d827a99af00dc01f827a99ab16fc1118278990f11f463ac5ab0dfd2f9e03d890f0be22e8e1be88b48b4316f42d04b9f859e0f125b4c141027e035c08f4b2d8bc619ba066c4b9019a24123bbc61519551d4e67b87a8819b01ec4878b6911f61a8448384f70982216c41388fd120219c43fd87fd0f0e1ebc62d858d1132033423e85450a7e0edc0d28529121216fc3a985db0bde177c2f889fb116a18641118635152616ac4854753876e242457986330b56183c48585590eed0ede2f485b115e50336260885b16d223ec03d890f0d42241c27b86710b1a22643fc87bb05a6033448485e9076e242c314c5a715950ede03d890f0bd216f4128827903e22b22066c2d30982216c5b488fb00f6243c350890709ee19c42c688990ffa1ebc62d87fb0f0e1fe43b787ff0e7a1fcc4ee833d104e23f448085bf08fa321c2a2853f034a14a45cf8b2d0dae1d4c1db80cd00ee184c31489b913f60fd420f40cd8c5e16ac349890b0c7a09445e580cd04f12cb630c82d9056a319434988cd01d22cb25cfc07b121e209c47e89010bb617bc2ef85f1080622d415a822300ee2a4c485458d8d42241c03d890f0ffa1ebc62d87f90ede1ffc39287fb09ee209c47e89010cb611f42db8063190a14fc2148b0b12120fd42ef858d05ba100a5b4cb691965289651289ba96d313045b4885a8b1b1e1c2db858c96d306e403d890f0972241423e84f714b62d9e64087a88feb1fd433b4b4b80ee17a452e866e964f2c9c3374ae78cda1fd429f4add8b4e195430a8ae694df169c5b449fd8bd224224fac72518ea09aa4d3c66f0746269a4e4c615196123fe191825506b11b1e4fe87e88c8b3404624449f8e921eca23cc9f50a85106654981e599ae15fa03fc6c70d9a01fa03dc41911f612f4483807b093e11e40f283a70a56069c322868188fa150a322c7a70f6627743b086970c520f4a23cc07b173e196c25e841911f6241c23c84c10972216c48281b90b6216ac2db84f51212242c44c85450ab223fc3d98645116a1d8417483d2893f01ec5cf865b097a106447d8907099a14a423e849f0f52262425c89050b6216ac27484891212242c250855919aa0fcc2bf449f8a8614fc0dc84e919dd079603d8b9f0cb612f420c88fb120e11f42d885ab0b6e242448588990ab20794309849f11fe22d417484c10c8a216c0dc868091ff180c68d468187a6331c319449f8bb6178454982231169079648589090ab2241c23e882711fa24043bd86c50ec6079426084b9081e216c48281b90c8a127c201861905be34643ac875d13061e1c31985db152607c41138a8f1199127e0dc847d05e6017c1e9875b0ebe1bcc3b787af0282127c2104645872e0e8c472825106ae1056259859e83cb24242ac88271202105436981bb05e6150c3d387b3133227743b081e507a6167c1cb83a311ca12cc1ab4415874a186416f81eb93921a5a066c227119901ee5cf865b097a106447d890700f603340dc8baa819b11f42a187a70f661eac4cc89dd0ec21dbc066860f0c2a242c0f581e511320bbc1ea41eb8b3a16842ac840d1212107c25c83fb12090796119825111ca195c1d18a6d068503362a187ad0f0e1eac3b787a713ba267c34b863507460b4c17782e911ca226445a81e500a610a40668d0a83cb09f413f823304a2088c4858a6f1211033631a82ef11320fcc1fd81e5121101ee5cf865b097a106447d8907104e23f44808527098212e442d8905037211f456e8d1500f60fcc1fd8909082a242c2ac857f0b06176c66a86810cf218bc24a84e51746194c03180cd03d6226411488fe882b0fec48483f507e6240447e8827097a241c20c88fb03722b7468a847d0caa2f9c44c81e50faa1f845d1899f0ec2105468c858f0aa6100a0f2c6350c5e0ba42ed8b4b116901ee48088fd104e12f44838b9f0972241420c88fb0982216c0dc865b15ba345423e85290a56345c5f3889903ca1dc44c68787085218d402982d305d20b7c13f88b50da607c4111807b1211079644c865508fa06e441388fd12021d743d688091a32151436186d309ea1c5436280770aa60e5c1d188e51a3e10a402981e50b22267c3ea86350c5e0b4c17485dd16ce09fa0f2c6ef0466090c1ab81e5022e191424e813a9a3f154c3b5876f133e1f642c886350c5e08cc16982e90bba09e45b3cb671169347620f858f133e1daa68bc90111fa209c68a847d0a56242c68b875d0f5a151427a8d191372100c20f876f0fb218d431782ef05d2176c2ee8899116a) (ReplayFast.packedGroup 6 0x209e279867081b30ce419880d901d60c2c33886af0cde13cc2838d32883b13b4294853e843f0ad42a28541015e061c36141db856e0acc2c841d183fa083c3fb86ab039f036419941c583fa1aba098c1cf026104ce03d890c8263071404e40cd814e02a431b407b83b6226406688e503a204c42d285bd0b7e27f4485890900f623ec1d18a5d1ab901ee03d890f0d42241c23e8d61174504c6659805303b6226403d890f026604c447d85f10bd222d448482fb149d04c6099807b121e32cc5d580cd11ca209c47e8901074604c43ab87f3150a312453a83cf0ce22e940d1844d1abd04c606688e5074604cc32b807b121e32cc02981db113223f4480899913ba1a5434985c7083a0b4c5428759130626244d08671089a133c359879f026208cc13d81f1043e2c0c466421f83b6226403d821f121d04c606688e50cae32cc5d5807b121e0d241a1811b0262190c2428b051a15107606688e50cae32cc02981db113201ec487827f04fa08cc3f388cd043f089c10f8d5a82670334472865700f6243c659805303b622645d5866f0fe6266420e82d304fa08cc51c88fb0746269c09983489473076c44c8cb300a61074169827f03e201ec48781d10cde1ff43d787ff0e7a1a8448384b9120a11f45d5807b121e2a3c52d8cb51199107603d890f03a219bc3ff876119662eac06688e5150a23ec35089070972241427b8d35119a3394646841b083a2bc220bc2d304f907460ed8899019a23940e888fb0746195c20b89dd1a121a4a20bc0cd11ca074447d83a30cae32cc02981db11322eac3ab878b0fe62a1462483cf16920b4c5d28133026a09fc6988ceb119a0fec113890883a332cc02981db113201ec48781d1119a2a0420b87f3169228e413f88b5044e28fc4844b4980f6243c0ed889913fa19ba20bc1db1132341c485807b121e32cc4cf865d0b4a16fc4fe8b4912122b7420b8caa9503076c44c8d07121601ec48782d317ce185467c8cb083a3033447286571966014c0ed8899175601ec487830703a20bec45a85f119aa19bc3f987ff13321cf41998331026207c41a3823304f5074606688e5060e195c65980531756353445a81d107c20e0c1cb887b01c20ccc3998739133226343f382331501353632e8cd5819a2394183807b121e076c44c85bf13fa242453b89b483a30334472830700f6243c0e8887b097225f44824a8183b6226413e8cd504ee16942de89fd121207c4540890a83a307446a64d678e7a350a6b2c1f91a85358e2f3866e9a9b241c25c89051a9a19726b0c4f71a15337e2d38bce9967337c6594d5f89de34826aec07b15da243a66fcd0b1756337c466807b1a6e243a6adc8b50bee242266fcd0b1ab6339447d84bd120e126c06688e50746337a6a6c1db113201ec48785bf1a99356e5d58d0b1ab623ec6ae86eb028206e46594d5d80f6243c6a48cb29ab72eac685807b121e12f448384f7196a050464086ea996b2eac0d68cb49a9b35344844ce59756038c65a4ba5920a130c48349818fe619ba418c2f30bde20c22c6ccb511f5076e2c68ce51216076c47d8bab019a239403d890f104e12f448380630972241427b8c85161624245f38ba5119a07c411d458d9a1603344728307119a076c47d8ce51216190c25e890713022f9c5d5807b121e13dc2c6866c930301ec48789f9097224244c089049ab307c42c14ce5819a23945d5823d0b5e018c32c81db11f601ec487882711fa24046ac84b9097a2414483847d172a21ec6ad837f119a08ec07481f5040a33c46ae8c5b19ca2c044cf82dd0faa34926aec7a70f66267c364820119c9356e06688e5060e0dfc4664d598aaa190406688e5175608f42d780630cb2076c47d807b121e23f448084b9097a2414483847d1ab21d0438e876d0f520d1c54c826b04d210a462d82b5005a2c026acc07b121e13dc31f8bab13122684582866d01d22f9c4664d578d2a280c2a04cdf80f6243c48289a91755076e66f890503b60f1c03d84c30d4a197266fcbab19be2edc6594d5584562a4a59dcb3b0d25354e06b80e70d55076e06688e50746076a6a8c4ef13f5076e0ed890b00f6243c2dc89090bd2331449e41db819a239411e85a517560bbc031826b03b61c6a572c30715c9220632b859f0b3608cc30788810fcd353e4d0871c94bb297403b4bc99792107a6a6c5b10bd20fec27b89810cee18fc57749fd80f6243c2df89fc969316f45a44d4b8eb235264d084f70ce1337e0668cde9a7319c4337844d09d61dea694c5db15252e8e33689ed0dfd2b2e2f482ef126719bc4d18a8489630e8c572861505de281a066c4b1121224cc47d8acb1132033469c88cd0cba169403d890f097a241c23e8c95174524ce6a484c110b62b2c44c80cd0cba169403d890f1a5224ca258cacb1132130442d80631a9234e446680cd0cba169403d890f096208ac45a82e517ca24ce3ff866e896334e44668acb1132130442d8063191624cc45a82e5096223ec1bf887b1a92033432e85a500f6243c6a589050986241c23e84ff15e1352e6a480cd0cba169403d890f0a0a2bc423e8cb28963130442d8acb113234e4466807b078e0e4c08584b0926734e44668c8b01a2130442d8acb11320e241be887b11f606ac17789329a93130442d8acb113234e4466807b121e17c42f48be7116a242447d8389045621ec64589d30356)))) (q (q (q (ReplayFast.packedGroup 6 0x18f41a04e0f8ec2272a4e1c06304d6270c09e49e593ca24f2706c25506a1382e23e862e9c1320143494e0781d213dc57ec66d0ffe1fe439e878f15f91cd639a813a9c0b1fe432087bb0ad9380e074886e9c0318546ba4dff92d617a44b94dfd85de22523bec21b0c0a1df26fdc2ef114d37e65ba847d16e111ae2db85b11151115622a846a9bef17a42b94df581c206ac5224df3879a28444d84df180c22c426f7c3ad113d03ae07587f69bdb03a42514deb81ae2e9a6f4c2f105ba100a6f3c6250c32151429f81b70805379638982469bc711f464a4de187f6287a650c4f71941377e10487f69abb26146ae4ddd89ee12a26edc3091b1d37662fb820314451f2e18e87ca9baf17dc1fd8c9a9bab26843364dd393122bf235ec6bd1655374636b8dcf8dca047a68dcc491a361d5a6e6c73d1a8d372e596866f0ce217d427589fa9a8b260c4d08339066235146ce42c99b320d440f782c9078919a6615843d087619a26ddc20503ea1aba382c705037d23ae2da88ea8e7f04fc39f8348997f195c65f4d3f8c9a15fa690c50d0d0d1b6638b86d8973b16cc69f4b7d844e2e723dac4890f69287e1018a1e8c1b0f9c5be46078c0e10d430646d988ce1b6265ec2f31a41328e2d58cbc8c57118c31544a7894e328a5d4c5b7175108ee183823a843f30a410f4a1f8b6e287a6cdc3e31b35347e2348d1e9777118c5dd440388ce100a5bec04516f9244e12f8072836306c4489483f902e20fa514cd8d14512d262dd8b489a4b0b7469247dd80121f7217ec2fd1b7526e602489b89667240c5994b8592a22e12208c051082107b60f6825a84cb16b417782649b9304fc4e182629adf1c8419846cb8d961f9a316c2d31add18ae316862a9a5f17a46974dc7891e25726e2c0ad015618ca6dbc0f9111d344619287cc96c70bfc5b1456f92a2212c12885590b7636dc1638a270b3a1f345a4861f19ae173c2c3454f8bda082c29585290b6211f4184854f1b8e18bc31b861905d63444201876d1b8a0fdc3dc85510add371e3f087d70e7a1ee419b856d0ae603542a88d9a8a9f17b4309854f18260a1c38687b69b8b17b410585b10eea1db439e87b9066e304c2b980d51b35370e08487cc9b8303a41fd84a49b7f0ee419083509b7b0bec4a8884b058e0d5c1aa8b3906461f346ddc22116c536e66c58279042a1f326dbcaad043209ec59c4db58b76334a6bdc66b06de01ca6a6c5b108fa17a43368ae70ff21fec3fe852b0ede1e1c3d7862f0a8a184c30c81b71a2120b6026882d1af635326d9c3d91b1526ce2a5863f1366160a6d8c385117d36be2d58dae9b5719441a684b4944f289c12682f91b5600d413c4ad38bda2b4c6d24daf8c2a36b62f48caa883315642cd839b086a173c20c4dab812201b45134da996722d6404e43c3864209341e183509b4f1ebc3404da5841617b46844d7b87b20d5a687c54d1012343c3c28d7a9587038c5614da394622b220c8c1910789368624b81290969367e1128c8b006609fa23fc47f037615126cecb2d1a71366e1fb83ff130d36661aa819506a118460cb84b48b9b184414385cc9b2f0e3c45b4d95806e09da664c1b908fa33226c9c5ed041628d46844d9188fa1fd264dc6750ff21e3c3dd8c9a9b1f082c19b4d8d809a013c1aa40f7863e03dc19d47f5835a13fc3fa85449b1709e401a827c9b13088413f4aad86462ab26c3c493018e12ba6c2c91914b2257a6c1c5db0afd360612883549ad335a45a94d7f8be219ba5cfc2510b3a0d441aa8195173d35f61a8899f1af708cc66a49ed93da19b26bcc655074a18743494d77845209fa3a9c1b309f21d4a66fc5e919bd35d62f48cb086070c0c13f4d7381c6141457b4d71871a21e26b7c05304fd35b648c82e9117d35ae2f48cad1a6535a63218737066d358648c869d12bd357e1d680769abb1fe451f4d5b970e259a6a6c04b009e09f2699c5e91a1134c632b8c3f0da6342e29586949a1315342d3856c8ea71d4c2a04ce58bd2339267cc65514dd31866308c8a99cb19b432a8ce499d71bc409c4ce58c2a1fcc4cf8cd4964f18545938cd58a9a169c2c844a787ce0f8c253462b977618ac38643c983760f241ae81e105622642665c6d70df2055c1af490d86ea0e04486839f1241330e0dc8ab8996b039402c814099670c8c639c25506a92f9e3fc867087db0c8c1f648c38b6a230a13dc279016a09ea5d5c0ed01c2219a56bc4ff13e5019e1288067058f0c9456b40678b7a2e94683825100ce09ec13e82c704a234542cf84b306aa0d5c191832107b20fb45cf8221011e0c0a5d2c2510b7a16842ce84b30c9e0d525a4c559045208641f6859e80cf16f425e84c109722d241288b4300a6012c5d284b306aa0d5c327830506460c841cb859d07da01ec3078a9f006a019c13c8b3905a62f9c5d5885110fa221c665887697cf21a448d895711b62f046614bab975606cc1e887570eb227744c189890d2618ec5f3885710ce2b144354be7977a236407083329757247442e89190b622b425d2c04b04a216f45a185a10b3e191c327856106aa0d446158195059e019c04e4b498b7a09445a1831906aa12cc4e64b47910a2d1a22ec9510bfa18045c2445988ba1162540c015001a043a53ac4a50c7e15aa276c4ed0a521502527c47d0a7d28e62a78c7293fb0bfc17c8b39013a048c1ab49018ef6) (ReplayFast.packedGroup 6 0x16f45a141eb84ba23b400e88a313c217a40f589490ce21fcc4ee8077129a09444f4c5bb1685278600e88a308da11c433787f313ba01dc4a682510b4225420f5c925106611842f789e1034e06ec29c84eb1062347c0f549e18be222f400e88a30bd2252411185db128a254426485bf0a4a130c4328587129a25041f9807718ee201212ec01d1146026c217833d13d225144a889b10cde176c2f485f1129222f411185bf0a4a2784261858704ba335c20549b18cae1fcc3ff899913ba1d8439e87e70d262a14581898b057e0bcc4d849e9837221942608950936300a4492883308c20f3c3f487e7017a05dc4c8c1df1321007600e8950883717bc283867681d703ac19c42679b761fdc06e833281b30db4099401d81b2099c46b801d097213044a088650836251434d86a112aa245c1778caf129214944a685ad0c2a2ad465881330be20ddc45e441b84ce235c00e841b122e1a744aa84c110ca240625c8d371281106e26088650972250413388d701d2339a132c1b905de33cc34040d984ce235c4d88955003a099448b842f086e10e45a386a1128a13fc33887ff0e7a1fcc4cf80d9129214944a685ad0c2a195425c894101da25f44c589ab0c8223b40998591046636fa132c41b130a099c46b8265040a03644a48525129a16b4177842f086e10e45a389b112aa2494419846115ca185432a8ab511da2794658813306420e5c2ef85ef156e21944e980e10eb20ccc4d087f71201106e177842f086e10e45a3875b13a60f5420d886484cb099c46b82ef085e10dc21c8b471bea2194132875b07aa106e0d9841a84cb099c46b80d9129214944a6871f130a09945818331046623b4182863d06a218541cb89e481b3099c46b842f086e10e45a389b112aa249441984610b66081c2f48a7701b2381419849b1885e10dc21c8b4704ce235c00e869b0d3a251448b81b305de0f543ac875b13061c7c4f4894d0a4a25242d98207136234ac6f7833111da08cc1cb8d1293d310bc21b8439168e007434d89450d3a245c0d982ef07aa1d74374c7870c2a340a133c01d086e10e421786e9122e0bbc133894d13d225541c6869b06ea2d1c4a2890303662eb24f4c267129a16b4374891705de10dc21c842f173a0dcc1b88b47117a17c44f589d310ca131c4a085050cee27a43fd4b9d9206099c4a686e9122e2c6e1778ab484cf1ba448b82ef086e10e42178525129216cc13388bd07120e2c5a389550bd219bc57987ff0ec2274c432847d083713244a242678a4a252400e826712aa1a6c58d894484cf14944a482030bda16cc374891705de11b4238866f193e32543ff87f90a961c943dd85a30ae608cc20d82669637378471549f58b66378a374c01d0d3a255435089450b6e11f464a853d86fa22f212cc6150b5a0b940f6c5f11961007625e894504b2245c177801d11ae12e44a084c110ca16dc0318bb703722ea41d1868f11da07b434042599c3e10bc21b8439003a235c1bf8b47097a25145ca8e2a83db2f943d941bf87f617a455284a0803b387c0df801d1c5a23b41d9806311da195c18389251066118425c894101d208ec461820503ea2524292894d0c2a08f46788b0105e206dc5d4401d837e0e5c00e8917086e10e421784b9097a250432e894501d216945ca8b4703da0d4c1a881170466270c1728383117907b6190890319420e1c4aa41bf88da11bc25c8941003a245c260886501d2097c25e894500c6230c4a48525129a06fc09e8141022e066c25a848700ee20144c48b05094625542738d7a837f300437440999a7203546dd401d803a026430a865513c9026600e858904b223b412f809b072e0e7c0998321037e255404c81ed06a106fe12c88ed073e04cc1908397003a18542d682ef163606fc31a89f50fc106fe24082ef003a16b458d86151962177c2f783a7074a1954492883308c227ec0df86910a5238b20dfc83308c21b5c38482ef124a203440287610e7a1c944d083d504da314433888270a7a08146a181be9637185465885df0bde0e9c1d28655124a20cc2308b1b13f62e7431a841b097231f44a04b9d8faa1f5c4ee89a10d22133c3384b1b814a02a41ea8021998e18d200ec25905de24944198461129a14944a485b3163634bc2f48b9d19522bcc00e80210fee02a45f44b1b929a14944a4820705de10dc21c842f12aa2c6c1cf813306f62d1c6fa8e1e96372534292894904b2007610382ef124a20cc1e687590eb6260c38f833106722c6c695830b061a281c00e86ab0c323792292c5b90a4937be17783cd0eba1e1c3ad871f0eb21ee44c1875713ba24944198461040e2c6c607833106721904536830b061a00742b685290d6e17ac216425985de097c19e83a30962253412c85b91be625221b3c1ff0671057e11f86aa81970c3c6f740998642198c21b809b01320d9c1bd815f0196004c12d835884b311b404d84710b362d0c2b082589c5b12f44a24e2b89722502714c0bd068d389e17389fa9c4b11b404d84710c9e0c6418e859b04b9149623684710a49388e0298c43027d227e18383a3113d3886236846f1b41387e26088649c3b0c4c08c83469c37041c3aa4e198c9a12d24f0c55d13c1385e10c82150c11278610c89e09c2b36641e1809c9c271a946834e0b959216c43dd87d91c1538461e689a3147d060e0c1813a869328444c543418692)) (q (ReplayFast.packedGroup 6 0x1c2e0ff833505ca3062365c5ed0b662f62292c8c7070a25ca0e0c7450caa25bc2ac863d179626143fc867109de19bc22685db12fa18ec074873b0f262c143b98aa904ca018c55c813d156205dc1f9857f126e253c2d28d23085a1b1438587650382103c056842684cb14944a7893710920994365895c8f1b19c444787ff01c2271a132c52504ca1c8625b89648a4b12e43908525128e210449886cb12b114963c680630a4a15642dc8419081a0bbc2db853d03e22a4c2c185db07e619bc3fc876f084920ce33783f31b051e3632a894b126a21144ad86cb8a4a18f45e589850eb61fe43388d2318be1b2a390c46d0a491b2e2778c708a4b09942a186550d961e3441987210a4a07fc446838f118920ce07484708f1b09943c688328e4318f419a8721137520de2dc8418906712f425c8957118625842ac85b90b0607c4512478d84ca18ec31e83f3097a12e44ab8ab10eab1e5439e8bca8e8f2b344dd4745918625aa39fc32102651c46447837b02651b2e32b88f704ca2594365812d0c7a12dc4ae80e900c62f2c58b873b0e7226140cd8aa90d821d6c09e811705de16dc1358913127a08cc1908b088d97099431d863d09ce150c38889650a261b2c4ae471189ce099431d863d097a12e44ab86cb81d22c8a2a1cb6f12e514f631e8d6f04d9149631e80e11a02274a241c63b01d21e346f6426585de06e413285b708fa1a34344802088e312e44ad446f93062f2a21cc1b90c7a2fd41cf8b9b01aa1d5c3ad875f08721d2c37987af06be30c42a084d70d6214ac37c815688db18f4654446192ba223c28e8972888f15042238542887324dc25c8928886f14742868519168d105e364876106aa0d4408b8397027e0f4c0298416885f0c841aa439395620cd41f98d5884bb25bc66e84b912d237044ad401d803a254432a8657129a0974476401d92a2130400e409b8c522874317401d803a255421b869b128a026c48b83930c2a16ac00e89550d36251443284b9128210e423e81b9003a255445e82e915a20084442839f085d10e600e895510ca1a6c25c89450372250400e89550716235c5fb83791205008601083d2872711f4432846d08de12e44a0809b122e06e41c98471129a149412e85a10b7a252447682330b360fec2d883a30c9a12d408b83410e7e1d143a3899900be1dc43d78757083e1a0468c852b137110de4328393097a251421b8d07129910de23e85ab0972250430a809b122e00744aa839319ba25241fd81151a1e22143b4842f86f6240a04dc01d12aa0e4c34e8d07129a12f466e8a59128a25242d2847d070a22f404d8ad311ad0e663dc8da4868f0bcc16f85dd0bd6100a155c71517d108461908ab683db184c38141eb8376076e17983d48297120c61d409b803a0e044aa409381aa039435b401d803a2542036c47d0b5613dc5d1401d872611b4237847100da235c00e894d0a4a09742d085bd0b36252447682330c9a17a418386570cde1fcc4cc8bb9068d007670f83930136245c00e894900da235c66e86a11202251200ec06d11ae169c2a685e90136007441984610cde195430a8d6b1c021fcc655820b133e277405781db183601dc0c382f480db052c4a485e9072611b4238806d03e2024c4a685bd0b36152c33787f90f7616c42b6409383e2052c6b5894880db052c4a485e9072601b42d285bd129a1854655847d1c5901b61c9809b122e0da4481814b129211b4238806d0c9e389418c859b04f223b44a682d3075a337a036c09b122e0e4c32e809306760f7413f803300d9052e1c9809b122e16fc292894d055633740a58077100a268433785f10a79052e1c9809b122e0da4481866b106e0e5c1d688ed13b62ab418c80c707ba367c334409b97ca25242f4866f0ffe1d8404d40c58b4e380204dc0c5117a0ba404d8a8511d903160f5839312a2026c4768be5129217a4236847106e2240c33787f3133207b404d88ed03d60dc44818399061e2f944a485e90cde1fcc3a5835d06be1fe43dd8295065a007449288330a9a169c69986590ad61f8c01681e1018a0014388821080db052c0364393803a228a155c01d1146089c2df833b0c9e0c7418f8e25153e1d520f6c94d0b4208cc065409b813616940f685ab129907b600e88a304a22d0a04dc09b173a253204dc1eb087210dc217809b16660dc445e85f105d227220a1c2e903d9026e33583c703d60d6c36589490286219418c801d1146089c19d8437087210bc04d824905562d1c7108755021a25046448945097a2542155c0f71c35026e1e381430632007445182270676026c21c8355018e0aac1c4810705262d843aa42ab86320074451822706760f1c1c982ab13c233ba155c319003a228c11380930eaa15740f782ab00da09da0a1c319003a228c113833b020203fc07983930eaa09242ae81ef06aa0aac0a182768d9717a433787f313ba2e743b4894c83d7235c365890315ca25242f4866f03d625341cf8b9d136223b2572c1eb129a14944a841eb8d96240c46b839f0ed207ac57246cb8d960e5c1d188ed06422e744a686550c2a2f944a485e90cde35f43f94be5878e19ac00e88a312a22eb666e89e9897a1a924f0c5bf12a11b2e46b801d114627845728077129a2e744768657134e1b2c2f4823313d225225cec25d12a12b9640689eb8ec20f3a4f0c1eb11ad097600e88a304a2) (ReplayFast.packedGroup 6 0x20b62ac82230b051e661748be288f306e423c83ce8e7f04d421047378bb617c454982231181199e2eb81ee803b007470a4665803a2882316c01d13f9172600e8a808adf00746d44131803a04c22a7c01d150d003600e800c802b007400a4017803a005a29ec01d167102de00e80b68a1300745294447803a28a21ddc01d077510f600e89cc813b007404e429d8c7613dc0df425d81d22b1a04cc65704ba23dc32a896f013222b4128812d0c7618f4163841712d61cdc12e829d082b12dc4ae429d84ba10544b98965088e04cc14e89210cae23dc32a896f013222b412882c7025a10f43ff873d135603844478383118e18f44da841712d510f632b88f70caa25bc12882c7087a25ca14ec25d109224dc4a780990c7a06e45bc839f1736039406a87570eb21d2c4c189a106ba0d7c19886710cde07842e4829d09a6084a223c25d0cae23dc32a896f013222b412882c7082a25cc4b2812d064236fc1a88921072e31243ac89a1087b19bc20b8dfe8873156420286530cca199c5c244158c76105412e8099115a19544b7865711ee04b412882c7082e25ac6e087950e7a18f45e544178b7611b220ac25d12ba12dc335825d1b8e259420b8133082a248421c80e10d7510e612e866b12ca371c20b8133082a248432b88f70caa25bc04c88ad025a18f42b7896b06661cec55487af087206b435d443992de09444248937129e04ec34081170a9e36f4463441584ba212449b863d03720e7c20a8b78882f007412e865711ee19544b78099115a0944163863d0642198c6df8d8d1c2a0d443298921072e15642b081b912d61f3417e88c704162f541e744159736039407080d50eae1d643af874b13061ebc1ae835f1506078421c8b290d62134c3cc86f90a12055c29584468547143428c8b8484bb195c12e8415054623e220ac65704ba12e447780e9097a105447842a384ba195c25e88f1097223bc32a88f50132225c2de8a591109097632a82a3097212f44ad896301d2105412e8970882b18ec586425d8caa0a8c25c895b013222ac31d863d082a196c3aa825c882b195415184bd12c612e44ad863d14b2247c0dc8bf7106604cc1bc88c4854712f4316841704a216f4151812d1a0e2e9426e82c7026611b429e882d04a20b1c3528a271a2a187c2cf841509660c8c1ab8db3087918b620b82a3025a09442de84b912be255c5d282c70c1e11b423e89590b6236b220bc2a3013218ec45388af097222940748b0c854704b415185bd04a212e452c863b0c7a105c0748ba5058e183c23684dd026614f448d891d0b620fec23e8dc10f2a1e4439e87710f0e0cd4214863503e218b229ec0e90c7618f41cf89ab0c8a1cec4b087931b8113761288ba50b7a0c841e18d150829105e2de8251025a24fc41c89291232255c5d282c70372183c23e846d12b216c420b87b30fc21a0431a862f0a5214ac16f82f30bd617744fd44178ec2105c5cd873e88db15645a48a9f19c50a8e04c88a7013212e4452847d09ba226c52c846d022a0a8a26ec099037214f45fb84f909ba2262442c8e7037214f45fb84f902660dec43c483385d229345e547f5954a2c1239bc7551b8114f631d8ded0f1e1eac28ac1b915b113761bd8872890729dc199446d8b7a16e4454439389ba194a04cc099072625ac31e8ca90a79099631e81c18e6e0cc204cc09909ce120c099853d0caa0e4c4248937038218f433887ff0ff21cf43b789ab0662039407080d503ea223c35585150eca259420788ba81330e4c0e087210726070424d8dc700c6120c099853d0caa25bc2ac8849126e253c31e82650b4a11f464a88c70fea176c2ef846d07e610a43ba876d0e7a26844d58099066111b6257858501a2086c116846d1b6e1f323fac47d00c62c2c655866f15e613ec27586890d16184c30c87f30ffa0bc44fd89dd0f5e069460a42658a7a19541c9896f0ab2099449080630b6e11f464a88c71066176c3fa48338c7a15fc2c083f303e210a457583308feb1fd43c6c383111d14f61c9853d12e51df632f8661170914f61c982651242018c2db8385118e07fc172853c890719541c9896f0ab2070424d8dc70cae23dc13289210c7a0ee419086530cc619943338973170a120c273851b0f19120e20285590c7a12bc25b80d112ca018c236888f021203e43e6877d11fe231c08b81ff138a0cc2236c63d035a2c5a1c9c4b90383195c32a81c1072611b447a895b19222e54241888d070e25c2236c1c110662a541c98833110a2564236895f11461f043658db09147081c31e8d16910b20cc0e082650c7a16e420c8d85081a22ec3ba876d0e7a268419888658cde07c4694483390ca07042dc883308321034074863d00c62a744e387749067070425e865703820e4c43285b9083210342ac80e904ca23c432e80630b6e356c2598a51026626ac39d89850ee61fe4419842490cb219446181c1097a2582432c0e90c7a2194199448380c613dc650848290cb03a41c9863b0e762aa43c98b051bda139c074825f025a219455c819b1af52196461896c872707041328655123e24641c988c312390e4e5e885b90ab22464074863b0c7a1064031840d153a1dd43b6873d13120e4a241c4830266045c5284415882a0d52385caff0279070631e895d01d2070438588c68d9718e436541c192ba07044b98265070a24823a2c5b30ad9))) (q (q (ReplayFast.packedGroup 6 0x26c426089210976130447080b7111e13044b2895d09f206cc128812706aa02644b58ac50f1e28b205bc4c112ba25944258251024e02141aa863d0c9e22141918099129a01a447a896b0b4a05341fd81c3016e11f404e8277059e07c411085a3118e10345e48bc4829305240e549fd83fe16d464f85f70c82329a4d8c4c1097623844b28921115a0f244ae463d81e203f4442863c87930f2444781b301da13e45fa813311da25cc1bc8955918e24961708bea91db03b44be864316a50f261e48973071e0dec46381330d9f07fc36743c9909224dc4a784f70ce21ffc3fe87610f5e0b6c23f80c103fe081446383c906ee04ca060c4f70ce21ffc39e87f313ba0cc419c80c1061603bc35586af0da62fa468543c989ee19c43ff873d0ec21fcc3a58309073e2e6c54189ab079a03741e446cf950628445c7463d98e61f320e5c1cb088d15c624b8129019e29cc6d044a5842e08943e643db98c63262180c1b909ee26a434689f28587094418c8561042e0b22158c65f1a1902d60dc8039112a37f45db868b1751029e10588c08133193c12885eb11d9021612883568073029c01c8c1e80cb09443164039814e0f6c4b98039013221bc42580850c7618f432b88f7024e10641588133097612fc4ae896509ee19c45a987f301a203b43a5814d111e02d41cb853d06be01940a7888506aa095458787cc816b0ac41f0835707060b0c05a8251060111562f9807d05510f6e04c80a710de021431d863d070a0f6c463896b041612ec4ae83fb094a1b3a158c84b03a614f415843db810a029c04c886f0cae23dc344884b08aa14f42528571115a16ec03583da8ae3029c04c886f010a0e1446381ff097e2594344863b0c7a0cdc39d8793124a128a22ac0a7013221bc25f896508fa0214344857112a900e60538039183d0f6e128862d04f90ac60e981c70292027412b83568173221470687cc80730264053886f097e029c35180a7013221bc25d895d12ca195c47b8127010a212c23e82b10ab227f42b883c10a7a0f6c1ec89b1110a01940a6803d007200ec05c84550b0926c62ac812706aa165c12a89b10ca612d433085349363212c24a849707de1174032814d007a00ec2c24571814e259404c886f0cae23dc093835306ae19442cb84b50a4e029c042863b124a14fc3d489890946129607686ba8563029c042847d013221bc32b88f7024e0cb431c896b07f616c415883db094a1efc2b585710bda29ac46388ad04a236f2252c63b0ee61e4c21484a500a603440a642b1814e25ac04c886f0cae23dc0938085065a0d5c12888ad14d626c43df8793124a0ac24fec3d712ab195c47b812706ae255412888ac92ab195c47b812710960d5c12b87710cae23dc0938353110a16dc2ac847d124a25543c88c17065d255631d84a109460fcc0688b310b05249627c86ba8ee3074c0e3809c814f021404c80a712aa02644fc84b9097a1304434886b10ce1dc443884f705621e444c68d0710a62d444d84771813227e4260886b0972219c1fd84bd10d2341c4298a1f070a2152217c65711f1029e04c80a712a90a7632a8970814f0264042869d0d42029c26084b910e221ac434829d10cd10660938a5084cb17a465640a781321a7435085b9098212e405388710832219c206892510a621a42db84f7085e11f43b88a9d065e098413249e1845208643e646058446291a2ffc6050bfe2e121d0c3a105be0f32217c63b0ff61e44217866c939b003400a80170f4125fe2dc8cd291eb072c0a688d781fa03c43e6468989762572236c46d15d90f260d383c8885f12842ed88d6810b0214217865711ed10be04c84c1014d0ac631d897e832f195432b88f4814f195c42c408581321a2415889371092212c437865512de09440938355085e0d5c3278651110a04cc03484bb12ba17ac4b5894d0b4a021425f8964810b0fec1cb863b08fa02140f88277058a02dc1e2814d032e034425a84a5081a1e443b8841e810b11f41fd8639014e15c430787bf0b461dcc042494d80d209441ab8355120633bc05b814c8bd716ec54f42b181320ac42eec4c110b90ac625e82b088db0fec57742b1898202644a884dd00f60e7c04c89510b7a341c26e807b04a20b1c236886b0972219c5d2860f00ce21a4407885f0d4a029c105838f10a9029e23e85b107f618e431e8e0b0ae217ac2ee87b70f7e1eec3a589dd0ee61f641ae8697085218d415880a708051a2604c894d10de12fc34449b18c7226c24e3c38f111d27161cf81328d1325343448920929306cc5fa4689915a0bbc4b2809910de212449b894f0c7a12ec4ae847d12921e1c68186890d16184c49e87590ebe260c3d78331066614fc10281f501ba2e224d8c5b51715253625e894d0982026431e885310d221745a882ef06621ce44c287870eb6340c345893c929b02644aa84b9098216e404c885310c6217c407886910ba219c4a6894892ab13044a8c65510d9253642e82ef17de21a24a4c63d0eba1ce449e81eb06660cc45f480dd1b7525164428b5d0f9925061288351064a105a492c251058e105a48bc0f91b8517f62fe85849207193c128859f1b160fb2480c5db0be2160411188c691ff16ec2ac8a890ca623b61288db507db0c941f648d787e6292245ec00d0461228e20484050882005400b83ea913315743294885864634423fac4f70fe9) (ReplayFast.packedGroup 6 0x1d5c43689dd0d26285c3078ba510b12ce60d984f90d612cce4c18dd2843f257410f800512ca21bc69b89728e2309444eb421f800a21bc4b2895d043e13e44b281b917ee1c42594c37b111d087e002886f12ca257407481b9109228843ac86eb0f52253462483d5158e0e8c10f86e3160f047c4cec30d1339289e35b87a493231fdc198489f8a5629b23f3c5290d290f9e1f383e312522ac442f4783808a20e412e880e815700a43f480bd079a0f3c3f380ab056626422c5c4c112c9067e327833a81e30c1c4be83a3144e067c39987570fe62c0c4c580f10cde19c401480dd09de14041098b0703be1e0c3a4889e833f0c1c1d1899913ba1f8c2c5889e81e30e8c1e780f102ee2d6c4e78cbe81d7067c07541758ed22ad440682f305be1d8439e8751079e0ccc0ba8b28800b130400240f3863e03cc19d4b3185d22ad22fec55b0bf900160028964965303b43824b2589722482577cd5d13692a762dd858283a31adc36e400589760012075c6d30d8607440754005800a29ce260895c823b055c05bc6fb170100162608005016e2484096897311ee00ae27b86710ffa1ebc07f87f90f1e315c1d187f313ba1a4c04487ff0ec226645398a8503760adc08e86d30c8632dc582802b094100162608004950f16c42f6847d16d929a62d8856a823b0d0c08e8344942f0c1c1d189990e96277465f89c786be0d8c34a80c309ae285a07fc52b01fd26fe4df84a8933b037454e41bb83760f4c0578544800b257400289208d630ba40e1400594d20e8c00288e1071a223c34bc1b309f233fc61b411d81120474251869715dd047604480bd023a1a5e37286d7057e1a4a002c0051241072e06e8c78800b29a41d18005065a271c0d98a86811311a42338696800b257453481cb118e24841d1825f025a24dc424897505d21d5c3ac899d133227744c18cbf13162c0c07780dd03f2001435887190dca0474044807704892c8e3c3863494d313045344b0f934219de2f88676961b16242084b0b901a1a4a572c1b315c92c2627c8aff86f621f257dc23315f51c9e3938c3695f72cf42ce49eb9a3e1a4a3d9c9eb0f652bbe245811c95d703745d34ae5879e15c43ac4acd8c2a0bbc23e8020954b0e341c788b084cf13dc33887ff0ec20b6c39e86c304ce030254ec48b16452a5611e80ca950f2574470834981da0d241e740a9815215120e5c4bb039528961778d050d01072e51481cb14492a061ba807a839713040e543c981da262a0e5c3c9111e257453483a3039529ce0228047068129a605b88f6879312ec26083c8949b0b8470843c992ca13041e44a2d8ffe1d845cc42cd8b720b321e4c8ad124202dc51683c9149a25721e4c92112ba0f244704a538b5e25ba056c0ad0e090b362ac82cd0b3e002c0f48b12949b0e341c48973118e352c5cc4a4787460e7c4724a2d874623da50ec22f043a1f321b2c20b06710b261248aad0aba0b241b281ee9327040c3e641af8a0a06bc3ff86708b2b2c942ca470f8ab617620d7c7610e7a06ba308c371119106be0d781cf943a0c340e741af85b606bc1e78a1f07a915c627f8c80851b07741464487935623ea224c529186502de26080b6828b13e456c8a210f5102de05b896481e30f3c1e680ab05ae1c1205bc0f10632264c0a280b68293085c11287da816f03c44c980b70291063631e833a8293104418c8a370c7a05240c6444781a20cea078c92101e21a221f7c3ef0e1d0526192857081e3049c05b8411132603c42238651064212d4293888f02660e7c0a44447816e264c078844701a2049c2088353072e24dc424896f111e06cc27c81490a4e12d424384a30f161e543c789dd0e021eac0b8854508fe1122223c0b7132603c40938411088e19441928323064212d4293861109f2223a223c0b7132603c4093841106a60d542b883970492238449b884912de1f344478069036613e4076814d088e027c0a48527096a121c251878b0f2a1e3c4ee87010f5605c42a28449889226c63498d790c36100a0a4c4f90366355a078c127029203c407e888506aa09243e64149824e10440a48651064a0c8c19084b50a4e1f340998069073e053434a819b1b4e202a308c7cd026601a41cf814d0336355a0a4c1271b1a0d4c1aa81490ae20924165814d00d201ac1f786110139264e51484c112ca28942608689132626c418c80b7129e21244b7897309ee049c550835305960e5c338825b0fe61fe43fe81e913ba1e3c3d78d790d2a1a4c23f833b0a56186c06884a6932726c405b838d111e13e41c6888f036625bc4248937129e0c64093837515420d4c09982cb072e0f1412d806f03ba0e2c06888c705c20f443ab87590ebe277437e87af1af211fc4c94a2989822482513c5530c361e0470448ed8a0a23b2512c4c1115928864c1898915f501be037833a943f0bb45f441af833e06bc3614a1d9b7603aa4a6c3a719a103ae0758330834f14d425a40ff834e150205bc0b7063203fc12884c1154205160908145031b129419d40ff816e130407f888f0d12259449081b3115a0c6427c812715420d4c12b8255072e18f419d806f078a0dd41b88973118e19c41708a6880df023c0c6814d006a01ba31ec0f302021f320e5c96509f224840d982ef0387341456c40ff816e0c640a480ff024e2a841a9814d04ae03fc1b9833b078a00d4047806e816f)) (q (ReplayFast.packedGroup 6 0x976002886e81570014055885d1236246412e83e79a6e248a15ec5ef1a3d0a2615e859084bb123412e80050156246c48c885d01d22524432851f11f60eb41d883e711360c241cb885d12320a2448e875508de13a427a820f03fa226c47380e9105624443758805124a04ec41981170c1a1e2c1ab87e304a22862492c1b70a72347c34848338dd6083c0fe80e9027618346e04755861203a43aa8abe8513059447d83ad11ce0e5c0748bfb0e661cec3a589dd15521e4c3d7883305110f9e47d83091232217407483e710fa06b40318b1690cb246c42e891901d20dec28fc87d028b06b40a2448d84ba0e5c00280ab1236246442e80e9091a13e443e8921151e1ccc39d873913ba2aa44c6851f11360dec47d83ad11ce20cc48e8ac90bda365a419caad11f60c242df87b5123e104460d85270a722c5c09d8da100a6045c3e38a8b1b560d4a3dac55901322e7a28fc0050156217448c891b091a13e443e84e70cd60dec489819b17f11236055891b04ba001448c885d01d22ccc3d48805151e1ccc39d874b0f26147c0b28865051337ac25484a31056244448a82d5076211f41fe8545036e1b4c2538a150d560a243da425d800a02ac48d892510ba2464074894904ba13d4274848d11f62fec399873b13ba20ca246cb0904b90f9e0ff8d9684bb03a44158911122a288437587a9100a12343ca873d1796262c1858a6d11ce1a4c29583e70c32226c102825c8a3f21f40d68ad88a23147c2888bd6929302ac49049258156249448c40b782ae172c05b49259236001442e80e9151e1cec3d7873313ba1e4c24684f5182220ce554883290cb0dec47d48339056244434a83490a723152246cc111056244448a86950d2614ac30c8613177615140db84a687cf1a4c03b860f174a247a1a4c69316721a52181cd631c4d087e3fb848d0fc502ae055821f06060014433895712be0d241d188ef073e01ec1908397127e24a441c86a507ce20cc4528cdd06a2256468382330bd22c9c4ad483385de08145f18a910eb2177c4c189a11a7235046dd43e7874a0e9c49f892910720f9c17782f3114a2fa466e8d4712b226143fc8dca87cf2f8c54887590bbe260c4d08d471a710d2649f89291072312468d87570eb214a44ee898313421a4c33786710b8e11343bd8d4703e20d22109c1fd041e084c3fb80d50c890d262ed80770bd2256c549895883d722245e080c18a0a2692001c003023d02ae181821f000a030403d839f01562fdc5fd83e7036a068c3998985125a20f44b389dd0ff219c462f84ef13d50306181821f06920e5c1d183a7074a07ac06086a512ce23c4190883319ba341c4b0835112c617a41198b26906720f44968943114e37ec377c26703ea0814377866f0ffe1d8439e8c691a851bbe07485ef0bbe1b3c3ac8c691a8627ec4c284ef17cd1b3e4c18c81066613bc61e426781d22a3c5228985036a1fe43388c5f1a4635420f5c21f06060d241cb83a3074e0e9406080e90d4a34dc49d884d12a623e41908267115e3374683896d06a60d440f5897084cf06e41778be3148a24bc3ac875b03ea260c379825d8402350a0f5c1170466185412e8cd50f0a1bba060c6a5000a218c42f880f10d221c442c84f7064219c43ff87610d9e214c0f5826701811b3e66e8d0710d60d44436823319c9099e102826686930c0c10f800501560f9c00280ab0d4a259c1a488a719ba341c4b08b4b12c50d2649e8caf13ca1d644b08615130626844b18865151d02ae431885f101e21a443884f70ce21fcc3ff899913ba1d8439e86930d2a01dc49e860f0a5621b44298ba510b2262c0558b0286070c0c4ab800510ce06e410f834900f60e7c5cd875713ba1a4c30786cf1292221a367c95710ce06e45cd875713ba1da43ad871f02ca0e3c36788be869306e41bc837b069222fc443839707461e6407088ef0eb60c84379878386a6045c09d4349910e03840dc8c370eb2260c19c89250f0622945668887186e1d5c4ee806706911e0e419878312b524964438c370eb2260c07081b9117e35b449288a515762b364c588ee9577221c61b87591306019c199895b0c2a281a419c1f1040e2aea3c1c5ad15991b3e36788ef0f06097c11b46cf92b62e9436788a48f07219c45281ff13750d2603b895a8607087c002878310d20c0c1bc838f120e0e7c1a4430381d223041748b4900f60dec4448bc1069237d4419892507aa0e5c1d183a7074a07c40fc820b04120c1418688a70eb623c44b0883b0de616fc04f83c31c460c0a5a4cbfb073e26143ad8974960f230c4534a419796377c5474a178db61e94242434991122f041a483cf11e21d5c3ac89dd13062a3c0f8807712c6019c45381ff040e230452089608f07087c0028a1703722fdc03d8b4906f20dec1d383a3072e06e40748b510eb21bac3d481eb0f321e0c5638c2917d221d43718b0696a303a44c18a21179613e4182887910ea1e643ad86f316a12c1e27c8b0696a3310c5634b49942e00141f3c1b901d20f3c32287570eb21d6c321830706160c344ee898313121bcc34a8ab1151e0f9c3c18ac70a5600b453f4b438b7a094413c4b398a56347a50bc21f000a285c1cf807b06f621445d581b30289285e50b8005071e0de4428885b12932eac4a44a17843e001442a8b3910a20dec50b885a967b183c5d24a178d9e214c1748975156a) (ReplayFast.packedGroup 6 0x21ac34289f910d901f61e3800510be00ac438880f04c201ec07f807103e2322c1c5838d0c1a034442a88510eae1d640d984f913ba2ebc37e817100ea01f41a4426181fe00ac1e3800506ea21c41b98865112103fe1e3800500e200ac07f839f02660dd44b940ff87460e7c1cb807b063607c419d80d106ea0dc41b9887111f223245e0889113b613e408b8ac70dd61bcc37e875b02e20a7c1ea402b878e126c055802b11c203fc1e38005093602ac015883281ff0f1c24d80ab00560e7c46683a311960c841cb835100e2001442b80ff112a094446f82330372098446e854d09ee19c44f987f30d1e16a43e142618cd60f1c12ec6a519b903fe1d183a7074a23540dc84f70ce21ffc3fc87610d921e3c6348be31bd609843aa813e805701c407f802a83770ddc44740ff83e203fa015c02b023b0f1c12e402b80e207c401580ff935206e427b839f07460e941d381330636111c19d8c290a8a03446a48b530eb21bac2458be3158e02bc3aa402b89ee01c40f883c7000a203c42f86710fe61fe43fe89dd0f1e1ebc23f802b10b2322c0688c1101fe01ec1cf869509ee19c43f989dd073e14a43fe87af08fe1fe43c784a907ea0d2207fc4f70ce21ff43d780ff0ff21e3c3ff87010ec2218c40781f106b60c6c19d80d106e20dcc582885510a2122c0d9886102b205c437c829f0dae0e941e84071878e126c23781bb12a624ec0028871109a1d9c055878b0c2222bc0388305063e0c6c18e831900f61f4452388f90df6006c44883891892232415f875713321d2c297835d02320a1c1428b8880e30f1c24d846f0376184445780050ece02ac3c588710372254c49d807100f61bec1cf88910712232462487570eb61d7c4cc874b13ba1bcc3d7836308920afc27a83c3061e14bc1ae835f02320a1c08e43c38d26183c34a81b912a624ec42688f9174a25c430d89b10d66017c3728b68857f0e7c624875713ba1a4c30781b90ebe1ebc224869506c61d2c4cc86fb12a624ec426854508fe11d422289b101ae25c45d288f9061e032c15f8cca80e30f1c24d846f037600143b380ab0f1621c41b9889110ca13e40dd83c7093611bc30888af01561d9c3c5800510e206e44278397074623e41e18353155a045c1b981d91122038c56386eb0de61bf43ad87ab02e20f542a28b59025201c41698473013a1fbc3e84611878e126c23781bb000a21c43b380ab0f162edc1cf890f06360e5c1d188f906a208cc1a981170372018c6e482e10c21064618c8d8d067608bc10e866902520b1c24b819113b51d560228dd0837713dc1e3849b0ece02ac237878b000a06ec1cf81330eaa0dcc33888510ffa06cc67e4755888e06e427b8ad8888f13dc5b341bb89ee0f1c24d8767015611bc3c580051352203c41d88630ce21fcc3ff87f90ffa27743b0878f0f5e00ac34a869303760f344a688590a4e183c15b8319174a10444368da10c361d5422384a6924b0eac4e7836290771d9c055846f0f160014438885309ee20ec1cf807b0ce21ffc3b0837310a206cc1ea82e111d70dc442a483b800a11bc43884f701561d9c3c58ae510a221c41c48671145a21523c5c8e309ee001441d839707460e7c465807b06421a943c58cdd06a22374119825119ca237a3c5c857073e01ec1d188cb06420e5c1a98117112a238c27b81b90ce21ffc364878a9077238c00288339352215a3c5c063027d1d9e00280ab08de23843b3878b10de25cc27b86710ffe1d843cc478b873e1da646383710265041e08387d08ecf21bc4d4897288df11bc3c58833107623ac2468925174206ac1e7875713ba1d2c4cc892711e2097c1ba8907061e032c1d5835d0ed20b541af8695050a05541228719890a1d9c38c492782ca0e2c03388c112c60ba455a8a8087970f2c0d580e3124d249645380e3035637ec49383d291d720cc3c5838d111120ee4198964825f039c06b812f068a0d041888693057e20ea419c78b08de0dd4475807b015302a437dc4f901c60e7c41940a9871a204c43f8883185a0dd403d839f03720f3c3ab875f13321d2c4ee87af06c61a4c224892510f20c3c29780cb02320d741af82bf03c60a1c0ab86f70df21bec35786d71702039c054492586ea01ec1cf83cf0eb61c7c3798c2d071a24940338b3111192496616838d10e60b840318ca491d71e2c475846e85970c6419d8225042e12944a28129092e0b1c0c8c0cf05960642475c38d111e2434432c4f901c620ce0dc8c37015211163af87af03721112054c75b0ebe1bcc3d780a9028111162a284490eae1d643ad89dd13121bcc61884a9088a0f8c1a4478b88de02ac46d88330f1614541cb83a3073e232c03d87b386420dec1bc835310ee22c408b80e305d22b1c5538be28a2b06e443288770f661452432c895037205941bd8aa500f60ba43cc8237156a1d5c46588df13ba2cf4349451589f21452419c46f0156236c3c581b911aa207c419887705b713e4040c8d301c61bac37986fd13121d6c0b884a907aa0f3c16d8c69004e112c170808090670dec552807b05c20e7c5cc87570eb6277438f86930c1e018c13688eb04c616942d788dd0466274446f478b815623823aac217044a1f3a306c38b079a0b8442a446f800a02ac42b886904ba123423784f90a3f0e34428448d873e2a02237c0ab000a21a442b838d0716214442a81b30d61))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6ac4de87ff0ec20f54174824786e2231a083c2e9020d06be145802b097e21ba056c28b12e602b414581af115a0a2c0158537127a27943ab875908d2184c4ee89a10d2a19c462f84ef126e212436282470f362d6c24241af851622b414581af126e21244a784f4835f0bbc1d383a5073e0a2c0158537126e21244a78133035e223c123870501420ddc46381ff1479091e17783d50eb22684691867118be140c27780ef01ba1dec6dd842a831b0ddc46340ad851625cc14588ad015a1d0415582ef05162384447818d079a1d644d08d7f04a906364a7884905de0e7c1d183a50ece35fc3ff876118d22fa438a85b70ffe1c942ca806318a2091a056c28b115a1d0417780ad05162384437896f031a0a2c47083cd0eb226844de8d7f04c109561c488c6831b0e5c1cf83a3026623dc18d835306a2048412a8a1d031902b6145802b0a6e25ac6ff85b3129e21241778d750cde2bcc30c87ff0ec20f341ea83a7015a141422747678ed223823a0c28b12e60a2c4568615051616b40a188e1118e0dc458d8132841b18546ba82ef04191c361d180771002262a1e1c69b19b9067e2df822719c60f0c0cf8a9e8df726644ee83410d2608cc30785a0826f04dc37cc07710022fea06bc3fb0b6229d42b580d701ce28e21d0c98b130a1d6c3fc83a0826f185403b880d100a1d844d08c81079a04dc1e746f18d8a1c4c12240f7834603da1e5c3071795076e3fb8d430d2e076a075c7610e7a0f341e782f305be03aa106c5a70c2a17a43378d6b018a32ac3f982f305be118c4cf89dd14de1a4c02381df0746083215fc2bf07951bbe30a8ca28dcb197c3308b468d9f0dec43b46a58356038c23589bc8d2f068c629467398a2313a043c2ef010d02060d58505010118461ae860d83c609122cac7ff0e4a099a2a2c7f30ffe27743b086930d2a0f341e7861902f60bcc38245158b72156461c8a92889f17a433687f90f1e1eec64e442b930626841988d2318790a2e25e802a84cf018c135413798be13bc16f81a304cd00061d283a700020bcc5f486db0f4a04dc418866f0fe627742428c1a84cf20c417986d3141a0ba465e86c50fe61ffc2a9870d0e7a0a2c1858bca826f03a4277851516ad00061d383a50c2a000421585010bde3204339880508f6285c60d4001874e0e9413380e90a8a06d41ea87590eb626842278c810de6348c000801f09de1acc6e781368a8b0e9c1d282670c2a2fa428a8d270bbe16ac658451581d213bc33887ff0ff21cf43c78bcb0ef200b43fb43a198be0e8c54283a1079e19c469182f303463542281c3d5148a1d6410286ce89eb0bbc1d283a70ddd134e251863f0b2111d60248043008e1654135446f9a6a14040748c7707fa113a235c6f10275113e4d08d230d9d03060d580c08557274c4d189bc82eb0c241cf8174841b0aac121402f80f2083402c802f089d112618c835106aa366406384a506ea0e341e28111058a111e0198276816f0b1c05b4445955a25121e5c5b1067603441a443c399de338a14cc5b105310d262f483fb0cde1fe43c787bb14e90c7e45487ed08d60fec14c866f03e21fe4645878f0f76034453a42bf8b6207c414c429f8b5625ba14cc3fb0bd234b2130c8c70712223a108c4ef0ce107ae0638110825f0e5c108411d8be2272205bc4a5115901c6475885a805700ac1e3849b0156236c097896706ea241c0028869071a2f04444846f00e2229c13080b7118224b44a1811d0eae1d644cc874b13ba1bf434a81eb11e2249c4b241eb81c60c3c1d5835f06ba0554242828705361e6c0b885030d8904be015812f053e23c2097c02b078e126c05588db000a21a413081eb06e6241c0b2892d12860c3c09787570eb226643a589a10a5e0eac1af86710cde04642698501192d04be01583c7093602ac46d800510d209840f58373120e0c3c05b88c1107a250c1e683cf18420b5c17386db0f4a0a643a088050d2a04bc24284d509de2d4a14cc74d13420d7414c866e853f00ac03888a7078e126c05588db000a21a413081eb02ca02dc4608319053e1d644d08a3f12c2089c1648c60853f0f1c24d80ab0056236c002886904c202dc4ba88c084c30e5c1cf83a3120e23c418d837506e6259c4448bc10a0a038c33887ff0d921e0a05bc371016e0e7c483411d97820f3a038c02b078e0014434849b0156236c03880b711820b8408e8967071a22245e083ca823b0f1c24d80ab0056236c002886900e202dc46082e1020f0f343ac80ff934235fa07bc1b50da502de1c5838903d6259a054c99913ba2bec065407d8eae26643a583db0a5d01c61e38005005621a424d80ab11b60e7c483837506e20dcc4b388c111122f04170850513ed00ae1e3849b015601c447083c7000a126c055807110ae00ac471807d0a2a01c41e3849b015600ac471800510ae2edc03ec857072e0e7c1d188cd0f66232a038c02b01fe01c403e8973071a2194447407d823a01c603881f1005603fc130807b00fa0f1c002829f01521bec49d8953115e03dc47c830f124a312415f875709d226643a589dd0a5e0d741af8693023202da07bc89101ee322c0688107189228dc3ad81170de62b1a14fc871071a1a5c428407d80fa03fc5db4107820e224203ec26100f603fc0158071078e001424d887100fa2164187838b071a215442881d905c2080c0d989131336) (ReplayFast.packedGroup 6 0x135c07b86130de901c60a1801d010e01bc1e388e10516195432b88df119601c425e82510b7a2e9446d84f5058e11f430781b911ba16c401082d305d209e46c588b1042a1ec2038c08711c20a2c038806e828700744e2412f84a20d6200ec12f003a021c0a180390d9d050e12a812f828601bc0718165010e00740cb8039051605ec3ab875913ba260c4c483331316190c47b815f025e01dc463896f03b637044b5415f810e05940a1819700de05ec3ac89830dfa00e4145894f126e212400e835b02be0e9c0ba80e30356290437b8be900ea05ac0b884f102b105ee03781ab02f60f3a0cbc8e10516195432b819682f7050c0b28087074605ec01c865511c2065e465806711bd05ee03781ab07aa0a2c00e82e902bf0de44634143810e01bc0a1875b0de6057c03788d31159057e145803911a622520a1c06f010e06ac0a1828b007237f41ea414393a622b2075c8e112aa22b2056cc3511f9021e00e817b032e050c056858902f6065c47b8657005614dc1d1806f010e03ac099830f15aa1d5c4cc874b13ba0eac1af82d50d2a055438c8310815b05ec0cb801d028605ec0cb88f700de038c0d5896f0c2a0e8c4a78849035e0bcc16f81bf101a202436487490f0a02b40a0811b02321b4c4b7893710920a7c02c815f0a0506fe1d18076835f01bc0d583a313c5065e00e806f051618ec32b8d71097a06ac0cb88f082f701bc0bd801d010e22b41c6888f035606bc1c588c705d204b424d83c707a61d5c4ee81bf04a211241ba82ca837f01dc4b741af873e0dd4099417b810e0074037828b0c76195424684bd071a2f040bd8067114e21cc0cbc47d177a13e4509417b9782258c446838b09f21ac44624087803a021c0bd802b0cae23c46b8806f0c760bbc0718bbd0ea61e543468e0e82f7021c0bd8657097a23da0bdc087003a0a2c47b814307462e5c0374143871a223a075c375003902d600680171855021e00e8375010d00761e380eb0072195400e88e111be02d4296889481af17a40df850101ad02d60758039003a01bc12f807191c202d45ed401d81d6195c1e3801d032e23dc038852d112d01c600e80eb0cae23dc0cb88f905de01c4523810711660f343ac89a10cde2bb42ed8d5511e501c603780eb0cae007447c82ab06e621e200ec0eb0caa18ec31c83c70632050c4b9896f00e222b412882c706a23664252801d05860f143e682cf058a275c6c5896b1bfe1694236401d84a2007413d85bb12d606fc282831a82870f1c03881430a5a22bc18f89e913f1050e038831901d619541e3829d11560afc5d6896880e301c4043c133073e021c037407180de021c1b9806f01d60c641cb8353022e0d4411980710d1622442db814306e221d2038c2ef01c616dc4e1406f835e01c412b8071035e195c03784c111ed01be0378071035e00e418c8341060605ec55b84bf05d20e5c0e1896480df01c40d786570caa00e41a088e112de23dc0938aa104a222b42e6806e86831304038c1af0cae00e442c895110de215c03885eb035e00e442b886f00e212f443483410a3d01c60d7865710b200e442b886f12a20f441b9807100ce16dc42943d1835e00e442b865710b221bc438895102660e7c1e8810707122152038c1af0072215c32b885910de21c44a8835b06e60f4434580708bd7214c1c680668a3f0bbc28f81c389f206cc0e1425780721304470406f84be0f1c18c84c112de2adc0938aa11966095c31e806f078917362608973097e259423e85b706e23254463452d897a384a1e8c85100ce214c17789bd0ffe1d841e881b312550d06437848d10ad01c64388857028601c2188c30f0c22032a0bec9dd133206040be8a6d06890226044852d030a0d141a083110d2601dc30986f08607223c1c688e083b716ec0ed40df85ae0c0a017c0df005d065610c8194803b0c8400e45958bc217322a2c6131bcd0b2632b86fa805f0ffc017419586460b22037c19500dd140e32c897a89eb16ec3da409b8b56026a24ec3e9147100766c6801c88df169c569444f80721b1a215c03910290e862ac85ea86ef156454e430d8b7620b217bc0390fd1098618c87ca84ab03ac1458b2883b71564302412f92ea0ba43ab875913ba260c19c83330416281c4b58077025d05ee4f788c682eb037409bc30d066503c6026812b013903ae1458001800225ca056c1ab01c604ea000c255051624dc424894f01d603a400083a111ed00061458849129e000412a893701d604dc4b780ad04a203c43378dff13ae183c349846f100903c614587f30ffe27743b086950d260f3c0bd861903b503ae000828b129e212412a80ad04be00ac29b80eb11ee0c1c4be85450cde19c46ff80f104c225ba078c28b129e212449b802b0a6e03c424e870c81d70a2c0008107118e253c424884b04aa02b4015853701d619bc6ff822306ee04cc0ba896f04a216ec04c8d99152e09ec17b809c86ef26f40dd40eb929e212449b87f30ffe15144ee80eb00ee1a4c4b5812f92de183c3884001874e0e941d18255015a0a2c0158537126e21244a7812f10de00044b781db0cde37fc130c5bb0ab224020edc94f109224dc3ff87f90ec21cf43c78bcb151e076c0168a7083b70c2c0ed412f873e04cc14583a3025e23da12ac1af04aa0304083828b04c2238212ac1af073e0a2c470813304aa0c6e1b9888e84ab)) (q (ReplayFast.packedGroup 6 0xe8c32b89dd0d26183c4cc808700fa2a641a1896f046612dc5a78965081a0b0a001c08112e6253c04380030182238400e895d01be04cc038810798921c8206fc081020e231c00e895d01be06ea083c08112e6000c08340df810225cc00181c2818302044b9807d0006042c04383c7044e0c6419d81950752223c060895d0093043407d87cc8007042c19e807d010225cc4a78849126e021c1cb839f02660c8400e895d1b8e12dc4b281b902862384097888f031a06e41d283a7036a08343ff866f0ce2358c0c8844d09d61b9c06f892f1632000c024420d83721d843648be3028204fc173831e836b0e941d3805900be2fa436d81910ffe1cf46b28d46832319bc33884eb0345050e11381910889042e0408973129e021c456814302660e7c08581b5118e0834447838911c201c449e420d873e07ce040897303872b9439041b5828604cc1cf808102d3041c4b94143810e02044568973129e212449b81690216050c4708039096e259462487570eb227744c189a10d260f14180866e8287020412380810636021c0d5808112e62e643ad871f0de61d644d0872b05c2018c4a78849126e015c67b8141017a050a0d1c5fb0bce10b20b4c3210102021c4568063067a253c4248937072e0e9c1d2810b02d2238425b835312ca045c0dc834116320f1450f416980fa0e941d38397064202040438063067a253c1b888c705c212dc4b281b917c62c643ad875f0de61c7c3d78cc301a202f42478755180611fc52984e708722c820a1c66f0ce2358c41385fb02d210b435b81f304c6078c152410b81020952055c4ef09122d4a03ec08112e6253c4248937010e25ac1558965037202ac47b83a30cae2b94015810b11c20c6c099807d0a52346a085c657074606e418383cf0386269c68d86450eae083c2fa85e301aa1b62055c14301020aac4b2897312d6253c4248937010e0f1c0558133073e068c4ae81b515ca2384447810b0595068e4d480868157050c12f808701020aac4b281b912e625ac4a78849126e02ac572888f06e6238401c81a3079e346c3ac8529134235146ce8b2d042619ba055c3210286021c04082ab12ca06e44b58973129e212449b83c7072e0834470803901560b3c24788c7037604be56b825d0a4e045c25a812f082108361908353088a045c112820d12ba0646086833a828702044b9896b115a050c0408087115a018c1558965037225cc4b5894f126e0cf40c88133073e2b946248cf70eae1d643ad874b13ba26843798d9d0cde19c466186e30bea13ac05e83db113e047a0dac39f00e22e6c61083cd036a17a418182df0cde083c0fe8d670ffd01f6187839f134e0f3c2fa807c834728fc1058e110ffe0b5c188876103460f3a167c3a5074e28fc10587ff06221d8439e83d51a8e1a5a155c081053b007420a420d810e1a9418d4191810e0204456896b12e6064452688c7041a238453582c50375083604088ad12d625cc0c88a4d048d06461908081010e22b4031896b0b6a253c4248937072e0e940c888e114d60d44167823305da09a45f4871d13060f120c8c081115a25ac4b9808705560c6a040c20d0102064416d83d1078e12e427a895f053a0a2a16dc3d109ba11aa0c8c08106b6083404388af05b604cc1e8839f12ce06e41e383cf0eb61bcc66180d10322238c01c84b901550b6e16d88ae87a310bc1e942db92ce0f440dc884d12a60a2c01c88e306e60b6c448446b853a0f4e14583d18972257a1adc081003a130c4af43018b8e34e212ec0e108d61dfa038c25d061200e43ab871700e1020625c808084bb06ac0708bf480e30c241cf80390eae1d643a589dd130626841af8695135619bc338818109ae035403840a98cae02a2040c3c7097a02040edc0390155020625e820d078e097425e820d010e0f1c0408133073e007446c8957114a06e41e7875b0de6330c068819103b50206040830111b2255c572835a860303044d483d111b502061cb83a3010223644ab88a511de018c4ed81b906e2045c45f82e1163102061458301107a250c46d88a701020f461b98888878b351c6dd80d516c9076e47782ef0cae12c40ed895a86b70dcc44341c38746070c62443418372018c39d898515521d6c661813f18d20c7e06a8754862328fc17387ff1b9a1b0a024c77b1a4e1fdc357805f01aa2c5a021c0490086109a181c5e90b620bce3378e05194d0b3e4ca826d0d2e1c744c18d46858b06ac0708a43079d0b0e17788bb15b6272a106c4b904190aae2f482aa841b083401c83c7057f12f4055429f832e2562106c29f078e083432a801d0a5a256a106c29f051625642d8828b12be0f1c296820d12b50a7e043829f003a23644af8959114a080c2f488bf0712221c155ccc513a50a7e14f8639003a257c4ac88a50bd21d1c3a2429f8516257c4ac88a50bd205ac4dd40f581ea264a12bc03f07d5095600e895c83b70e8c54287570eb6277438f86930c1e24cc2ed86230a29070e5088b02832f081c0cb41bf803a23620d7c7e10fae1cf469e41978b6632a42f4864102f71ef4337416b9a9e19ba0afc4b910cd050e56588f6810f007404386890982021a002c4c90009021e00e8867097221ba038c44d192d01be02480470b25007603880390516050c00e806f026621244a78bfb17ee2d2418487330356068c3a589dd06ba0d7c16a86930d2a) (ReplayFast.packedGroup 6 0x144027804d17f61ccc4ee835506ae19441cb8c4b09690bb625c884a84c3209400382611b190ba64128097012a02340278011000e0134007882906420d641dc82df80021f1a014c02913550afe4b782bf192100a60148330859326d410585ed16bd0afe4b782e910da0afc4b882c911be34dc23842bf92de0b7c34e82be85bf25bc23882c911be0ba443680e912de000448f836f12162fec39d879318221ce44c68773155211f416f88ab157a0e1c44642df8002247c16488df01d2252c49a884519ba29644b485a507f62b0453a8429003e07f462642018756080455582de85d313044b742e78d8627ec0978c1285c317c466d42df937222ea16dc0691aed087e01c821e8103018c04042a980aa1afa016c3ad0be20c3c3378a5f05861fcc3ff87fd02a2054c0aa874b13ba1cbc242835d010e078c3cd879f0f4a0a1c35b86c50dae01e428382eb08f61b5401682a885af368c56142cf835205c2165c4f914750b264b78c910592256c15f837f070222344b88c89098221b206fc3b101bd0b261648381057d0b264b88001123e0dfc1be888d118a0b14263886c858b17c46c842c386be270433742bf8002247a15ec5e914d10aee0d68080855726e411e8754826f035409b429d8ab22aca0f6c28703d9078627f8676817f0d7c1ae815102a62e0a014c1e300520d741af86930b96078405f8bb2817b078c01483ad0a5e032c1ae8693017a077c5da42678bf20aa4225857284c70cc419c830901c22bfc47d425d8a0a19b43fe80e30f2612a212ac30715dd091e02f81b7027d039e0738b7a848316bc133423f991221f211bc37310f9089617882dd13f506061d8835f03021a52109c3091369066618c8198841b22dc6208bec83e71a6c0ed41e5807200120f1c3af06ba0aec34941c5860e25f20e1c91d124628fc45b41bf923a22dc101889a830b061417b405980b20fe421441bb88ee12044f541b98c9e0c94544843a836b0c945ae41b18bd225620d5c73513150656070898a832319c40c6c9ad1355060e22d860a82d312e44ab414384163422097c20f0389047e1fe86b4821727c425441078bd20fec2d88c7d0ad618fc5768a6701ad03de583896081d7082c56440d3860e0c24472402b80be016401540b58882005405a40c382f2060a060c9371092253c5c2844313f502262ff88c6810f0c544cb408383ca160203ec209067101c62778c6a80af003c00387ce80570d0c1a28241047e2c02010c2870c361c0a001c77f01c22d52000c087000600ac4708039109224dc00083c7004204cc1cf830900fa25940dc8c490eae1d6c3a589dd0de60d7c1ae83630d261a5465a85cb057614a402b8071118e2ecc1c781e1058a223a038c295050a0e440b286ac80af0354061813a8043000c043800106f6223c0d5802b11c2038403e896500ae31243ad86f30282017c3af87af09da1d5c4ee8039109224dc01089770a5627aa02bc00300fa2594038808300562384043800106f6223c07081ab06f2231c3318057091e00e41d188f7064223fc4ec896f0a961e6417486ee80e3000c01588e1010e00041bd888f06f2231c038896a8107000c01588e1010e00041bd888f01c206ac1bc80ea80af000c12a402b810e000c03e8965037200044a78849126e0f1c1ba890d07160e3409988c7111e03040158c370eae1d6c4cc89dd0de6015c456808911ee195c06586930466183c4eb872712dd015e61b87570e96277406f875b0de626643af81b900c60b8455c805703622c640698b7f0105037e0a8852b14da0d7a041c755023e0a0c370835d062a1aaa015c00300020e344478375026601f4043812d078e2574015808317e222b2060c00300020e34447838b118e243403e896512d630dc3ae8787150d022616580d1021a03ec09d87cd022e28da041c6550cae25bc47b825108920b2a03ec003053900864b2847d08f1000e25c8003004201f4000808307863374113801d12ae02244ad8683152502261c68727110d020e010807d0002021c1e384bd010604cc00e8959107224fc4948957037211f4044895b018223bc06f840d071a195c443830f0b6211f456a87570eb611e44cc874b13ba1dbc29480cb0a5e0d74349841f0232078c3098d9a81bf06e412f82370b7a2b543ab8479059202a429381171c3103062de8319174a10f42cc8b9e811316c423e861500ee202c40487af0f0e1a0464383470c69020e1e38371003a25644ab88bf0b6235b42f68cc88043022425c8087010612f403e801d12ae0bbc2db847d058606e4010840d0c2a20dc4ad40838106022600e84b91149020e043807d097a12e42db8063003a0bbc4ac88391252255c4e581b908fa2f0c3ae8adf144a00841fb85690f0e14ac2948a7d1a3d02060708ae880fb000424684b9000501c6174820b1be9000e1e381bf00720afa000c081000623dc1d189730cae021c038807d00022574060875713ba1a4c34a875b0ede1d644d089990ebe097c4a78849126e19bc33885c7089a133c354877b0d8a186404480770c4e0af431186250d9a1d8c07b805f0da2103c0f98423004e020a060c107010d01c6040800311ee0e8c45680c112ba037c470830700e21d5c49e40df8102000c47b88ad00fa231c060895d010e0e8c1b88133061e01c43ab81068183195c000407d8102000c47b83a302d101c6040800311ee))) (q (q (ReplayFast.packedGroup 6 0xcea020c965098201020b4c1ff05ca05ac5ba40419182259402085a5014e17c40b489610b7e0dcc0f588a682d316940b482c9014e17c46564041918201044b08169014e17c465685b1059105a605385f114ed01064b288c107e221a447880410636029c2f88169097203a4000891b0cde105c3ff84b30e7a29444838b2b03e207fc1e888a704a22a7a020c965014e23042f88869007216ac02081f103fe229c337861513921fcc3fc82d302d2267c3c7827901d226cc622404192ca029c2f8886902d203a4000804114f2246c444836d120d0fc6460858b12ca21a405385f1060e19bc3ff873d179605a20b6c31b0ca5041e0aa816c805b16b42f882e50c2a2cea00cc3f1014e20f449689430972255c000891b08962584083830306d20dfc1be83d700f622244608c7f15ea0fcc31d808d005a08bc10e88f1036a00621fcc71d16e9041e053800112360df44608259020d07ae17289c8820f12e40f5810712c107ae05384b912ae000445381eb12360dfc444822707f202341f9825c83d712e4000891b114e0dfc096844d12c216fc113845b19ba0c640cc83dd07ae09fc1a9803303d5116e000891b06fa2304053837f11120da403d8655107a24b44a1802d11e1113625c89570002246c1bf888901c6029c282854d07f612a43c8898d0579112e25c810792ae041c05344498a0a375a220c2e50239029e05380011235029e05388db0702259a053c0a712c910f60038d948877021c05f44318d0a0f821f7c1a701390a2e1bc828a87d7032c297824502323092145c3230ca503de0d383e0814f00e44b383ef12ae029c1458b86814f0fbc4ab803905160fbc4b3895707d6130443480e912c2246c07b83c30b5215341fd836f00f60c241c280a71465102e1b7813287d7246c1c28387118222241f583f1898221a21f5c3eb06050fbe24d816887330e643e243eb81c2337445381ff06ce018c2d787390d822f72132cb3f06a1041e41e8943125a099408343c595b2336445d43bd80be2c4217fc2ff1669095e2478652800f001c12b41b9800e06e21ddc00707dd01960038064874f001c3b8439b800e1992193c0070cd10bde003862c85df001c2b74131800e04c2176c00719710ba600383a685bf001c19342bf800e0faa13ec00707e10986003843a8477001c21841a7800e14f204ec0070a11025e00383ba812b001c04e408d86360dcc2c14057808a29fa028c52b16b61502027c65b073501360708ce08097049c25f81a6808314140768afc8023190c57b400f89ee16c41fd85e91935001e11d884b0022003c00380010f8e0bbc00c804108fa16fc3d082bf012e025404686150972282c04d85e90bda1f441c287888083212c2608011001e001c3e782f70476013c025884b04fa0bec3c482ef00320afc30a82d304c2196402b8097012a02344178835008229643e885f108fa16ac643804d179e279c3eb87df088212e41da83b30a5226843d785c51416317c62d89fa809b0044003800f05de006415f861504c21964028804d08fa16ac4f3849515f10afe11d884b012e0144027835b078a0d142ea861e84770bb40038011001e1e5c02b8097012a0234505823b08160b7c4258011000e003c15f84c10f9d0afe0088007001e212c34e87d105de006427b82610cae11f4028804d190a1e8415f8615140a149c32d84b51a7e176c4f68c8684770044003800f04760ba43e742e386d204ca11dc08d012e025450580070022003c3cb82ef0032098402080010f8e018c17187b1060e08ec0ff878907062c740d687a285c7001c008800f0f2e212c1718063060616bc130823d05de023404b8095141600043e3801906fa1e24172826b0e462aa4570837f0f450b8e008800f000e023404b809514161e84003800f00220bbc00c83bd0f4600043e388c306fe1ec215fc84305c60afa14ec29d057d02a605482be8873360415f442f95c60afa211cb43057d0dde1bb82be882f20dc15f42cd859a0afa158c2b1057d019603282be882b275c15f409981320afa208c941057d0fe639b82be87ab240c15f4085810a0afa05cc0b9057d0c3618682be87430e8415f43d3882e0afa1e8cb13057d019e03382be879f220415f439b87360afa1e6ca49057d0f162d082be8787341c15f43a78a9e0afa1d2c58916f90e8e54982be865f0cbc15f439f8b121f72127c24f057d0e462cb82be8497092c15f43798ac20afa128c251057d0dce2dc82be86c716ec15f435b8b7a0afa12dc58904b50d662d182be868f167415f43458b3e0afa1a1c59b057d0d062c48620863f157c15f431b8ab20afa18ac5890b810c462c485c2860727e415f42e390960144027897e81ff185404d40578022001c00782df10960b8c40c8011000e003c1778019086a025c028804f0096187c2d084b909820afc3ed80570b56185423e83030d3a196c427827d05a60bec31a881d01fe1f5a181c011000e003c177801908fa0b8c40c884b19ba210c08a809b0f4617a41c3884e85df12f442542e38022001c00782df086a10cc04b861f10960bbc25e8847012a14d417142ef85de212c1308097012a02340088007001e12e425e87db0032320c5ca882906da1e8a171c051009e0134171430181ca330217bc011001e001c16f426184c20bbe40882e98982212a130c011001e001c17687db05d209844108039104a) (ReplayFast.packedGroup 6 0x19e4196823119ba1172090c69d03e5043e09081cb021e0004015867f0746083426e8918841b043c09081cb0002083417fc89b070e068643984c110a605140d0420d821e0484323867f0b0a0fcc331813300020bfc260839f10ba21f463b838f0e3a08321cfc387070a214443a8c7703fe0b941fc42ff87e60c240768ccd01da12a427c844a8243072c330864708ba1604188866302660bfc1d688f7072e1df4323866108ba161420381cb115a0004490802b12ba043c3258387111e0e1407688c709c221bc05cc353024202e217fc77d0c8e198422e858507e6110c087802b039622b44ae8663026606cc0008921109224dc1848387070a223c46380ed03fe0cdc39987390e960d7c1ae808702aa054c143898700f2016c35f41cb821e00e4331813300561984323839f07e2257422e877d126e21242c2829d088611641f98453080e18541c3888f070a03b446381cb11ee0eb458581b306121cf43a8833706be0d74043820902aa054c5d841cb92ba03b430a8849126e00e417f886f0396201434983970889072e0d983091306262419b81cb156208240fc863f0912261c14385e10dbd05160768144873f0004330865f0c8e0e7a087c0010cc2197c323866b021e044c1c0839f92422f5c2df8aae8227282466e88e0821f198c09980010056198432f86490c96191c1cf83ef17c22f3446788e1112a0e1c2c283a3080e0e1445882e50982232c44a823d061e215c0898241021e1c6a1f7c3810cc604cc00086610cbe24845eb889b11ce180464183a2873f00041f7838112420e7c33d8302873f1954000802b0cc2197c3238c8b0cfe0e041c6839f0b0a00145eb840702210fbe000802b0cc2191c46c8be1119e238444a83870b020dcc43b85a5070a185445882e517b62b441c8c4c110ad0bfe17f864b07dd0aee43c80ed11dd043e3a589990a5e0eb4065811706be0d74119814f050207bc067823a81032a6c1c8804a8057198432f86471146043c32f86611146192415d84370a3212bc25c802b043a03ec11d402b805623840008081124110de32f866111460aec0158015002e00043e3808107022f3215dc6610cbe192401d800d0a3212ba063c00117ad00ae32f866111461924323802b0afe160c54486010cfa089c00a84af17c2000459284bb018d00ae32f86611146191c015810f8cfe1612063c10f02ca10da015c3630b7e08a410c8271044e12ec32f82a303e206cc32f86611146192425780d10cc6192c49b88e1000204cc490886f0f9a0c2421b80c706aa23dc19c83ad0e66266401582bb08e1020621b865f0cc2228c19684cf09b602040534437870e197c33088a3065a10dc27684ce886f197c33088a30c8e10dc37286010afe13b626d888e886f197c33088a30c8e192421b84af09da15fc2c186010cf2385c66e891689db197c33088a30c9210dc257864709b613b422e858489db086448b40a7897621ba040c165065a04b405380811159029e32f866111461924323845b095e172405386010b0a00ec1c282308103197c33088a30c8e06b4276858503e2020226dc32d0b7e136c1b944ed8cc21172271c5db190d137626e812d114a0e1c4438bab1b62138617281ff17fe0d9a26ec32d09b629cc43344db8972197c33088a30622133e330865f0c8e15fc2c186010c06132e00b88bc8727136c1c944c989c2138c32944c5800222da261c61705b218d20d9c1b3129d07260e4809481e7089c07941b3889606cc4a984c3127e13dc5b38c58898712e44a741b38366235400083811229119634e8302817b195c05e402b8cb200aa1a4c5b106910aae23282aa897f16ac4ea417d8cae05f2016c655005903ae2f680ea85ff074c17f44bd8cae31ba25bc65713fd12c629b86a2894b14dc26541d78a6e075a246c5370a41076629b81d883ab14dc29a401983aa00620e4c1c9003111fe298801888f7142c00c44798a920062238c4b7003111b625f801888d714cc00c44698a2e0062233c5470031118e262801888b7144c00c444d899200621bdc6a100310c76261801885931a6c00c425b8d3e00620d9c1b3129d085e111829c836700e40d9821704b60b244a941b3889a22840d98303128e0c7443188c306f511360d9835b089a254c0edca590cba1a6c0ed444d836600e41e182c9897224fc10b801909ee0b2462c41b3889a06cc00c894f06f6119c2348463007213dc5024217929e1a8410b444d897a253a225c4bd00310dee25c893e842f000448a41b392a606cc49f82171142253c01c837b128e000448a83f18d3a33721bdc46908ca118c2a685a907f6347218ec4c1129d085e4a7846508c600e42d784c110c6018c213876b0eea267c39e82170c822f2a0d9c1b30032130c4a741b3807206cc164c7a713ba224a0d9c95318520c74164830902660dec1b788830366245218ec73313ba00e444942c988ce118c29f8c29063a220c1c382c8863b059c19942c98a6e076a12dc69d03b5085e23284690b1d076e0008b2503b5030e0618d0a81530eb405440a78026002c087401992ca12e400c404196ca36ec0778990803300644838957008200741b5891a803325944ab801d1236029c02082950032236c184897d1925051e1d3824d028e28ba0c8c309007219c40c881c10fe626643a589dd0179010602088db003225920f5c2c7077e096a0b5c31d042e)) (q (ReplayFast.packedGroup 6 0x36841cb83c100720c2427c809f0096149c19b84cd0e661cec3a589dd0f260d7c34c84a902a2186c30e83f5086d01ae01e826f00d6069c1ab403d810a03f404e814d01a203dc1248233007a019405184c108da2adc32a80f511ea0e5c03b86150b56223c402880909f226243c284d2810b03dc1268085020503de04282f701ed040e091834f151a025207ec1a1028d027603581a7007a0272042c3d7156e00f6327808501fa09dc13f8147069a0d2c1f0814d0cb600f408181c70b0903d607a895c838f071c23641e98a0a32020e3c6830961040e32d831500c900f601e82ec81fb0e6c0e380850246053406882f704e6193c03281e9020603f401e85830caa0c6417b827305f601940fb88dd1162236443b85a70892238c52c88e083ef0bdc11982fb03ee0836260896a83ef019430a8321060a33542a687c90f8a1cf43dc8da5103622e445a88bf062e1e0419b8489025e140c31441e985ee09cc11982fb06460c9418c864f00ca0bb43d887890b0600e430a87a107323352042c06909822212032c25100ca0214211827700d201ac44282e8810b0194042806b04ea0f5417441e595da25ca0e9c8e1026625cc6ff8a78810b094454d808503a6023c32883250646049c0a6803b07da09840254085834e049c04240f784ee051c03580f683bb16341b4823683430be41d3417786ea0e0447d413d885a2e4205fc5f7017d04761288dbe817f082c17940bb80722c52051c1a716820bba03fc95d0002246403f865d017622fc66e88a505ca0dcc2d28381023a257a03fc001123201fc1c0895e80ff25744ac80bb117e17b441c8929027a24146bf87f30ffe1fe44cf872f0f76009c45283c30a9a169c30a8add0ad6104c655402793ba1d2c2f6820305ca16cc64a8c9f1bb21b2c2f281f704ce15cc65886410c7e028c16a80270302347c03f80bf018e13cc34784d8827b00041b48918821f1d2c0d940c782a6055427a40bb80020df448c40b38636089c1b18a9f14c902060008918804717b41058a79076e288c0118477090201fa030c0b3012900560ff82e5002900ae07084e0802b2dd45e988ba801b0c6432940058cd6043c0408001000a089c2df81db0225001600080051726043c002822b0102000400681f10056191c03084c1188216dc42e8063002a0dcc20b857f081a0fcc2128ce90ee900560408001021e001403085b704563104331807b03e200541d288e680c30e04002c081000200ac00288d91232018426e837280c300ac040800114b22462002c081000200ac00280611136233c090865d021e08b4040800104361f1c05d85b70cc601ec184865f0cc2031c00681f10afa0684157838f08be21f423980ed03ca121c42e873b0e72018c6048bf915521dcc360813d04d20acc17881770556109a0d0c65f0cc2031c000851108d221f40a281e510b9064e0948da1019e064c0ea4061870a00160408001000a233c4588895070e21dc52c85a506e60b941c8861515a22f6a002c10f041a0004006864703ba001c2bf8061000a226a030c08106e61694015866300f6043c0f8864b070e06841848061057603b419b873303d209b215dc4c110a107a618489dd05ca18540f48d0300ee12f43f083970e7a0cdc07682bb156e21420f4c44d125501860748309066a1ce4360873b1552018c1348233047201840f441dd8102000417f810f01020004331807b061207c40ee88b7070e21d407683370e762aa40f4426d898221520f4c87501da130442a8abd089507760028081070e043c0f481dd0cc601ec0f8864b08ca018655187390d820c2401c87330e2e1d2c4cc8a95098216bc184803905ca2dd430a847504da214442c806100b60d441cb80be800b0204000866300f60c2401c810f03e23104604800510b90206040843b800224820d9c1b308750b9e0d982e68a0706cc4c742258366089205fc1b3017d068e0d981a289eb06cc4c340d78366035a278c1b30ea912760d9849c89db06cc5a642f583660bd226dc1b31b35133e0d98d4c899706cc698407f836601fa1edc1b307b5129e0d984a6867f06cc19f4459836624e2229c1b3187d10de0d989fa885b06cc359440783661b121fcc1b308590fbe0d986da873f06cc36b42a983661b4a045c1b3011508ee0d9877a846306cc36141f383662c020e5ce0312b902060f9825f00560e0408781f10cc2197c3318387070a132c221813312ba231c470888f061203b419b87330e721d2c04088f7075a0d7c0a981ca810300ac1c088e10cc604cc184810f03e20e1c447895d01da0cdc39d8793070a231c33081f3001a1924325864704620204270886e810303b4174808f08da13e425483f3010215fa118c6610c92192c11d8b0d046108ee015838111c2198c0998309021e07c41c3888f12ba03b419b87390d821cec55481f30c9621bc07685af00c61c2a118cab70782012a0f9c1f3115908360048013046107ce1c0877d070a0e1c221802b021e07c4330865f0cc608a410c823b017604cc4ae88c711c2223c18480ed066e1ccc39c874b03960e5c1d6894511ed072e0d98849126e0d7c1ae808702a2055414182870182261c03a83fd0551007612882c6802f094420a4015861e0eb411e8a00801b197c330810f0af6180400a800d002e00ac3f2801d0f8e072c5f08a591439072e08786610cbe180400680170c06) (ReplayFast.packedGroup 6 0x4c401787f31afe0e0c463402f8cd625744ee8c0707c212c4238401991c208cc437801912e600bc0748849126e02ac019888f0706231c06c85f10c2a03a405b8d7f075e0ec453c87f30ff21fec10481f913ba1e3c3c38c1b007e1404045843705d616ac318408b8aa607b201fcdeb144e308a019c615007207a457a87c50c7e16ac2c8402f92e634dc470401988162384126802f072e0064018c86f028a1aea017c02f10dd006612d801903920f82017c6f911c1004e003843b00262384017895d019200c41a8886f072e0ee437c81328063004c01788e10192072c4ae88ad0876008c003886f0c9e192c328832506420c8c4428d8b087a169404581a706ae00fc18a89e104ee161402980330062024414a809308ba0e1c34183e10316075c0ae847f09c9024e2ed811712e619bc3ff86c90272066c1ca8173031e058c219843f0c150246456802308760c941918885087a001c00988e1005e257406481cb064204cc6c585a50116069c18a864f13c216142ed856506ae006c01c8849126e231c301897301221af433a8af70fe618fc245899f0d4e03c40ef85910c1e0ab416840918a0a1e32045c885060a02445b1896b03e214ea01fc4e710de25740e583250646221421e8d8b00360c84099864f109224dc1ab8117007e25cc18a89e104ee161402985db0d7a19d457b87ff0ff2122424586c90f1e04e4254819b07ea0f8404588c7030607e42e284f481170e0c291403f8862129423c402f802622b421d8023000e0324437808b12e601f41ab802f01460c941918885025610f407d84310a3a075c22d402f90de01f44708973013e126c4378849126e024c4b5854d0b5236fc1a88133060a221417e8b63007e231c0f880fb09ce10c41518461033617140708337146600bc39d83f7075e0ec435c8107086d024e1a88091864a22144f08b628033006412d83e0805f0384184854d041616a419b802f021e1cca03ec8e112e6301c406873d0ea211441dc8133034e027c1cb8973109224dc35d830901c201f40d9408b80262384456843b0046001c064809101260e5c0d383b908e2231c04584ff0f19022e46382fd013e04cc18488850cd600e442486710fe61d2c4ee818106ba078c34985cb01160b1c394828d064d024e04888c711c221bc1ab811706a22214110827700a600dc07d80930f1a038401d409388ce11e41f040918122024c4b540b794ba35fa049c2950cd60b1c24789e104ee17c433787f313ba301c1ab844506a204ac019840916c6193c04a8585095e060c2e985cf05a10246470849b007221bc42489370a9a17dc6df8133061202443db87c10f761d2c3f1873d0ff2376c33a80e101ca0354268821f0dba1bdc049828518d902460a188e0802702dc18c88ad0046032413b8013067600341d48033058e0442009c43b115a008c00380c90016004c13c83191b7e29541df837d06fe0c545b082930676024424781108123158c3338652807706b4675877e8047001c06488ad08760e6c1e0803b11c2008c17d88c7073609cc048864f0ca222141a68b0d096a11ac23e84a508de2a244b5409187822d6201dc8ad08760e6c1e0831916b100360248c8a800f10ec4568251019221bc04888c70206001c4b5860701ee0304163848f001a0a8c30484570fe203ec1aa8351014612cc1df861f06b20de413e803b16c50036060811d04a2197c2e882b1001a0c1444280fd01f600fc6ca40fd92d6238410580fc81f722143f5803b088d0306128839b0782008e0958356800f22b40648091023a0944081896b01ee001c0118319085e322c1c083bf021a03ec193848f06f207bc14585d70525008e04888c70206047443780c112e604cc470896b04160c242f68022818309444b588e1041603041ab8117085e192c08e81330612048c343838707ba096c13b888f035a014c58f412392d62384105811d02660c2407e4007915a0324081896b01ee0244463811d04a221bc0f8814f14aa10bc55683050ca20c944428007007612bc07ec13312d617b407e89730047008c4c040fd89ce126c335812308b6118439d81ad19f9008e4ee874b026623844b580390b6217b4424897301fa29dc6c781e303020bac0708022829f07c445680c9020625ac07b8091118e094443780b70183047409981a7013e0e5c4b585b10bda238401c830901fa048c06087328247084c47040c18e9627741ae835f03c60604349869505020a1c0a7860f0a4e135c3e980c10cbe0c7c2ec40fd92d6238409983090072212449b897301fa19bc0e985510fe6039406a874b13ba1abc0f181810461040e128841106c600740d389e104f503de064886f12ba22b404888c7023a04cc07b88e10206038c1bf888e8207238409187bb0205051e1c0897282470fec2d885ed14ea1e3c081c3810ff2079207bc95d0612082c0e58a3501d50246128886f01ee0d8c04881a714aa10bc4708305070a0e0c4b98dff111e0384241409184a2024417e888506aa0b1c3e6821506f20a3c30f84b306b103f64b589731bfe05ea07bc2fb04a20b1c6dc40f58bc210da064c8ad007a10ea04ec15502a210da042c319087101ae000803d145101960348d8880970c246c9403d807a07c40328b0d0976049c20c8a2f00d628dc09983a7029a130423680d1007624dc424895d0c7a235c44287cd088a238444780a30192)))) (q (q (q (ReplayFast.packedGroup 6 0x18542d5806d00ee18d42f882b505e906d6000887c8343089c08985bf0342076c44841a1836a01ec1138113061206820dac21904521e8c000887d06de22440e98879077206d20e9c22702260c1c0d0c09503e2056a0c2c6ed0281055e0ab8a150551036e24580db094504360c68001097206142ee8919021a068411f8922830b00040c68bd08307320c0c281328033060c00c414382860062032c0650031073e10b801883870a540e141bf852a06fa0e4c2951881071e14a860a83730e3c00c41a385f600620d0c389003106361be8018830b0dc400c415f830e061203cc30700f207d41984079860e0cc44c5820500f100be4d0802e80f301e4667409b90de06840c6809b08ca21ac429815f031e378405e41a1813621bc0c68853031e0e041b78385070e215c42d801910a207fc17284b910a62eac59586e90e7104361c58018813721bc0c7800110ba1a741f883c310d6185423e84b910ce043404d419d8bda2dca0cdc47d073e100c21b87090d0210740de418f889621ba060c2eb01810636000885c831318dc15b862e82fb277429583b5073a05f45ad81888317000448e4183875a0dac099415b8be2329a06cc21b0031029613583e51a05025e10185b505ca11f406c40958446006200bc3c7002e215c007886b0936089c2df8cdd06fa0f7400c827f0be201b41e880370119005e24d8095002e214204ac4f709362eac33887f90f1e025455f886a812b13dc33887fb0f0e1fe43c7849b175616fc23e8d69095207c41f98587011a176c63a40178072219c27b885d101e05940c585bf08fa060c573806d0cda149c29585290286105c3f987f90ff61ff400c84b30e9627743c787870f5e295c00b8aeb14c221640528133012a18cc6e282d909d902560cd81650c1e186420a84ed049e027c04b815b0129029601c885f101e0eb416a8087058613b435680a1014a0824077811e8317003c43540998aa6165200bc01704a20264132417b822623820b6c4fb18b9057618783ad06b9012e2aa804a82272f6c1c88001119e044c43b817b022621dc25c88d90002233c27b81830cda268425c88d909ee057400088cf025a044c43b816d112a003c46e81830cda1fcc2df87d7190e0c6c05488cb003b007412883d2830717c40b9c383003105b60ae84b911b211f4468881f00c616dc0c184f7001e23740c5840d082e195430a8a05031a10a41fa83fd02da1ea43eb8c5b190e34940b9416d89ee11f432a8615140a14a42958989134237ac33685df044a13d411c816c831b13dc3b5876d0ede27744d087ab05aa317c3368c5b02e5062e27b88bb078a1db43b781a513421eac3ec8c5f0cda293c2ef85450a5208946814183822621dc00088cf02f70e1c471415d82ba04ca0b9c5df080505b627b85b700c609ac38e87230e3e26843d787d918be19b42a28d0282bb0004467815d022712e446c847d000213e45ca82cb022a22543d488dd1902044a0b1c5cf068505761b68876829f1cfc6ee41438b7e0bec186822304fe00dc1e8413189ee19b2095c36b0031048e6a982a8823b0afc2c1410f8116090a033c88f0896019c0878891111e044625c888b001e221a087c3c7185d019e4478067111504362f680bc80cf019c448844b0d3a0f0c43b847d08de02f61c2801880cf21dc2d885e90cde1fec3c387ff0e7a1fcc4ee874b13320c2401c887f10260f1c12f80bf15060ccc0c082d5017a00fc43c861500cd041e26a84d10a7d040e294869081fb13a425040fb85820a2207bc2eb14f503c60788387123103c61c38b2481b317b45b88b748193001c47b40c1890218da051c30f075a0d7c5ef84b6812713fc51d409180be07ca045c715046101f605e8a8280f30c4c714403f8c6200fc3174061800a05b201fc0af05e900ce1918898805f106c41381cf1a4608ea010c3f30119006600088b7003223240178021006600fc6448c64809708e4525403380420064464802f116200cc69b88be807f22fc019c4b9118d00662628019070222c200cc8c700420e1c00c8874805f323c46340278ff6008e3c38c868043215426088c68033112c25c8145117d004e57687f30ffe1fe439787bb004d003603c8075061e06ca003c8ad000e10ec00c800d03e2089c4b58d6b028d003621d88ad002600641248007019221bc0118133070225cc18c80a3013e00344ae8655109224dc1be837f118e223c0718505137a1fcc3ff87fb0e962774380819d15ea31fc05586430c7e0fd40f183ef086e068c010402380320da421d4019915a032400380230876004c00c824d005e25cc1c2824d003200bc4b9834112ba21bc238807d070e231c00c895d11c20924437888f01c20dbc099803300961934249849112d61f344f0845d13bd00ce46388e1111e21bc0708249049a04cc148804b12d6001400c895d11c200e4124824d00660f7c01f80610d0e1c3c1514061800a11740dc865306a615dc0c5806104fd00fe00286150b4a09c4586847d088a10242fe82a30d0e176c2ba89e70ca6149c6d54033800a223c437801912ba18544708039046610c41f08683006616941388445081216142a5864f0b220d4c3e481170d920132019c03313c20c9432983530af2361a019c58708121112017c86f005e0db4447836b118e17c44ae8d9108e100be470886f026600bc44780e1031a1dfc238895c805f) (ReplayFast.packedGroup 6 0x23744358b371bf1059645480bd12d60b94106886b026a237459b831d06de25646058908823f00ac132409d8dd633d2026c96b009a197c3438265087e10d402a816508950136026895900ab12e44b5404d80aa25ac1b7890904ca112c27c813511ba0c2407680390666267451087330dd61ea440284c10e96052c028804d10d501560bb89cd017a0dbc48483ad026a2374132830901da110c498884107921ccc39d874b06ba0d7c0068087050e031c04e820900aa047a0bbc26502ee066447980bd06de24240cf8959026a23744b583ad126221041e487330e7613043a586b910d60034023419f8cc234820ccc1770cc2099409a88dd017a0dbc48486870a1a25644b5865d0b4a06640a2886a83330f1c09a88dd1262210401e80bb115105de330847b0d0d04d609a896a829f07843fd878703a504d60a7896d026a2474116810d0be2112c6c88161898221aa0a7c1350702247209ac3c70315048e2d8896a824313044b9411584460584067410b875a027206bc9850f7634ea057c98b06ce0322040c25f000d002e005832a80e70e040bd407183c20772010c02109720202033c063040e16cc07081ad19ea2b3c65d86eb0de613f43dc87ab182637a4340402197a20084038889b119e019c0e481ff00e62dd42ee407380e2226c01088cf00ce07fc039871d130609342ee406780e601c444d8067172a1772039c44b1246008446784f7098234d442e40718bba00844678071123a126c0398121078604d4225847d022a019a039c0e90692248a038cbd10042233c260885d07ce16fc01081db119d008608685dd015e01c41b9831b089601cc61789230be204c43fc876f01ae089c14e873108ae071c2e78343081a008206bc44b00e630bc491810d0be204c43fd8787042a226a039c44b015e01c42ee84c1093606e4644892300e60f0c1138683053901ce260892306ea0c0c342807280e302bc2ee810d123a17b403883c3037e035c16b8bd081af2474488882b021a02bc03883c3113630bc0a7892280e324742ee810d122220ac0858c2f1246070c3fc878f0f760fec15e80710c7e035a085c91d0bba0fec5fe8c7f0592248a05bc3ad016d02be08680af026a2472057c5dd0216239c09184c119ba067c11980af08fa2efc61781770596127c065410b824617740868135123a16fc66e822703320344057847d177e1a0c617858709f20b2c1f9810a815f043416489230be202bc33741358bda18a43dd87d9190e2f42091c89b17a204340e486150b5617740f48ad104ce248a057c5dd021a13043fd87870ff21e3c3f989dd133e2444415861504b2195403b8c1b1136061c2df8227033e16ac25f82330c5e164405782d9136615540914021924617c423e81d90f52296c01081351a6e233a09ac227011a0fcc646402181d204d40bd8421044e00820ecc4f7161d05960b2848c837305940ec416182ca0582033c1b900cd04260848066839b0734033426b8a3a019a134c36d00cd099e1c6806684cb0e1c03340f981f2019a131c51b00cd0446088845882fb195c0be422b864a08aa111c32504450936000826280d70fa42ab401d80d60072023c4f9008d058e1b98162833b16cc0ce404b8caa012a07ec48901f909266d8808084870ae43064237863210ba0ebc0011ac1066e086823680f300e403c41719306075a05dc4f9005603b417281ff00720c2459587330e761ce43a589dd175e1ebc396878701be078c19f814b02ea17840cd402993ba1d2c18480390051011e07181ad02e1011602280470176208a11fc08b048903c607080e901e2019a11cc5b70369055e0f1815706bd06ce187800d059e06ca11bc001031a2482026c309007201340f184f08463032c40183c8845b0dfc033422b8252123c26484ad019d088e24c84c90252033a110c58306760fcc0688ddc8437143c033407d860e01f44d54219850a0a1c27a409d86ba0d7c141809c842f07fc0ad421583a6248a01ac64f006a2d12109c0390cae232a108c211115a04341c088af0be20dfc033844b1b22130442942118002226a102c0ed06c907de15a863083eb00e40af8b5b0d0107ce105829883df0a5c295862a83db17c403640418e661fcc02041e985ca17c40f48130838307fc0e041e5832207920f4c5ad0c2a26dc3fd41e5825604ca0b9c17300cd01e63f987ff13321cf403c40cd836e03340a041df8612056a0ebc9a10081074e17285f1165d06d623e82e0805f260c017417585ca07fc22a406780ce223a020c1750422317c6918041047504464dc88bb09d9019e08888910896000443e81b50c2a019c43980bd05ca340c26087e110a21c941c08bed022506d60da83031116074c443806710e6075c089810d1bc2112a0ebc1b50606222c0e9888700ce21cc46182ba83a706d4181888b022222440338873063a131c4288001012e02f443e41b58222224434e81b48223112c0888113021a17c4033887305ca12e4443813119f61fea0a7c01303b90446260844b03a634dc4284067836a112c0a7806710f604441b788908223053c08841d38972221a0a7c1b50342053c1f8889083430dec66e414f8972053c443416386360c0c02781630745053e0da83c70342097c409849b09ee19c426087f30ff21fec3fe885108fa27743b7878f0f0e1ebc56c8c5b034a074c20b808d081a0fcc0a741d388fa)) (q (ReplayFast.packedGroup 6 0xaa402e82f10ce5003e01e849b001e0312022c0c312e5003e011800f007900fe18c81a705de094c52a403d80260114042803d0492257a01ec085008a004c4ae810d022600e4000803d06f620e401181b1012e229409589050b620c2433787f30ff61d2c4ee878703c6060401f86150785025e022808512ba004c0868097022502fe00080be810b004c000803d02e6000401e8013025604cc01180850a0a032c0bd80ed0bd226ba065c0130335021604285428187000405e803c808b011402a40ad988e307421b4097832e008a022c013008a02460c6817a808b008c022819700260242022c46d0002004c022803d012302f418e8972808b004c01e818d008901f607c8164808b0244009802315da1fcc3ff873d025605ec4cc804513ba1d2c109801301a604cc056833300fa2164070817281230c74003408b8046022c06280910422227440b88a510a617a40bd813101d200e43f987ff0ff6381c64687f513ba1b243c3820f03fa159c20084890916030c06684f5107e319c15a8c0e812303140458001007a004c01181a3012e04340bd85e90196024447785b101ae108c0f882f28123025c009810d0116000401e80c502f6032c43389291072008c2f485b108fa035c26784eb09f6024407280d5093a36b4309823b025e15b410f87b6812320e40118929099e13ec27585b10122186430983f9080e1d9420780eb08a60fbc0d2811b089d03ae02f81b7171a0ef2048c47d004616c418380390bd2279c31785390faa1f844ee873d0d921a4c1808a63027605041d981fd0121035e23e8daf0045032e01c80230bd2005c09880e90fe61ffc3fc87fb1c0e32343fa89dd0d921eec3c3856707c61004244848b17e6030c0668d1f05ce07dc3494097812e0316000808b004602144af887117fa02fe00981730079022e260808b012f008c007895c811713040394085800200f400980bc80e7000401e80130a4901be59588010979009606582d5047d004e0118001007a004c012820300de01cc1bd808502f60c7414c807e810b009401189fd00dd01ce037802313ea0092037c01300de112a038c269026501be0128013000200f4037817b098201c41c0887080e3025c011406f804600942d982030bda11f40d7819c804b004c000803d00460094108807300e20dec1e1854d0b4e19540df899f13ba01bc67c8077183603ec0c38369026635ac06280b703f60bac0874071802612e403980250422004c000803d004616c423e800f00fe01c4477808b06b608dc042825107b204a40a482788117008c2f6877680e3008c039800f107224a423e85b1004a00042f680710116219c26784ff09d613ec0ee8a5f15e632ac29582eb1a3d022e260801280e3008c039800f107224a40128001037202dc03840738026112c00984b9004a004c0e180250422004c000803d004611f403983c30d3a13044388bfd045901ce01185ed01fd0096011802502f616c405f4025802612e4012844b002500960bd802502f6004c000803d00461a740e9847d08de0f0c45280eb14622b12012c02308fa11bc012820b0bda24ec4af83fb01d603f47054013804601cc0458849126e004c09980d702f600041b4803c81af01cc0118197011701cc0118123109224dc000803d0bda032432b808b045a0da433781330fe61fe41d6830f0e9627743dd82c306ba021c633818102a605540dd84db076e0a5c6fb408b82ee01ce000803d12e60e04000803d039225cc03982650116097c0b08463031d01ce000803d12e601cc01185ed08fa048c04582e50c6e1f6410180d6811707244b98001007a0e0423880c90392048c424893702f6029c011847d08de0c1c10586570bda0cc406b87330e761ce43d587d9100e2664554898d01ee06240fa85730ada132c1ff855101161aaa0e4c02312ba0724091844903b5077e236886e83b70724011895d03e605ec0ecc001045a00f20e4c001007a25cc039802312ba07245e387c10e7a25cc10281d38002099401e41c992e6000401e8381000200f4064895d004605ec10580eb060e1f0439e833701da099207ec7bf0f76186430987730f261ebc3ec841f01fa03dc20789b90eca14ac61384068387075c03f41bf804617b44c041b98cae1fec3c387f90f761fcc4ee899f004617b430a854d0b4e34cc60d89790c6218bc08181ee833f076c457419984320572045ce1d02320914123808a8317186c36f4177804605ec12a80c882cb04243e64161915a00ac0bd413586ba0d7c141824302a2022a02ac001007b008449040258b62008e01e802312da04d446e81770efe1ffc380873d00aa097c4988841041a21ac00181ad01c204dc50d8333004a0c2c16286a680ab25ac01e802312da04d446e81770efe1ffc36488a919ea0582026c5051a6900f601e813511ba008c4b6896b041a21ac69b804c807b062c02a813511ba05944b58001123a066401e87ff10d60c7439e895904d22fec484418b82ca04d446e8b370316059409a88dd004625b40ef82691211015602a813511ba0834435816511e60c1c4ac8bcb130a1fe40ccc0231afe25b20b2c1730315008e0c580230d3a25aa011c96b0046013625c8958804705dc106886b02ca25ac1e1804d0bb604d446e836f12120c245e580230e7105de225896a82cb059405e804d041a176c0bb85b7115105de45482e5026a) (ReplayFast.packedGroup 6 0x25cc00d800f12ba13dc0ff8039109200344378671001635a43f987fd072e0ee40d380ed01ba1d2c4ee87af0fce04cc04f80510612055a005c009005e003c4ae84f7000e07fc6b480d101da07340048007012e049c0058ab6803710ec007895d02f625cc4768172801b003c69b895c801700d40a64009801210ec005838108da21bc005843b04ca02f447b800f12ba24dc424817b060e0f2c39987390e961b04019836f02660eb4118800d026a06a402f848105d602c2005c8f70cae10ec007895d126e21244b98029001622b41b4819b02660c3c1d6822d0a0a16dc2f882e51afe0b0c57887f302a205544ee81ba801700240ef8849126e23dc014843b06d204cc1d6810f01fe00f40c6822d001e25744b985050016176c33a87f30e961ffc38080e30366006c06b402992e6003c4ae88f7126e21240bd830700c222b40328133075a085c020897d032226643a5802909de1404297898507b628aa032c17b11ee22b4183843b042e04aa030c97300c20194004846c80cb23dc0bd800f12ba21bc03285f10cde26b41e5406581120502030c10f001e10ec07f8433087e01a4099806f00ca018421d406f91ee05ec007895d01fe21bc1e580a90e6501a621f8433021e003c07f812b00cb071c0414061821e003c07f81a3012a019406b400980d210ec1c088f70cae0004007895d126e21240bd83070172031409983ad019604b400488ad154616dc39980bb13321d2c4ee89c70a5d0026062813311ee003c4ae817b060e01a442480ff021e03ac27c80ed016614ac07980d500c2002406b81f1066e01bc39d86190c261e4c3d7814b094d03ce087810501fa07c41f989bf066d03ae21d826500d1018624a806081970314099817b11ee195c007895d01fe21bc0e583cb0e661cec4cc8aa90ee602a4100810f11590316034836f087502e603480bd087502ce5278a03096d01a6034843a812f003c4ae84f70b4a06d2034c09700d225cc456819b001e257427b8238812f01a445688f702f60c1c007895d12e613dc0e088f712e6003c4ae84f7126e21240f2407988fa16dc0e284f70ce201040b880790ffe1db43d487d7046605f404b8a5a80d3003c4ae897309ee03fc08780b3007a002c11680c500d2176c1f9886f0cea038c3fc878f1bb902ce4b9817b021e003c4ae84f711ee03fc0e286710fe6028e0548070812f03fc1a28347081a183c6f88d0305ba0442034c00f01fe02cc079803d049e092c06283a7057e040409d8069073604940a6400b807a0412004c009001500be44280b8801f12ec00740238efe05ca009c5b71bf1003e25c8937001e0cf4009809b0192000421d838102f602f407884e08027003c009897310de008c19e80c90be205a2011c86f001e0cf4064806312e6004c21d85b7109200e4095813302e6038401789ab0dd61c7440289850ff2008a00fc325091e007c0c94045812e0424590401f84c2086c07c822b1641003e49b8471001e007c012c3810875007e007843b10de000447b8045000a03fc0bd80f1004a043c00f81f1027e0ce4399825701520ca4099402590de0584132401f800203c423e8849000a03fc12f810f01d6041406583f301aa143424880ff04ae0b7c09983ad01520f3c399876b081a0ce4210801f03f2017c012815d01460a0c406874907d5009632b874f0e9a1d0c40283ab0049011602289370cd6003a010c0010041003e02a84bb001e25ca019c1ff19d9003e0198013001e07c447b830702b5003e009803311ee0c1c4378849007203fc24d85f1042e056c33788ad03f208243f987ff0ffa043c082873d0f5e031409b80a7038e171400787e308e211f408381d0806725cc00988f710de05cc0ca89850ff21dfc23840138972004a001c033000500d601a8002829f0884001406b8342000a007c00f00d505260b18002812b025400141438286000a044c089000505060e7800281b30364001413f93c2000a030c06100050016002800281e703cc00140b38166000a09dc2db000504c61f88002825f11940014123859a000a08ec3a10005043e1b18002820b0a7400140ff8636000a07ec3cd000503ee1e8800281ef0dcc00140eb86ee000a046c08d0005020e041800281cb287400140d794ca000a06ac45d0005034e66e8002819b0cbc00140cb9512000a062c5830005030e1148002817f08bc00140ad843a000a053c4050005025e2048002811715fc00140858b02000a039c5870005019e2ae800280bb156c001403d844e000a011c2d50ce219bc41385070bbe02b4203816700ba2dac09f401d803a000a009c97300aa004c437846302f6004c0cd886f004622b40a7822c8047000c082831b06c62a2411380f302d60472009c97300aa05ec116818d058a11c2007c5650007004c02a80bd0046003c49489370982217c009810d022624ec0428003012d008e007806700aa004c01180bd12bd008e009800f00ce25740868113007a0a7c04540038046081c05f80030079019e25c80a7109201cc011801300aa06340bd8097017e019c01e40978972001a039c00f00e6030c04b88668187003c5394097801e01cc05f801312ba0434089803d0116008c41c806680e701cc25c88f680e712e4065817b00e602fc01e877f0ffe1cf40ca84b9014d0216009810d022623a4183802300720fa41f1893b0e2e1edc15e405d8e26))) (q (q (ReplayFast.packedGroup 6 0xc0c18001000600b41d682e2801700040028007000608441b4806b026623dc4248937061e003c2d5880d100a20243a889a10f0e057420d818d0be20a1c060810a800f000400284ff000e19dc2f88026800f06340014005845a000e00284c100050016001844b000211f42d58005000e002c04d88708017001400c80030226002c0a2802b001a04c4452400b8002000c23e85ab000e099449d895f0012260c134811317f601ea003c0010c2a0052002c0010b5611f430a80190006044c01c83c7017a001442f880f10e2219c00584f700da005c50285df10a614ac2948de9080e08ec68187070faa1f5c3ef898913421ebc575877f14b6001c6dd81bd00b60ff407780a10d69001600c80010006044c05e85ab0c2a00144af80e902e606b427c8b9515a205fc0c288af05a6014c04a827e800b11f40028172803312e4001400b800205b42f78026800f000430a899f13ba012c08184f48007000c236817b10de002c003801912e6047c05e401982f621bc005800700060064238895d009a05ca00cc2590001002e437817b00060f1c47b800b12e602f413280f106de04cc00083ad0b5618541838039126e2124057842b0e661cec4c2811b02321d2c4ee877301320d7c043869902aa121409e879d08ee0164357400b800623dc437817b126e006423881cb00e2002c0074019800206543998985133227743fc8c1b02be209c691841b027900162b887a90125000e00083c700060014424893702f616ac00c80bd0036001c20c81330176099200dc001126e02f400489890e9a260c37e847d0c2a212432a88f7060e099407684f9066e036c25484a3182208240fc83f50c7e28140cc86af09ea14ac37b85e10316056414d816e801300042d5876d0f521f5c40280088033000c0bd80310009002600086550c2a040c23e8c87008618d426185f30bc20bac03b8437080605e434040058002000c32a8849126e25cc27b86150b5611f40368015140a17bc2ef852b0a52001401180070ff60894591400591ee00040b9801914ba1dfa001c95d09760024002801b067a21bc064825f017a371c0b0800304d6007a004c95d0976000400e83110b56006c19e817b12e621bc06480250002185423e80150012176c65540098042007c131821b0011007e03e801e80130024255808a804b15c404e402180ce0364042401f8002123c586804516420eec05382ed003e04a46d0800909be033a00ec08100371a2400d801d02f6212449b886f11ee02f400085ab08fa185418381ad01c219544c581ab162e1ccc39d87390236017c4ee87af0f0e040c4bb86ff098603d200ec2650037000400d861512e623dc3bf847d0b561fcc00a89dd003201da00dc00102e609a40998973016e23da00ac5f11955004e00081eb12890046000825901920da405b8132801f357c000400b900226aa004c6470c9e017405a400180120084004812f0012008400484c1001203dc000844b001e0434005800d09f2004443880e3035a11f456c87a90f5a262425483f3011a00f410882e50b6e0332008c4f9021a17c46c8801704720842006c95f058a219a000c0090982002407b800108960074089800b001e2eac006801110e22e540cf401189f200243bf8d690ff207c43c7808d07e63772006c0090226002c0078bab12be219c45284ff16ed0006004844b0012044c008800d0026002c000814510e1000600880008027002c004800f12be219c01585f1114a36441bd83c2801b004400780090016050c091840d089600340098871115e22ec5078ae08027002407b800f0286112c0088113078e004c42c885310be203c03c40139a6e044a006c00b001e257c43388a509fe06b41e2400b83b2002426080090042003407b865d06f60074089800f01fe002c00d802510e2067c0ff82e5002a004c20685db009e10d4041402589ee34dc11c885280370024089800f12be219c45285f103fe0b94009400d83b20024008800d089500462608008801b003c004811300160034000887101d2004409188af081a0052008c8f90012008407b83c30022030c046803707ba09fa008c0090042003c08980f701fe03ec0f88a6301461cca000c0090042000408980f71a6e216442f880f002e01e4429400d801e0024089803901ee03fc477895f10ce0c1c2f8847d042e056c33788a503e21fcc3ff87f9011a052406b89990e7a1dbc1f9840d023a262c210823318f5002e0048173004100260058025087600342368973003604cc0058009031a08b4007895d0a0a001c49b884910de038c2f882e50b6e19bc6b9825d1baa004464a8cb101561fcc31d83f5100a120468f874b0301006e1b4800a801b25cc21d800b00120c640c6822d001e257427b8007126e0cf407f877f012e1fcc3ff87f90e962774364878f01b6053c05680bf01ca251424b8129072e0ee41e0813301be021c006886f0c7a0452006c0e3035a018c07380570271002e0048007001a002c00d802904be05840ef402984ca10ea00dc43b02f60024003800d03fe002c007895d126e2124172836f02660c2400d80ed09f22cac399873b0e721d2c3c9872d181a036c25184a902ea18fc1fe8219054e0a941b085e100ea054406384a7046a079a00dc2650015003621d80bd0017002c0bd801b08da002400381ff001e2574602886e801710ec004800702f6) (ReplayFast.packedGroup 3 0x51c001800b10de004c645800f0949004e005833d0192097c00180ad017e004c072400f8002123c005833d0192018c001822d06322c34068804900ce00fc047803b022e12d41c981d48017002c00781210702000a007c00b0006003c1c088f8801f00040058003065a003c11e8015031e024417282410e36266454a82e2802b000430a8003070200042d6823d12e621c4086806305ca0292007c00b00060844007806b028d003e00183690266003c40688090e021e1c1c080010016000c1088c870c2a16ac23e863512e621c408680d309720a840eb80470459002e000800b0b5a000c00a88f70882043200ac0010016)) (q (ReplayFast.packedGroup 2 0xc008818c800f00242608007028e000a004c00300160034004865d070221c400284b902fe01fa004c001001a002c001818d0d3a21c449d86150b5611f400484b91312070c002817f09f22b4407182cb05ca12a43d6821107e61e1c01e84e300e5003600584b9000200143358003031a07b4006400b8006) (q (ReplayFast.packedGroup 1 0x2c03f838100160004002897302fe1972005c001000e096c1bd8972801300040038003063a051a000c001000e000c0c6800906f6034c12c82108013) (ReplayFast.packedGroup 0 0x2a8003070200140008120800b001c0c780030012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2478513 : (runProg 6 (evenMask 217) (s2478513,get4 s2478513 0) p2478513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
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
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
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
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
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
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3332 := (m.bitC 1 2 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3336 := (m.bitC 1 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3913 := (m.pairC 2 1 32 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3921 := (m.pairC 2 0 41 0 (by decide))
  have Z3922 := (m.pairC 2 1 41 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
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
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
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
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4041 := (m.pairC 26 0 41 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4056 := (m.pairC 28 0 41 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4085 := (m.pairC 32 0 41 0 (by decide))
  have Z4086 := (m.pairC 32 1 41 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4092 := (m.pairC 32 1 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h28 h30 h36 h43 h56 h58 h60 h61 h63 h64 h92 h94 h100 h107 h108 h122 h123
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2478513 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,Z876,Z1729,Z2796⟩,⟨⟨(R Z270 u5 5),Z3967,(R Z270 u5 5),(R Z270 u5 5)⟩,Z1023,(R u56 (R u36 Z2030 36) 56),Z3198⟩,⟨⟨Z480,Z4054,Z480,Z480⟩,(R Z1231 u120 120),Z2346,Z3458⟩,⟨(R u7 Z720 7),(R u94 Z1539 94),(R Z2589 u122 122),Z3674⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3904,(R u1 Z39 1),(R u1 Z39 1)⟩,Z902,(R (R u36 Z1840 36) u44 44),(R (R Z2857 u120 120) u127 127)⟩,⟨⟨(R u7 Z336 7),Z3988,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1092,(R (R Z2138 u44 44) u58 58),Z3309⟩,⟨⟨Z522,(R Z4076 u60 60),Z522,Z522⟩,(R u121 Z1274 121),Z2377,Z3512⟩,⟨Z762,Z1558,(R Z2645 u123 123),Z3755⟩⟩,⟨⟨⟨Z88,Z3927,Z88,Z88⟩,Z935,(R u101 (R Z1904 u69 69) 101),(R u57 Z2927 57)⟩,⟨⟨(R u1 Z395 1),Z4010,(R u1 Z395 1),(R u1 Z395 1)⟩,(R u7 Z1149 7),(R u108 (R u107 Z2259 107) 108),Z3335⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4115,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,(R Z1362 u28 28),(R (R Z2458 u44 44) u64 64),Z3574⟩,⟨Z782,Z1585,(R (R Z2694 u100 100) u120 120),Z3783⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3947,(R u36 Z160 36),(R u36 Z160 36)⟩,Z982,Z1958,(R u121 Z3137 121)⟩,⟨⟨Z452,(R Z4031 u60 60),Z452,Z452⟩,Z1193,(R u101 Z2320 101),Z3424⟩,⟨⟨(R Z649 u69 69),Z4147,(R Z649 u69 69),(R Z649 u69 69)⟩,(R (R Z1472 u30 30) u61 61),(R u121 Z2529 121),Z3619⟩,⟨(R u1 Z817 1),(R Z1657 u92 92),(R u56 Z2757 56),Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3884,(R u65 Z21 65),(R u65 Z21 65)⟩,Z881,Z1758,(R Z2802 u120 120)⟩,⟨⟨(R u7 Z314 7),Z3973,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1041,(R u57 Z2070 57),(R u63 Z3228 63)⟩,⟨⟨Z484,Z4059,Z484,Z484⟩,(R u57 Z1242 57),Z2354,Z3472⟩,⟨Z728,(R u94 Z1543 94),Z2594,Z3706⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3908,(R u1 Z43 1),(R u1 Z43 1)⟩,Z906,(R (R u36 Z1844 36) u44 44),(R u56 Z2866 56)⟩,⟨⟨(R u7 Z341 7),Z3993,(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1102 u30 30),(R (R Z2143 u44 44) u58 58),Z3318⟩,⟨⟨(R u107 Z535 107),Z4085,(R u107 Z535 107),(R u107 Z535 107)⟩,(R u121 Z1280 121),(R u63 Z2385 63),Z3524⟩,⟨Z769,Z1564,(R u36 Z2650 36),Z3759⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3933 u60 60),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z945,(R u37 Z1909 37),(R u121 Z2940 121)⟩,⟨⟨(R u65 Z422 65),Z4015,(R u65 Z422 65),(R u65 Z422 65)⟩,(R u71 Z1169 71),(R u108 Z2268 108),Z3339⟩,⟨⟨(R u108 Z579 108),Z4121,(R u108 Z579 108),(R u108 Z579 108)⟩,(R Z1366 u28 28),(R u108 Z2474 108),Z3579⟩,⟨Z794,Z1614,(R u37 Z2710 37),Z3792⟩⟩,⟨⟨⟨Z181,Z3953,Z181,Z181⟩,(R Z994 u28 28),(R u37 (R u7 Z1974 7) 37),(R Z3155 u127 127)⟩,⟨⟨Z456,Z4036,Z456,Z456⟩,(R u56 Z1197 56),Z2330,Z3432⟩,⟨⟨Z670,Z4153,Z670,Z670⟩,(R u94 Z1527 94),Z2560,Z3651⟩,⟨(R u65 Z840 65),(R u37 (R u1 Z1678 1) 37),(R u56 Z2764 56),Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3896,(R u65 Z26 65),(R u65 Z26 65)⟩,Z885,(R Z1814 u100 100),(R u56 Z2807 56)⟩,⟨⟨(R u71 Z321 71),Z3978,(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1070 u69 69),(R u121 Z2096 121),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z488,Z4065,Z488,Z488⟩,(R u57 Z1250 57),Z2365,Z3495⟩,⟨(R u71 Z745 71),(R u94 Z1547 94),Z2616,Z3712⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3914,(R u65 Z62 65),(R u65 Z62 65)⟩,Z911,(R u101 Z1890 101),(R (R u56 Z2881 56) u64 64)⟩,⟨⟨Z360,Z3999,Z360,Z360⟩,(R u7 Z1132 7),(R u108 (R u107 Z2198 107) 108),Z3323⟩,⟨⟨Z548,Z4091,Z548,Z548⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u107 Z2409 107),Z3545⟩,⟨Z773,(R u63 Z1569 63),(R u56 (R u36 Z2659 36) 56),Z3763⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3939,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z952,Z1931,(R u121 Z2944 121)⟩,⟨⟨Z440,Z4020,Z440,Z440⟩,Z1177,(R u37 Z2281 37),Z3382⟩,⟨⟨Z602,(R Z4127 u60 60),Z602,Z602⟩,(R (R Z1389 u92 92) u123 123),(R u57 Z2497 57),Z3596⟩,⟨Z800,(R (R Z1630 u30 30) u64 64),(R u101 Z2732 101),Z3806⟩⟩,⟨⟨⟨Z247,Z3958,Z247,Z247⟩,Z1000,(R u101 (R u71 Z2000 71) 101),(R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨Z467,Z4043,Z467,Z467⟩,(R u56 Z1201 56),Z2336,Z3437⟩,⟨⟨(R Z678 u30 30),Z4160,(R Z678 u30 30),(R Z678 u30 30)⟩,(R u94 Z1531 94),(R Z2565 u58 58),Z3656⟩,⟨Z864,(R u101 (R u65 Z1704 65) 101),(R u56 Z2768 56),Z3868⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3900,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z894,(R u36 Z1830 36),(R u63 (R u56 Z2815 56) 63)⟩,⟨⟨(R u71 Z331 71),Z3983,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1080,(R u121 Z2109 121),(R u63 (R Z3237 u61 61) 63)⟩,⟨⟨Z496,Z4070,Z496,Z496⟩,(R u121 Z1265 121),Z2372,Z3505⟩,⟨Z754,Z1554,Z2632,Z3742⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3921,(R u65 Z66 65),(R u65 Z66 65)⟩,Z921,(R u101 Z1896 101),(R u57 Z2920 57)⟩,⟨⟨Z386,Z4003,Z386,Z386⟩,(R u7 Z1141 7),(R u108 (R u107 Z2252 107) 108),Z3328⟩,⟨⟨(R Z568 u44 44),(R Z4098 u60 60),(R Z568 u44 44),(R Z568 u44 44)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),Z2439,Z3568⟩,⟨Z777,Z1580,Z2675,Z3776⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3943,(R u36 Z156 36),(R u36 Z156 36)⟩,Z964,(R u101 Z1938 101),(R u57 Z3014 57)⟩,⟨⟨Z446,Z4025,Z446,Z446⟩,(R u56 Z1186 56),(R Z2299 u61 61),Z3388⟩,⟨⟨(R Z625 u5 5),Z4134,(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1393 u123 123),(R u121 Z2516 121),Z3615⟩,⟨Z807,Z1641,Z2748,Z3828⟩⟩,⟨⟨⟨Z264,Z3963,Z264,Z264⟩,(R Z1018 u92 92),(R u56 Z2025 56),Z3186⟩,⟨⟨Z473,Z4048,Z473,Z473⟩,Z1213,Z2342,Z3446⟩,⟨(R u7 Z713 7),(R u94 Z1535 94),Z2577,Z3663⟩,⟨Z869,(R u36 Z1725 36),Z2772,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3881,(R u1 Z15 1),(R u1 Z15 1)⟩,Z877,Z1730,Z2797⟩,⟨⟨(R Z272 u5 5),Z3969,(R Z272 u5 5),(R Z272 u5 5)⟩,Z1025,(R u56 Z2031 56),(R u94 Z3199 94)⟩,⟨⟨Z481,Z4055,Z481,Z481⟩,(R Z1232 u120 120),Z2347,Z3467⟩,⟨(R u7 Z722 7),(R u94 Z1540 94),(R Z2591 u122 122),Z3677⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3905,(R u1 Z40 1),(R u1 Z40 1)⟩,Z903,(R u36 Z1841 36),(R u56 Z2860 56)⟩,⟨⟨(R u7 Z338 7),Z3989,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1095,(R (R Z2140 u44 44) u58 58),(R (R Z3311 u120 120) u127 127)⟩,⟨⟨Z525,Z4077,Z525,Z525⟩,(R u121 Z1276 121),Z2378,Z3514⟩,⟨Z764,(R u63 Z1560 63),(R Z2646 u123 123),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3928,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z938,Z1905,(R u57 Z2928 57)⟩,⟨⟨(R u1 Z398 1),Z4011,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u71 Z1161 71),(R u108 Z2261 108),Z3336⟩,⟨⟨Z574,Z4118,Z574,Z574⟩,(R Z1363 u28 28),(R (R Z2460 u44 44) u64 64),Z3575⟩,⟨Z785,Z1590,(R (R Z2698 u100 100) u120 120),Z3784⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3949,(R u36 Z161 36),(R u36 Z161 36)⟩,(R Z991 u28 28),(R u37 (R u7 Z1962 7) 37),(R u121 Z3138 121)⟩,⟨⟨Z453,Z4032,Z453,Z453⟩,Z1194,(R u101 Z2322 101),Z3425⟩,⟨⟨(R Z651 u69 69),Z4148,(R Z651 u69 69),(R Z651 u69 69)⟩,(R Z1473 u61 61),(R u121 Z2532 121),Z3620⟩,⟨(R u1 Z823 1),(R u37 (R u1 Z1666 1) 37),Z2758,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,(R u65 Z22 65),(R u65 Z22 65)⟩,Z882,(R Z1760 u100 100),(R Z2803 u120 120)⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z3974,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,(R Z1044 u5 5),(R u57 Z2074 57),(R u63 Z3229 63)⟩,⟨⟨Z485,Z4060,Z485,Z485⟩,(R u57 Z1244 57),Z2358,Z3475⟩,⟨(R u71 Z736 71),(R u94 Z1544 94),Z2607,Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3909,(R u1 Z44 1),(R u1 Z44 1)⟩,Z908,(R u37 Z1875 37),(R u56 Z2869 56)⟩,⟨⟨(R u7 Z342 7),Z3994,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u94 Z1104 94),(R u108 Z2154 108),Z3319⟩,⟨⟨(R u107 Z538 107),Z4086,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1282,(R u63 Z2392 63),Z3528⟩,⟨Z770,Z1565,(R u56 (R u36 Z2653 36) 56),Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z3934 u60 60),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z947,(R u37 Z1912 37),(R u121 Z2941 121)⟩,⟨⟨(R u65 Z424 65),Z4017,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u71 Z1172 71),(R u108 (R Z2275 u100 100) 108),Z3341⟩,⟨⟨(R u108 Z587 108),Z4122,(R u108 Z587 108),(R u108 Z587 108)⟩,Z1378,Z2488,Z3589⟩,⟨Z795,(R (R Z1627 u28 28) u30 30),(R u37 Z2716 37),Z3801⟩⟩,⟨⟨⟨Z184,Z3954,Z184,Z184⟩,(R Z995 u28 28),(R u101 (R u71 Z1988 71) 101),Z3158⟩,⟨⟨Z457,Z4037,Z457,Z457⟩,(R u56 Z1198 56),Z2332,Z3433⟩,⟨⟨(R Z673 u30 30),(R Z4155 u60 60),(R Z673 u30 30),(R Z673 u30 30)⟩,(R u94 Z1528 94),(R Z2562 u58 58),Z3652⟩,⟨(R u65 Z845 65),(R u101 (R u65 Z1692 65) 101),(R u56 Z2765 56),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3897,(R u65 Z31 65),(R u65 Z31 65)⟩,Z887,(R u36 Z1819 36),(R u63 (R u56 Z2808 56) 63)⟩,⟨⟨(R u71 Z322 71),Z3980,(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1073 u69 69),(R u121 Z2100 121),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z489,Z4066,Z489,Z489⟩,(R u57 Z1251 57),Z2367,Z3500⟩,⟨(R u71 Z746 71),(R u94 Z1550 94),Z2618,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3918,(R u65 Z63 65),(R u65 Z63 65)⟩,Z917,(R u101 Z1891 101),(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R u71 Z365 71),Z4000,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u7 Z1135 7),(R u108 (R u107 Z2205 107) 108),Z3324⟩,⟨⟨Z551,Z4092,Z551,Z551⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u107 Z2415 107),Z3563⟩,⟨Z774,(R u63 Z1571 63),(R u56 Z2660 56),Z3764⟩⟩,⟨⟨⟨Z141,Z3940,Z141,Z141⟩,Z954,(R u101 Z1932 101),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩,⟨⟨Z441,Z4021,Z441,Z441⟩,Z1182,(R u37 Z2285 37),Z3384⟩,⟨⟨Z605,Z4128,Z605,Z605⟩,(R (R Z1390 u92 92) u123 123),(R u57 Z2499 57),Z3610⟩,⟨Z801,(R (R Z1631 u28 28) u64 64),(R u101 Z2736 101),Z3823⟩⟩,⟨⟨⟨Z259,Z3960,Z259,Z259⟩,Z1003,Z2011,(R (R (R Z3182 u30 30) u61 61) u64 64)⟩,⟨⟨Z469,Z4044,Z469,Z469⟩,(R u56 Z1202 56),Z2339,Z3439⟩,⟨⟨Z700,(R Z4165 u60 60),Z700,Z700⟩,(R u94 Z1532 94),(R Z2567 u58 58),Z3658⟩,⟨Z865,Z1712,(R u56 Z2769 56),Z3873⟩⟩⟩,⟨⟨⟨⟨Z35,Z3901,Z35,Z35⟩,Z897,(R u36 Z1831 36),(R u63 Z2817 63)⟩,⟨⟨(R u71 Z332 71),Z3984,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1082,Z2117,Z3302⟩,⟨⟨Z499,Z4072,Z499,Z499⟩,(R u121 Z1268 121),Z2373,Z3508⟩,⟨Z758,Z1555,(R Z2641 u123 123),Z3752⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3922,(R u65 Z69 65),(R u65 Z69 65)⟩,Z922,(R u101 Z1898 101),(R u57 Z2921 57)⟩,⟨⟨Z387,Z4004,Z387,Z387⟩,(R u7 Z1145 7),(R u108 (R u107 Z2253 107) 108),Z3332⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4099,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,(R (R Z1338 u92 92) u122 122),Z2444,Z3569⟩,⟨Z778,Z1581,Z2677,Z3778⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3944,(R u36 Z157 36),(R u36 Z157 36)⟩,Z966,(R u101 Z1939 101),(R u108 Z3095 108)⟩,⟨⟨Z447,Z4027,Z447,Z447⟩,Z1187,(R u101 Z2313 101),Z3390⟩,⟨⟨Z628,Z4135,Z628,Z628⟩,Z1447,(R u121 Z2519 121),Z3616⟩,⟨Z810,Z1642,Z2753,Z3829⟩⟩,⟨⟨⟨Z266,Z3964,Z266,Z266⟩,(R Z1020 u92 92),(R u56 Z2027 56),(R u94 Z3188 94)⟩,⟨⟨Z476,Z4050,Z476,Z476⟩,Z1219,Z2343,Z3449⟩,⟨(R u7 Z714 7),(R u94 Z1536 94),Z2580,Z3665⟩,⟨Z871,(R u36 Z1726 36),Z2773,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3882,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z878,Z1755,Z2798⟩,⟨⟨(R u7 Z304 7),Z3970,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1028,(R (R Z2058 u100 100) u120 120),(R u94 Z3200 94)⟩,⟨⟨Z482,Z4056,Z482,Z482⟩,Z1235,Z2348,Z3469⟩,⟨(R u7 Z723 7),(R u94 Z1541 94),(R Z2592 u122 122),Z3701⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3906,(R u1 Z41 1),(R u1 Z41 1)⟩,Z904,(R (R u36 Z1842 36) u44 44),(R u56 Z2862 56)⟩,⟨⟨(R u7 Z339 7),Z3990,(R u7 Z339 7),(R u7 Z339 7)⟩,(R Z1097 u30 30),(R (R Z2141 u44 44) u58 58),(R (R Z3314 u120 120) u127 127)⟩,⟨⟨(R u107 Z526 107),Z4082,(R u107 Z526 107),(R u107 Z526 107)⟩,(R u121 Z1277 121),Z2381,Z3515⟩,⟨Z765,(R u63 Z1562 63),Z2647,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3929,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z940,(R u37 Z1906 37),(R (R (R u57 Z2929 57) u58 58) u61 61)⟩,⟨⟨(R u1 Z405 1),Z4012,(R u1 Z405 1),(R u1 Z405 1)⟩,(R u71 Z1163 71),(R u108 Z2262 108),Z3337⟩,⟨⟨(R u108 Z576 108),Z4119,(R u108 Z576 108),(R u108 Z576 108)⟩,(R Z1364 u28 28),(R (R Z2461 u44 44) u64 64),Z3577⟩,⟨Z787,(R Z1603 u127 127),Z2700,Z3786⟩⟩,⟨⟨⟨Z178,Z3950,Z178,Z178⟩,(R Z992 u28 28),(R u37 (R u7 Z1971 7) 37),(R u121 Z3149 121)⟩,⟨⟨Z454,Z4034,Z454,Z454⟩,(R u56 Z1195 56),Z2325,Z3427⟩,⟨⟨Z652,(R Z4150 u60 60),Z652,Z652⟩,(R u94 Z1475 94),Z2541,Z3644⟩,⟨(R u1 Z825 1),(R u37 (R u1 Z1672 1) 37),Z2760,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3886,(R u65 Z23 65),(R u65 Z23 65)⟩,Z883,Z1765,(R Z2805 u120 120)⟩,⟨⟨(R u71 Z319 71),Z3975,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1046 u5 5),(R Z2086 u43 43),(R u63 Z3230 63)⟩,⟨⟨Z486,(R Z4062 u60 60),Z486,Z486⟩,(R u57 Z1245 57),Z2361,Z3483⟩,⟨(R u71 Z739 71),(R u94 Z1545 94),Z2613,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3910,(R u1 Z45 1),(R u1 Z45 1)⟩,Z909,(R u37 (R Z1888 u5 5) 37),(R u56 Z2875 56)⟩,⟨⟨(R u7 Z343 7),(R Z3996 u60 60),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u94 Z1111 94),(R u108 Z2158 108),Z3321⟩,⟨⟨Z546,Z4089,Z546,Z546⟩,Z1288,(R u63 Z2398 63),Z3531⟩,⟨Z771,(R u63 Z1566 63),(R u56 Z2654 56),Z3761⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3935,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z948,(R u37 Z1913 37),(R u121 Z2942 121)⟩,⟨⟨(R u65 Z430 65),Z4018,(R u65 Z430 65),(R u65 Z430 65)⟩,(R u71 Z1174 71),Z2276,Z3372⟩,⟨⟨(R Z593 u92 92),Z4123,(R Z593 u92 92),(R Z593 u92 92)⟩,Z1381,(R u57 Z2490 57),Z3591⟩,⟨Z796,(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z2722 u61 61),Z3803⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3955,(R Z189 u100 100),(R Z189 u100 100)⟩,(R Z996 u28 28),(R u101 (R u71 Z1997 71) 101),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z459,Z4040,Z459,Z459⟩,Z1199,Z2333,Z3434⟩,⟨⟨(R Z675 u30 30),Z4156,(R Z675 u30 30),(R Z675 u30 30)⟩,(R u94 Z1529 94),(R Z2563 u58 58),Z3653⟩,⟨(R u65 Z849 65),(R u101 (R u65 Z1698 65) 101),(R u56 Z2766 56),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3898,(R u65 Z32 65),(R u65 Z32 65)⟩,Z891,(R u36 Z1822 36),(R u63 (R u56 Z2811 56) 63)⟩,⟨⟨(R u71 Z327 71),Z3981,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1076,(R u121 (R u107 Z2102 107) 121),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z492,Z4068,Z492,Z492⟩,(R u57 Z1253 57),Z2368,Z3501⟩,⟨(R u71 Z748 71),(R u94 Z1551 94),Z2619,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3919,(R u65 Z64 65),(R u65 Z64 65)⟩,Z918,(R u101 Z1892 101),(R (R u56 Z2884 56) u64 64)⟩,⟨⟨(R u71 Z366 71),Z4001,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u7 Z1137 7),(R (R u107 Z2222 107) u123 123),Z3325⟩,⟨⟨Z557,Z4093,Z557,Z557⟩,(R (R Z1312 u28 28) u58 58),(R Z2432 u127 127),Z3564⟩,⟨Z775,(R u63 Z1572 63),(R u36 Z2663 36),Z3774⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3941,(R u36 Z154 36),(R u36 Z154 36)⟩,Z958,(R u101 Z1934 101),(R u63 (R u57 Z3010 57) 63)⟩,⟨⟨Z443,Z4023,Z443,Z443⟩,Z1183,(R u37 Z2287 37),Z3385⟩,⟨⟨Z609,Z4129,Z609,Z609⟩,(R (R Z1391 u92 92) u123 123),(R u57 Z2503 57),Z3613⟩,⟨Z804,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u101 Z2738 101),Z3826⟩⟩,⟨⟨⟨Z261,Z3961,Z261,Z261⟩,Z1012,(R u36 Z2022 36),(R (R (R Z3183 u30 30) u58 58) u61 61)⟩,⟨⟨Z470,Z4045,Z470,Z470⟩,Z1203,Z2340,Z3443⟩,⟨(R u7 Z707 7),(R u94 Z1533 94),Z2568,Z3660⟩,⟨Z866,(R u36 Z1723 36),Z2770,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3902,(R u1 Z37 1),(R u1 Z37 1)⟩,Z899,(R u36 Z1834 36),(R u63 Z2824 63)⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3985,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1083,Z2124,Z3303⟩,⟨⟨(R Z515 u43 43),Z4073,(R Z515 u43 43),(R Z515 u43 43)⟩,(R u121 Z1270 121),Z2374,Z3509⟩,⟨Z759,Z1556,(R Z2642 u123 123),Z3753⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3925,(R u65 Z70 65),(R u65 Z70 65)⟩,Z926,(R u101 Z1899 101),(R u57 Z2922 57)⟩,⟨⟨(R u1 Z389 1),Z4007,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u7 Z1146 7),(R u108 (R u107 Z2255 107) 108),Z3333⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4100,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,Z1341,Z2450,Z3570⟩,⟨Z779,Z1582,Z2682,Z3780⟩⟩,⟨⟨⟨Z158,Z3945,Z158,Z158⟩,Z969,(R u101 Z1941 101),(R (R (R Z3100 u92 92) u122 122) u123 123)⟩,⟨⟨Z450,Z4028,Z450,Z450⟩,(R u56 Z1189 56),(R u101 Z2316 101),Z3395⟩,⟨⟨(R Z646 u69 69),(R Z4137 u60 60),(R Z646 u69 69),(R Z646 u69 69)⟩,(R (R Z1469 u30 30) u61 61),(R u121 Z2523 121),Z3617⟩,⟨Z811,(R u94 Z1647 94),(R u56 Z2754 56),Z3830⟩⟩,⟨⟨⟨Z267,Z3965,Z267,Z267⟩,(R Z1021 u92 92),(R u56 (R u36 Z2028 36) 56),Z3192⟩,⟨⟨Z477,Z4051,Z477,Z477⟩,Z1220,Z2344,Z3452⟩,⟨(R u7 Z716 7),(R u94 Z1537 94),Z2583,Z3666⟩,⟨Z873,(R u36 Z1727 36),Z2784,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3883,(R u65 Z19 65),(R u65 Z19 65)⟩,Z879,Z1757,(R Z2801 u120 120)⟩,⟨⟨(R u7 Z305 7),Z3971,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1032,Z2064,(R Z3205 u122 122)⟩,⟨⟨Z483,Z4058,Z483,Z483⟩,(R u57 Z1239 57),Z2349,Z3470⟩,⟨(R u7 Z725 7),(R u94 Z1542 94),(R Z2593 u122 122),Z3703⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3907,(R u1 Z42 1),(R u1 Z42 1)⟩,Z905,(R (R u36 Z1843 36) u44 44),(R u56 Z2863 56)⟩,⟨⟨(R u7 Z340 7),Z3992,(R u7 Z340 7),(R u7 Z340 7)⟩,(R Z1098 u30 30),(R Z2142 u58 58),Z3317⟩,⟨⟨(R u107 Z529 107),Z4084,(R u107 Z529 107),(R u107 Z529 107)⟩,(R u121 Z1279 121),Z2382,Z3519⟩,⟨Z768,(R u63 Z1563 63),(R u56 Z2648 56),Z3758⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3930,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z943,(R u37 Z1907 37),(R u121 Z2939 121)⟩,⟨⟨(R u65 Z415 65),(R Z4014 u60 60),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u71 Z1165 71),(R u108 Z2265 108),Z3338⟩,⟨⟨Z577,Z4120,Z577,Z577⟩,(R Z1365 u28 28),(R u108 Z2473 108),Z3578⟩,⟨Z790,Z1606,(R u37 Z2703 37),Z3789⟩⟩,⟨⟨⟨Z179,Z3951,Z179,Z179⟩,Z993,(R u37 (R u7 Z1973 7) 37),(R u121 Z3150 121)⟩,⟨⟨Z455,Z4035,Z455,Z455⟩,Z1196,Z2329,Z3430⟩,⟨⟨Z665,Z4151,Z665,Z665⟩,Z1499,Z2557,Z3645⟩,⟨Z833,(R u37 (R u1 Z1677 1) 37),Z2762,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3895,(R u65 Z25 65),(R u65 Z25 65)⟩,Z884,(R Z1791 u43 43),Z2806⟩,⟨⟨(R u71 Z320 71),(R Z3977 u60 60),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1056,(R u121 (R u107 Z2093 107) 121),(R u63 Z3231 63)⟩,⟨⟨Z487,Z4063,Z487,Z487⟩,(R u57 Z1248 57),Z2362,Z3488⟩,⟨(R u71 Z742 71),(R u94 Z1546 94),Z2615,Z3710⟩⟩,⟨⟨⟨Z61,Z3913,Z61,Z61⟩,Z910,(R u101 Z1889 101),(R (R u56 Z2880 56) u64 64)⟩,⟨⟨(R u7 Z344 7),Z3997,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u94 Z1119 94),(R Z2168 u122 122),Z3322⟩,⟨⟨Z547,Z4090,Z547,Z547⟩,(R (R Z1309 u28 28) u30 30),(R Z2404 u43 43),Z3534⟩,⟨Z772,(R u63 Z1568 63),(R u36 Z2657 36),Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3936,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z950,(R u37 Z1915 37),(R u121 Z2943 121)⟩,⟨⟨Z436,Z4019,Z436,Z436⟩,(R u71 Z1175 71),(R u37 Z2278 37),Z3373⟩,⟨⟨Z599,(R Z4126 u60 60),Z599,Z599⟩,Z1384,(R u57 Z2493 57),Z3593⟩,⟨Z798,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u101 Z2729 101),Z3805⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z3957 u60 60),(R Z190 u100 100),(R Z190 u100 100)⟩,Z999,(R u101 (R u71 Z1999 71) 101),(R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64)⟩,⟨⟨Z460,Z4041,Z460,Z460⟩,(R u56 Z1200 56),Z2335,Z3436⟩,⟨⟨(R Z677 u30 30),(R Z4159 u60 60),(R Z677 u30 30),(R Z677 u30 30)⟩,(R u94 Z1530 94),Z2564,Z3654⟩,⟨Z859,(R u101 (R u65 Z1703 65) 101),(R u56 Z2767 56),Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3899,(R u65 Z33 65),(R u65 Z33 65)⟩,Z892,(R u36 Z1825 36),(R u56 Z2813 56)⟩,⟨⟨(R u71 Z328 71),Z3982,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1077,(R u121 (R u107 Z2106 107) 121),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z493,Z4069,Z493,Z493⟩,(R u57 Z1254 57),Z2369,Z3503⟩,⟨(R u71 Z751 71),Z1553,Z2630,Z3733⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3920,(R u65 Z65 65),(R u65 Z65 65)⟩,Z919,(R u101 Z1895 101),(R (R u56 Z2885 56) u64 64)⟩,⟨⟨(R u71 Z368 71),Z4002,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u7 Z1139 7),(R u108 (R u107 Z2250 107) 108),Z3327⟩,⟨⟨(R Z567 u28 28),(R Z4097 u60 60),(R Z567 u28 28),(R Z567 u28 28)⟩,(R (R Z1313 u30 30) u58 58),Z2435,Z3566⟩,⟨Z776,Z1574,(R u56 (R u36 Z2666 36) 56),Z3775⟩⟩,⟨⟨⟨Z155,Z3942,Z155,Z155⟩,Z961,(R u101 Z1937 101),(R u63 (R u57 Z3012 57) 63)⟩,⟨⟨Z444,Z4024,Z444,Z444⟩,Z1184,(R u37 Z2291 37),Z3386⟩,⟨⟨(R Z621 u5 5),Z4133,(R Z621 u5 5),(R Z621 u5 5)⟩,(R (R Z1392 u92 92) u123 123),Z2511,Z3614⟩,⟨Z806,(R u94 Z1636 94),(R u101 Z2746 101),Z3827⟩⟩,⟨⟨⟨Z263,Z3962,Z263,Z263⟩,(R Z1017 u92 92),(R u56 (R u36 Z2023 36) 56),(R (R (R Z3184 u30 30) u58 58) u64 64)⟩,⟨⟨Z472,(R Z4047 u60 60),Z472,Z472⟩,Z1209,Z2341,Z3445⟩,⟨(R u7 Z710 7),(R u94 Z1534 94),Z2574,Z3661⟩,⟨Z868,(R u36 Z1724 36),Z2771,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3903,(R u1 Z38 1),(R u1 Z38 1)⟩,Z901,(R (R u36 Z1839 36) u44 44),(R (R Z2856 u120 120) u127 127)⟩,⟨⟨Z334,Z3986,Z334,Z334⟩,Z1088,Z2135,Z3306⟩,⟨⟨(R Z519 u43 43),Z4074,(R Z519 u43 43),(R Z519 u43 43)⟩,(R u121 Z1271 121),Z2375,Z3510⟩,⟨Z761,(R u63 Z1557 63),(R Z2644 u123 123),Z3754⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3926,(R u65 Z71 65),(R u65 Z71 65)⟩,Z932,(R u101 Z1901 101),(R u57 Z2926 57)⟩,⟨⟨(R u1 Z392 1),Z4008,(R u1 Z392 1),(R u1 Z392 1)⟩,(R u7 Z1148 7),(R u108 (R u107 Z2256 107) 108),Z3334⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4114,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,Z1358,(R (R Z2456 u44 44) u64 64),Z3572⟩,⟨Z780,Z1584,Z2688,Z3782⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3946,(R u36 Z159 36),(R u36 Z159 36)⟩,Z970,Z1957,(R u121 Z3136 121)⟩,⟨⟨Z451,Z4029,Z451,Z451⟩,(R u56 Z1191 56),(R u101 Z2317 101),Z3397⟩,⟨⟨(R Z647 u69 69),Z4138,(R Z647 u69 69),(R Z647 u69 69)⟩,(R (R Z1470 u30 30) u61 61),(R u121 Z2525 121),Z3618⟩,⟨(R u1 Z814 1),(R u94 Z1648 94),(R u56 Z2755 56),Z3831⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3966,(R Z269 u5 5),(R Z269 u5 5)⟩,(R Z1022 u92 92),(R u36 Z2029 36),(R u94 Z3193 94)⟩,⟨⟨Z478,Z4052,Z478,Z478⟩,Z1225,Z2345,Z3456⟩,⟨(R u7 Z719 7),(R u94 Z1538 94),(R Z2588 u122 122),Z3670⟩,⟨Z875,(R u36 Z1728 36),Z2786,Z3879⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2478513 ok2478513)
