import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2267056 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 130304007577765) (lf 6510321741) (lf 3408215)) (node (lf 1140957193) (lf 1482805) (lf 16846282987) (lf 1695751)) (node (lf 2214813709) (lf 1441187618913386528) (lf 1711436586065690684) (lf 13893025846)) (node (lf 3557072901) (lf 14027432133) (lf 3457321) (lf 3557072901))) (node (node (lf 10000343173) (lf 12819243183) (lf 122610177917086) (lf 3424613)) (node (lf 10134659219) (lf 1396146124410372118) (lf 1957999) (lf 10201096216)) (node (lf 10805829783) (lf 1859779) (lf 141304224555201) (lf 13087801408)) (node (lf 10846892702916925472774) (lf 53331750395977) (lf 3506485) (lf 10846892702916925472774))) (node (node (lf 22541666230281) (lf 3288702993) (lf 876643) (lf 3252619)) (node (lf 3691175955) (lf 35738222026805) (lf 203417839222834) (lf 109962437656616)) (node (lf 6510092321) (lf 57729796874311) (lf 3178761) (lf 2031683)) (node (lf 10920940892388331913224) (lf 2785348) (lf 3473729) (lf 10920940892388331913224))) (node (node (lf 3020005381) (lf 3557187619) (lf 9076870067985174806694) (lf 3506559)) (node (lf 119307280507017) (lf 8389107765) (lf 140754200363224) (lf 16644407340)) (node (lf 6644097059) (lf 1695949) (lf 3424537) (lf 16912449615)) (node (lf 96218878664867) (lf 6376104027) (lf 3293515) (lf 96218878664867)))) (node (node (node (lf 1597573) (lf 1062946280693907596) (lf 139103322218715) (lf 3539287)) (node (lf 3288604689) (lf 1387141674136125476) (lf 7315742765) (lf 1884167)) (node (lf 1279055281669750796) (lf 141300197630113) (lf 141304224768237) (lf 138550679928886)) (node (lf 99517413531813) (lf 15906611405) (lf 3244331) (lf 99517413531813))) (node (node (lf 11074183301) (lf 16040452267) (lf 1585320401457348640) (lf 3285391)) (node (lf 14161207443) (lf 1107989974220161174) (lf 131407344681134) (lf 13892780056)) (node (lf 12819095703) (lf 598085) (lf 3187075) (lf 123158187999296)) (node (lf 127004935774371) (lf 53331750363153) (lf 3424567) (lf 127004935774371))) (node (node (lf 79791760533807327459983364) (lf 106114751783085) (lf 7315431461) (lf 3375485)) (node (lf 100615985504407) (lf 4094124085) (lf 2056419) (lf 15436415016)) (node (lf 53330676293649) (lf 12101532530700077023240) (lf 3211535) (lf 13422420040)) (node (lf 128104447385737) (lf 22952001606) (lf 3211591) (lf 128104447385737))) (node (node (lf 9961593105864873607174) (lf 3691405331) (lf 7047028777) (lf 11274616839)) (node (lf 972865490711134356) (lf 106115691405471) (lf 8389615675) (lf 105565196386356)) (node (lf 11476983971) (lf 1925327) (lf 3391773) (lf 138553498501216)) (node (lf 129205167038635) (lf 16846135515) (lf 3178833) (lf 129205167038635)))) (node (node (node (lf 1597587) (lf 3288719399) (lf 6510338139) (lf 3375457)) (node (lf 10805715081) (lf 99517749035156) (lf 8389500973) (lf 16912449543)) (node (lf 2214846491) (lf 1153027620231053472) (lf 139105000063196) (lf 109963645616186)) (node (lf 810742502202319010) (lf 647239) (lf 3440941) (lf 810742502202319010))) (node (node (lf 581639) (lf 1450033) (lf 141302345441489) (lf 3457393)) (node (lf 1237015) (lf 1531963) (lf 7449747505) (lf 138548666662936)) (node (lf 4362346527) (lf 565253) (lf 3293443) (lf 13422362691)) (node (lf 127005875364007) (lf 123709085556937) (lf 3359035) (lf 127005875364007))) (node (node (lf 110512261111941) (lf 106114751766673) (lf 1603340847549022244) (lf 3473789)) (node (lf 18143619768329) (lf 8389107771) (lf 16712130791) (lf 100067101294636)) (node (lf 123705863905425) (lf 128107132035209) (lf 3440913) (lf 16644636744)) (node (lf 1044928033423917192) (lf 136904298930377) (lf 3342663) (lf 1044928033423917192))) (node (node (lf 1695889) (lf 12550840499) (lf 128108608430249) (lf 12214919222)) (node (lf 1269787) (lf 105015911309471) (lf 8255135803) (lf 123157382692916)) (node (lf 2751766563) (lf 1053962173398220994) (lf 3359007) (lf 2751766563)) (node (lf 26941055131685) (lf 1810525) (lf 3342673) (lf 26941055131685)))) (node (node (node (lf 2483101701) (lf 7449468967) (lf 6510338079) (lf 3514795)) (node (lf 7674638256168252833928) (lf 170427993702438) (lf 7315497005) (lf 98966247473176)) (node (lf 6375596059) (lf 811075) (lf 25636585566) (lf 15436562490)) (node (lf 810742502202318980) (lf 1695943) (lf 3375413) (lf 810742502202318980))) (node (node (lf 1630343) (lf 35737416605737) (lf 9445746397716005126304) (lf 3359091)) (node (lf 30238650343447) (lf 1126004372998078634) (lf 1657384043480219696) (lf 102265856147496)) (node (lf 4362346521) (lf 927851487757353094) (lf 3482023) (lf 15033172035)) (node (lf 10920940892388331929636) (lf 1008921229322190992) (lf 3350935) (lf 10920940892388331929636))) (node (node (lf 6198790635083801870468) (lf 864788446912512144) (lf 9076870068535266394278) (lf 3383707)) (node (lf 1261025489527685128) (lf 4362575917) (lf 1153058410315186392) (lf 109962706092076)) (node (lf 1008894837821472912) (lf 8560262142083443769480) (lf 3227927) (lf 1884239)) (node (lf 32438613270563) (lf 136354476007624) (lf 3457353) (lf 32438613270563))) (node (node (lf 1695903) (lf 12282388643) (lf 7315742763) (lf 12886007872)) (node (lf 6107389979) (lf 1581121) (lf 16846250171) (lf 102266795671606)) (node (lf 3557105701) (lf 6241755205) (lf 3309863) (lf 3557105701)) (node (lf 90673421238059478307602444) (lf 761947) (lf 3473749) (lf 90673421238059478307602444))))) (node (node (node (node (lf 1106053) (lf 792728653582860428) (lf 8389402717) (lf 3424599)) (node (lf 5435957261) (lf 1387141674136125476) (lf 16040943787) (lf 1695879)) (node (lf 4093911067) (lf 175926222913568) (lf 1711436586065559612) (lf 123157516910646)) (node (lf 95119098552483) (lf 14832771277) (lf 3506473) (lf 95119098552483))) (node (node (lf 11074084997) (lf 16040468655) (lf 1843297) (lf 3457381)) (node (lf 10403094675) (lf 105015642841239) (lf 909419) (lf 13087473688)) (node (lf 12819112095) (lf 1613893) (lf 141303956119745) (lf 109964048269376)) (node (lf 10846928735012479320070) (lf 5436448841) (lf 3522869) (lf 10846928735012479320070))) (node (node (lf 40133852274697) (lf 35737416572945) (lf 811043) (lf 3449251)) (node (lf 3691241495) (lf 35738222026797) (lf 2056439) (lf 11274936360)) (node (lf 35736342700049) (lf 44535120453641) (lf 3227913) (lf 2031811)) (node (lf 92919941079177) (lf 22817767492) (lf 3506497) (lf 92919941079177))) (node (node (lf 5167751181) (lf 3557187603) (lf 1908841) (lf 3539327)) (node (lf 88520954912905) (lf 8389107757) (lf 2056315) (lf 138550008840236)) (node (lf 11208532131) (lf 1794253) (lf 3473689) (lf 16913129596)) (node (lf 102816082665643) (lf 6376087579) (lf 3342667) (lf 102816082665643)))) (node (node (node (lf 1204359) (lf 1062944631225090188) (lf 139103322218701) (lf 3359067)) (node (lf 82209907429036952849055752) (lf 169328817643556) (lf 1024109) (lf 1884295)) (node (lf 1279072875734892570) (lf 106115624206496) (lf 1153060609606910172) (lf 105565599039546)) (node (lf 95119098552453) (lf 15906480269) (lf 3309867) (lf 95119098552453))) (node (node (lf 73735) (lf 12819226791) (lf 1585320401457250336) (lf 3375473)) (node (lf 99516071190675) (lf 1107986125593821334) (lf 7449976913) (lf 123155503644696)) (node (lf 14966841503) (lf 4899512325) (lf 3195139) (lf 15436611648)) (node (lf 100617059377319) (lf 5436416017) (lf 3473719) (lf 100617059377319))) (node (node (lf 79791760605864921497911300) (lf 106114751783081) (lf 1603340847951921220) (lf 3391869)) (node (lf 711652314142883974) (lf 68723570860085) (lf 2056371) (lf 16644374568)) (node (lf 106113677910169) (lf 12101532530700077006856) (lf 3244303) (lf 13893173320)) (node (lf 128104984289417) (lf 22952001558) (lf 3227975) (lf 128104984289417))) (node (node (lf 1187975) (lf 3959840803) (lf 7047028777) (lf 11275395112)) (node (lf 972861642219094152) (lf 106115691372719) (lf 1007723) (lf 13087703092)) (node (lf 8338730055520019054755) (lf 1794243) (lf 3440925) (lf 2031846)) (node (lf 1053937981860438178) (lf 14832853147) (lf 3211601) (lf 1053937981860438178)))) (node (node (node (lf 1597603) (lf 7449485359) (lf 6510338139) (lf 3408225)) (node (lf 11879456905) (lf 99517749035156) (lf 7315497005) (lf 16912539772)) (node (lf 2214846487) (lf 140750441808032) (lf 140754468831452) (lf 12482895930)) (node (lf 774711505958748292) (lf 778319) (lf 3457325) (lf 774711505958748292))) (node (node (lf 1122439) (lf 26941189365801) (lf 9445746397716005191888) (lf 3482023)) (node (lf 17044108140563) (lf 11585104750433446281258) (lf 1657385143260479568) (lf 94569274638376)) (node (lf 35736342749209) (lf 112163408068740) (lf 3326211) (lf 13423370312)) (node (lf 6715398561535624495238) (lf 123709085556881) (lf 3391803) (lf 6715398561535624495238))) (node (node (lf 92919001391241) (lf 106114751733905) (lf 1603340847951675428) (lf 3506557)) (node (lf 1261025489527685128) (lf 35738221977645) (lf 16712130743) (lf 102266124582956)) (node (lf 123708011454617) (lf 7969930299079227113608) (lf 3522833) (lf 138551887888456)) (node (lf 1044931881915957384) (lf 123709622395033) (lf 3375433) (lf 1044931881915957384))) (node (node (lf 1302663) (lf 12148170915) (lf 136904835670185) (lf 12482723847)) (node (lf 3959676955) (lf 864796144299262110) (lf 16980599019) (lf 15436513332)) (node (lf 29140078370853) (lf 1679437) (lf 3440927) (lf 29140078370853)) (node (lf 24741897609229) (lf 6510321755) (lf 3375445) (lf 24741897609229)))) (node (node (node (lf 2483134469) (lf 11142328842871013457958) (lf 778331) (lf 3539297)) (node (lf 1204243) (lf 170427993702422) (lf 139104127639725) (lf 100065759117336)) (node (lf 6375596055) (lf 1614019) (lf 25636487262) (lf 16644522042)) (node (lf 1368103) (lf 1827023) (lf 3391797) (lf 1368103))) (node (node (lf 1122313) (lf 26941055115281) (lf 9445746397715736690848) (lf 3391859)) (node (lf 2080579607) (lf 1126004372998078618) (lf 1007715) (lf 105564391079976)) (node (lf 6509830169) (lf 1035941177349128326) (lf 3514795) (lf 15033983072)) (node (lf 89464347790445215167578120) (lf 119860928987282) (lf 3375425) (lf 89464347790445215167578120))) (node (node (lf 7379454313395251101828) (lf 1466419) (lf 8781695141208057757862) (lf 3408255)) (node (lf 153933775577096) (lf 8389140541) (lf 140754200477928) (lf 13892943916)) (node (lf 1335331) (lf 8560262142083443753096) (lf 3277079) (lf 1884367)) (node (lf 58827831877675) (lf 123159866572952) (lf 3162443) (lf 58827831877675))) (node (node (lf 1695919) (lf 12282388627) (lf 7449960491) (lf 1597575)) (node (lf 50029859659795) (lf 1441187618913386528) (lf 16846119099) (lf 105565330604086)) (node (lf 2751766533) (lf 5167947789) (lf 3375401) (lf 2751766533)) (node (lf 97318390292645) (lf 6510321741) (lf 3490133) (lf 97318390292645))))) (node (node (node (node (lf 1204357) (lf 1062946280693907620) (lf 761933) (lf 3473751)) (node (lf 2214731785) (lf 169328817643570) (lf 1941613) (lf 15033171975)) (node (lf 6241394715) (lf 1441187618913386528) (lf 14020088513050138345532) (lf 15436529718)) (node (lf 99517145063587) (lf 15906513101) (lf 3522857) (lf 99517145063587))) (node (node (lf 10000375941) (lf 11745452199) (lf 53332690051153) (lf 3506533)) (node (lf 14161191059) (lf 855784546461073558) (lf 7449960495) (lf 109961363914776)) (node (lf 10671579287) (lf 5167980613) (lf 141304157438144) (lf 12885549120)) (node (lf 96218610196643) (lf 6510223437) (lf 3359031) (lf 96218610196643))) (node (node (lf 40134926016521) (lf 4362477609) (lf 15772475619) (lf 3187075)) (node (lf 84022336846697872777953286) (lf 4362575931) (lf 2023651) (lf 13892911144)) (node (lf 53328528744465) (lf 12101532530700077023300) (lf 3326217) (lf 16912449603)) (node (lf 128104447402149) (lf 22817767492) (lf 3522881) (lf 128104447402149))) (node (node (lf 112711552868493) (lf 3959873587) (lf 860233) (lf 10200743943)) (node (lf 119307817394325) (lf 106115691405495) (lf 1024123) (lf 100067638165556)) (node (lf 11476967587) (lf 1925325) (lf 3490073) (lf 15436873824)) (node (lf 129204361732267) (lf 12765696389844770185242) (lf 3440973) (lf 129204361732267)))) (node (node (node (lf 1335431) (lf 1062946280693858444) (lf 123160135155916) (lf 3490139)) (node (lf 9731940489) (lf 12148162724) (lf 893005) (lf 2031623)) (node (lf 1279072875734892556) (lf 140750441922736) (lf 140754468946156) (lf 12482797626)) (node (lf 99517145063557) (lf 1695823) (lf 3326251) (lf 99517145063557))) (node (node (lf 188423) (lf 16040452263) (lf 1585320401323032608) (lf 3408241)) (node (lf 99516071190661) (lf 1107989974220062870) (lf 7449976881) (lf 15436283928)) (node (lf 1318945) (lf 630853) (lf 3227907) (lf 16644571200)) (node (lf 127005875314855) (lf 6510223377) (lf 3506487) (lf 127005875314855))) (node (node (lf 92918464454789) (lf 106114751766697) (lf 1603340847951921188) (lf 3416479)) (node (lf 819742003734659206) (lf 4094124077) (lf 1859763) (lf 138549740404776)) (node (lf 123708011454623) (lf 128107668906183) (lf 3293455) (lf 123158724870216)) (node (lf 792726454291169416) (lf 22951804950) (lf 3260743) (lf 792726454291169416))) (node (node (lf 1302673) (lf 3959840787) (lf 136904835915977) (lf 11543830572)) (node (lf 972865490711134344) (lf 106115691372703) (lf 1007707) (lf 109963242962996)) (node (lf 1351717) (lf 1925315) (lf 3490077) (lf 16913318012)) (node (lf 1053944579064422562) (lf 14698569883) (lf 3244369) (lf 1053944579064422562)))) (node (node (node (lf 873787397950718084) (lf 3154468903) (lf 794719) (lf 3440993)) (node (lf 11879587985) (lf 12148048020) (lf 8389501005) (lf 92369177608216)) (node (lf 6375612447) (lf 565315) (lf 210014909087838) (lf 13893058618)) (node (lf 810740302977712260) (lf 909391) (lf 3522861) (lf 810740302977712260))) (node (node (lf 1237127) (lf 35737416622121) (lf 8302034753247350751392) (lf 3506545)) (node (lf 30238247673875) (lf 11585104750433446281242) (lf 1657385143260479536) (lf 98967321215016)) (node (lf 53330676293663) (lf 1630279) (lf 3350935) (lf 1695811)) (node (lf 8486285992611741450374) (lf 123709085524113) (lf 3440955) (lf 8486285992611741450374))) (node (node (lf 110512261177481) (lf 797232803100295312) (lf 128108608643239) (lf 3539325)) (node (lf 153933775577110) (lf 4362575925) (lf 16577781943) (lf 105564659515436)) (node (lf 123708011454609) (lf 8560226109437932765320) (lf 3358995) (lf 15033172047)) (node (lf 1400875) (lf 136904298930329) (lf 3408201) (lf 1400875))) (node (node (lf 1433735) (lf 12148170899) (lf 128108541313192) (lf 12483354682)) (node (lf 3959644179) (lf 864796144030826654) (lf 16980599003) (lf 16644472884)) (node (lf 3020234789) (lf 6241787981) (lf 3211559) (lf 3020234789)) (node (lf 90673421238059478307651620) (lf 6510321755) (lf 3391829) (lf 90673421238059478307651620)))) (node (node (node (lf 4630618117) (lf 11879702699) (lf 778271) (lf 3375461)) (node (lf 1812127763) (lf 1396146124410372118) (lf 139104127393965) (lf 102264782405656)) (node (lf 10551960966121102983190) (lf 1630403) (lf 141304224751841) (lf 138550948364346)) (node (lf 30239321546787) (lf 1958095) (lf 3424565) (lf 30239321546787))) (node (node (lf 22541666164741) (lf 3288703017) (lf 9445746396616225063072) (lf 3424627)) (node (lf 3691192343) (lf 1126004372998013082) (lf 1007667) (lf 11274838056)) (node (lf 4362346513) (lf 1646665) (lf 3547567) (lf 1884227)) (node (lf 10920940888539839889416) (lf 22817767492) (lf 3408193) (lf 10920940888539839889416))) (node (node (lf 1155085) (lf 3691421747) (lf 9076843046387410583718) (lf 3441023)) (node (lf 119307280507029) (lf 4094074925) (lf 140754200477912) (lf 123156845821996)) (node (lf 2617548835) (lf 876621) (lf 3375385) (lf 2031695)) (node (lf 10994736874783114616866) (lf 136354476007576) (lf 3195211) (lf 10994736874783114616866))) (node (node (lf 927837191354318982) (lf 12550824099) (lf 16040960235) (lf 13422362631)) (node (lf 120409073868947) (lf 175926223011888) (lf 2072701) (lf 13087719478)) (node (lf 3557138469) (lf 7315628109) (lf 3408169) (lf 3557138469)) (node (lf 130304007577771) (lf 8389402717) (lf 3539285) (lf 130304007577771))))) (node (node (node (node (lf 1335429) (lf 8707655931444491223180) (lf 1024093) (lf 3490135)) (node (lf 5435957257) (lf 169328347856932) (lf 893035) (lf 15033491552)) (node (lf 6241624097) (lf 141300197744817) (lf 1711436585126035516) (lf 16644489270)) (node (lf 99517413499043) (lf 15906480325) (lf 3195179) (lf 99517413499043))) (node (node (lf 11074117765) (lf 12819226795) (lf 1585320401457348688) (lf 3539301)) (node (lf 10403111059) (lf 1107989974220161190) (lf 909359) (lf 10201194520)) (node (lf 12819095707) (lf 5167980613) (lf 141303889002688) (lf 13893107776)) (node (lf 100616656707747) (lf 6510223433) (lf 3408183) (lf 100616656707747))) (node (node (lf 40134926082057) (lf 4362477585) (lf 15504007331) (lf 3219847)) (node (lf 100615582834835) (lf 33539064504365) (lf 2023603) (lf 123156577386536)) (node (lf 53330676293657) (lf 12101532526851584983048) (lf 3162383) (lf 16913031292)) (node (lf 128104984289445) (lf 6375923735) (lf 3547567) (lf 128104984289445))) (node (node (lf 112159850864772) (lf 3691405347) (lf 860201) (lf 10201653272)) (node (lf 720660063086346376) (lf 106115691405487) (lf 8389615707) (lf 102266661453876)) (node (lf 15235063971) (lf 1794255) (lf 3522841) (lf 16644833376)) (node (lf 102815948431523) (lf 14967087323) (lf 3490125) (lf 102815948431523)))) (node (node (node (lf 1335443) (lf 1433647) (lf 1826911) (lf 3318163)) (node (lf 11879456909) (lf 12148162708) (lf 892973) (lf 2031751)) (node (lf 1302559) (lf 140750441922720) (lf 140754468946140) (lf 13087752250)) (node (lf 99517413499013) (lf 663631) (lf 3391789) (lf 99517413499013))) (node (node (lf 319495) (lf 16040583343) (lf 123709890961569) (lf 3441009)) (node (lf 83572884127876) (lf 9076653868811560468630) (lf 7449944113) (lf 16644243480)) (node (lf 2214846489) (lf 5167947781) (lf 3252619) (lf 138551351017536)) (node (lf 127005875298467) (lf 101553310987325458780586000) (lf 3522871) (lf 127005875298467))) (node (node (lf 92919001325701) (lf 97318390276241) (lf 1603338648525766692) (lf 3441021)) (node (lf 1253401) (lf 68723570860077) (lf 1126035161941164210) (lf 98967589650476)) (node (lf 106113677861009) (lf 119310502125705) (lf 3326223) (lf 15436677192)) (node (lf 1044931881915957412) (lf 188022797156374) (lf 3293511) (lf 1044931881915957412))) (node (node (lf 1433745) (lf 12282405043) (lf 136904835915945) (lf 12080701492)) (node (lf 972865490711117960) (lf 105015911309487) (lf 1007675) (lf 13893009460)) (node (lf 24741763391523) (lf 1925339) (lf 3522845) (lf 16913465468)) (node (lf 1417261) (lf 9224371956933029675162) (lf 3293521) (lf 1417261)))) (node (node (node (lf 1089541) (lf 7449468971) (lf 6510338079) (lf 3490145)) (node (lf 14027202705) (lf 1499191) (lf 8389500973) (lf 94568200896536)) (node (lf 2080595991) (lf 581699) (lf 25636585582) (lf 123157785346106)) (node (lf 810742502000967812) (lf 1712335) (lf 3457327) (lf 810742502000967812))) (node (node (lf 1368199) (lf 4362477615) (lf 9445746397716005191840) (lf 3539313)) (node (lf 1677910035) (lf 855786745484361882) (lf 1657385142991847472) (lf 100066832859176)) (node (lf 2214797329) (lf 12027628456416746422278) (lf 3449251) (lf 1695939)) (node (lf 1384489) (lf 1008921229322191048) (lf 3522875) (lf 1384489))) (node (node (lf 110512261243017) (lf 864788446912544912) (lf 9076870068535266394310) (lf 3359103)) (node (lf 153933305790472) (lf 68723839311925) (lf 141303956185305) (lf 13087637548)) (node (lf 864779649745617040) (lf 8560262138234951729288) (lf 3490067) (lf 15034081376)) (node (lf 32438747504683) (lf 136903761928345) (lf 3424585) (lf 32438747504683))) (node (node (lf 1433759) (lf 12550856883) (lf 136355079848104) (lf 12885426183)) (node (lf 6107127827) (lf 860289795624386718) (lf 16980598971) (lf 138550545711156)) (node (lf 29139809902597) (lf 5436448781) (lf 3227943) (lf 29139809902597)) (node (lf 90673421238059478307651596) (lf 8389369947) (lf 3424597) (lf 90673421238059478307651596)))) (node (node (node (lf 9463472261) (lf 11879702695) (lf 123160269275294) (lf 3391845)) (node (lf 1234013787435221011) (lf 170427993604118) (lf 130307833036972) (lf 105563317338136)) (node (lf 10805829787) (lf 1728707) (lf 141304224751809) (lf 12885450816)) (node (lf 30239724216359) (lf 1712209) (lf 3473717) (lf 30239724216359))) (node (node (lf 40134925950981) (lf 4362477613) (lf 1859683) (lf 3539315)) (node (lf 30238650327059) (lf 1126002723126591642) (lf 811059) (lf 13087604776)) (node (lf 6509830161) (lf 44535120453701) (lf 3383707) (lf 1884355)) (node (lf 10920940892388331929608) (lf 2785372) (lf 3440961) (lf 10920940892388331929608))) (node (node (lf 3020038157) (lf 3959857203) (lf 9076870068535266164902) (lf 3473791)) (node (lf 119307817394327) (lf 68723570810925) (lf 136905708339416) (lf 15436447788)) (node (lf 2886000675) (lf 12175328519692063703106) (lf 3408153) (lf 2031823)) (node (lf 10994736881380318601250) (lf 1794139) (lf 3244363) (lf 10994736881380318601250))) (node (node (lf 1187857) (lf 12550824083) (lf 15906726059) (lf 13422878792)) (node (lf 119857371898002) (lf 175926223011872) (lf 1711436586065690716) (lf 109963377180726)) (node (lf 3020201989) (lf 100344827939109294114897932) (lf 3424553) (lf 3020201989)) (node (lf 130303739125925) (lf 794717) (lf 3359063) (lf 130303739125925))))))
set_option maxRecDepth 524288 in
private def p2267056 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x238e02681cc8b6f171c2db45b18cb216c240ac09510292386127807c8f6719643d948df89f20ae22c6c1dd0a6b0d7c29a858c8a07229c28148578e2a215a0f4c27709f207a415c48dd82f21a5246dc41d08361f6219fc427067e0f2246cc4a108c1235e037806d05ed1676170859c91ab0e6c1cb843a8707139428142bd87060ee215bc2bd09960ada1f4c3e907d60aea469c4150e2d0cce0aa831286370c6c1994581850e16040dc48d1873a0e6422f48cf8942145a466c2ed05d601f2465c0370072117a3d7c25d0f5d2036129880c8b3b167414248578cea01f22cec59d10ae140a464c1e702d5231e02a81d2918b139428c48c3882a109a301c05703a5174e05883350799150e3208542868b0d141e481990ba514de05e813b079610a429b86028123024401080e300b1230614287b7077d178e2f1835e917f09c414948bd8a4a137245dc17908ce07022cdc0db0b360a1245cc25f05820a120e1c2a503860a4245bc8b11096140a412c2cb104922d630a842c91670ca41e08819089522c61fe83be85f7099417d87998f321df205cc0b9016a14ba457c179115b097414348ab85961e8a408c19b05551606408858091531414453c84b077d22960cd81be914714043e984b8903f069c3eb477d817a0a6a311c251049201f22b3c81f0c45158632185608a7b14f42b345498a9201a229fc53f017a1df2322c46d09b114e629c85808a8f01a42f486450a8d21be0d6886e914306b4153489f8986227628f84da9137058c3eb47978996130c00780a10f2e0aac11582a891330ffc1df4897870a0e0c289489581420a3a2bfc6430afd1e4e3c9857e91270e9c2164891858a223a2efc5df06bd223e09c82fe8ffb1ff43ba488d828e222e12280470382222606d87b98b0218cc2b145f58f7217d243ac4f30992130c22b887508b9221e1eb84de910b0ca423284529107051c06a488187fe1dd243fc329078121f609d887b808e036a43cc3d509b921de28f851290eb08b42544873881e10e2438c1a7054d089616182fc82d308940b481ec8acb18642b2486f855602c406a886d85f621ae3c9856090d30b1c12f87ae90cf09bc15548658a021e6c17e429d805a00bc14e47bb889a12ec28045ff897a1eea0ccc6590bfd064613b82e50575001e0c880070331218e05183eb01fd2186064807c90bf1e9c42d45db8902133a294c5290bb60d7a42ec25f05820a0a238c33b08e20ce242dc4e50a01216612f82cb05121e9c28048578c86193a42ac4ef0565214e25e851890a31e34141484f82f21bd2426c22d0446074a425c64f0bef190c2fb4849897a140a2b6c1e30ad917762ee835e8adb0bbc15c453b8a7615b2423c26f051d14d629a85e290370b9c40d4845882a1462421c4ef0caf105429f86570a31210623987f0907f0b4c16086d2907b1054215483b87fa10b241cc835050d20de17282a8906711cc41948358b4217ee29d85fb078120ce26984de906311b4364482f830e0a4a2b4c64d0ad120b6182882b8fea0a2a3f6c1ad03a118a61ea87ec8b9b18a42e6482989ca209e24b8500904b13a4281482389a20cea410c4d10ed9203e0fc880f0a01207e3198650834b06940e6481d82a60f54076435786360c741ab481b85d201f240cc6230c6617e2409c1ab10260bac40bc4c705592056110812300f9204e17582a4902314e42cf4359872e0e641ac47eb87ae1faa2b7c53d0add203e32885938c66164a406c24b00f9202e25c84530c5a187e326861e90130614146480784ca0a62402c273030e0a321c0c35906ae0e0419945378a6e1852401c4d10d91163e326858e900314dc2fb83c08fff11c4239876a8ffb10b43eac7d50be91fee13a87f981560a3a3cec79d0c3d1fde126818903991fd63bd85bc8b0f191c2c347f384e20a323f8c3d709c11fbe1e887ec87a70f5c1e987668fdb147427047eb8a3e1382310c6430c411c3e387867500291fa629b85f707851f9e202810c8fcb1ba437b851f0de91eee3dd82fc8fc7134c26e47e18a2a1f7e3e886108fbb130c26e47db84ea0a3a3ecc06906be152432385dc8faf0a9c15581290195185e30c86168fab193430947d38c9618b23e4c7d10c551eee28b87bb0cad17162e287c90a3116be29e85ae8fa3196432b47cf84de0aa23e6c4f7099d1f2e20a84288f9314f433147c78cba16a632185a88f8b09bc0d682a708ba117c222822f09511f0e1e587c18cba1efe32186028f7b121428647bb8cb216ea2d1c53d0b45166e2cd87b98c9a157a31cc4c10a0618e432c86488f6f1e942d047b5880e140a3d9c63909811ec62e8854f80d214d42a747af82e60a0a3d6c2df02fa0a0a3d5c14d02aa01f23d4c17905051e9e3c0864e8f4b14ec2fd47a384be0a123d0c20d041205940f6479f8f360bfa3cec64d0b791e6e2de864b8c9a192a3ccc5bb0b4b19642d24797802a06d405082aa8f2b001400781928f27190c2df4791821a042c03080f501e614be00080690a56191c2a4452d800214bc296478f889a1e362cf878b8c66188a3c4c25d05091e1e29e85c48f0b19342fa478380020d7c29686410bbd1e0629b859c8eff13a4280477d8b4a0a6a3bdc64d0b351de60c4828c8eef1c443bac32907791dce0b281eb06db0db400a4417817a0f32208c0c3082e0f2a200c3a5080210b21fac3f5082210a23b8c23f05f9) (ReplayFast.packedGroup 6 0x1c1c384869b0df2208c37586fa90470b3411c8139060a16fc2e185610c2e036c02386ff07a2208a17bc11105ee1ac434e86af07ba1bac34f43dd859a08e417e85c30c2e0f741e886ab07fe05043e543dd84ca0b3411c82fd0b76169435684d106720a640cd87d109de145c2508461087e1eca17bc6d705ee1cb43a0876f0d1a1d7438d82cd11fa0f7237ec19f11e50f76132850f0a2613cc27a8901070a0f743be84390b5a103c2ec88e485ef1f7416682f70dfa21f629b88fe85ef1f7434887450ec20bdc1e888f90ed11bf63ee82f707a21bf429bc3ff082a14da3eec70b0dd61c7217bc2f711d21d4c34887450ec21cbc291876908d61f72410c8f10ea51f7602383ff027621f42ae855f0ac616942b48539021a1f7402f882085ef0bdc05e8723008e224a410c6830f211bf617b872885f704e417d46d78e761d0a088c6fd116a208447581110e0e1c2436b86fa9203004c008860e91ff147c28e872891d71aec36686d70d95208637086e30dae1b52088c821022122d6358869f0dae1aba410c821059a1c6a410c2cd11d5044645a88210e5a1d043b7868d0eba1c6c08888fd8a421d9c47cc3ff02761cfc132855d0abe16942b482990d0604340ce805f0f210446132875d0d1a1d0428784e3017a224c473803d0082169c2d685b30aca0ad442a80d5022203d40ec88f583ae14ba410c8eb104223e43a287610e5e148c3b483ff027623bc47a88fb88da1db247cc51f0a3a1c7c392872907fe04ec47788f511ef11b439548f5807623dc2d288f511cd23de2f98611078a10b4191839f06b523d6020803d04ca169414c868311e7067405c48218d7e208426e48b5916a1c6c3a888f1808e23be05e889291d71c2c36b871c916b23ac3a9872f1042137429188b50ed123b62d685d9079923ae47486be911b02f444648e98a3e14743918729116b0ffc09d887d074e158445a489381ae1574446c5a511cd21662bf862e8fbb06740b781bc8dfb1cec37e86d10e0e1c2435b869b0df208e409c83050b86185c2dd87d10fba1474411c70307fe1f2a3eec4ef0a32103c20a84370e051bf639d86fc8f8b13bc28c46fd8dfa1ae43ccc7970d291bf63cc86970d621a7435086650d4e1abc11c826505fa16ec2e085c30b4a16c43e885970c2e1a0c35686fd0d560ffc0a08401085a10a427788550832104c28b83ad08f61f623ccc7430da61e5e13287478f3222423a1c13904720c142df85610e7f02f406a473b858a0b64369473783b22152399c13905fe16ec2df85a50ac2035406d803d008e010439887490e221a0c13280b9033a0a62390c6970d4a08e417e85c10b86165c30b86ad0dfa1aac1ff814111251bf6268851d087a13641cf8463091e12e2375c51f05ef0c3c189822105ee01b412a46d78a3e1afe3ee850e8d4702c4473468384ca067c14c44c58e721d54342852e834f09dc0f38183034e05ac26282ab054e0324177807d00a6093c0e6467b85ca19ec18582490c46032432c467b849a0c2a32cc277054a0aa426184d50572079c0da464d84ba191c14283eb8ef6169a04cc26104c614b2026c04d013103f61f584fb01fa09f415f464784ba0a6a13fc25d053103f627d836b01fa09fc15f445b88b6131422f40fd81fa0daa321c41511891906008860a8c7f13543e2463d80161e5a31dc4e910b1005634380148c631a4c31846198cce1862307c68f0c1d1836338860c8c1719e430546078cde181a2f7c68b0bdd179e33585e68bcb19b42f245e18cfe1782238c39908e10dc63418370863b00e418e46338732208a19dc39906750ce61cc83388b731a0c2dc433787220c5c19b43718cf60dc2009c01306e100260048370802300441b840158e760052318c7470029186635180148c1f1d0c00a460d8dfa0052305c7210029181e37580148bdf1cfc00a45e78d7e00522f2c6d70029178639980148b731cdc00a436b86d6005218ec31d00290c7e18f801486430c8400a45338b7214ca2a2c5b90a890d7e307835e80d3183c03440018c1e00022eec60f0bdd173e30785ce8aef19042bb45598c8215622e5c6410b95171e32385dc8a57191c295408b8b8e022a2c2c5c70b0916562e385948ae3190c2b845d78c86175a2abc64d0aad16ce32685b28aab18642aa45538c32154a2a6c6190a99176630c8606843718cc10d45978c6618c22b9c6330bb10f9632c83e48aa319642a8409f8cb2027a260c63f098115c631e84c08aaf18ec26043e58c160f922aac60d07c90dfe2f2837e8aa7179c1bf435f8bc20d7a10dc597043504762b9811c8aa315c408e409f8aaa027a2a6c557013d022e2a9808a8a97154404540698a9a01a2298c54b00d1000629880008a6714cc0004791859a1e42445c46b11191e5e0088796817300b405c438188d6222a199c25106650d5e1ab838088e30c74238456d84ee15b2417c273105d239e132829a834700bc0d140c5805a03120d0c02f0341012e015804a809300ac024433780620cda1d7c38f075d0af61cb82bc8f9f134c3e74823863a208a02dc03300b50166019805887730e5c1dc43b7872e0eda065c0350195033601a80cc836b00dc0da41b3806e06ca1ddc31f077512a61ce84a888430e6c210441f8736107a19dc31d06750ce618e8338812300cc04848e5817a0f2a2cec4070b3905de131826102ee14b2295c52b0001)) (q (ReplayFast.packedGroup 6 0x19cc38687130e2e234c49f80bb028e09140bc8889111600f402085cb0a620c0c25385bb12371f4428d45cb8b960264143859903320cdc1e44889911222ea375c8b9058224322e9c5f90f16113a1cfc5d302220e7c37589510dd2246c26984db09ba143c189830f09ea088412a82ed012e108421c83db12a711b43794951873e1bac48ac9151295253e2c2853d112d253640c844c929709bc4788949851e00a4439c193001e02ba375c6e50df619d648a86ea873f0e7c37c86e70ab3134c13786750e6615621cfc0c5073e21ca303c6ef0c0d251e0ba844c912f09bc0df819b055602c406b443787b611b44228764873f0914289850f090a138c4a388970d9e08942dd85c10fa2165c42285190de2103c21b843907a20e7c376846b0971251e28784cb09a6091447884db051e05b423188910b7e15fc0dc819b128b0a9c15581291287028406549178afa187c44248978dde143c27a84f30a260f7424e891690e7144c28784e309e613d44a0849d112e1b4411285bb0fa2241c28c88730e05250638080130012004430645d38a3a147c08880c50ba61be438586e70e2e234c1228467028e09bc26988f102da24fc05882ab03361e4e1818793037124fe44183cb127b06642ae493b845624c60b181b48ba704442e984ef126124e630b8634926323fc42288ff0e87196c3c288988ba7174c26884d30e09174e06287430ba6147444885bb0fa2241c3b245d39262174c48ec16d11e1174e1228931123a24e4236826f112216ec2df81990fa215fc27785170942119c0dc819b0556174c22d49398a3a17143a64937919e115a498c51d0de2171627784150b8a224248ec245008e11ac0e085390b822242478c26f05191d0e122851d0e06051c277826d91e20c0a087c45708ba08b425440c58d3a1a6c062810f11ba097c26987430d2e136c163889b04da1a9244dc48f10a2221242ec5a30511173616082450b991f0628a87c10791202e11e848f074e202a2e6c90d10b9043e28f869f0582091417e85bd0ef6237442e40c58d361a64062810e8ab30a3c14680290326003c44d410f89a6137413785590d560f443528329021e24242dbc8850ab717ec312455989b6137421183db04db11b4356410f890a144a062c69b04de134c34e851f0a3a1a7c35584ef082a146433186610cbe16dc2ec86170b2e0f2c1e480b105520aac11582f3021e0914277869b04de1a9c33286ad035e09b4062855b0ab2173419b846b074e10ac25b8149094e14c2136c09b04da027430c82b505860a340c786969043128c2e347dd88da137a088c1110fba1ac438e876f123a2082485c265121524ae29885cb066d21f62eb862e90431c74277826510fa13bc4108437081e14643e088e490430f44410491d8ede1cbc13284ef0a4621f648e87688fbb044414b887d0e161c6c28f87330fb90bde00482f690fb044443e8931125524d627a850e92571abc490876709de1d7c132850f0a2613cc27a8901070a10e4207892a9203002448048fd8ebe23f2499c75f0dc223f61ee88fc92631abc396852112421d9a495c92b0a3124be20984190fb124b6020814501b524ae33185af0ef9249e023846b0381244606d80d5008202e243ec1111222249c43e409f816a027a494c23b00be07e2493c265124b242c48fc179050d241605e864c90fb21f448282970dd5181e00980110012181a482c87d12421ca448f826509de1df436a823d0b5616a42cb865d0a32103c21b843907a20e7c39189050a25248e00980110012182a48fc265123e23fa490c265123f13bc48ec77d0b521974422487d90fa246e37487e512331bbc43b850f07ba126c24e84f5122f004c008860690fb21f448ac5130a1e132c320831304020a32320c50f09ea144c24e849b0e4e0f7400986409227067c25382990f8e145a488c2970d3e147c3a186ea921f210c2cc47438d521d0a47cc2c1120622e2088c11111f124363bd85bd05f91cce38a8732921714fc2cc49038ef616f4479c24505f923ae12e824505fa1d1e2de877b0509044608887470e3922d624788848e8f09943a386b0912715cc2b1473387ba1cca3a1c3dd11d516ce1d287d8822304442d987150d3a04e445a889307b91c863c283be8b6704443cb86a9116a0b1447983dc800300042c581dc87bb143c28984f309ea127400441118e76044436987430d39044639d8111002e09941ee851d12061a5c35086650d4e1aac112814109de16ec2e185b30b4a16c430b80f501f20a6442a8401033a076c3c143dd8e76044400187970d2e0f7439086ad0c8b134432249038a3a240a484c16d0519241e27788449207240c44685ba920b11ac24284b89207089436e81470daf091418145b384720b0c17e82b50b6616f2112c2390449199e132877c82230a5c33381110d521b5c36d46678e7619b43a1866691fb143c28984f309ea127448048b5916a23e635787970e3522d645a86b10d3a0b1447588f38a3a1aac277824505fa23c632b85ba91d7143c28984f309ea1274474c0130022186245ac7970e3a04e439988938a3a1c5c1ff82450606170c30b882391a610a2399c50f0a2613cc27a849d05ef004c008870e8223044435c86b70d9a1b2c3cc86eb0d75044608882f70dc21b8c34b86d10e661bac36a47338da61cec399889107a216fc36e8561017a220a17bc11105ee) (ReplayFast.packedGroup 6 0x5161d6814510752616079812f0215260e1fe84ff1303193c2fb88b092a7254c376497f891625f619485011002193a4bdc1db00c61f623f4c7e90c9d25e6220894692ef044c08d84288aaf09ac221855692eb13a416887b492e7177c221852c92e310743ec496f89aa111c0d7845892db1e1419883c092d709d430645e98bd20eba484c44312111f7601587dd0fb125a60cc83cc82df05bc0ce81b88dfb0a6437e829a8287050c2984967807a05ec0e0496586f2178a047c20b011e12342e345478a8e0eba4b1c7630026002400886309293051c17f48d989ea13cc354800911b1247e020813701b5245627984f50c0d190632086d4921b08f412286d4921305c422648fd89da1462474c0410286036a46cc6a909e613d447445dd897217741d685489117050417f44a58a5614b42a484a50bbd21a61c78395096d20c618f8321099d11260dc8449096920861d283fb084d0de61df837907810f9607c83f907c20f923eec315078108d611a82fc8f4304cc08d80d487c30f841df479989de046c28c46c3872a0e4c28a467586321eca31ec4190a31177625c84b5074a20821b9c4ef094e145a047c20b08a60cb42e3406580ca1ae436686cb011e0dcc3cc86b682231b1408843738d72023c35b83730d7619d434a86b5059224121b9c6950d7a19a4361851f0a3a1aec1b986c68b8b128422c44358b4a1f443d982990a2e10fc0cd88d886e713bc0a38265058a0ffc44885bb0b7a170c2d285b10fa215a430b829910aa146428b810d080210b410c847b010624ba1b8c18f05290b06160890c811f1ae404786b50d2a0dcc48a8139011e1ad416284d309b61a5413783710d82118c2778329078217cc2fe85f90fa21e1c3c58517060212b44848452881f108c1ed437189a613741e8837086e71ae428f851d0d760dc62e286c6811f023c34a41118012004c00885e6811f023c35d84d3022222e42d087a509ba0dc443f86c086e322e42cc87d107a2241c36341118582147420786c6811f19ac362851f086e1acc047895504be20c4360817d065220d4144408f8d8a19ac163830f06260dc43594065822201943b787090e3a023c1b984350d61164e1188312886b134c26e84db09de118c48e84350ed20f443a9804706520f042f985f90fa215cc3c5834b110a12ac28b443588c623ec21a43738b2609141b9872e8b27134c35883730e5e149416282fd0b7e1db42b0857f0a121d4c023846b112d14261e887dc886b1d4c0238329074e0d2c2ea83ef8f0a21fa1b9c5230ed2031642185f31131023e384871d0dee03141b983ef0b421e943b6808f10fe1d4c20fc3d10c890fbe349876310d210dc37140c58dee1c74062837391f21cba062c71d0dee148c047c76904be222a032c111018a1c6c03283ef0d5e107c21a86f50a26121412f875f0a1e23f427984f50dc2247c4808173058e167c1b985390b26165c45d892703ea119c02081d90972023c1d785dd0af1107e1f7841f086b08f4499441f87de144c24286af0dea097c3ae868d0e8223f4370891f058e16843d282010a99103e0a3890c87df1bd447c872d0a421d9c12f86f5109e0f7e14383b18b421e9444c434d8962146a105c48708821132100c3f3077d02ce25184870969023e143859f0b2e12d42c0821903450196032870704de23f405940658e0e023c3968065129502ce4a4828c80cb1484137828f051a00a4347875f100a183c05080b3098613cc27a85090c7a0aac154890103620c1c46680650f4102ce137828f051a00a4402860f014602943af851109361274100890106160fbc176841e811f1abc383871b0eba1a343a0824508ce023c37082c3044a123c0ba85bd0b7e17042e1858f0c3e15fc2cb81f903ea113422981b90972020c0ec81d7097e0cc40d185750af214ac0598068811f119c12286af05f21c6c3af82c502720e7c18285bb0b7e1f442b0857f10f61d441ef84c909c613cc27a85090a4e24041d8876b011e258c10588cf08c1082e1a68435081e1462047c19b036206bc0dc81ed02da0814105808f04b1258e467845887bf09141628139060a17042cb85bf0ac216f43c284670ebe1444242849b093a12d448084a3094e0f7c3ae868d0e82036c06a83c1008202ec19687d892c311340dc843f033611624acc7c90969254611784a8907f07540fb439f89aa1daa062c111018a0e7a2e5c55b089d15360b9828b0b3e164c2d0892903f207d403180610a9910de189830f06e30bb431140c5818a20fc2e58371086e08c411e83130da910de06285cb107e0dc40bc89590b3e165c29c8599086e25424afc71112bb11b438c443782f2118c0dc819b124e1f4421b495b91321d9221bc4630a26143c24284c90986138c25a84a112b613741e8843692b711d433f833908c12566145828704be0b74369495192a2143a2a6c25f03b2075c0ed85df0bc614b42a780b381ea02cc2a649578da2255626984da92a3130c26d49238e4e248a1b8c5cb12a2118c28986410a1e1ccc24d849d0992130c27a825f12820dc40bc8313061e08c412482510b0212a4466819b073211843ad49518c8224fe44f850e921b22e43bd85bd05fd20fe2e5824511f205e4399883f121a0a2a015c02d0056035a2e5c51f0b9624fc38548f791ee1c8a49fc25f11fe222e0bc8889921e0a1a375c3f30fb1172e28e82450dd6))) (q (q (ReplayFast.packedGroup 6 0x122c16d824510c90d1619483448b6f1c4c4aa895f0f621f5437388f102da0ca42db49bd8a62229e04c82848fab1f54136871d0916229c38883d112361c5a453c4650e26273c44147778652119419e848b07fa1ddc2fc85f70f16193c22584bb09fd2126453884911811f563f187138faa1c5c4de87130e21270641a828a937b1f5438b826d0e3a148c38582db0f62216c32789a98bee21fa4c5c4a709461f620bbc28b02ee0a124a4c3fd116d246e272898291fb111425448cf804200a40e847d5884609b438e88d30faa20f632d87f98f0a22c23eac26d118a1c723d8c26d09161c7222fc46f08bd1d1e11782f2867f185c19f83bc8e27134c28487188e1f1c5c136871d09ca195a339c48b10b5177620183828b671e7c42d45ad89a2136225bc3a708550df63e888ce869b1d1c4a441498a361f2425b41358b7e1854317865d0606146c42281350292129c25184ed0fb217742d9837d084d0c9e2d685d907950bde146818f100a1fe4387426d84da0c9c26b82f7137a1c2c38b89e302820d321fdc4a7046e262c28d432587f60c9441085c38faa0ef22a7c3ef0cb50d3641e83a7075a153c2dd85c30ce61efc32e834d060519ce38883d70d3a19cc38983c907960cdc05d87b08a9f0e9c38883d70d3a0eb4339871303321f441e483cb0176153c19b470d89d61c322a7c5d10a9e230e253851a907b10ac308861b0b4a06643e88787107a128438c88fd11861b5c35c48fd88b60cd41e448c3833606b437c8853053120f6215891b0c21170e11b8302864f156426f89c1137a1c2c12282f70ab2137c38b871908da1c441d383270606170c30b883c8e1b13b43ec43278e2626f438582f70e2e04d42ac84df1352230c253867302921c642368711074e128c12284630e1a0c9c25c848d11f918d62768844864f26f438582f70e2e04d4339871302920e9c386862d0c6a187c30b8415084e0fc442284e3097613b428887d9090a0c9c22549a9848a198c3c38141060523f649788fd0fb1230e469851a8b670eb42d9426d84da220e35c87191047134423784da896f0e9c23584b68f53123c25a45f584ba1ea2136c9bd0e16208c37c82f70e2e09b4388895d0fe21a7405e88990bea220a136c26d090a26f4385824505ee1c5c1d3846b097218b43c2861f0eea22141f881750e671ccc369426d937a1c2c12282f70e2e1434271814104d9208e269882308c6136a411c4d310461a7426e82f70e2e0f5c38883a71396121428988c307e2275c30948c38a260fc44614823937a1c2c17b8717028e272c242851307e226a441149cb89a6136c26989bd0e16091417b871713961b4c4ea869d09ba0f5c38883a709721ccc31683f113ad27564de870b05ee1c5c4af8147048a0e9c02384b90c6e14f406d49cb92ba272c38849d3828e0c0a4e5c9bd0e16091417b8717074e12e4316861f02ea22124dec9d3137a27064ef86b8937b27044e9851f05ee257c0db833d08ea0f6c4de49c193c21ae44ea83d70e22274c28f82f70e2e0e9c4f385f90bee1e2c30a89c11396123c369873307e2234c21349c182da05e40ba86e70da620144e0829493cf27544f2c3d710fe1c424f1c2f711a527864e989df88de1c624eac51f13a927761b7849e8ffb0e9c09d83ff0ff9276e129831293a7147c4e949d987fe27224ebc7850eed27261df83c90f0a180217bc51d13a6147417b89c90da6275c1e889d90e3211bc35c81751396189428787a507e21dda4ecc51d05ee272424786d293af14744eac55909b9272638a8733081610244e4850c8ab3134438c42f78e2a13d427982f70a3a102c28984850ab21ccc36984c3113e13741e8871106521c6423786b902ea16da2acc5590a3a274e38c84d109b5274623489cf8652172a2acc70b0ab21c624e2c8190779156628e846309a211b423784dd0e221ae41ea83290d3a27142e580470dce156437c89cd817a264a4e5c88512bd272624d82f6938f189c2c28926938b14741f887770bfa14f438c84d108da11bc26e87110d720f544c7869c938704b4032486d848a04e4436898e938302b4055870e92730ffc1d38141127124f61e5893d01a91ee60e087b901b124e62168939097126fe28f84c709b926f626884dc9377091449349b988e6137a4dbc7b7050925d620388a712e926d6168870a93670ca423487751032114a4d8c181050d26363be898d11c9160e2c186cd08de1db2326c2d50c9923ee0c487f290f7062447848398f0a0f022c1c9b10b06148c39785fb11f61d4a41bc26f054d17ee1228139131e15842df83028b2709dc41b458388c61db423684d10ea60ca42e586f70bf6160c43f85fd0a7a263c397804710f6035c0968593017a225c38445cb82f2172c25f88388b9705e42e549b18ed226be1ff89ad827626ae3e589a987fe269a39fc5fd0a7a1cfa4d3c7210c2526962fe853d02761cfa4d1c47307b5268601e80da92f312f428b4861919a0a9c15481b110c112262448978933f02ec05b852e933b099c134852a93371f24259490382f2240c1454995932a125c4ccc78b0ca214024cbc4070fd225d2412c2cb0f461e9c4124995892e251a116c22d0365264e1e089918bea035a4c7c13910f5228e248823d114526362ec85ac93171f2425b47e18fc2109a4c4c3fd130f1fa427f4349871e0e44434887d069120ee13a82730c1d) (ReplayFast.packedGroup 6 0x134c44e89c388da1d6a2cdc4d30b2602c41e5435b8c86241c3b1819104d906d620a825d1319016650c872714221aa402c81b5124a1c020daca190e4e284402c86a9036e134c0da871512ea1f8c1e882c90e96230402383f11386166a0dac1910ec6032e272859c80b306dc03d807900e20e5c1b0825b04be097413687010f6e0b9426982a9019600140078059036a0c6c4e8835b0e95286616a89028347129c0d149f185aa27c2508c3d51421285e0b9828a91170b544454a1584e201ec03c836905720aec0f5886302ca0a4a509c189052916e60c3818f0b7128460a988d4941f0b5c42d430184860c021acc05706b11e6e17e879b10b506ae4af81ab00f928361e883388feb1fd43c44a0b82f21bca504c46702f60cc44fa4a07808e0ca40df88390af91eee145859f0f021e2c32787ba86b70f44236835a940b19542d187888433086410981ba94070ff427f4417866a105a3dbc4d3132517ae3db88ae8447088c25445e98bd60eba13ec5290bd106a60d4827c8f1b1e344574a0189161dba4ffc2450d6927f612286c693f709743be49f9893a126c00949f788ce1b224fac48b08a520b609c882c93e70f5c19c49f185fa1fd42fa49ef8a1a0e2428749ed84e20a3a0d1c575034527ae12a830a90170ca440545098f0214224f4c9351281217e42f828a901f125c0ba880e92d709cc4b549e787aa1382470c497065223824f2c7a5077d237e23f88de844f09cc147416b92be0a9c0b5822705e51ec61228047060616fc2b087b09193061c0c7863084fb09f422381831191278e2d78626933f17f41e045c5833617124c5c3ff118125c602980e691c70c5c471480b82ea202a0d3c00d034d038626a80e0925f0e641ce845a916f0ff427288b6826b105409a454d85ba1532471c39312e112961ca84a4901711ac405474789aa1d1a297c395131500be017852e91b700b44cf44f18726236a1f2c4f107c9207e1c9892e84d3003440f409f84d2027a127c24f11c5117e268845e92031d7c480471d89f21c72238c03908e118ce01c8632867700e419d486581ae23a401e886493c31df42d784c093bf10ec1f3c3e70841224e3d9861c86af0d5c148c0ad031a0a4206cc89301b1275e24d850c90d721ac06a49d583260a4a4e7c0cd01d9272e1fe82d710910b9e17382bf02ca07aa4d3c4151319266e13d860e93270b9413b82a69307266c28d48e38316238a0c8c2e509ee06423ebc8d10fad0ce601c8338835709dc0d582ef054d064613b8191014e0aa24b9c7e512a6255240fc00f103d0ea61d4842a92c710541e4495f855604a415348a9880e22a24acc27b019523863f4850491a300d401b82aa9197073c01181d2903f09e440f487184f221c2092c1ad0555029e05381248fa7122c1fe84b50fa613fa458c12d06250c760a083ff063922562398894901309cc40448a789a21caa441c883093d22561e8895891070dbc2064503880e140a430c4f710c121361f8850e9053128422d463d8e5608fc36f45098c9e20a21a7c63d0a910c764d38428860f122c4c1425784ca0a82092c125019503a6074802101d9065e13c831c81c306b4237882309be03840cb8883060e0a9c15284cd04b609e413b803508ba0c740688339069e0f5c28481d103a62134065816d031601b412b82f90a3e225444486cf0fca13bc247898287630ec414448958dba1da4378863b891e18ea183c46f09be220c41181ad045e23f422e803906720d3c1eb81d103a60c1c3eb4883835a11bc22f845911960ce426683d70fad065e070846f09be06b446880050016003c13d82ab054e04a4441845f069e07440e9819704422382441c1ad0e8d1fb617082d50e5d1d1e13d82a7045e0aac05488fd0bb7176c254430784f209dc183831d0e8e062c036825681c3220c0d6826f055600d423784df0fae221c07083390fda11740c68185099220c21a7c34f0671220e13781ad112a0aaa430c2710575205e289851109ae21d22e1c5c3084d1f0e268846f09bd0a9640b82a48e3b13dc27d89628e370b3415a4711874e109a387c44112e50ab6129824b119a01f406482ac8d73135443045b781de048407545b38302229a28ac17908a509b6068871a810b021c042842a81a31c4435c89df04da1c7406882db0f850346136871d091616dc37c826d0e3a13944af803b0e221ae428a85010c921694458823103a6066c387870b0b66034414f470f84da1c7444184e50a021924291870e932302f44c848b184da1c7444184e50a02193c2fb86550f0e0bf43858523116126460cc83ca91071c44441495f8a2a16dc37c80bd132209b438e895d880e0efa4acc52309c11f0e385871909a2136c29187c28a5f067c0ce852e8e2316dc37c871909a2145405e87c30a121c44469c04710fb0ca44c94865933a15223efc4d10a111f0e136871d09ca16dc37c8515017a1c5c46987c310891f5628c87df08511ec605e80d88eef256428b4559897221f41a545158a2a1c444ae869d0a2a1c442ac88868a2b1a743bb86b910ca2794136871d07aa1c5c1fe87d509ca17cc2fb87d10c9e185428a84ff09561ec2458c8b10e2d21964ef855909bd1f561ea88d28f631c5c136871d11a60ff421347778d3a1c6426887d50eee1ec426e47778e2e09b43bb871c8fab09b438e83d50eee1c5a3d8c5230e1609b438e871389ca)) (q (ReplayFast.packedGroup 6 0x188c3944283897a12ec14146238e9a1b1c31186f08ec70ff427287aa8eaf055c18e84d309ae137c395846d0ec50fb61d3841511610b4e15f83ed077505de3c385a302ed08d6169817310561d5a0bbc2d502ee08d211dc263050908d611a85cf05fd021611d80848db70b1436d45718ae216d243ac185031a0052433c0ab015a0052418c185031a182a414c7cf1276219a26bc4d70e56135c40dc1570ec91b9e4e5876e879f0f5c3b54085810a0702016c02d00620f3a36dc6db0dcd1d5e1698756902f0b8c45b4815831e0052408c0ab015a20c203dc415035a13540cc87d1108a13bc1e5807b0e150ea609f83a88b9f04c409e85308af3173c2bc480d872224aa3b8c02d00620f32293c5270a1d135e26b826f09aa1dc43b3872d028210541ff84290c2206641e580b110ce06bc3f8c28f0f8b02ac056860e8f6313dc286477187ae1dc413781570f620a3a3dfc55b11691ec626a80ab015a037400a81af10cd1eae20a86ef867e211226bc4d70dde1cb4377878f82ae1d9a3adc45d08b6111411146ef835a13544f9846f0ddd135e26a831d07ae27cc3ad86f10dd210540a083ff085218443e8864309ad1d6e1eb875b0ee31ca43b1ca1b0e451d7e1df85f70c2a1c423adc3d702ae18b6363874d0c470b54311450389ca140a311c1790652270226bc6ed0d6a1bdc4ff83a708d60ca440585c30d9e0fc43118485093a126c25c89150c5a143c30f84d7089610fc087433f8cb619843c285d9067d1d5e11c82fc863b1d9c20a831d0e591d2e0c2818d0c1d05ae0d6826f088e06140b5471590120a3c3a5828c8d73003c35c40138012004c38a42ad835a0ab23a5c0290c1d1cfe249806303f11cd60d682ad03a51c9e0a7814b00f91c7624e88d88e2b004430c4701938a112a377c45d08b61334153822f11f911c60cd8335105106fe29c81be88b3118423884588dd7126c48046db85aa0b243854197899a06b422e88cb04f6065a362c011002600242f746b9835e1f5a354c27913351a0601a8037054906ce0b181b2835705f40bc86b280b301640d5467b80b2203231fc05913f10ab602c82ac8c47016440b45d180b21ae221bc059086d002602c80088023016400843dd80b20f722dcc0590c45069e02c81a680270164009457380b219ea21cc0591199104602c8814873b016443a439980b21eaa1c0c05910350dd602c863e80fb016403e42838f1e0a0a1b4c24f0c1d0d863c5844a86b711bc23686c086b3119c22642f588520dd4215407b816201e613b82aa80b31d7c1ad876300b21d5c28e807a80b3105402c86a906b224943a540598eb60e0438080bd05ea1d6c1c0870100b20e641ce845f03360c9c03c82570e290c9e20a832686b3016423983d706b10bd61ad87630a3e01ee02c88230eb501e6380835b06c21c743b1805900f601e417a827f0dde23ec1b48a150a210fee28f850c8737147426e436980b20da41b088fb093d0e5e1698770860b091c18243678a661742069c18d01a50d6e3af875b06b61c9c02c88230a461d5c272848b140601641ad87271046148c4c0875686b7139416d848b0a0219543c3835b0db608fc16d82fc86b70b6c1ad80590ebe0d9c380848b07320e7447d871509d2140432485a5072d016602c86c4872f1d6c22f838d8336201a1adc35b0ddd0e0602c86c5035a11bc497435b86b61c041b3c0590d8a0e641ce875b035a117c3af435b89ca28143da405980b21d7a173c32d08950aee17382ba864b051c4d543078f0e23ca0a4c2e1026b119c0bc848b0f75016609a872700b205243b1851d0eae055e20a831c829304d43898726826b016428f876309ca148c183875681a702b414a405986b60162038c1ff05250166069872700b21c0412280710eae10540a486a9026a1372038c0d30e4e0164380807900e221e43548157027223541e887b10e950166069872700b21bbc12283250d5204e4269826f12aa06dc03d807911e20a3c1c089430e960aac2368930864b134c26e895508c60d841b3887907ae1d5c206874b02820ffc1d38939085a121430d8787060a0b6c28987628293274c4c885ba826b034c3938415048a1cd4340838d07ae1d2c23583a702920fec09a84a30bae1efc20883290696170c19280450dd50e06146816d0701034e21c86a901a61c0405e88d308721aa42b980d30e020e5c1cd874b07a210ec219812d07e21cfc1df457388721aa406987010a6e1d5a21cca110fe21d5a069c7e301a61aa450883d70eae286c3a540d392aa034c3ab89c30276016437789550fc6034c3ab846309a61d2c0238a1d082a1b6c25b823d129e186a1e3c1630fad034e02c86ef0fc6255423184d307a21d2c0238329078e04b406943c784de06dc03d8071072e0e6c21c831307e208c412a83bd11e216e42fe884702da02842c288110375034e19484d3078217cc2fe85f90fa214f42b980d3068e02c41e385930f8a1c524c3c3290916261a425c84b09fd287647885b90ff60f6a1adc4d10eb5016602c875706b61aa43f8ca1b0e96270c3f84a1b882a24961d3832911630ffc2e1435b86b61c042cdc25d12490d6e02c87570b361d2c3ad84d1008e033c20a8a190e4e0d6c33186610b0a185c45d84b7046222c22cdc0590eae033c20a8a190e4e06d438084d306b6198c33085a30bb2166c38a8a1b11561d8a50dca190e4e) (q (ReplayFast.packedGroup 6 0x55c17c80190de210040b688f10e06011435580d1036e27f416282fa8a4b055c17c80450a121aaa200c2f902ae011435580e10a121da2131c1870c61038602282630802055c3c7852503a208fc070870305b204e417f85bd0b1e150417d87168a8313dc13889ed051a21d405182bf091e07540fa41d181c21c0c36e88fb0ef20624275871704b609d40578021112216ec2d2829903361d9423781d081c303843b245258a4a1c0c09c89fd0a5302f428d452582721492293c1ef1295149613784d30d8e0a344238029015e0284155819b13fa119c3c9451b90d60c0a275c809052a0a3c0c6818904ea1792228c99d0df910b628784f70e65106618c831508a1100600c81570de1098e02281570d5505061ff89aa80f715142f8401b921e1e8a00cc01b00f61ca41ff8018809713bc1df86570be50066022869f0e5205e433b871f0e4a0efc2f985fd0bee1f4429e861502760fd406d842d080200641d683a70282012c27585290a8106d627b850e80f7006c13186bb0e5210642cc81b500f61caa20cc729050e12f43a1884484c7006c13141418a2e050428c441389760d620dac0450d3e1ca40da86fa84c7011434f82630e510f7e12f888884c70f7c09d83ff04c61c842af891e84c719dc38f83ff04c6098425e87210faa157c309865b0826106406d842d0a2e00f41d284a48a1304e420386d6898b1b34411876c869b16944fd42c187e20efa0a3c77b028d006e022801b0d560b0416a81390fea0bfc38185bd0ef60a2c3b280e102f21b1a0a3c17d0515006e00d82d5028e0bfc1a685bb097a195a235c32d0789086e253821a839f11bc0d681ce873b145c0a0c4190a5d006e16a80450cca1a84353814107fe222c2dd85bd0fa215a43bd8785021a0a2c142801b097a098413188530a2e0f0c299841309460dec2f14325891a1c3a160c2c10dce1d9a160c0450d5e1d9c0a382c104da13dc19283f10a4d0c9602286af064a1d9a195c5f70c2a1f2a108c3cd0b920cda075c13107390116022821108d61f0c0758764842303ac02282110de20c7640480d30ff60052108c31d01d61c0c394825d08d60f5c3a686850e721d54284864d0fea230414280c1018604f420285990b421e042d287a50b7e09fc1e082fd04220cac262870d02c21eca284c2d50e5111ae0758766885314243d6439d8a6216cc145412787e2049a075c04501d610a41ce872f07fa13942358525108111ae20a86ef0e450e7602280eb08d620441ce446b81d611ac0a087f488d7011418e870908d6272c372446b9012034c3fd860c873b1bdc40480d30ff618c2075c0eb02ae0114415842881d7055c022842908d61ba407583d713e61c8c20a872b074e11bc268839d0652170c1f88511090a10541d3832908ca260c25088ca896f119422544298e5a0114215842901d511c61988835136111ae40487fb01a6182a21ac6f5085720243e28295051e09d43a54429828220f21f9c3950726146a075c31d02ae1bea066c5b7019a03aa1d4c54f120d0d0642e8662843306140c6860c808b01141a08219075222f43b243a9808a086439486c7063a1c0c343834107e61bc421486dd100a09143b284d109be0ea42368717067213bc13282c505fa10d42dd44298e521d9426884df08da0d0c3a643f3808a1ca4363831d0e0627f44f842f5902a0a5210cc0450ecd049e20a871082270ae409382be808b10a40ab86bb06820114374872b09a2137c23682190e4501162148157063a105417a86fb0d761cac022872308da11c42cc88ae808b1aec37d86770e3e0e9c23583ef0652169c2ea86130cb60d2c32387111042146c022811307e50bd618e842902ae1aec37d84b70c36030c39186770e3e1cac23684710c2210ac17a83ad0c96198c33085af0bb209fc4b1819f1019186e193864688e316940cc87d108e112de30d84b6925f14bc38685168c97146c28c84ed0a5d177632585dc824f049c07f4371815a0dc245ec4d111791f1e27788070f8e1462495c09d0001221e236888687e70fcc297447184fe258c238851a88531cb421486ca924b25e414c483d8dea1fd616a87f505fd204641e86428c5b13bc13643a1831e17ba1a0c3410e520e8431687690f3f0b6c281462d87ae18b4378874d0d8e1a1c3b284d113fa0ca41a186dd100a0ea438b82c50f3b0bf4213c8390b790ea613884f710220a3a1a1c175116a1e741a143a186821d9a121c243027a0c0a1a1c23905b20bf21a0c31d02ae1aec39683d70e461e7c3748219882a0ffc33b871f0e4a0cfc44c8907108a146c2f985fd0bee1c2c0cc85850c2a09c44b183cb084e0ea4146897707420d041a1816d04321c3246ac18f0156061c305479f8d761bec2f5c5eb11311b5e16d879e8c370fbc309442982820ffc20a84290c361e1c36b479f8f3e0e0a466c9ed100a1f12465c45708b610fc0cd844b13c609fa1b3c367066d08b622e845702c608b23e6c2710f9922c624d8011001217821b0c5f909760d8240dc49b0da1188e19883bc805f0a6414d80c1005d135e19486d8863b188c26b831d103620ae3e1872a9037135c311831d0f86206a3abc035006e01cc03a868100f20bca311c7570d8e0c7426984d709be188c137876508da1d343d586dd100a0a344238029015600523d5c32902ea1efa311c757063a134c26b84df0c4611b43b246238eae) (ReplayFast.packedGroup 6 0x16ec2df85c104ca16942d8857f0b2e244c42a82b5100e239c4b380b302be24aa089c4d3073502e6070842302ea08e4277848f044a13c434487770b7616f42df85c1094e16c43e8858f0c3e15fc2cb851903f2251c0e084b906ee12fc2a28119056901c628e84f70a1e14344f78409017212641388005093600440048113015e01c201fc0b501c200f41e8833d0286034447c80d1058a034428e83d10c8a0cf401f817705f5050e50c814285f71b7c35684dd098e0a3440287fb074105de211807b82ea08e4233848f044a16f42df85c10b1e15fc2cb892903f2070425c806106ee012403d83ae8287147427b850f0a1a27bc20480b9093209c4002849b0022044c0ff87f2800b127c23f8004817307bc24f847f007e001613882bf0226001400780a313a900fe4a985ad0de500f601e803f02f20b54122882c807b038405a851d01721bb401e837d09ee143c28689ef08120b6436c863f116100f61228467007e038405a851d007a1bfc17e85bb0b7a16fc2e085a50ad215fc2cb89670b5e091433e87310e92108c27b850f0a1a0fc4242813909720434041837708a217a201ec2450cfe19f4398874908ce00fc06780e1016a1474269895508ea050c17e803d008216ec2de81990fa205dc06884ef06e6155c28c88db083a20341e6417784de1ae44f682fb08aa251205cc467007e02d40708177060e038405a851d01720df218ac40b093a144a05cc047048a0d2419484f70a1e14341f884850a8e15640bd81710756281c1e2819f0bfa17e429e878b01ae0c5405c43078652011c12282fd069216f42df896d0bae0d2c1a383170956156a0bbc51d060e05dc436854f06f915f624e89408a9f13dc287850d13de10244a082d910350c1e28e886d060e0df616280d0860f0b6424c417789a6011c23380cf04de211c478894502da066c0de83ef0af9050e122814305f900fe07080b5007e0b5428e8177053e0c1c47586fe860f119c28e817906520c1c2e6862706fa03420bbc4670a3a199435086a70d4a23742e680d10a9e05dc313454f86520df628a8343890a1ec201fc03f01c202d428e834306fa134443c44a58a26127448a44998d9e0ac427b87b1085a27bc24d84090c0d0df623a86288687119c07086650d421a9c352869b0686129434e43438a3a13dc286850f13de1024009834309361a5a01fc0e1016a147427e82f909a60a7c34c824504de1ab401f8945108d0c064b48598853f134c43c426784ca239c131c9e10b5210fc32e8936837714c42d285770efa0a7c13381a082870df42df40b586021b3405a82f904c504ce0998142816b0c0407084990d9a06ec37b854f0e1209142c680b5060516be33380d08b1b04e40dd44ab848a0bf42df857f08ce259c2eb85bb0b4a011c194834b09560eac2ff86fc8ab7119c2de861f0b76169419483ab089612fc37e40b58b82165c1228467016616fc2bf89670b7616943b087450d2204e42ad848d0b1a12f4276829b0532177c05a819d0a5916362df85610b761f442d287610e8a1a4428b8519094e02f43be841d10c9156e2df857f08ce259c2e085970ac216f430f87610e8a242425a84a71221153e12284d10fbe1d4c23380470652253c4cf437d8ac215fc44b41bb86021b3417c86b10376098e3f689028377038418087610e8a1a44366849909a21bdc1be846703761c2413180d1094b0b141f1c26509de091417e85bb0b7a17042d285b10fa2187c2cb80b3100e1a0c47382b3056a145c28c819d0f320f8c04e84a5091a123c2c644a5910a12e40bd83ab07461292131c27106861b8c3fd828f051a02b413143018a120c0218ac3150632112a2a3c91713750c0624c87130d2a038427284d1071a0c022a2c041008e151a278c6c30f9221a224cc76d0e261b221bac46506e911a618d835286af11cc4dc8057098e18cc1ab444f87aa1f0a169c4f705a61f321bec3d50fbe0e6c3a943018d960d6c1ea84de842f038410b816b85f209bc180876b09aa06b415580c70e96211c3f9816b0f890c0626983d50f860e6c3cf876c842f149407081bb0ed61b2c13783250dc205d416c846906521a343a0833d0672156c227848908a610fc25f84bb09320df44f6826d10fe17cc2fe85b10fa21e1c42a85170a320c0410b84f086fb13543e2887f035e17cc1be84608377134c1ea839b11e205b443f81bb0bf21b8c2a0c78b11691496272838d8652101c3f4831e86eb0ca4245899913e90c9640287f0860304f4180431f85b61ed2179c4fd140106ee47887fb1191048e0d6846f09a61f0c506845f0eb61d1c0cb87d680cb11bc3e18a0d06e900fe34a86b109a60e6c1e886a50a3a23c40b6832904de1ae44aa84630eae1a9c3508665033606c422a82fb0d3a13bc18f87cf05e6048c03283f1081610241de88d90be617f42fc84cf0fa216143c583bb0a3206ec229844f0136106c01f8324863f211c01480a1015d0bee3e687f313da0294014831e83a31354450415782ae06240c2818d0bc9055e359818f030e179a070c15705f61b1c17c80190de201140e885250ed203840b687670d5607bc47882950fe60a3409c873b0e06034413a80af05fe1d942dd846f0b4a0e3446741d182ae1d9c17c801902ae1bc417d86c7008a074435542fb82ae0bec3b344018b4a1f4440385c50a2d0bee0ab82f900321bc4200816d0fe6))))) (q (q (q (ReplayFast.packedGroup 6 0x832017c4670e821a34064802e80c702d42dd85a5000a00fc383803d0dea016408082450b7a163c2b4810300c604160988105083a030c2a841058fa2169408c811710a60a6a081c271027a017c27b810d02120fc40788511057e121441f40638e0e119c2df857f02de018a080c245094e067c2ff829880c71d0434685bb0fa20fcc2de858f056201a42c580630b761f44080864a80c70d74249806303be07da080c5bb0fa2106c0d540c987f210140d540b581920b5417e82ff11e604c411b824705aa00fc00287070d1a1d043ae825d0f12173c2a485990b42167c2d185770b4a1f443d2878b04fe040425780b50a2d04063ae8741034205740b0808f09da1302064c0c9007e0014383868d0e821d7402c824504860c0c081810708ce0404331865b0cc2197c2c287850b2e02cc2358123033e129c08241238262048c38685550fb1048e20d846b0fb104060028467048a00fc3838101033e129c28b84bd0532169c2d587850a72165c082c449078504060028467026200fc38387410d1a00bc2d387850c3e048c20d846b035500be3a0868d005e146432584bb065a1234380402f8eba1d04346841b005d03ae0f387c4805f15240d5832d091a0f0c2fc878b011e112c0bd84bf005d032600282fd048a016636584350d5d00fe075800500b2032408085bd0ef609b401f88b90de904060758059042e0bf411f82ff02620224064800504da1a343a086e109de21ec37a825f050a16642d085b10fa20ad428b810501f2040425684b10a5e0cb42a94217858a1cec112826f05ed032602c800504da1b2c162824505fa16f43bd88b900b209b416280eb01c2108c00286f504de085c03d80c8846b135439a419789aa065a112c2f90db506ae1f9892e806300c447141a986321c3a0d3c4d50559065e13c86b882ef131c0cb416b806220320b3c14f12e1051e27b83fa8173148c4f3407984de25aa02cc277000a03ac0b380eb0172001421586f5028e1b843b581a70d1e09dc0d684d500f201640638368828f0e5c0a385bc817309dc00280b902cf0b5416c80c88247146432584bb091a0b9a064c6e1064a1bd205cc03d000a032413b86cb0dc2091417e85bd0ef60c9405c86f4819300140918847015a032417787fb0fe607bc13b868f0f8a1dcc0b3839f05a5048e00286cb046a1bd2075c0050d5d032613b84f710c2211c15c87fb0d021fcc056816506d603fc03b80c90cb21dca05cc84f051500f6002803d0edd02d61bc870c80e304e406a403d800a00f40388a01141d01c63ae868d0e820b5c05a865480cb1e841f087dc807b142401e84e5036e001416d8407063e1b5c3248655027a04c42d287d10f0e1b0c28b82fd094e08fc3b5868d0dea1abc37085310aee00fc383806504da201c13281a102c218e2032c18903521f1414a403f82d6038201ec0050ede0014365800514020b6c122879a800b00fc01e800501c2019405c80e1000a048c07582d50a3a01c41e886450287241438241238a3a0f5442087c30e9d03ae28e86ad083e1a9205cc51d01d60a7c091874e80cb0b5419488390cb616f4232887f0bfa168c14284bd097e0bf428b84ad116500fe070803d000a00fc28e882301721d3a01fc0e1000a00fc067851d00ca1bcc268846f024613643728a0d017a050c06884ef04cd050e24c823f026704e428d40658652033c070851d000a208c0328705017a04cc06888e707de169a099c51d10460ca447d87f30dbe05b43df406590460be4269895510f618f436f806501a20b0c3ce406584de1fcc14781c5128900fe28e82f900ca02e441186ad0e9e21e42638779007e18f416c82fd07de16f205cc4730fdd01c648286fe807b00f400280e100e2033c05c86f70eda048c38480bd0c99044e22584b509660cb4123827c81d70f4441940b9891601c4067800501c202e416b86f30fbe048c37686e5065211941e088b30be612fc29f40b989161394067800501c2216c32486550fa21e1c2d186c30a2e231417f84a7022a25fc05c87df02461bb43c486fe81731a2439e86f305160a140c08099137a04cc1824071800a038403886b107aa1f0c3b640b58f0e168c17e82ff048e08dc0754071800a038428182d700cb1a6422786f2807f1b7c2278696807b00f400280e1007e0344277800501c214243b684d108de01943e18709141a0994131877c807f23ec17c803f0fbe01c201fc8fb007e1b8c3b6823f00ca04e42948708807f23ec272848b05b60e3401f86d8807b0014070803d01a213bc00280e1016a0f541ab87c30e9e0e343b640b589de038435886ad0fbe0e34352403d807a0f441ab87df0d5900f647d803d0f860be4038c76d0c7a0b6c245879b0ed900fe11f879a807b0f5435885250d49001601e80e1016a01c400286b501721e042df82d50a3a00fc44880d0807f00fc35981ab047e20b205cc2d50a3a22e414580d1007e06aa002c0e1016a147401e800501a201c405c81130f2e1ada05cc51d000a03441e886c10652109c448400589ee00fc286850f13de10240024071807a1a5401e80e1016a14741ea880309b900fe27b87b1062a126c2878409022100f607080b500e200fc28e803d07a2191416a8281048a282c4164071816a038428e803d07a2191401f80cf13ee0cf403880d1058a038428e83d10c8a02e408984ef048a0bf4344873d0e0a) (ReplayFast.packedGroup 6 0x1ab401187650732083c3b5803d061a02f411889f70f72035449e80410aba157c0cc87850c3e0f341bc83e1091200c2051c423012326944ad40238846003c0f780b5091e008c186809504aa01dc0ac40238146246c3b6400f867602d436481530eca03dc1ff814f02ea003c4fb848f004602444d983bf0e9e17e42fb878b0c9e114c0b083230eda0d4c05182bd0a1d008e0e281ef052a1e540668023044e17ba07bc3ff01ee0f3c3a740f782ea039619483bd0a8217e205ac30f0616028c3b6876b046200f43b280b30d92093411d40b38916101c27284ff0ca2165c32786210c921f4432987590e7a1a242338a0912121f4c05984b9094e0eb41d2834f103e14ac2e380f70169003e00780e5061e1c644ba811e82170b444a440e582ca0c2426184cb051a071c0b2800f0e32042c3b680e509e613d4362830909960a34147802902660c5443941338d5a07143828265134e1d92072c4c309960a3c18480e509ba1daa085c12d09960a34147802902da1d6439e868902161ab43fd8153030e17bc11c87650dbe056c09986c88217132c1468095046204b40b684e30eb21cf4345868903c61b240f585b900fa1b7c1078491059e101c28286550ade1654085810d130a07d449480f912f507ae0e28705029a06043b241e38d16062433d86df029a0b344a48764838f071c26d876a82cb003c38c830d02ca0b4408f416589c609643b28949023f1db4051c51f0ed5003e265828f051a13e408f800f0156028c15b816506160c3427c81eb03c609120f5c1eb00de01dc12c815882cb07ec10e81ea823f13ec265828d051e00a40c385ef030a059408f82b684b3148c3b5411f81fe01dc036811f13d5091e189830f05da19ea121c76512b604ec12142458d1604b41cc876512b6090e1ff832a846f0b3c41341c58ed608940e2803d04861d920e2c26f051a0a3c01484d309b6137411b80af01420aac0e288288487147c11fc8110ed908ee40b86de807b148c01e872a84730a440c285ee846f134c137828d051e1fec01480dd0bde20244144233852a02b42f74187831e061c2f74225805e1caa10dc48b096d085e397849109ca0b7c28086550b46285a05bc3cb079202dc1b34211816e0842103c34d0be50586201816083ef0c4c186814f0701079e27782b510aa03cc07a88f4837f190c17085dd0cb5001e003816308b106e60b981b88377097416f84288357174c43f4181882a23943fc860082e305c40bd872a82e31c8c022832903021cbc0b884070fd20e0a0c0c3d5114e0e6a0b8c18102e226d20c0c2e30da905ee268888682e309c414788d50519058624882e30a0d05761c088de8033147400c41438a26143c27a863e827b0a2431084bf06b104e61b189dc8267100c166849709d2141432a856f0b2a24a43c881d7046607d2098c81910fd04961e583c9018605aa064c23d0191048e47f850c823709742ce4119805e1b8428f86d4822f05d435d41138236191a084c1ad03a2133422e4107893a1baa082c7a71155040e20984fe82031d344e886c681e305f444240eb84ba097c37c40e182861bca06cc0d9068d03262338175037102ee23e8483040d02d627383f70aa9029e1358736813b13d4008408189f20202043c00b00061862040c47f057d01fe46486e280f70f54022407189a60e7a017c03d00e20b54002868d0e821d7401785bb0b7a1f443bd878505160a1411d84bd04c2214c28b84a3030214cc20d8964805f00f403882d5111e00ba038c0050de9019626a8124807b01940028707007a1d74346802f017a04e40998071127a091c11b855d083a06ea032c02f000a00f4365887b0dc208fc137813905b21dac26a886e807b00f40028707005e091405e8132807b001401e826d0e821a3401784ef048a04e444882c50a3616ec2de85bf01761f442b487850ac20dcc28c8517123e106c064852f078a0dec086403d800a1a3c03282f105de01f403f803d09ee00bc09c8245060616fc2b089a1131e17042cb85bd0c3e1e142dd87d10a3602ec05b875d0e821a340708423007a0efc1bc846701660fc406483f90a22129c0d48485022501960178005007a13dc03d84d50eba1d04346826f048a033c43082b9014e0754157813903360c0c28d85c1017617ec10d8467005e091409c80650a7a26840404065805e119c12285fd0c1218dc1bc83bf01660fe403287d90ac601040df40818a7a1614038891f037205c446d406591d20de4032816b079101ee002876a807f058c155402f805e00fc002870704da1a343a0875d04ca13bc162807b016a16ec2de85a50b621f442b4880711ce0acc15a83730a2e057c04e847b01f206842ba85770b0e14ac2e385cf03ba01843f3407b88ce00bc13684ef058a091417e85bb0fa2145c002803f0e0e09942d882b308f60ad42d288e7013a201c0ce85bd12261d743a0868d01c2108c1f1807b03ba16244b6852c805f02d42de877b007e0014383802f05aa1e22017c0050d5e1bd401782d90dc2001446640638fa21694253819f124900be002803f0e0e1bd402c86af016a16ec3e885c10b2e16fc2bf85bd0ad2169403186e1020a001401e846702020914215827109ee0be4017813d01020fc428884850972021c04181c1021205b407888bf01d60afa040c07f02160434078805d0106020415f84b90382078c242816d04b2)) (q (ReplayFast.packedGroup 6 0xc005851f0c62139400680030016037c00a83fd130d006e00680030016037c00a868f003600bc305851f0c6200cc1eb81810c3100ce01a80df00d60ee401c8033000611a2095c00d0006002c0958619001a000c00581e30bc2003400580030652037c1f6801483c71a3c01a800307ae0c6c0f1412b801a000c005812b0bc201ac06f8035007200cc18d81eb07720d520f5c0750d1d078e06f803500d600e401983b906a504ae06780df0d1e0cf41ed800e81bf1a3c00d800d0006002c06f83d107aa178430c80bd0256234c2f340df8d1e037c291800f82521372003c007001d05ee0bd800e8213042400741d18802003a0e7c645001d0196032800e8397074400741c7839e003a0e2c22d001d069e0d3800e832f065c007417782ee003a0d8c235001d06be22c800e835b0d6c00741a58f86003a0d0c8fd001d043e087800e830f1744007417f92de003a0b2c961001d05860d8800e82b706bc0074159888e003a0a2c1ad001d04a6268800e810f1174007407388ae003a01bc445001d00d601b868f006a00bc33c852300e604a43354073801a00dc34783d5010e006c05e814511a619fa01ac00d0006002c049807306c600dc01a838507121a3c29184210865051601b8035070a0e1c347803900660f441a94037806a0e141c3868f007200cc01b867f06aa01d6236800e806f00d400680030016005401b8693093a19b4347802f0cf2147c40580e10cd500de232848506520ff44c38361077900d601a866b06ca1a3c03a8039006e12a422f868a82571a3c01786790a4604a6070868e81ef11bc0074035801a000c005809301ee1a3c345846d0cfe003401a8087008e006c05e887c806b1a3c019800d000600d4005881d002a0e9c20a83290b860fc41fe88770d2503de03a8365095200e401b80e988b6003a05cc3f7077d028e164878880b70cdc2bc81a0803719c400d805b014619bc16480b881c3208c00740b98ce200d401b80a30cde016c15584cd09de00e405c40df801a002c0018092817302e428b84a1018b118400740b98cc6168c3d140a38ce2000c03c88d080b719c403a807300d600dc0068003006a002c42b827700b60abc1728093805e182a02dc6710037134c347400f8ed6003c017872b0126028c00d876502a61a2c189830f0442016c03e809713be10f202dc153061e0c4c05c806d025604a421d881d01d2072c1a8805a8147003c00d876507aa1daa04fc1f7061e094c1c0400f801e1daa022c4e9046d003e00786f3008a1db405184071091024e00d87650a460892022c22500361d9428e804507a21f8c38286ad001e1bcc10383bf07e20244049871912161e22022c74f0d5a003c379801b0eca14740228705040e0efc1f8809301c1011600786f300e2064438c887f04be0b244db401b847e03dc356876b00361c1403880c50846027c26e80450e56164c17280df061d011621180f70d5a0be4022401b801e1bcc12e801b131504ce27b85730ada1c9a00dc00f0de6006c170876c803703dc356876b0266003c379801b05aa1caa099c00f0de613dc16487188037003c3798423013e006c4f78133098e051436289d705ba1b7a0a2c00f0de61a2c16e82c90dbe1c6406681f708220fa2099c423013e105400d83f109ba0f5c3af874e823f0b9413b82b88207194c312810281ef108c121401b847e1dac00d851f0449006e3b58093001e1bcc017872b0122006c38c40c5818a1c62071c8430be5034e3f58044819b0c4c18782510701024e00786f30a1e06d428980930e32127416386de8167139408d40a3801e0b84379409f8a3e0112048c4f70a3e143a007c00f0449022e07a809e804704ec3ea400f80461d6439e86890ed6003c36f809101461d9424780b309b6137423183d10e9e0ca440085b510fe22cc2fe85f9097e110c3c588b502da05fc3f98719059a21540f381f103e604dc02183ab011502ce3b580a30eca003c36f8023098e0a34147816d016622543a780b5826222d2059c029019e21ca051c023038a14dc3824091801e1b7c3b5848f0a3e1db4291891b0ec9003e3b580230e7a1a24051876d09ca101c007852309161d9439089890276184c32d832d0faa05141fa839c801f028c3b68407001e13940f78023038a1c143ac873d0d16024419980bd12ba0e042f985f70e3216942d881990c9e0994168825711ca1ecc15985050836110c220821503ba125429a40a38ed6008c28f80a301231d940e280910e09028e18a80930a1e1434204849b0d89024e27a84f30d8900f613889ed0fe60ba44318081057500c609b810c80471ab400781c50ff600c436f80230d921dac01e87650126147c11e80b30ed9024e0e2800f0d5a1fec01880230ed600f43b286c90dbe08f404984c301661db4287850d13de220a049c4dd09b60f5c23a403d82a6148c1ea8313044209540368093139d008e40480d30bdd003e05a868b001e008c356803d0cf60534121403d80461ab405a868b007a0e64121407789ca042a01ec30d004602d403b806f02b200f43b54023801e02d434587270496008c0c681850ff617ba011c295015a02ac07181a50bdd003e00786df00461ab4018c7fb100a061c11940238ed6071438280cf001e1b7c05a868b00460e640518764804702d403780770492056401e830c801f1b2405a812d038a1c143458175001e) (ReplayFast.packedGroup 6 0xffc20a80e90da6241c19f80b081d302440a3838905b5037e34b86e104b202ec01786d501b304a402940bb8d2e1b8405d8259001d02ee37186970dc21d8c058c1430db102a608c86e2811b094c157406f8232015e07086e0809b091c0e7401d859e19cc324864f0c420072011c06100be007e132804c8007090c3658003003e008c3a8401f803e1b840e1826d00e205143ff803b106e072c15281090dea096c05882c7066a05f4180828880770bb401a81e3118d008e00186cb003e1b840e1826d00461bd4098891d1169008e12f817d058e226a00fc145049a008c01a81cb0d52062c0e6801f041a008c01a814501d201c441b86f50ffe1d440e1826d0d5e00ec3b78485046e193c2fb84070ee900ee0e586a9049a05140c581cd003e00ec15280b1099a01c443880e90ffe1d4423181c309360c2c101812d03da08a40628329066a0362011c1c3028a01c412786a9055601bc0748463049a1abc13480df128a02a450986f5011a073401185db035d008e0b6826d04be13bc21f84c9006e02ec07680570a2210541f8802281db1dbc500844d0ace08da05dc16d090a224c226408d80de09340e4808d017606bc01b81ed040502ee05d84a881d30934038814502ee074c153803505d6015419c8087034203a2001c6cb0006090a073c3390189031e07c80f3057d0196137806480af0944285801184c60a1400840538a3e1372027c25309b90136053800c800f015c1e980ec800705140d38003038e073402780530d52061a001c1a70006014c0e48177030d000e0a2807102a201bc0018167030a063406f400382a201bc0a2807101ce0aac06380030306056400384a906de12041dd81f08007051407380710556031c0a8814f00de069c06f8029004e01340a780ef036203dc11d8267053209ac0014267853e09da06fc07d01be12a40d740e784f209ec2668151029e01bc0a28071035e099c15184a901ce00a403e426782a2053c0d3830a82a3069c0a28071030e00d426681af09420c2c0d880f7038608ec0a9875104da13bc20a83ff074e1f8200ac15104ce0052060c0c10795092e12581e685e3125c17842d984a60b6217ac3fd02f2279408142f182fa1eea0b3c0ab018e059a177c4730107091c270401d8b620b3c272848f02ea08f423388a3132a203c4848453097e020c00e800c81eb03d407c82ca85d30c34187814d03c50b9e4f782db893e0dbc14d401b829a055400d42d9819a0c340aa803285af091c19c4089850a098c04442d5893615f2169c51f0986098c46c825909b9090e017872c83e7090c0f9400d84860032165c2430f0506a612181a8858b090c46d42c38486153215fc2430fb1023e121808e857b090c1af42bb8486171a034c24300d10ae61218530856f090c48842ad84a20ab206dc1550069006628f801881af09442894089805e248a020c5850a7a010406b80db0162022445282aa855f00bc36a424384861d841c98395072213943e04239825208e2156c2630a25090e12187490eba00bc0948725113a118c1c98391071e0d12121c2430eba04a403a889c83e70b340f941038916040a078c48f01e10a7e21183d88537108c206429988460eda00ac43b00290a4621e801482a3054400a415582aa00520a6c14d00290a16204801484fb10bc00a415382a6005213bc3b3002909ae218801484cf0ed400a42638816005212cc3d50029094e291801484a3148400a424787a20052122c89d0032136a121c02f0e49034e239862901a508fe09484da844b1e944ae421f8bf212ec11241c385ca09dc0e54105820a08da0d9c21f0365059e137881302ce079c01a81c301cd08ee3ff8057036108e603a84de846f0b2c3bf4015802a08d62728233891607ea116c49103f508963c5821a83f7101c425895c81cb101c4704015802a00bc39440158ece1da407286f10a3e00541f88225063a1fec36381430e9a0ca41de85f90f1607ec113c175116908963b387690a3e003c3b383db00ea1d9c3b481291139005607286f10ece1da428f850f0996130c279889f051e0a3400a82250052147c26e80af13461e52112c76901ca1bc43b3851f0a1e132c14684f3002a1b740b684c309ba0f5c05a874c843b0a3414780290f2a0f1c0c9420f938e22120fdc6dd100a0bd407288670de10396072876683e7029c00641f182b201c413c84ce8373097c0f84101847a06e2072c76901ca001600288fe81cb00143b4872901ca1aac080874d03e61c0c10381fb077e1b1c1f88473127d07ee457820712160efc13683f1012107ce03a895482030cf4070810081cb03940f9874d0a1e13cc00a86dd03ef05f405a41f387ae1afa072c0e502861d32072c3f101ca1b740a580d104be0ca41de85fd0b460384363817903e30b2414440e582fa050c072874c82870f5c0e7401582860f7443b850f002a127404e412185be122c42f4095861e087c09080950035052e06681eb029603f2001c003048d027e001809e8267000c09940cd800603320aec00302b907ae00181f6834f000c0d341e780061c9a0d8c0030361078e001867a830f000c0c3412b800610da07ec0030b71037e00183208127000c1b5407d80060db2035c00301f900e60018572806b000c21c403380060e0200dc00300f9003616681e680170b7450b400380060034005812b00361784049868f001a))) (q (q (ReplayFast.packedGroup 6 0xe203fc12b03ce0bac0e5830c803b042400e80d0809f0964027407984a6013203bc1c103fd01ae13e850e80af183c007c079030e015c05680ab0112286c007405780ee01fc02b800f01261a94094806b0ec61ac2049c057012501fe02b807f012701d411f407f8252003c0678057081e137203bc02f001e26bc0a74057801e26bc02b800f031a20443584057819e015c28f810a80af015c03c80ab00ee1c2403f88f080ef01e405680ab001e061c04e4057801e024c03b826d021e1fcc0c3816d031e00bc0a7851f00ae1fec05240578cca1a84358869500ae1394233848b0ec6040c27f85d90c9e18845048909082a030203bc09300ee042e017814e80ef0464049800f0a3e061c03b87fb09de042c318407780ee003a08cc09300f2003c056818d00ef01dc35840938a6e003a03ec7230a3e1d4a03cc1e1051e09d414a818f00f201f430c825b134e003a03ec07d03c20a540c7828f04ea024c265800f014a147c09340a58c6202763b1808982f6178203ec02f03c20a540c781ee80af100c3584047887e086a008c02f0e461cbc2458885044a1892007c011040a003a008c187048e011c263828d051e00a402b85e1002208d43a94057808e131c147825900ad011e102825905ae091c0528089008e015c1028089014a091c16b8259008e08d40c38753019a00442f081e9050a098c0044011840a0224066825900220272023c4db08c6061c14a828f13da05b40c784cd04ea09b40ab807d0c321784023888d0af60562052c235040a029426e87e309861c2428780c593de03341428940814b091c12c80a50dfe015c1478295031e01e2052c08902c2211a044c205005e02241014057840a00bc02b8089014a1cba02bc057040a03140708205019a027414282630221033627981fa813b07a443b850f015e06bc0e4809c818b081407080a50d99015e02b80130d620296203811880af0584102802f008e029426384cb04e2136c13684ef11de08cc2c1850f02460a1402b40a58252081426d8463051a00a40b68047036e061c16b8209019a0c4c13681b311de18340d580a5087e133c06284810445082610284db08c60a340b682d70036072c186822b045e031421f81ab865206aa0b0c20504de134c095816112890226320808909e607240914205800a094c0178203846a1cba0f7c7db0c1506f618988d7044206f209cc1ef027103a60f780e8806f07bc01b405785aa015a0ffc2d900ad052e0a5805683fb0dc402b403d83de00f20fdc9d700ad04ce0998056819b033402b41f183de1e52083c10700ad07b63bc805683d707bc48641e987ba015a07ec0fd00ad00e601c805683cb07a402b41e38ada015a0f0c82f00ad074e3fb805683a3079402b41cf83c2015a0e6c1fd00ad072e12480568393126c02b41c783de127a0e0c24d00ad064e0f78192837b07bc12a41b18412015a0d7c49d00ad069e10280568343083402b418f831e015a0c4c18900ad05860b0801a821f23ec02b4095812a07aa071c20300ad01ae08786a5002601ac071410f80ea136a071c69d0026043c426832901c60f12087c4c3021d049e28789ef053501ae3f980e9028e02440c7849d03fe01ac14d410f821e015c00986af031a038434a880b0d4a01d444f410f821e049c352410f802613dc34e84f30992241c35786610bb201d44b18335021d049e00988d9093a13dc34e89070d5e198443b8617024d036600986af031a0364029895500ea103a0c6c51f01b1062e11e87a880271abc00980d9805e1a7a009c0050026036402b88770e3a143a06cc01301b2091c35280050a1e132c0fb8699051a05b405a401381b2091c3528329000a0fc400982d3077a275c2fc80570f16089c070869480270a141318012830f201402b41858972084c2594183817a23b43be40c192c603041b34167850a098c4804159837a07040cd8231018a2544186415194361d4a0a7c1710d3d04c607686f481e7099442a40ed81da04c411a80f2825704ac02b4131826200bc07683a70dee1f9420a80e10d6a0ca440580570b860fc4252884c82631d8c076410985ca164c046899281db03b4376824702121a6409885370dc904c6017897301da1bb4408824682131bb41eb80ec81e703cc08484650dee0ca409883f1050a098c1de89150c0e17e43de89d70f16114c02b80e102ea1ad2098c1090dee21fc2fc80e10f161ad4113891900ad046619483bd043e261a084c02f0fc903ce01786e881db08e437640df8dca1fec076828f051a02b410c860d0d6e201402b880b01be1bfa076c4cb00f20dc4383851f01d9037e0bd87068153054c128830e813f03dc122400380061c1a04bc4ef03a100de26480370a1a27bc24f40958496027a01ac9a1056d00560a983d3061e0c4c1768035012e00541f38290811b0254186403b828a1ffc01d405780ae08d4371406f89ca07ea02bc4fd01521b8406f81b700de1b3c27e80a900ae023406780ed098613dc07986d312421b42076c50d05ce143a037c4fd01521b84084895701da01bc4e886b28213015c29b808c80af1b84157825300ae1acc046804d0db2011c09480cf09ae274436789cd0da203ce137821c81df094c00740ed80ea1b6206fc0e10d6502ee103887e8163094c070408d8dc202c404680b101521b8434b876302f61b62058c0df0dc202ec34b802f0daa) (ReplayFast.packedGroup 6 0x5f41d8409d837604c2047c17d091e16842cf87a50a721e2c2cb82010202242404e808f034502b629b8002810b105411e825d02fa22bc2c085990b42167c0cf81990c2e14e4042812480630b3401880f28043003c006818903da1fcc010883a81570b240bc827f0d06119c0ce8011089a0a0c19684410089029609888ad000501ae0d7806a81431e2c0474099854e256415240978a1a27bc23e81c681231ec44f781c6810f08b44ae84bb129901ce007804f0d5d01ae0e481108027004c3584005800a1cb2033c25305dd00f627b81b5007a1ec2031c12b01b6018a032c38b00cd018e186830f0396006a029c15513b5013628f800f0a1e14344f781390535011e007851f003a0ba4187803f098e132c0358052804f06c40d3802700cd007e00f832f002d010613682c7026100fe146828f03e200a40574035882a2722016c0910009006614281b4802305e44288514800b004401a86bb000a1ba40bc802d09161cbc00c83430e16097c14385a10f4a123c02683be805b001437480350d762744391817908ce1c7c33b80410e5e0064023835908a6082c484803f097e0cc419682870b3216842cf81990aca1e942cb802d125a0efc40f84250309011e31386250b461e94143825f0e160b040da4041806a1aec00286e905ea27440bc84670e3e19dc2e58331065a011c45782870df6096c25f82610132134c1ac85ed0c3a189c31081990a7a010431783af030a0b1415c80d5022a0f2a023c9d102f2119c2cc85a10b3e06643d2878b01720d640478211035100d602380350e46001437480bb0021011e37d84d3006a1c8c19480050dd20ce443f85f901ee05143c58245010e011c397404d87e2190201ac03508e60014374804d0e5e034c34f85370df6134c122404d902200d61238473003a20cc34f86fb006a013415880050dd2018c10383bf046a0fc4216872e80c70014374801901661cba026c0050dd205f401f81210e5d00d600286e90e1600d421f8129007e1cbc45580970b3100d638580050dd2097427789e08023007434f4005801e05c4056800511e2065c01481930c1602840324005809a05b40a78129001e123c00280e109b61aec03a81eb01550016026816d0df600d40d28063048e001400840638a6e053a026c14f0df6013407081a5051a09c438580630e4614dc123406386521ff44cb80050e5d01360a7800f0d7607ac08b848f041e1c8c03a8035009a0294094800f00e6205c01b872e806b053c35d800f03d6123c107872300ea119c37d81290e3e0294039843f128e08d430e86270e5e14f42c2800502de04ec031803480e7021c039819b0942032442c809c815b0a540a788470252003c0b680ad0d7607ac14784cd091e083c3918075038a02960a7800f03d6123c37d80b5082e027430284a1014902d637d862b0332105a056c28f04ea20c2055c20f0e45029623381290a721e2c49388f702c9005e1668016805b00b405b401f859a007a011c2cd0045028e17180e481270b74049409d88ce062a046c2df05e1015e0c4805680bf0a1402f407b84de20dc04682a880bf094449a40578382038a027c1fd0ff6061c02b4025900e0fac0514021831e13ac010802503a607040b480e2808b0acc15a81dd01f20272018c1d903b60b2a00bc2b30e36075c063400d8d96013c007807b04da13bc0068273051a05b400b86cd059e02aa00bc00d04e60a340b6800f0252029444e400d803a1a5400686cd002e00c4094889d0ffa06b2018c16d001e064c05a80290d820a3c12389be802f0034366851f051a096c26384cb04ea227428785e707e2005c03d826d001e0b3400e86950cd21af401881f30b6a17dc1e28329035900c6007813700be04342b589a90359003603d826d003a1a5400786690d7a0b3c02286490caa16c42b780ad051a23c412d82750d6e179c00b80a7080e00340118030815b003c03d826d059e13bc0b680ab86ea1b0411c88b7048d01ee00789ed0fe600a40c987f302da058c3db86b700f6003c09484db014b02d40d6407b803a1a5428f825303021b32027c02f0d7500fe002804c803b00bc00e803f0032147c0b880ec807f00740528129005e033c0a1807b01da0384007814f009e1374136803f01be0ea439880aa807f211c13788f1015a037401f81928157105427789070cb6198432e85570bb220043b883290662030203dc01d0286029403d80ab01de040c074801d014a050c03d80ef0156040c0bc826d09de0b1c12f83411089040e20a867d0e6201fc0a580eb0dfe09b448387c708e219840ce85d9018103be03d801d01560294405814b075209b2055c0a50252227450d81ac80f704a403d84dc814b04a412c800509b9027615e858a809f033c00780e9029d007600e881102f6054400ec02f04b20074077400188f2000200ec01d009e03b40528253029609b424582370c9e17dc12c84e108c6122c203809d0eea05e40d640a5809e03b401787ed014a04d435d401d8206013c0768259005e007410b80a50d750076247817d05be19cc3278621083219542d1812909ca0dd412984e100ea03dc0d6867d003a02aa081c259005e03be077872e809f00bc067814f020604a40274103820605ec0a84103902e003a068c1c1062502ae36085f50dfd029612c81a4813b0b843dd4093847a05cc39f408984da05e40dc403982a6)) (q (ReplayFast.packedGroup 6 0x412000c02f000a001c00080030012004c007807701da00440a486b68013000c00380090026003c0a480ec8027000c179806e8013000c2728001000e0024007811b01d9002600386cb0166043c0984003805e001400380010006002412980110e1200b427b80c48023094c03140098ede1c1c12884f700460b9408f801b062207940e6816701ad000e0098007005e001401080010b3600bc00280070006002403b86cd00d60a140164009800e00bc002876f020e094400c4003805e0014003800300ee051c3664003805e00143b782510f6100061368003000200240a48130801309b400082d109de22a4003800f05e60006136800309de00bc0028007002600840bc80890592097c2cc85a10b3e16c433a85650a761e943c5800108ce00442268909065a0cc4220825f059200ac07a82b48003001c0178005004227441648281036e1214014825101ae0ab41f882850c460004004812b019a2502004c02f000a001c096814d0036055408680fd004e01740e781d1034200240ca400184be13bc33a85b10b4a0b240038025053a022c34180f3033a0002014c02f000a1dbc3a982530b06020a010c131001e00363b78251019a059c49940038042101c00188250261000e168840709de00bc0028007001e00340c480030382122c282897d0c921d442d285b1100e03cc0cd81d503a6015c0d3805100aa0192010c02f000a001c009802105921e8c2d087a500620b040144017891a121c12f82c909de001c01280f3042a005a014c007005e00a400240318d9a1dbc033887f0ea500a6164890501ae07240d7825100c627a2010c131001e1dbc12880cd0041008e27b81e2803f0944095401782be011200ac25101a1002e0058015135e1a5200ac007002a003c0988129013e054400a8007001e002c098802f000a04a404f86b1038214dc094809f01ee1c240a2803b02ee257c04c4015801602b4357400b8016001c02781bf0261002e50d800b003a1b2a005c02f0016008c3a8400b800e013c098802f000a07043ff801d0c06000c0cd825d082a002c06181411132276409f85f302d61f44461400b864e0a82003c48f002e05d42338087002e1eac00a8007002e06dc0058131003a007c29386fe8017005c4e8801f005e001400a8017047a001c24787530cfa1cc437f84d3003a036400585990b4206443d2826d07ca0b0a00fc02f000a00540148253002e08f40ba81b7000e123c00f801d0026083c3a98731008e00fc01e825b0c5a025200fc131002e007c3c68226803f005c003867d0e62007a014c015006600bc0028031002e06dc003880b02521d4c03e86ff11e2211c01b807b0052016c0c9815b01cd00ce00b880b002e04c4018846702ea0054003802f000a1d4c398807d0dfe023c14582870082096c27b814705ca00d2018c0310262005c003880b00661d4a01ac8df012100ce00a802f000a01341ff84f7009609b2018c0171016005c2338084802f00540178005002e0034058848f1236005400b800d005e00140588017001a00540178005000e038428f8150804701f40704017802e04c40be8007013a008c232808c804704c401780050d821bfc0e1863b04d9005e0178005002a04c40118253098a00bc0028015000e07dc00b4023804604c400a8007005e001400b80f11032220200bc51f002d008e0038150802f03843604015800e1d4400a84e5014500560038751005e00143b78015036e202c23b8251002e04c4011870700e223c4423807b03e200a402d817f0c1d008e11e80070ea2202c0ba81b7005e001424782970046083c357402384a2012401e80a8802f001c0fb8750802b1dbc003875106521a343a0802f000a123c3658003002a0944018828100b2014c1748033100209b42da84ef04ca0b3401182b303b600d400b81370482010c1d5854a806b10141d1837e8063001c3a8813102fa03c431385a3014900560038751015e0a043fe8058800f001c017800500f22044003802f000a01e4003802f000a01d4094801d113a26bc3584007800e13941164007805e00143b78031000e06dc01a825100be005413684f704e206d43d8809102ba0204036886301fe07c414940158ede00bc00280350062001c0db80150e0e1d0419e82b109de099402480950d5d016e04b822f09e612a2024c25102a606f4054401584a209bc00a803e806b001c0ba83ff08ce1d0419e80350e420efc19b865b0bf2172431a80a0806304c416e8007047a05d43b7868d0e820cf40178005091e00c42c881f503aa007c383805b0e821a34247817505ba08f4018859103f2018449485b504be07ca00fc48f02ea0b7411e80310b2207e403081f51252024c2da84670f5e09742c08283002216642cf819f033a169429c878b1176122400f81df0b12162c2a1852d00d20af402480bf01f604bc089811c80b709b427b811e80631e0409e400780061b2c3b7868d0e820cf40178005000e0a0402c89af04a20ba401e826d09de099416680bd00b617cc1df83c106f20fc41fc83310a1e132c38a809b035215c4018405b8b4a16c40cc825701e6029c1e681d700b502563be898d030627842d3841b066e11043c285c906f20aea003c0030ede04c40be82dd04ba0a242cc85a5015e1b2c16e8003000e24143574007805e00141288153012a001c351826c815f04c416e800304ba) (q (ReplayFast.packedGroup 3 0x5e4006826d01d62222006c02f000a000c004851f000e003c0768001046a002c0a585eb0d3500260018235003a1ac2001c003135e0002001c00700e604c400082350016213c357876f005e0014001813307be09b2001c235000e01cc0988001001617ac3834001800600740004003800e0004027800302620524003802f001a0012001c0070002013c098802f000a000c01c870704ba054c365801501961dba001c0070002013c1368003026200bc0028153011216642cf85a50b621e2c0048707003e05243b740098006001c000804f0262097c3a080170155000e0038001009e04c4017800502a61b2c00a876f1402) (ReplayFast.packedGroup 1 0x20ffc4d68003005e0014003800b09a6002428f807f01b1002e0038003001e03b400082350016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2267056 : (runProg 6 (evenMask 217) (s2267056,get4 s2267056 0) p2267056).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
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
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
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
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3900 := (m.pairC 2 1 19 0 (by decide))
  have Z3902 := (m.pairC 2 1 21 0 (by decide))
  have Z3904 := (m.pairC 2 1 25 0 (by decide))
  have Z3906 := (m.pairC 2 1 26 0 (by decide))
  have Z3907 := (m.pairC 2 0 28 0 (by decide))
  have Z3908 := (m.pairC 2 1 28 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3910 := (m.pairC 2 1 31 0 (by decide))
  have Z3914 := (m.pairC 2 1 32 1 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3934 := (m.pairC 2 1 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3943 := (m.pairC 11 0 26 0 (by decide))
  have Z3944 := (m.pairC 11 0 28 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3947 := (m.pairC 11 0 32 1 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3982 := (m.pairC 19 0 26 0 (by decide))
  have Z3983 := (m.pairC 19 0 28 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3986 := (m.pairC 19 0 32 1 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4047 := (m.pairC 26 0 59 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4062 := (m.pairC 28 0 59 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4098 := (m.pairC 32 1 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4100 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h10 h14 h28 h31 h42 h43 h44 h50 h51 h56 h58 h60 h63 h64 h92 h94 h106 h122
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u37 := Z1871
  have u101 := Z1872
  have u107 := (R u43 Z2170 43)
  have u114 := (R u50 Z2541 50)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u63 (R u57 (R u43 Z3011 43) 57) 63)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have u41 := (R u57 (R u43 (R u42 Z2067 42) 43) 57)
  have good : Claims4 f s2267056 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1115,(R u14 Z2344 14),Z3718⟩,⟨(R u7 Z335 7),Z1288,(R u101 Z2740 101),Z3918⟩,⟨(R u14 Z654 14),(R (R Z1630 u31 31) u64 64),(R (R Z3180 u58 58) u64 64),Z4040⟩,⟨(R u50 Z884 50),(R u101 Z1932 101),Z3512,(R u50 Z884 50)⟩⟩,⟨⟨(R u65 Z63 65),(R u71 Z1163 71),(R (R Z2434 u107 107) u127 127),Z3778⟩,⟨(R u65 Z415 65),(R (R Z1367 u31 31) u59 59),Z2806,Z3946⟩,⟨(R u71 Z736 71),(R u101 (R u65 Z1704 65) 101),Z3306,Z4066⟩,⟨(R Z940 u51 51),Z2022,Z3569,(R Z940 u51 51)⟩⟩,⟨⟨Z158,(R u56 Z1198 56),(R u57 (R u50 Z2493 50) 57),Z3854⟩,⟨(R u43 Z509 43),Z1501,(R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59),Z3987⟩,⟨(R u14 Z774 14),Z1824,Z3351,(R Z4097 u60 60)⟩,⟨(R Z996 u28 28),(R (R (R u42 (R (R Z2141 u10 10) u41 41) 42) u44 44) u58 58),Z3617,(R Z996 u28 28)⟩⟩,⟨⟨(R u14 Z264 14),(R u57 Z1244 57),Z2646,Z3885⟩,⟨Z581,(R u14 Z1519 14),(R (R Z3104 u92 92) u122 122),(R Z4014 u60 60)⟩,⟨(R u1 Z827 1),(R u101 Z1889 101),Z3434,Z4128⟩,⟨Z1050,(R u37 Z2278 37),Z3668,Z1050⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z1126 u94 94),Z2358,Z3724⟩,⟨(R u7 Z342 7),(R (R Z1313 u10 10) u58 58),(R u50 Z2760 50),(R Z3929 u51 51)⟩,⟨(R u14 (R Z673 u10 10) 14),Z1652,Z3186,Z4048⟩,⟨Z901,(R u101 Z1939 101),Z3521,Z901⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z1171 71),(R (R Z2458 u44 44) u64 64),Z3823⟩,⟨(R u65 Z428 65),(R Z1390 u92 92),(R (R Z2856 u120 120) u127 127),Z3950⟩,⟨(R u71 Z748 71),(R u50 (R u42 Z1726 42) 50),Z3318,Z4072⟩,⟨Z947,Z2029,Z3575,Z947⟩⟩,⟨⟨Z163,Z1210,(R u50 Z2560 50),Z3873⟩,⟨Z525,(R u14 Z1506 14),(R u121 Z2939 121),(R Z3994 u51 51)⟩,⟨Z778,(R Z1843 u44 44),Z3384,Z4103⟩,⟨Z1012,(R (R (R u43 (R Z2191 u41 41) 43) u44 44) u59 59),Z3644,Z1012⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u57 Z1251 57),(R u50 Z2663 50),Z3899⟩,⟨(R Z595 u92 92),Z1582,(R u57 Z3112 57),Z4019⟩,⟨(R u65 Z849 65),(R u101 Z1896 101),Z3452,Z4151⟩,⟨Z1058,(R u101 Z2310 101),Z3689,Z1058⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u7 Z1135 7),(R u43 Z2383 43),Z3758⟩,⟨(R u71 Z365 71),(R (R Z1338 u92 92) u122 122),(R u56 Z2768 56),Z3935⟩,⟨(R u7 Z707 7),(R Z1656 u94 94),(R (R Z3209 u94 94) u122 122),Z4053⟩,⟨(R Z912 u114 114),(R u37 (R u7 Z1971 7) 37),Z3530,(R Z912 u114 114)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1182,Z2478,Z3829⟩,⟨Z493,Z1447,(R u56 Z2869 56),Z3958⟩,⟨(R u14 Z761 14),(R u50 (R u42 Z1732 42) 50),Z3325,Z4079⟩,⟨Z961,Z2048,Z3589,Z961⟩⟩,⟨⟨Z183,Z1222,(R (R u50 Z2566 50) u58 58),Z3877⟩,⟨Z551,(R u14 Z1510 14),(R u121 Z3027 121),Z4000⟩,⟨Z802,Z1863,Z3394,(R Z4111 u60 60)⟩,⟨(R Z1020 u92 92),Z2266,Z3651,(R Z1020 u92 92)⟩⟩,⟨⟨(R u71 Z322 71),(R u121 Z1268 121),Z2683,Z3906⟩,⟨Z599,Z1591,(R u57 Z3124 57),Z4027⟩,⟨(R u50 Z868 50),(R u101 (R Z1904 u69 69) 101),Z3460,(R u50 Z868 50)⟩,⟨Z1077,Z2329,Z3696,Z1077⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1148 7),(R u63 Z2392 63),Z3763⟩,⟨Z386,(R (R (R Z1363 u28 28) u31 31) u59 59),(R u50 Z2772 50),Z3942⟩,⟨(R u7 Z720 7),(R u37 (R u1 Z1678 1) 37),(R (R u63 (R (R Z3234 u31 31) u59 59) 63) u64 64),(R Z4060 u51 51)⟩,⟨(R Z916 u114 114),(R u101 (R u71 Z1997 71) 101),Z3563,(R Z916 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1193,Z2485,Z3833⟩,⟨Z499,(R Z1495 u94 94),(R (R u56 Z2885 56) u64 64),Z3983⟩,⟨(R u14 Z770 14),(R Z1813 u107 107),Z3335,Z4089⟩,⟨(R Z992 u28 28),(R Z2061 u120 120),Z3613,(R Z992 u28 28)⟩⟩,⟨⟨Z188,(R Z1233 u120 120),Z2642,Z3881⟩,⟨(R (R Z571 u28 28) u44 44),(R u14 Z1514 14),(R Z3099 u122 122),Z4005⟩,⟨(R Z806 u78 78),Z1869,Z3425,(R Z4122 u51 51)⟩,⟨Z1028,(R (R Z2270 u106 106) u107 107),Z3656,Z1028⟩⟩,⟨⟨(R u71 Z331 71),(R u121 Z1276 121),(R u37 Z2710 37),Z3910⟩,⟨(R u14 Z609 14),Z1606,(R u121 Z3149 121),Z4034⟩,⟨(R u50 Z879 50),(R u37 Z1910 37),Z3505,(R u50 Z879 50)⟩,⟨Z1102,(R u42 (R u14 Z2336 14) 42),Z3712,Z1102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z1123 u94 94),(R u14 Z2345 14),Z3719⟩,⟨(R u7 Z338 7),(R (R Z1310 u28 28) u58 58),(R u101 Z2742 101),Z3920⟩,⟨(R u14 Z655 14),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R Z3181 u58 58) u64 64),Z4043⟩,⟨Z891,(R u101 Z1933 101),Z3514,Z891⟩⟩,⟨⟨(R u65 Z64 65),(R u71 Z1165 71),Z2435,Z3780⟩,⟨(R u65 Z418 65),Z1379,(R u63 (R u56 Z2808 56) 63),Z3947⟩,⟨(R u71 Z739 71),Z1712,Z3309,Z4067⟩,⟨(R Z943 u51 51),(R u56 Z2023 56),Z3570,(R Z943 u51 51)⟩⟩,⟨⟨Z159,Z1199,(R u57 (R u50 Z2497 50) 57),Z3861⟩,⟨(R u43 Z512 43),Z1502,(R u121 Z2935 121),Z3988⟩,⟨Z775,Z1825,Z3353,(R Z4098 u60 60)⟩,⟨Z999,(R (R u42 (R (R Z2142 u10 10) u41 41) 42) u58 58),Z3618,Z999⟩⟩,⟨⟨(R u14 Z267 14),(R u57 Z1245 57),Z2647,Z3886⟩,⟨Z583,(R u14 Z1520 14),Z3105,Z4015⟩,⟨(R u65 Z840 65),(R u101 Z1891 101),Z3436,Z4129⟩,⟨Z1051,(R u37 Z2291 37),Z3670,Z1051⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1127 u94 94),Z2369,Z3733⟩,⟨Z360,(R (R (R Z1314 u10 10) u28 28) u58 58),(R u56 (R u50 Z2764 50) 56),(R Z3930 u51 51)⟩,⟨(R u14 (R Z675 u10 10) 14),(R (R Z1653 u92 92) u94 94),(R Z3205 u122 122),Z4050⟩,⟨Z902,(R u101 Z1941 101),Z3524,Z902⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u71 Z1172 71),(R (R Z2460 u44 44) u64 64),Z3826⟩,⟨Z469,(R Z1391 u92 92),(R u56 Z2862 56),Z3953⟩,⟨(R u71 Z751 71),(R u42 Z1727 42),Z3319,(R Z4074 u51 51)⟩,⟨Z948,(R u56 Z2030 56),Z3577,Z948⟩⟩,⟨⟨Z164,Z1213,(R (R u50 Z2562 50) u58 58),Z3874⟩,⟨(R Z541 u107 107),Z1507,(R u121 Z2941 121),(R Z3996 u60 60)⟩,⟨Z790,(R Z1844 u44 44),Z3385,Z4104⟩,⟨Z1015,(R (R (R u43 (R Z2193 u41 41) 43) u44 44) u59 59),Z3645,Z1015⟩⟩,⟨⟨(R u71 Z319 71),(R u57 Z1253 57),(R u56 Z2666 56),Z3900⟩,⟨(R Z596 u92 92),Z1584,(R u63 (R u57 Z3116 57) 63),Z4021⟩,⟨Z859,(R u101 Z1898 101),Z3454,(R (R Z4159 u51 51) u60 60)⟩,⟨(R Z1072 u69 69),(R u101 Z2311 101),Z3690,(R Z1072 u69 69)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1139 7),(R u63 Z2385 63),Z3759⟩,⟨(R u71 Z366 71),(R (R Z1339 u94 94) u122 122),(R u56 Z2769 56),Z3936⟩,⟨(R u7 Z710 7),(R (R Z1658 u92 92) u94 94),(R (R Z3210 u94 94) u122 122),Z4054⟩,⟨(R Z913 u114 114),(R u37 (R u7 Z1973 7) 37),Z3531,(R Z913 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1183,Z2482,Z3830⟩,⟨Z494,(R Z1469 u31 31),(R (R u56 Z2880 56) u64 64),Z3980⟩,⟨Z764,(R (R Z1763 u106 106) u114 114),Z3327,Z4080⟩,⟨Z964,Z2052,Z3591,Z964⟩⟩,⟨⟨Z184,Z1225,(R (R u50 Z2567 50) u58 58),Z3878⟩,⟨(R (R Z568 u10 10) u44 44),Z1511,(R u121 Z3029 121),Z4001⟩,⟨Z803,Z1866,Z3399,Z4112⟩,⟨(R Z1021 u92 92),Z2267,Z3652,(R Z1021 u92 92)⟩⟩,⟨⟨(R u71 Z327 71),(R u121 Z1270 121),Z2693,Z3907⟩,⟨(R u14 Z602 14),(R Z1603 u127 127),(R u121 Z3136 121),(R Z4029 u51 51)⟩,⟨Z875,Z1905,Z3463,Z875⟩,⟨Z1082,(R u42 Z2330 42),Z3707,Z1082⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z1151 u31 31),(R u63 (R u43 Z2394 43) 63),Z3764⟩,⟨Z387,(R (R (R Z1364 u28 28) u31 31) u59 59),Z2788,Z3943⟩,⟨(R u7 Z723 7),(R u101 (R u65 Z1692 65) 101),(R (R u63 (R (R Z3236 u31 31) u59 59) 63) u64 64),(R Z4062 u60 60)⟩,⟨Z917,(R u101 (R u71 Z1999 71) 101),Z3564,Z917⟩⟩,⟨⟨Z141,Z1194,Z2486,Z3835⟩,⟨(R u43 Z500 43),(R Z1496 u94 94),(R u57 Z2923 57),Z3984⟩,⟨(R u14 Z771 14),(R Z1817 u107 107),Z3337,Z4090⟩,⟨Z993,(R (R Z2112 u106 106) u107 107),Z3614,Z993⟩⟩,⟨⟨Z190,Z1235,Z2643,Z3882⟩,⟨(R (R (R Z572 u10 10) u28 28) u44 44),(R u14 Z1516 14),(R (R Z3100 u92 92) u122 122),Z4007⟩,⟨Z811,Z1870,Z3427,(R Z4123 u51 51)⟩,⟨Z1032,(R (R Z2271 u106 106) u107 107),Z3661,Z1032⟩⟩,⟨⟨(R u71 Z332 71),(R u121 Z1277 121),(R u37 Z2716 37),Z3914⟩,⟨Z612,(R (R Z1627 u28 28) u31 31),(R u121 Z3150 121),Z4035⟩,⟨(R u50 Z880 50),(R u37 Z1912 37),Z3508,(R u50 Z880 50)⟩,⟨Z1103,(R u42 Z2340 42),Z3713,Z1103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z1124 u94 94),(R u42 (R u14 Z2347 14) 42),Z3721⟩,⟨(R u7 Z339 7),(R (R (R Z1311 u10 10) u28 28) u58 58),Z2753,Z3925⟩,⟨(R u14 Z656 14),(R (R Z1632 u28 28) u64 64),(R Z3183 u58 58),(R Z4045 u51 51)⟩,⟨Z892,(R u101 Z1934 101),Z3515,Z892⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z1167 71),Z2437,Z3782⟩,⟨(R u65 Z422 65),(R Z1388 u92 92),(R u56 Z2810 56),Z3948⟩,⟨(R u71 Z742 71),(R u42 Z1723 42),(R (R Z3314 u120 120) u127 127),Z4068⟩,⟨Z944,(R u56 Z2025 56),Z3572,Z944⟩⟩,⟨⟨Z160,(R u56 Z1200 56),(R u121 Z2525 121),Z3866⟩,⟨Z514,(R u14 Z1503 14),(R u121 Z2936 121),Z3989⟩,⟨Z776,(R Z1839 u44 44),Z3359,Z4099⟩,⟨Z1000,(R (R (R u42 (R Z2143 u10 10) 42) u44 44) u58 58),Z3619,Z1000⟩⟩,⟨⟨Z289,(R u57 Z1248 57),(R u56 (R u50 Z2659 50) 56),Z3895⟩,⟨Z585,Z1580,(R u63 (R u57 Z3106 57) 63),Z4017⟩,⟨(R u65 Z843 65),(R u101 Z1892 101),Z3437,(R Z4148 u51 51)⟩,⟨Z1053,(R Z2299 u41 41),Z3674,Z1053⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1128 u94 94),(R (R Z2377 u78 78) u106 106),Z3739⟩,⟨(R u71 Z361 71),(R (R (R Z1336 u92 92) u94 94) u122 122),(R u56 (R u50 Z2765 50) 56),(R Z3933 u60 60)⟩,⟨(R u14 (R Z678 u10 10) 14),(R (R Z1654 u92 92) u94 94),(R (R Z3206 u94 94) u122 122),Z4051⟩,⟨Z904,Z1958,Z3525,Z904⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u71 Z1174 71),(R (R Z2461 u44 44) u64 64),Z3827⟩,⟨Z480,(R Z1392 u92 92),(R u56 Z2863 56),(R Z3955 u51 51)⟩,⟨Z758,(R u50 (R u42 Z1729 42) 50),Z3321,(R Z4076 u60 60)⟩,⟨Z952,(R u56 Z2031 56),Z3578,Z952⟩⟩,⟨⟨Z179,Z1219,(R (R u50 Z2563 50) u58 58),Z3875⟩,⟨(R Z545 u107 107),(R u14 Z1508 14),(R u121 Z2943 121),Z3997⟩,⟨Z794,Z1852,Z3388,Z4107⟩,⟨(R Z1017 u92 92),(R (R (R u43 (R Z2194 u41 41) 43) u44 44) u59 59),Z3647,(R Z1017 u92 92)⟩⟩,⟨⟨(R u71 Z320 71),(R u57 Z1254 57),Z2681,Z3902⟩,⟨(R Z597 u92 92),Z1585,(R u63 (R u57 Z3117 57) 63),Z4022⟩,⟨Z864,(R u101 Z1899 101),Z3456,(R Z4160 u51 51)⟩,⟨(R Z1075 u69 69),(R u101 Z2320 101),Z3691,(R Z1075 u69 69)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1141 7),(R u63 (R u43 Z2388 43) 63),Z3760⟩,⟨(R u71 Z368 71),(R (R (R Z1340 u92 92) u94 94) u122 122),(R u50 Z2770 50),Z3940⟩,⟨(R u7 Z714 7),(R u37 (R u1 Z1666 1) 37),(R (R u63 (R Z3232 u59 59) 63) u64 64),Z4055⟩,⟨(R Z914 u114 114),(R u37 (R u7 Z1974 7) 37),Z3534,(R Z914 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1187,Z2483,Z3831⟩,⟨Z496,(R Z1470 u31 31),(R (R u56 Z2881 56) u64 64),Z3981⟩,⟨Z768,Z1765,Z3328,Z4082⟩,⟨Z966,Z2055,Z3593,Z966⟩⟩,⟨⟨Z186,(R Z1231 u120 120),Z2624,Z3879⟩,⟨(R (R (R Z569 u10 10) u28 28) u44 44),(R u14 Z1512 14),(R u121 Z3040 121),Z4002⟩,⟨Z804,Z1867,Z3401,Z4118⟩,⟨Z1023,Z2268,Z3653,Z1023⟩⟩,⟨⟨(R u71 Z328 71),(R u121 Z1271 121),(R (R Z2696 u114 114) u120 120),Z3908⟩,⟨(R u14 Z605 14),(R Z1604 u127 127),(R u121 Z3137 121),(R Z4031 u60 60)⟩,⟨(R u50 Z877 50),(R u37 Z1907 37),Z3500,(R u50 Z877 50)⟩,⟨Z1098,(R u14 Z2333 14),Z3708,Z1098⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u71 Z1158 71),(R u63 (R u43 Z2401 43) 63),Z3775⟩,⟨(R u1 Z398 1),(R (R Z1365 u28 28) u59 59),Z2799,Z3944⟩,⟨(R Z728 u31 31),(R u101 (R u65 Z1698 65) 101),Z3302,Z4063⟩,⟨Z919,(R u101 (R u71 Z2000 71) 101),Z3566,Z919⟩⟩,⟨⟨Z155,(R u56 Z1195 56),Z2487,Z3837⟩,⟨(R u43 Z503 43),(R Z1497 u94 94),(R u57 Z2925 57),Z3985⟩,⟨(R u14 Z772 14),Z1818,Z3339,(R Z4093 u51 51)⟩,⟨(R Z994 u28 28),(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),Z3615,(R Z994 u28 28)⟩⟩,⟨⟨Z247,(R u57 Z1239 57),Z2644,Z3883⟩,⟨Z576,(R u14 Z1517 14),(R (R Z3101 u92 92) u122 122),Z4010⟩,⟨(R u1 Z814 1),(R u37 Z1876 37),Z3432,(R Z4126 u60 60)⟩,⟨(R Z1046 u5 5),(R (R Z2272 u106 106) u107 107),Z3663,(R Z1046 u5 5)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R u121 Z1279 121),(R u101 Z2729 101),Z3915⟩,⟨Z644,(R (R (R Z1628 u28 28) u31 31) u64 64),Z3158,Z4037⟩,⟨(R u50 Z882 50),(R u37 Z1913 37),Z3509,(R u50 Z882 50)⟩,⟨Z1106,(R u42 Z2341 42),Z3715,Z1106⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1125,(R u42 (R u14 Z2348 14) 42),Z3722⟩,⟨(R u7 Z341 7),(R (R (R Z1312 u10 10) u28 28) u58 58),(R u56 (R u50 Z2754 50) 56),Z3926⟩,⟨(R u14 Z668 14),Z1641,(R (R Z3184 u58 58) u64 64),(R Z4047 u60 60)⟩,⟨Z895,(R u101 Z1937 101),Z3519,Z895⟩⟩,⟨⟨(R u65 Z67 65),(R u71 Z1169 71),(R (R Z2456 u44 44) u64 64),Z3783⟩,⟨(R u65 Z424 65),(R Z1389 u92 92),(R u63 (R u56 Z2815 56) 63),Z3949⟩,⟨(R u71 Z745 71),(R u50 Z1724 50),(R (R Z3315 u120 120) u127 127),Z4069⟩,⟨Z945,(R u56 Z2028 56),Z3574,Z945⟩⟩,⟨⟨Z161,(R u56 Z1202 56),(R u121 Z2529 121),Z3868⟩,⟨Z522,Z1505,(R u121 Z2938 121),Z3992⟩,⟨Z777,(R Z1842 u44 44),Z3382,Z4100⟩,⟨Z1009,(R u43 Z2188 43),Z3620,Z1009⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),(R u57 Z1250 57),(R u56 (R u50 Z2660 50) 56),Z3896⟩,⟨(R Z593 u92 92),Z1581,(R u57 Z3111 57),Z4018⟩,⟨(R u65 Z847 65),(R u101 Z1895 101),Z3439,(R Z4150 u60 60)⟩,⟨Z1054,(R u101 Z2304 101),Z3677,Z1054⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1129,Z2382,Z3756⟩,⟨(R u71 Z363 71),(R (R (R Z1337 u92 92) u94 94) u122 122),(R u56 (R u50 Z2766 50) 56),(R Z3934 u60 60)⟩,⟨Z705,(R (R Z1655 u92 92) u94 94),(R (R Z3207 u94 94) u122 122),Z4052⟩,⟨Z907,(R u37 (R u7 Z1962 7) 37),Z3528,Z907⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u71 Z1175 71),Z2474,Z3828⟩,⟨(R (R Z488 u78 78) u106 106),Z1393,(R u56 Z2866 56),(R Z3957 u60 60)⟩,⟨(R u14 Z759 14),(R u50 Z1731 50),Z3322,Z4077⟩,⟨Z958,Z2033,Z3579,Z958⟩⟩,⟨⟨Z181,Z1220,(R (R u50 Z2565 50) u58 58),Z3876⟩,⟨Z546,Z1509,(R (R u121 Z2945 121) u122 122),Z3999⟩,⟨Z801,Z1853,Z3390,(R Z4109 u51 51)⟩,⟨(R Z1018 u92 92),(R (R (R u43 Z2195 43) u44 44) u59 59),Z3649,(R Z1018 u92 92)⟩⟩,⟨⟨(R u71 Z321 71),(R u121 Z1265 121),Z2682,Z3904⟩,⟨(R Z598 u92 92),Z1590,(R u63 (R u57 Z3118 57) 63),Z4024⟩,⟨Z865,(R u101 Z1901 101),Z3458,(R Z4165 u60 60)⟩,⟨Z1076,Z2325,Z3694,Z1076⟩⟩⟩,⟨⟨⟨Z35,(R u7 Z1145 7),(R u43 Z2389 43),Z3762⟩,⟨(R u71 Z370 71),Z1341,(R u50 Z2771 50),Z3941⟩,⟨(R u7 Z716 7),(R u37 (R u1 Z1672 1) 37),(R (R u63 (R (R Z3233 u31 31) u59 59) 63) u64 64),Z4058⟩,⟨(R Z915 u114 114),(R u101 (R u71 Z1988 71) 101),Z3540,(R Z915 u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R u56 Z1191 56),Z2484,Z3832⟩,⟨(R u43 Z497 43),(R Z1494 u94 94),(R (R u56 Z2884 56) u64 64),Z3982⟩,⟨(R u14 Z769 14),(R Z1788 u51 51),Z3333,Z4084⟩,⟨Z970,(R Z2058 u120 120),Z3596,Z970⟩⟩,⟨⟨Z187,(R Z1232 u120 120),Z2641,Z3880⟩,⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z1513,Z3095,Z4004⟩,⟨(R Z805 u78 78),Z1868,Z3408,Z4119⟩,⟨Z1025,Z2269,Z3654,Z1025⟩⟩,⟨⟨(R u71 Z330 71),(R u121 Z1274 121),(R (R Z2699 u114 114) u120 120),Z3909⟩,⟨(R u14 Z606 14),(R Z1605 u127 127),(R u121 Z3138 121),Z4032⟩,⟨Z878,(R u37 Z1909 37),Z3501,Z878⟩,⟨Z1100,(R u42 Z2335 42),Z3710,Z1100⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u71 Z1161 71),(R (R Z2433 u107 107) u127 127),Z3776⟩,⟨(R (R Z410 u10 10) u41 41),(R (R (R Z1366 u28 28) u31 31) u59 59),(R (R Z2802 u114 114) u120 120),Z3945⟩,⟨(R u71 Z733 71),(R u101 (R u65 Z1703 65) 101),Z3303,Z4065⟩,⟨Z922,Z2011,Z3568,Z922⟩⟩,⟨⟨Z157,(R u56 Z1197 56),Z2488,Z3841⟩,⟨Z505,(R Z1498 u94 94),(R u57 Z2927 57),Z3986⟩,⟨(R u14 Z773 14),Z1819,Z3341,(R Z4094 u51 51)⟩,⟨(R Z995 u28 28),(R (R (R u42 (R (R Z2140 u10 10) u41 41) 42) u44 44) u58 58),Z3616,(R Z995 u28 28)⟩⟩,⟨⟨(R u14 Z261 14),(R u57 Z1242 57),Z2645,Z3884⟩,⟨Z579,Z1518,(R (R Z3102 u92 92) u122 122),(R Z4012 u51 51)⟩,⟨(R u1 Z823 1),(R u37 (R Z1888 u5 5) 37),Z3433,(R Z4127 u60 60)⟩,⟨(R Z1049 u5 5),Z2276,Z3665,(R Z1049 u5 5)⟩⟩,⟨⟨Z334,(R u121 Z1280 121),(R u101 Z2736 101),Z3916⟩,⟨(R (R Z647 u69 69) u78 78),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z3179 u58 58) u64 64),Z4038⟩,⟨(R u50 Z883 50),Z1931,Z3510,(R u50 Z883 50)⟩,⟨Z1109,(R u42 (R u14 Z2342 14) 42),Z3716,Z1109⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2267056 ok2267056)
