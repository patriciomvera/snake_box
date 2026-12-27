import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2480439 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12080701492) (lf 286725) (lf 286725)) (lf 55528357404707) (lf 1630279) (lf 495453140528414790)) (node (node (lf 253969) (lf 12080070708) (lf 253969) (lf 253969)) (lf 59926403964965) (lf 8707854109071898083468) (lf 139104396091565)) (node (node (lf 98966248267908) (lf 15435874371) (lf 98966248267908) (lf 98966248267908)) (lf 3959840803) (lf 9076770979996205891734) (lf 16577781943)) (node (lf 4228128799) (lf 69823350956063) (lf 140202699579551) (lf 3227913))) (node (node (node (lf 4630585349) (lf 14362001415) (lf 4630585349) (lf 4630585349)) (lf 12148056197) (lf 468418346611163144) (lf 57731273498697)) (node (node (lf 1140957193) (lf 12214362166) (lf 1140957193) (lf 1140957193)) (lf 3288719403) (lf 12396644407632502259728) (lf 140203907735787)) (node (node (lf 100615985488019) (lf 139651399532616) (lf 100615985488019) (lf 100615985488019)) (lf 99517816152213) (lf 4501428942933745877018) (lf 17114816747)) (node (lf 14966579351) (lf 864796144030826654) (lf 123710025179297) (lf 3260709))) (node (node (node (lf 1105927) (lf 100065759117336) (lf 1105927) (lf 1105927)) (lf 15503581351) (lf 876623) (lf 7315742819)) (node (node (lf 1543675923) (lf 647226) (lf 1543675923) (lf 1543675923)) (lf 16040452263) (lf 712787) (lf 132507192074417)) (node (node (lf 88520954929289) (lf 126458199326806) (lf 88520954929289) (lf 88520954929289)) (lf 105015642841255) (lf 6510321741) (lf 2089087)) (node (lf 53328528744465) (lf 106115557105825) (lf 6913024035) (lf 3260743))) (node (node (node (lf 110511187370117) (lf 100067101294636) (lf 110511187370117) (lf 110511187370117)) (lf 127555161342088) (lf 6241787981) (lf 59930565189677)) (node (node (lf 3556941843) (lf 125357211287616) (lf 3556941843) (lf 3556941843)) (lf 106114751766673) (lf 50583038361620) (lf 67076786634802)) (node (node (lf 6107389979) (lf 16913399932) (lf 6107389979) (lf 6107389979)) (lf 106115557138605) (lf 69825498701911) (lf 1148555360443547838)) (node (lf 2885984291) (lf 5167980613) (lf 486445941139456036) (lf 3195235)))) (node (node (node (node (lf 1106053) (lf 1105978) (lf 1106053) (lf 1106053)) (lf 55528357404677) (lf 98531217821735768159698950) (lf 128108608413863)) (node (node (lf 647215) (lf 109963242962996) (lf 647215) (lf 647215)) (lf 103915728511147) (lf 778319) (lf 139104127393965)) (node (node (lf 47832447000599) (lf 16912449603) (lf 47832447000599) (lf 47832447000599)) (lf 12148170899) (lf 123709622509721) (lf 8523849851)) (node (lf 6375596059) (lf 69823216705583) (lf 1843297) (lf 3211535))) (node (node (node (lf 2508919334607006007301) (lf 15301640199) (lf 2508919334607006007301) (lf 2508919334607006007301)) (lf 125906229502117) (lf 128107668906183) (lf 128108608659657)) (node (node (lf 5435957257) (lf 13893025846) (lf 5435957257) (lf 5435957257)) (lf 7449468971) (lf 132506252353741) (lf 140203907735727)) (node (node (lf 6715326495144419672198) (lf 15301640271) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 99517749035156) (lf 14832853147) (lf 8389607532)) (node (lf 2214846489) (lf 1144019320927797406) (lf 123709890896033) (lf 3309863))) (node (node (node (lf 581639) (lf 13087473688) (lf 581639) (lf 581639)) (lf 8486322024707295297670) (lf 1695949) (lf 7449960491)) (node (node (lf 1812127763) (lf 15301640250) (lf 1812127763) (lf 1812127763)) (lf 35737416622125) (lf 5839151123) (lf 1085498367919587536)) (node (node (lf 119307817394325) (lf 125359358771296) (lf 119307817394325) (lf 119307817394325)) (lf 135802505322663) (lf 8389369933) (lf 69827176546398)) (node (lf 106113677910169) (lf 106115624206496) (lf 15369789603) (lf 3244363))) (node (node (node (lf 13490069641) (lf 13087637548) (lf 13490069641) (lf 13490069641)) (lf 58827026571307) (lf 7315497029) (lf 59930162339885)) (node (node (lf 29138736029701) (lf 139650862661696) (lf 29138736029701) (lf 29138736029701)) (lf 16174817457) (lf 51682885648406) (lf 2023603)) (node (lf 14631026843) (lf 105565801316524) (lf 69825364418591) (lf 3162371)) (node (lf 3615787041520735256611) (lf 55530236715013) (lf 130307766132901) (lf 3260783)))) (node (node (node (node (lf 1204359) (lf 1105987) (lf 1204359) (lf 1204359)) (lf 11611185315) (lf 8486466157489704943750) (lf 9076870068535266394310)) (node (node (lf 1433745) (lf 123157382692916) (lf 1433745) (lf 1433745)) (lf 130304812884133) (lf 1827023) (lf 1957999)) (node (node (lf 84023517438318590189256710) (lf 13422420040) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1482805) (lf 123159866687640) (lf 8523833451)) (node (lf 10805829787) (lf 96114251522628260181950494) (lf 436900847076114464) (lf 3326223))) (node (node (node (lf 13221568645) (lf 1966087) (lf 13221568645) (lf 13221568645)) (lf 30239724199971) (lf 8560262142083443769540) (lf 15638257865)) (node (node (lf 10805715081) (lf 126456051843126) (lf 10805715081) (lf 10805715081)) (lf 11879702699) (lf 123709085524113) (lf 9372026984762366017742)) (node (node (lf 144128933447761928) (lf 1966159) (lf 144128933447761928) (lf 144128933447761928)) (lf 34638307680279) (lf 9224371956933029675162) (lf 139105067180221)) (node (lf 53330676293663) (lf 4362584112) (lf 1013431976714698912) (lf 3178801))) (node (node (node (lf 1630343) (lf 117657945423896) (lf 1630343) (lf 1630343)) (lf 11879637129) (lf 1794255) (lf 16846266603)) (node (node (lf 12013707411) (lf 17046683706) (lf 12013707411) (lf 12013707411)) (lf 106114751783085) (lf 981902380672499858) (lf 1085498367650955440)) (node (node (lf 7969714099905612644488) (lf 139653010145376) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1107986125593821334) (lf 139103322218715) (lf 572024230268092478)) (node (lf 123705863905425) (lf 581699) (lf 8634112179769926238370) (lf 3178833))) (node (node (node (lf 3020005381) (lf 117659287601196) (lf 3020005381) (lf 3020005381)) (lf 95669055742114) (lf 14832771277) (lf 139104396091627)) (node (node (lf 172037) (lf 1597519) (lf 172037) (lf 172037)) (lf 1466419) (lf 122609976631495) (lf 1859795)) (node (lf 6241394709) (lf 35738356244535) (lf 123710025195735) (lf 3252619)) (node (lf 15235063971) (lf 125907840344261) (lf 1044961022799544484) (lf 3252619)))) (node (node (node (node (lf 1597603) (lf 647175) (lf 1597603) (lf 1597603)) (lf 125906229436579) (lf 57729259986953) (lf 9076870068535266164902)) (node (node (lf 1695903) (lf 138550545711156) (lf 1695903) (lf 1695903)) (lf 8707655931444491223180) (lf 53331750395921) (lf 69826438291503)) (node (node (lf 118207768879251) (lf 125357748158536) (lf 118207768879251) (lf 118207768879251)) (lf 29140413874196) (lf 6376104027) (lf 8255135803)) (node (lf 10671579287) (lf 140200686117039) (lf 123710025212121) (lf 3244315))) (node (node (node (lf 11074183301) (lf 17046683655) (lf 11074183301) (lf 11074183301)) (lf 10847144907794593103878) (lf 8560262142083443769480) (lf 16175145161)) (node (node (lf 14027071633) (lf 12885426234) (lf 14027071633) (lf 14027071633)) (lf 11745452199) (lf 8265082710607389065360) (lf 132507192107241)) (node (node (lf 17593863929864) (lf 17046683727) (lf 17593863929864) (lf 17593863929864)) (lf 34088551858198) (lf 6510321755) (lf 139105000063164)) (node (lf 4362346513) (lf 4362469408) (lf 6913040483) (lf 3350935))) (node (node (node (lf 9739988966106397196292) (lf 16107372568) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 96768164659336) (lf 1925339) (lf 16846250155)) (node (node (lf 1220629) (lf 12885549120) (lf 1220629) (lf 1220629)) (lf 132504104607919) (lf 6241689621) (lf 1007667)) (node (node (lf 972865490711117960) (lf 139653278580836) (lf 972865490711117960) (lf 972865490711117960)) (lf 549473243359494186) (lf 1826911) (lf 140204310388927)) (node (lf 1008894837821472912) (lf 1630403) (lf 59930162520101) (lf 3244383))) (node (node (node (lf 112711552868493) (lf 16107536428) (lf 112711552868493) (lf 112711552868493)) (lf 128654538793122) (lf 13758931085) (lf 139104396091621)) (node (node (lf 99516071190661) (lf 15033172035) (lf 99516071190661) (lf 99516071190661)) (lf 3557187603) (lf 135804116066455) (lf 17114783975)) (node (lf 50579682525196) (lf 35738356211759) (lf 123710025162911) (lf 3326211)) (node (lf 12013887651) (lf 1026932878649893058) (lf 57731273482279) (lf 10201653272))))) (node (node (node (node (node (lf 286727) (lf 12214255623) (lf 286727) (lf 286727)) (lf 55528894275619) (lf 56630687899719) (lf 495453140528414758)) (node (node (lf 647185) (lf 105565196386356) (lf 647185) (lf 647185)) (lf 26941055082509) (lf 1695823) (lf 132507057627309)) (node (node (lf 1237015) (lf 15436636262) (lf 1237015) (lf 1237015)) (lf 3959840787) (lf 9076798002144061472918) (lf 16577650871)) (node (lf 6375612447) (lf 34638576148527) (lf 8265145767599913156766) (lf 3326217))) (node (node (node (lf 2483200005) (lf 14362402902) (lf 2483200005) (lf 2483200005)) (lf 15369412773) (lf 468418346611146760) (lf 7047274569)) (node (node (lf 3288473613) (lf 13087719478) (lf 3288473613) (lf 3288473613)) (lf 3288719399) (lf 123709085556937) (lf 132507192090799)) (node (node (lf 118208171532435) (lf 14362001487) (lf 118208171532435) (lf 118208171532435)) (lf 103915996881045) (lf 14967087323) (lf 17114816731)) (node (lf 14966841503) (lf 1144019871287656622) (lf 123710025113761) (lf 3309861))) (node (node (node (lf 73735) (lf 10201022488) (lf 73735) (lf 73735)) (lf 15503646887) (lf 876611) (lf 7315742763)) (node (node (lf 1812111379) (lf 1695802) (lf 1812111379) (lf 1812111379)) (lf 16040583343) (lf 745555) (lf 132507191877809)) (node (node (lf 119307817394327) (lf 16107880534) (lf 119307817394327) (lf 119307817394327)) (lf 105015642841239) (lf 8389402717) (lf 69827243663455)) (node (lf 53330676293657) (lf 106115624304816) (lf 106993846205060452603936802) (lf 3342663))) (node (node (node (lf 13490004101) (lf 11543199788) (lf 13490004101) (lf 13490004101)) (lf 127555161325704) (lf 7315529805) (lf 68726792478765)) (node (node (lf 1677893637) (lf 126456722931776) (lf 1677893637) (lf 1677893637)) (lf 132504104607917) (lf 6174572564) (lf 2056439)) (node (node (lf 10404369013426501148690) (lf 17047617662) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 139101174472885) (lf 53332690001951) (lf 1148555359906676926)) (node (lf 2886000675) (lf 55530505183301) (lf 468429893160960036) (lf 3309933)))) (node (node (node (node (lf 1204357) (lf 12885426183) (lf 1204357) (lf 1204357)) (lf 55528894275589) (lf 127008023060679) (lf 131407143526567)) (node (node (lf 9961593105864873607174) (lf 12080242740) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 103915728511141) (lf 909391) (lf 8855504637150434525356)) (node (node (lf 47832446984211) (lf 16913031292) (lf 47832446984211) (lf 47832446984211)) (lf 12282388643) (lf 119311441666201) (lf 8389615723)) (node (lf 4228112407) (lf 69823216705567) (lf 53332690051105) (lf 3244303))) (node (node (node (lf 9463472261) (lf 15301927012) (lf 9463472261) (lf 9463472261)) (lf 125906229436549) (lf 119311039013061) (lf 15638257893)) (node (node (lf 3288604689) (lf 117659958689846) (lf 3288604689) (lf 3288604689)) (lf 4228243495) (lf 123709085556881) (lf 140203773485287)) (node (node (lf 7895918115861830975622) (lf 15302516836) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 846776247694688404) (lf 14967070931) (lf 8389607516)) (node (lf 4362346527) (lf 1581121) (lf 123709622460577) (lf 3326247))) (node (node (node (lf 1122439) (lf 109961363914776) (lf 1122439) (lf 1122439)) (lf 11879637157) (lf 1679555) (lf 4501501009324950700074)) (node (node (lf 5570256915) (lf 15435874362) (lf 5570256915) (lf 5570256915)) (lf 35737416605713) (lf 14698602707) (lf 1085498367919587504)) (node (node (lf 119307280490633) (lf 126458870415456) (lf 119307280490633) (lf 119307280490633)) (lf 855784546461073558) (lf 761933) (lf 69827176546366)) (node (lf 123705863954585) (lf 106115489988768) (lf 15772475619) (lf 3260747))) (node (node (node (lf 13490135177) (lf 109962706092076) (lf 13490135177) (lf 13490135177)) (lf 32438613270563) (lf 7315628109) (lf 68726792233005)) (node (node (lf 1677893637) (lf 13422362691) (lf 1677893637) (lf 1677893637)) (lf 16174686353) (lf 47834259308566) (lf 2056419)) (node (lf 2214813717) (lf 138551351550124) (lf 105784551419033653416149022) (lf 3187075)) (node (lf 11208532131) (lf 6778626117) (lf 130307497435301) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 1597575) (lf 1335431) (lf 1335431)) (lf 12148056227) (lf 1646665) (lf 9076870068535266394278)) (node (node (lf 1302663) (lf 125356405981236) (lf 1302663) (lf 1302663)) (lf 130304812884109) (lf 1958095) (lf 69826438324327)) (node (node (lf 84023517546408279781031942) (lf 13893173320) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 29140480991253) (lf 119311374549144) (lf 8523833435)) (node (lf 10805829783) (lf 106115691372719) (lf 53332622934048) (lf 3211543))) (node (node (node (lf 10000375941) (lf 1966215) (lf 10000375941) (lf 10000375941)) (lf 56628540137507) (lf 7969930299079227113608) (lf 132506789388489)) (node (node (lf 11879456905) (lf 16107618358) (lf 11879456905) (lf 11879456905)) (lf 11879702695) (lf 132505178546321) (lf 8855513644349823500462)) (node (node (lf 17593863946260) (lf 1966287) (lf 17593863946260) (lf 17593863946260)) (lf 30239992635415) (lf 1810525) (lf 139105067049149)) (node (lf 2214797329) (lf 4362584096) (lf 1013431976446263456) (lf 3244337))) (node (node (node (lf 1122313) (lf 123155503644696) (lf 1122313) (lf 1122313)) (lf 15637815463) (lf 1925327) (lf 15906726059)) (node (node (lf 14161191059) (lf 12885450816) (lf 14161191059) (lf 14161191059)) (lf 132503030849709) (lf 6241804357) (lf 1085497268139327664)) (node (node (lf 972865490711134356) (lf 126459138850916) (lf 972865490711134356) (lf 972865490711134356)) (lf 1107989974220062870) (lf 139103322218701) (lf 140204578824383)) (node (lf 123708011454617) (lf 680003) (lf 1876069) (lf 3342673))) (node (node (node (lf 9887797121270329483268) (lf 123156845821996) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 1053937981860438178) (lf 15906513101) (lf 132507057873069)) (node (node (lf 434197) (lf 1695939) (lf 434197) (lf 434197)) (lf 3691421747) (lf 122609976631447) (lf 1859763)) (node (lf 17593931038732) (lf 35738356244527) (lf 140202833862875) (lf 3260675)) (node (lf 11476983971) (lf 112713432342661) (lf 1062975421309026468) (lf 3187075)))) (node (node (node (node (lf 873787397950718084) (lf 1695751) (lf 873787397950718084) (lf 873787397950718084)) (lf 12148121765) (lf 44535120437257) (lf 9076870067985174806694)) (node (node (lf 1695919) (lf 139650057355316) (lf 1695919) (lf 1695919)) (lf 8707709976289488486540) (lf 53331750363153) (lf 13503516619794991923246)) (node (node (lf 100615985504407) (lf 126457259802696) (lf 100615985504407) (lf 100615985504407)) (lf 29140413874196) (lf 6241869907) (lf 17114833147)) (node (lf 12819095707) (lf 140200686117023) (lf 123710025212113) (lf 3277083))) (node (node (node (lf 13221666949) (lf 17046757502) (lf 13221666949) (lf 13221666949)) (lf 12282290339) (lf 8560262142083443753096) (lf 1080992019110461640)) (node (node (lf 14027202705) (lf 548922) (lf 14027202705) (lf 14027202705)) (lf 12819226795) (lf 8855378520966094717072) (lf 132507192107217)) (node (node (lf 88520954929301) (lf 17047347326) (lf 88520954929301) (lf 88520954929301)) (lf 30239925518358) (lf 8389369947) (lf 139104999932092)) (node (lf 6509830161) (lf 106115691421873) (lf 7181475939) (lf 3178821))) (node (node (node (lf 9740205138888510980100) (lf 138548666662936) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 127555161342116) (lf 1053962173398220994) (lf 9224444023324234498218)) (node (node (lf 1677893651) (lf 13893107776) (lf 1677893651) (lf 1677893651)) (lf 12953460909) (lf 6174687300) (lf 811091)) (node (node (lf 1269787) (lf 16108011622) (lf 1269787) (lf 1269787)) (lf 549473243359494170) (lf 53332690034775) (lf 140203773386943)) (node (lf 1008911880453079184) (lf 1728707) (lf 55531981545509) (lf 3277151))) (node (node (node (lf 94567664820356) (lf 138550008840236) (lf 94567664820356) (lf 94567664820356)) (lf 1417261) (lf 15906611405) (lf 132507057823949)) (node (node (lf 83572884127876) (lf 15033983072) (lf 83572884127876) (lf 83572884127876)) (lf 3959873587) (lf 9076798002144061571270) (lf 17114783959)) (node (lf 1302559) (lf 35738356211743) (lf 140202833862815) (lf 3350935)) (node (lf 8338730055520019054755) (lf 918844288368394372) (lf 61029808365639) (lf 11543085063))))) (node (node (node (node (node (lf 286739) (lf 12214919222) (lf 286739) (lf 286739)) (lf 29140078338053) (lf 98530627489893313900199942) (lf 468430992672604198)) (node (node (lf 385055) (lf 12080144436) (lf 385055) (lf 385055)) (lf 59926672416805) (lf 663631) (lf 139104127590605)) (node (node (lf 30238247673875) (lf 1966147) (lf 30238247673875) (lf 30238247673875)) (lf 12282405043) (lf 9076798001593970114710) (lf 1144050110474928310)) (node (lf 2080595991) (lf 34638576148511) (lf 9371954918371161129118) (lf 3244301))) (node (node (node (lf 4630683653) (lf 15033171975) (lf 4630683653) (lf 4630683653)) (lf 15369281669) (lf 114912455614661) (lf 7047258185)) (node (node (lf 2214731785) (lf 109963377180726) (lf 2214731785) (lf 2214731785)) (lf 4228259887) (lf 132505178579145) (lf 140203907735783)) (node (node (lf 118209782145171) (lf 14362992726) (lf 118209782145171) (lf 118209782145171)) (lf 103366241173668) (lf 14832853203) (lf 2072701)) (node (lf 8191210140627843104918) (lf 1144019871287656606) (lf 123709890961617) (lf 3211559))) (node (node (node (lf 188423) (lf 105563317338136) (lf 188423) (lf 188423)) (lf 127005875298467) (lf 876635) (lf 7449960547)) (node (node (lf 3422724115) (lf 14362001466) (lf 3422724115) (lf 3422724115)) (lf 8781505959783715651750) (lf 679955) (lf 132507057856721)) (node (node (lf 119307280507017) (lf 138552827412566) (lf 119307280507017) (lf 119307280507017)) (lf 100617327796375) (lf 794717) (lf 69827243663423)) (node (lf 53330676293649) (lf 106115624304800) (lf 15504023779) (lf 3162443))) (node (node (node (lf 10268844169) (lf 105564659515436) (lf 10268844169) (lf 10268844169)) (lf 1400875) (lf 5436448781) (lf 68726792429645)) (node (node (lf 3556974613) (lf 16107700288) (lf 3556974613) (lf 3556974613)) (lf 132503030833297) (lf 1761367) (lf 2023651)) (node (node (lf 120407194820755) (lf 139654889193596) (lf 120407194820755) (lf 120407194820755)) (lf 139101174472877) (lf 69825498701855) (lf 1148553160883421374)) (node (lf 3422871587) (lf 6778593349) (lf 486445941139210276) (lf 3211631)))) (node (node (node (node (lf 1335429) (lf 12886007872) (lf 1335429) (lf 1335429)) (lf 10773132750418740527108) (lf 7896134315035445444742) (lf 131407143297191)) (node (node (lf 1187975) (lf 13893009460) (lf 1187975) (lf 1187975)) (lf 130304812916909) (lf 1712335) (lf 9298240007368015970476)) (node (node (lf 47832447049751) (lf 17046683715) (lf 47832447049751) (lf 47832447049751)) (lf 12282388627) (lf 123709622395033) (lf 8389615707)) (node (lf 6375596055) (lf 69823216672815) (lf 53332555735073) (lf 3260687))) (node (node (node (lf 10000343173) (lf 15435874311) (lf 10000343173) (lf 10000343173)) (lf 8412526040113556504708) (lf 114912455598217) (lf 132506789404873)) (node (node (lf 5436219409) (lf 123157516910646) (lf 5436219409) (lf 5436219409)) (lf 7449468967) (lf 132505178579089) (lf 140203773485231)) (node (node (lf 7896026205551422750854) (lf 15435874383) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 103366241058964) (lf 16846151899) (lf 68727664902236)) (node (lf 35736342749209) (lf 35738356162593) (lf 1013431976714764496) (lf 3195179))) (node (node (node (lf 1237127) (lf 10201194520) (lf 1237127) (lf 1237127)) (lf 11208532105) (lf 1794253) (lf 16040960235)) (node (node (lf 3025491222364862709779) (lf 1966138) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 1369121227842879504) (lf 14430134419) (lf 8892402629997261095088)) (node (node (lf 119307817394313) (lf 16107962464) (lf 119307817394313) (lf 119307817394313)) (lf 1107989974220161190) (lf 1024093) (lf 69827176415294)) (node (lf 123708011454623) (lf 1597507) (lf 15504007331) (lf 3293515))) (node (node (node (lf 7379382255801213173892) (lf 11543371820) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 58827831877675) (lf 3984911095072614285324) (lf 13429720636300764741676)) (node (node (lf 3556974613) (lf 13423370312) (lf 3556974613) (lf 3556974613)) (lf 132504104607889) (lf 51682885550102) (lf 2056403)) (node (lf 6241394715) (lf 138551150149804) (lf 105785658228184424664121374) (lf 3195139)) (node (lf 11476967587) (lf 6778560517) (lf 1062977070778040516) (lf 3309935)))) (node (node (node (node (lf 1335443) (lf 13422362631) (lf 1335443) (lf 1335443)) (lf 15369281699) (lf 44535120453701) (lf 8781695141208057757862)) (node (node (lf 1433735) (lf 126455917625396) (lf 1433735) (lf 1433735)) (lf 6936768500368374268044) (lf 1712209) (lf 61030076833839)) (node (node (lf 87421443301523) (lf 117661166649416) (lf 87421443301523) (lf 87421443301523)) (lf 3557179428) (lf 123159866572952) (lf 8523833403)) (node (lf 12819112095) (lf 106115691372703) (lf 53332622835744) (lf 3227927))) (node (node (node (lf 11074117765) (lf 16912449543) (lf 11074117765) (lf 11074117765)) (lf 56628540203047) (lf 8560226109437932765320) (lf 16175145189)) (node (node (lf 14026940553) (lf 138550679928886) (lf 14026940553) (lf 14026940553)) (lf 12819243183) (lf 132506252353681) (lf 9372026984762365821102)) (node (node (lf 13745371906056) (lf 16912449615) (lf 13745371906056) (lf 13745371906056)) (lf 34638307581975) (lf 6510321755) (lf 139104127525053)) (node (lf 4362346521) (lf 35738289045536) (lf 1013430876934635680) (lf 3326257))) (node (node (node (lf 40133852209157) (lf 125354526933016) (lf 40133852209157) (lf 40133852209157)) (lf 15637733513) (lf 1794243) (lf 16846282987)) (node (node (lf 10403111059) (lf 13087801408) (lf 10403111059) (lf 10403111059)) (lf 12953460911) (lf 6241804309) (lf 1007715)) (node (node (lf 972861642219094152) (lf 16107995236) (lf 972861642219094152) (lf 972861642219094152)) (lf 9076653868811560468630) (lf 123160135155916) (lf 140204578693311)) (node (lf 123708011454609) (lf 811075) (lf 59930430972003) (lf 3162463))) (node (node (node (lf 95117487743109) (lf 125355869110316) (lf 95117487743109) (lf 95117487743109)) (lf 128654538801323) (lf 14832738501) (lf 139104127639781)) (node (node (lf 3556941829) (lf 14362001475) (lf 3556941829) (lf 3556941829)) (lf 3959857203) (lf 135804653068487) (lf 1728691)) (node (lf 50579682574356) (lf 35738356244511) (lf 123710025195679) (lf 3285391)) (node (lf 12013854883) (lf 125907571875973) (lf 1062977070777794724) (lf 3219847)))) (node (node (node (node (lf 1089541) (lf 1105999) (lf 1089541) (lf 1089541)) (lf 11611185285) (lf 468418346611163204) (lf 1908841)) (node (node (lf 927837191354318982) (lf 12214288438) (lf 927837191354318982) (lf 927837191354318982)) (lf 8707709976289488437388) (lf 12396576851988690042896) (lf 13503584176538449985582)) (node (node (lf 118208171548823) (lf 16107765832) (lf 118208171548823) (lf 118208171548823)) (lf 3557064724) (lf 8255152219) (lf 16980599019)) (node (lf 14966579355) (lf 140200551833775) (lf 123710025212065) (lf 3178785))) (node (node (node (lf 13221798021) (lf 94568200896536) (lf 13221798021) (lf 13221798021)) (lf 15503515811) (lf 647245) (lf 1925227)) (node (node (lf 7674638256168252833928) (lf 1597498) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16040452267) (lf 8855446076609906966672) (lf 132507192107185)) (node (node (lf 84122774184073) (lf 123159664394326) (lf 84122774184073) (lf 84122774184073)) (lf 34088551759894) (lf 761947) (lf 1139548160517701820)) (node (lf 6510092321) (lf 106115691421857) (lf 6778806307) (lf 3211591))) (node (node (node (lf 9731907717) (lf 139648178307096) (lf 9731907717) (lf 9731907717)) (lf 1044931881714614408) (lf 1679437) (lf 1941613)) (node (node (lf 3556941843) (lf 117660629778496) (lf 3556941843) (lf 3556941843)) (lf 11879686289) (lf 6174687252) (lf 811059)) (node (node (lf 3959676955) (lf 138553901154406) (lf 3959676955) (lf 3959676955)) (lf 549473243359428634) (lf 69825498701915) (lf 1148555360443678942)) (node (lf 1335331) (lf 1859779) (lf 59930162274341) (lf 3318163))) (node (node (node (lf 112159850864772) (lf 139649520484396) (lf 112159850864772) (lf 112159850864772)) (lf 26941055131685) (lf 14832738445) (lf 132507057823917)) (node (node (lf 98966248267922) (lf 15301640259) (lf 98966248267922) (lf 98966248267922)) (lf 3691405347) (lf 8191327264458147414166) (lf 17114783927)) (node (lf 2214846491) (lf 69823350956087) (lf 140202699612375) (lf 3178761)) (node (lf 1351717) (lf 1026930679425286276) (lf 61029808365607) (lf 11543830572))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 475143) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 55528894341157) (lf 98531217785703672605851654) (lf 495452590436827174)) (node (node (lf 647199) (lf 13087703092) (lf 647199) (lf 647199)) (lf 59926672416781) (lf 647239) (lf 139104127590573)) (node (node (lf 30238650343447) (lf 1966275) (lf 30238650343447) (lf 30238650343447)) (lf 12148170915) (lf 123709622509769) (lf 2056315)) (node (lf 4228112411) (lf 69823216705591) (lf 9371950412022486253726) (lf 3162383))) (node (node (node (lf 4630814725) (lf 15033491552) (lf 4630814725) (lf 4630814725)) (lf 99517413499013) (lf 114912455614601) (lf 132506789404901)) (node (node (lf 3288473609) (lf 12214460470) (lf 3288473609) (lf 3288473609)) (lf 7449485359) (lf 114912724066449) (lf 132507192058031)) (node (node (lf 118209782210711) (lf 15033172047) (lf 118209782210711) (lf 118209782210711)) (lf 103366241173652) (lf 16846135515) (lf 68727664902236)) (node (lf 1318945) (lf 1144019871287591070) (lf 123709890961569) (lf 3227943))) (node (node (node (lf 319495) (lf 10201096216) (lf 319495) (lf 319495)) (lf 127005875364007) (lf 12175328519692063703106) (lf 8255299691)) (node (node (lf 5570207763) (lf 15033172026) (lf 5570207763) (lf 5570207763)) (lf 1450033) (lf 6107619411) (lf 132507057660081)) (node (node (lf 88520954912905) (lf 139652339056726) (lf 88520954912905) (lf 88520954912905)) (lf 105015642742935) (lf 8389402717) (lf 69826438225983)) (node (lf 87046201075363972919787536) (lf 869299194305052832) (lf 15772459235) (lf 3195211))) (node (node (node (lf 110511187435657) (lf 11543273516) (lf 110511187435657) (lf 110511187435657)) (lf 32438747504683) (lf 6241755205) (lf 68726792429613)) (node (node (lf 204821) (lf 138551351017536) (lf 204821) (lf 204821)) (lf 12953460881) (lf 51682885648454) (lf 2023635)) (node (lf 10604470418) (lf 139100905971885) (lf 69825364451415) (lf 9408965512754617893054)) (node (lf 6644097059) (lf 4899512325) (lf 125909316706469) (lf 3244399)))) (node (node (node (node (lf 1597573) (lf 1597447) (lf 1597573) (lf 1597573)) (lf 10773348923200854310916) (lf 8486430125394151096454) (lf 135805189808295)) (node (node (lf 1302673) (lf 117659824472116) (lf 1302673) (lf 1302673)) (lf 103915460010125) (lf 1695943) (lf 9298226494919463764140)) (node (node (lf 84022336846697872777953286) (lf 17047249022) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 819754100241744018) (lf 123159866687688) (lf 8389615675)) (node (lf 6375858207) (lf 69823216672799) (lf 53332622934096) (lf 3293455))) (node (node (node (lf 11074084997) (lf 15436144742) (lf 11074084997) (lf 11074084997)) (lf 1368103) (lf 128107668971721) (lf 16175145191)) (node (node (lf 10805715085) (lf 125356540198966) (lf 10805715085) (lf 10805715085)) (lf 7449600047) (lf 132506252353737) (lf 140203773452463)) (node (node (lf 1253401) (lf 15436734566) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 14967070875) (lf 8389492828)) (node (lf 53328528793625) (lf 35738289045536) (lf 1013431976714764448) (lf 3309867))) (node (node (node (lf 1368199) (lf 13892780056) (lf 1368199) (lf 1368199)) (lf 15637733541) (lf 1925325) (lf 15906726115)) (node (node (lf 10134659219) (lf 16912449594) (lf 10134659219) (lf 10134659219)) (lf 11879702701) (lf 14698569875) (lf 1085498367919390896)) (node (node (lf 720660063086346376) (lf 138553498501216) (lf 720660063086346376) (lf 720660063086346376)) (lf 1107989974220161174) (lf 8389369933) (lf 69826371108926)) (node (lf 106113677861009) (lf 565315) (lf 15772442787) (lf 3342667))) (node (node (node (lf 3020038157) (lf 13892943916) (lf 3020038157) (lf 3020038157)) (lf 10994736874783114616866) (lf 14027432133) (lf 132507057873125)) (node (node (lf 3556941829) (lf 647235) (lf 3556941829) (lf 3556941829)) (lf 8855301943827497320592) (lf 122610110881943) (lf 2056371)) (node (lf 2214764557) (lf 1564735) (lf 105785658223678075989245982) (lf 3227907)) (node (lf 12013838499) (lf 97926681079912863791333380) (lf 1062977070778040484) (lf 3342703)))) (node (node (node (node (lf 1597587) (lf 13422878792) (lf 1597587) (lf 1597587)) (lf 99517413499043) (lf 40136939708425) (lf 9076843046387410583718)) (node (node (lf 1433759) (lf 16107601972) (lf 1433759) (lf 1433759)) (lf 8707709976289488486564) (lf 53331750395977) (lf 69826438324271)) (node (node (lf 100615582834835) (lf 123158724870216) (lf 100615582834835) (lf 100615582834835)) (lf 3557179412) (lf 1794139) (lf 8255266875)) (node (lf 14966595743) (lf 140200686117047) (lf 53332488618016) (lf 3277079))) (node (node (node (lf 13221601413) (lf 16912539772) (lf 13221601413) (lf 13221601413)) (lf 10846928735012479320070) (lf 8560262138234951729288) (lf 15638241481)) (node (node (lf 11879587985) (lf 139650191573046) (lf 11879587985) (lf 11879587985)) (lf 16040468655) (lf 8855446076609906966728) (lf 9372022478413690945710)) (node (node (lf 17593863946248) (lf 16913129596) (lf 17593863946248) (lf 17593863946248)) (lf 34088551858214) (lf 68725987057755) (lf 139105000063196)) (node (lf 6509830169) (lf 35738289045536) (lf 1859683) (lf 3277119))) (node (node (node (lf 40133852274697) (lf 126454038577176) (lf 40133852274697) (lf 40133852274697)) (lf 11879620745) (lf 1925315) (lf 16040943787)) (node (node (lf 7748434236364146507923) (lf 109964048269376) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16174686383) (lf 5570600981) (lf 1007699)) (node (node (lf 972865490711134344) (lf 138553766936676) (lf 972865490711134344) (lf 972865490711134344)) (lf 279255615845777434) (lf 138553297944780) (lf 140204310388959)) (node (lf 864779649745617040) (lf 1614019) (lf 59930162520133) (lf 3211615))) (node (node (node (lf 112709673787525) (lf 126455380754476) (lf 112709673787525) (lf 112709673787525)) (lf 128654404575394) (lf 15906480325) (lf 139104127639725)) (node (node (lf 99516071190675) (lf 14362894422) (lf 99516071190675) (lf 99516071190675)) (lf 3557187619) (lf 122609976533143) (lf 1126035161941164210)) (node (lf 50579682574348) (lf 69823350956091) (lf 140202833862871) (lf 3293443)) (node (lf 15235080355) (lf 125907840311429) (lf 1892455) (lf 10200743943)))) (node (node (node (node (lf 1409359877) (lf 1695879) (lf 1409359877) (lf 1409359877)) (lf 15369347237) (lf 468414498119122952) (lf 7047274597)) (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (lf 1433647) (lf 12396644407632502292496) (lf 132507192090855)) (node (node (lf 118209782161559) (lf 138551887888456) (lf 118209782161559) (lf 118209782161559)) (lf 103915996995749) (lf 6107586587) (lf 16980599003)) (node (lf 12819095703) (lf 140200551833759) (lf 123710025179345) (lf 3178789))) (node (node (node (lf 7231862348606289805445) (lf 98966247473176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 12282355879) (lf 745551) (lf 7449976939)) (node (node (lf 1204243) (lf 13422362682) (lf 1204243) (lf 1204243)) (lf 12819226791) (lf 1728595) (lf 132507192074449)) (node (node (lf 119307280507029) (lf 125358687682646) (lf 119307280507029) (lf 119307280507029)) (lf 279253416822489110) (lf 8389369947) (lf 139104060407996)) (node (lf 35736342700049) (lf 106115691323553) (lf 7181492323) (lf 3227975))) (node (node (node (lf 10268778629) (lf 98967589650476) (lf 10268778629) (lf 10268778629)) (lf 127554490237064) (lf 5436448837) (lf 68726792478821)) (node (node (lf 172051) (lf 123158187999296) (lf 172051) (lf 172051)) (lf 16174686381) (lf 5503483924) (lf 679987)) (node (node (lf 3959644179) (lf 139653412798566) (lf 3959644179) (lf 3959644179)) (lf 549471593488007194) (lf 53332690034719) (lf 1148555360443678910)) (node (lf 2617548835) (lf 1613893) (lf 486445941139456068) (lf 3342687))) (node (node (node (lf 112161729912964) (lf 100067638165556) (lf 112161729912964) (lf 112161729912964)) (lf 59926672416811) (lf 15906480269) (lf 139104396091597)) (node (node (lf 98966046916740) (lf 15302418532) (lf 98966046916740) (lf 98966046916740)) (lf 3691405331) (lf 9076798002144061571222) (lf 16577781975)) (node (lf 2214846487) (lf 69823350956079) (lf 122610245099679) (lf 3211529)) (node (lf 29140078338083) (lf 1026932878448541828) (lf 61029808136231) (lf 12080021511))))))
set_option maxRecDepth 524288 in
private def p2480439 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29c1dc4a7d84360b7c1314a7b8dfa0e7c1a74a7988ee11d439b4a778486097a53ac367064929ce354809c94e31a943af4a6f8a1a142c516893c94db1c6c39b47c18fd61f02535c0f7065129a61b883ae94cf1c24532c6670e51298e387872a94c31b5c3954a5f8dca17ba52ec2db0436098a52dc3cb032a0f0a52cca5111c1295e11d830b06a1295611d825894a70e5c37e875e94a316e430f85e2949f006c526c3d707b210da525c3050649292611f8a3f947e0e4c523c6e906a5291611d830b0695290e15a8a41832a027251fc393069528f616a823f04c128ee16a809c9473098c13081eb045928de4fb8966946b084c1924a33860e0c92518c6810e7128be21c843708de0ffa516c4c109bd28ae25786d2945315343974a278db6137a512c639112d288e1b1832694430c2407b8326943f03dc0aa4a1d93ee0ca250dca1b05b60b7c4724a1b90ca0ba443c4a1985b6086c12c4a178d0e1ce250ac54509c51eb63fa87ac942712bc21c4a1191da205c4bb48bd917a202400d4a0f84460cb2506c2e90d9527f64fe8918941718dc111825e94130ba43684a078de617c2502c3870e99280e04584470f121fd43e34a018e361ce24ffc37d076127f631a891c93f715140de859293f31714315861293ef0c24183801a93eb066406a812893e706d41dc49f1860a090c1a686170c32172c16186b493df197439449ed83a202724c7c397131d27ae26089e98a9a13724f3c2e903920f224f2c08b00b61e1c3f9877c93c719744f0c5330e5d1e463e1877b81161dec3c849df8a8e164a4eec1fd0629276e117825893b3081c18a49d783e609224eac2df04b5274e0e681d50139274632e872c939f0ba412d498f87360ba404e8065131d26f61ef84de845319f411485ee92f325e44de891e939b0bd418b49cb853a0a6c0f682789393070c1d949c784460ca24e2c4b50b6126f645f89bb8e1e261e2a6872a92f325e4352891b0d42261c4dd86fd114a26f44e1c9ad111126f634889c30cba19e448c86bd0d7226f24e1c91311da1ce439b836312fa235c45f891713830dc44dc49bf86c60f0a4ddc98712f21a943488761135626ec39b865d0d721af433c8919123626f62dc86030bc208bc0fe825a937723b448986a112fa245c35286a9102e26ec35c86bd0e6a26f446b839b072e02741e580b1131d26f61b789b8937723b448986a112fa245c1b7873906c6235c4dcc1bd076526de11189b58c6a0bac13180b50da507c60f885d0936705e40ba807102be05744d8c00701161db43fa8788935726ac44449af800e1dc43b749ad85e6269a4d5c8bf13530bd44d3c0f3062d269617a831493470bcc18a49a1899614124c9c2f3062d261e30e89790d4a246c30f89190cf21ce439b898708ea11c42fa86d3043e088c1748368930f23b448989790d4219e439b897d0e721aa44c386e50ec2264c2fa81fd043e088c44480f3133622944cfc2f30631266e1cb8368932723b42f383fb0062264c175826293270dbc40b891309720274369839b058e0ec446b49878bde17b411283fa92fb15442a9845a92f323b43ae86e50df2246c4c3891f12f2187430f89190cf217bc2f686c9044a11bc1fd4979930e247c4be886b0eba1be448d86fd114a1d8c1b786fb0dd21b9c4c989791336235c1b789130e6e0ec416386cf08e212e44cec08f01220e824cdc915122623b432e86790ce219fc48c845b0b7217840fe8207111213044cd85330e6a137406c832a9337145c48888eb102a266a4bcc75d0dfa22944c3891f12fa21ac37c891b0df624543b1836f0dce244c476891111d620544bc865d0cf219c433f891908b6145c2a8899b8a62056c45f82fb0b720cdc19c835b0bc2177c119810b0e2e08241f58999800e111c3b787f10f9125e63ae8987123e264c4be86fb122a1d8c374891311da1ce439b85330aa2154c22d84c112f20aec1b4827103da13744cbc0d90651264e4c3891f0eba1bf445286fb122a1d8c1b7881712260e6c1cc809d117e0bb417d8992932b0d8c39c49938672040c084884b039e01940a783cb01b20d8c18b8888932311642ab49878eba1bf4452876306de1b9c40b891311da261c46b839b0732027445f82ed05f61c3c1ac835b0e521cac132815b0cba14cc36789790a6212b422d498f84c2098c0f58248931b0b1c1d8498b896a0bac3684987902a23ac488875d0ec60dbc37d89150dfa229437c891b12fa21ac4c5891907620b1c31a89870d95262e33385b90c3e17842ef87290e5e082410086d90e161c342338339088e042c3e78779800e1dec3bc497d92fa1a0448f89878cba22fc4c0c70f0e5125f63ae86fd114a09ec37c891b0df624543b1836f122220544be8399117e235c17d8987021a0ce24bec75d0df2246c37e88a504f61d8c1b786fb102e244c4be8981013a05ec1cd88d7122220544c3498985be1b2a4c3c33707620ecc11a89858156260e04582cd0f0e1fcc3d84981922a023c17286cb1306247c4c0870f117d260e39c83650741260631a89190b7225fe26086e092fb0bec45f497b84360c924bcc6a10cb61b943ae49778426088400d49758c5e090c1304973917e23244b8c3e509b5115e22b801a92df1b7419b496d821213aa2b1c10d0ac60dec4b5c4e90dbe0ce229cc5390ab6164a4b4c9550c3e256a4b3c325064e03dc07c82130035) (ReplayFast.packedGroup 6 0x2e86404809c973f2af418b4b9d8b8a171c35b42738cae09ca5cdc2250bdd2e661758b9780d209822adc4c70ab6139a5cac7090e992e363f98769000d2e1e1b78336970b01ac1304b71820613aa3c0c7f10f012dbe37c86a50c2128de37c85cd0ded2876371867f0e6d27de2808503099616123d8c2db0785051e058802d028e01b20bdcb85124206440ca819302f6069c5c38951171a2dbc0a3805f11d220ec48787b1146e226c1d989f705e2269a4fbc83b121e2dc445b834f148a1b9c06b801a8f6323a441d890f0f6207f41268a1d113627dc1a588d1167e22da50ec31505e20bcc1a588b68f6320ec4878a1d0a8a1ec25c9cb71116d1ec6474883912720ecc1dc8597054a126c04587870fe61ec41668b9184f60da25c7c0f316b72d6c18b4b8d83922dba5c5c70f1713151c3954b8783962dba5c2c06b16dd1f3e3e78446970719743974b8185e62df25bfc2f306752df6072831696f7126c2104a4186a20d3c15f8a4096f3025c0eb4b77869609341944b6f80a62dbc42e4b75860a0ca25b9c3b316e30dc44684b6f834e039c09c4b6d8c6a25625b5c0ed02712da6371834c96cf0f9426f4b6580d610da5b1c5bf0b8226625b0c54309b92d7e36b84dc96970f945a54b5d86322d6e36f84dc965f15642824b2982120ce2170c4030c090b4617082d101392c2e0db85968f131e240454aa388de1b4a550c9cd11a129a62dc86008e6703944e644d3823e0552143c71b121e24ec5508b2909a62484399828712b1259e08c80d68e671a141118b2e850f1c6c14381fd16521bbc192873312c5129e1178336850f1c6c25388e911a20a1c30e861f12be258c4b3871b094e23a4487893b1542134c49084a50cfe0ec416386d292cf1bbc3718a68850f1c6c25388e91652243c49d8aa111a220ec37786e312c619fc399896716160a1c42e895115be070c1d9895f14d30dbc1b88b5a8e671c6c26989210c72129c47488d1121e24ec55084a50cfe1c7437786e30e661b2436982b7058e1adc5ac895115460ebc534836f16b722dc121834c9547069c0da8aa310b92d660de83b8850f1c6c25388e912c62d6443e890f12762a8433f8b2910761bbc4b3885d1616254419380d9036a15141dc828702f12d6638d84d3124218e4487893b15421294540497b86ce25ea253c71b09a6248425389778c72258a253c71b094e0ba44b144a78e362ca43778363064a129c487883b064e03644b3885d12ee09841e58053034e04e24bbc24b06c60f2c4df8195057e0ea2253cb2906c61bbc38d8327121e20ec1928977019e134c490893b15421c743718a4906a20d3c121824f04960e5435b809d094e1b444b14b5788e611c439f4b55898213725a7c2230649134e38d890f12762a8426989590d0a2d3c5944b538c4e17ba5a7c6eb044617bc3b8c63512c51dbe081836f069d134e31283e516521c6c487893b15421174486883912721c1c377876f03fa0ca453a80d910fa137c271820904021b6c36f84c3098a2d3c269476f944e178c07880df0db616ec2de800709b61dbc29e87710f931f242234b51836a0eca5a7c66113312d3626084da969716e42ef4b49823e14025a3c0ed168b070c0994b4381e62cea5a0c3e5144f289c2f14b3f86e20eca59ec3e514592cee2a28b3987ca138a59bc36f06992cd60998103069d2cce10389a4965f1bac5974b31858e2c8a597c6370bdd2cb60928350965703b426f4b298e36226c38d8b2793522342592c11f069d2c8e0d383b8964319fc4b14b1f840e0c6258ec2e90da52c6e0a08258954714345514b198d121cfa3e5c23b06991dd622387750f952c5e15c81f304f125f637585c712fa1cda58ac3f50be12c4e39686d50bc12bb62e2862b15d92c3e1128b0e96230c141a84b0f84be17bc2f8847700620fea4f6c1cb13d92c3608f835096171cfc39c871d12f92c262e286ff081618a430b4b07808a011c19d4a9f953e1ce423a8aa0960b03b418e47b7839e0b9c1e4439181160e443c687eb0f6d2c0e112825e9603065c05b809c95ff0d8c5004afd86c61cea57dc11d09fd2be63508af694e707340ea8a7295ef19c43644af58d3e172c3084af38ae2132c27d4af182360272577c1a707652bb610a85ee95d70b5c04e4ae98d4a090c3094ae78dd61d7a538c71b14e12b9631c86d289ef00cc01b815109ee10ca571c2ed05b20272570c4b301391f1605b82b701391dae3b587c5088d134e37084d30bbd2b7e2dc85e095bb0ce419b810b046a08cc4d84adb882218c42064ad98e121ca256bc19b02cd2a7e39f873b0ce219fc54f4ad5814e02941db4ad38c7e19142ef419d833a14bc2c24ad1898213a2567c41f01521072566c3170dbe137a565c5b90c052b2638a8358958f1b643a64ac58d520b5c3684ac3870e0ce2560c1d307952afe3498748957b1b643954abb857e098255cc6eb0e792ade381834e956b102c2824ab38b9217ba558c7c7088d2abe1828326955b1bf41a74aab85ea0c6a554c5770df61d82553c38711d12a962b0874c9547128c2da4aa18e3a2a7e38f845a953b12bc28685b495370e641cd809c953309840f58262952f08fc04e401f803e0c7254ac2d704c12a4e16f821f04c52a4610a825e951f17142f64a8d8d0e17ba545c21714e92a262e285f0950f19e42f74a858cba2a0e299873695030b7c34086d294ff)) (q (ReplayFast.packedGroup 6 0x31c60fe832498df006400b884898db1cec39f871d0e3e1a24635c019002e22f2634c5590b25319e3ed856a98cb15643b04c6384ce26c2630c3e709c51e46243879108112f462f885ef08ee0fea5e7c6f90d56184256dc8f9124e20944d84ab18e122e541d983b10e56060c28c856b01561dec3ef49f18d56172c32d49d789fa13fc37f840e931f019c25980bc921f0bdc17c89ae9217017405e49078b7a1b82481c72f0e5214fc2a7870b0f9123fe179833891f70bcc19b46158c2a1b9430c48f7971a26bc3cf87c90cca083a479c399131d23c638089f08057142c015401b9066006a46ac82711a9228e41b88a290931fe44244887900a221a434c80d10d1203e400880e8feb208c3fa47f3905e1fca3f8c82b0fe11fae41d87ea8fd31ff43f447e1902e1f82476c03b07f5207e2478ada88b7207c22d47d5903a1f523dcc0410f710f6602883d8879b20441e64813809e275a208c48f08211036247840c881f123c20747dd903e1f72204c4870811101e2438406880b121c202440987a21022203c3d1080d10161e8840488b7204c22d40198032116a007c00f08b5005e00b845a8037241c00d48d591f6006a451c90b00352126424801a910f228c00d486991aa006a407c88700351fd647b801a8fe7240c00d47f191fe006a3f5c90f00351fa6434801a8fc323b400d47dd91e6006a3eac8f100351ee6407801a88ab115400d43d987b2006a1e6c3cd00350f6e1ed801a8897112c00d43d787ae006a1eec3dd00351ed63dc87b48f571ee43d547838f721e0a223c7dd088d022e3ee808a800f1f7400347738fd61dca3e6c7eb0fd11e863f587a08f4f1fc43d347958fe21e523dfc7f10f7d170e3fa85c28f1f1fd4558476d8fea1db23c3c7f30f0d1e2e3f987d48b871f842e144478f9a111a045c78f01151e1e3c3808a8eef1e2c04540078eee001a3b9c773000d2d8e2488bd089ef2ee45e7402b805613da587c00f161d1f1e24587c6953f0f545b14a4d87ae2a7a517ca4d145d279602189e492fb0f744be4b998c722e625d5c6f91755317e30f8ade95b70f6456d4ac385f62b0a549c6351525282e0358a0a846f011c11b410f808a043a11cc0470471170e1ea85c28d3b122c34e449d890a12721f7c3cf07dd1a6e245869a8adf12242b7456b891215aa2b6c4890ad9016e021805a80b3010c02c440980921022203c049080d10160248404893f121424f44a1890a1282089c045022504460228110973b124c5ce4bfb891a2fea3e2c4930f892c062488b0095170c1c54543fb87ae0fea036c04b00d912ee24684ba8973123425c44bd891a12f225bc48d096d04ae026812a825b01340964129809a04a24ebc2b913ad1ace24986b28493013c124458589221612268c3db09a10fe61eb83f887fb0f5c1fe46b189261ac235ac4930d6907c61ee81f08ba30f742e845878922161a2c1c4910b0510461ec8410881b0f6420646b789261ada207c3d9081d09ce15e8272828f012c0a3419d892206724fac04d13e93176258809c98b7232c31188be98b32d7c3954c57872e0f2262ac6ff08161842629c4c1021213a25b2c40b16c931463cb878d8f1a022a544c62b1511313e2e285ee8edb1db40034c4d97162272625c05d04b131263488602988f150c3934a43816e290a622c5c903f5310e4228c4181da30e261fc6eb0c2530f636e85e0987704941a74c39939a22e23b4c007041e1da43f9879e973f15345cf4c3789822d8261ac577186712bc28385ac874b1b0c3b142d385ca0b4c04e4115822a133c06b43a3874a025c1d147c7888e1a6c3e387f50fc930c602f8156985f01943b2815908fa00cc03f4c2d8e06049c1a74c2b8dde1d82614c5270a461d82613c47b08fa0a6a612c533171d308e026804f10761bf41aa4c218caa1d8411f86ef0699307e08b80fe983b1aa43674b9f81e62e7a60dc11f09f92e864618ba098331bc4376865a982f1c243964c1588e211ec36741f785da12d436741f583ee07d437b4c1380ca053a608c6350da5303e2b485671405303626b84da9817208c2ac84fc98131bfc4fc4c0783fa268a602c67d043e17d2601c091011e0ea2600c6ab0ebd140e08e857909fb13f4373850297ff040c0a94bfd81da2e7a531ca6311991e363f5878c97f711c425e4bf983fa2d72573c6a515ce2dba5fbc1fd04b92fd646388d10ac223125eec6830d9d2f3e5e78bdc97e7087413143ff87ae0ffa5f8c62d0d4a1b425f7c06901792fb62ce81d513a62a6c354876297d7298c45c4be98dae1c9a26bc6db09ae178a5f3c11909fd2e1e1178b8697cb087c5444be3806217c254bc34f069a046c54b4be1822e053a5efc23f06992f7636886d308f6193422d4bdb807203fa5ecc5250a4613ea5ebc47508e210c25eac06b02b12f4e1ca839301392f462cd857b15c61b3a5e7c3d707b210c251dc2e71475195637e87630ec2124c3778655069a090c3594bcd868e09625e5c39d073e02725e4cb5511b92f1e25885b2978b047c0ab4bc38982100c2754bc1920e116a3b2c06501791d8e3b286e30ec52efe0798b549323113c4c84bbd8c6a2eee33785c70bdd2ee6249848d0da12ede5318bb58e5e199c4644bb38e562ec636b84da975f13042754bad8cce25525d5c2410d5e184a5d4c6330bd92c0e0318b02974f1c243954ba58b8a2dba5d1c2e90791) (ReplayFast.packedGroup 6 0x90c1308a4302b13766079831c9baf1e9c3bb4dd5876606ac0dc8dd30eee26bc4878dc69ba70a9c15186029ba3372c45f4dcf85e20bcc44e8dcd84861c041a64dcb81e629fe1f28acc8bab201c45d86dd0b7a372c2ea88bf0c4a0c5c18a80dd01ca03bc2ed876d0efe108c02c81b914fd29c63178b6e8bab16e446586310dba175446381bd07720c5c18a82c701ca07f442185d980d6098a2ebc6f914e1175646684af0baa233c36e8a8113b2218a2eac6d50e5217542eb85d89b97233424a8dca8bb31b7418a85d91b1d372e2dc88cb0daa1b7418a82070bb2218c3178a810e52233a6e4c2030416243c3b68dc781ba0c5a6e2c203135d370e39d87370d020da2547c627151d37060798b3c84f30a7414a867304f136fe34f85cb18a936f634f85cb0c2536ee25786d095c32fc46db8ae08f8b0e5c37e83c5078630ac3e241018a4630a4080875c974b189c5d24d8f9b1e1ca26dcc5770eb936de35286f91b6b1d740d1875e814b02a405285949b670f24539ca7313a6168c60e4db18c721b426d7c63909ed36b6034843497d32fa426d4a73879229cc3b14dab858e09826d4c1df0629369e38586630e5136960e183b897fb150c5fe4a618a8629845b04da38fae15b26d0c57709f613f437684cd0252067c3b04d9f860e0c2445e4d9d8dbe13aa6cdc5c50b92092229bc5371b331c343954d9787620ee46a98379038a280a6cac3e50839364e0d0812c9b23069c0a74d338ab234ca6c7c6d50bbd363661e83149857064c0cb8c2a9b0336042ef4d8b8cbe1f226c4c63d1331361e016803904bd3616018803d04bd277e0db89de9b07040c5d74d818daa1cb2615cc2b069d35fe2e485f10bde1a141fd4d7d88ea0ffa4fbc4fd0a0227dc37a81a3185935e63888d789af713042734d798e26280a6bbc053084135d636d86009ae7172c37b4d7182122ca436f84e8856f1b4c36482b70d6d35be36986c9056e2e726b6c0e5026535ae20186009ad315842c7410187321aca07ec0fd001604026b3c2e7079535961b18aae9ac7081c18e4973898225ca6b0c363169d357e0db81329abb19e439c8a4d0dd617b26adc22108ad34ce699875c9ab3171430b4d57850e33da543c635150d355644e870f1169354e1bd8d5183620eca6a7c2bf05821d7a6a6c20b06312bae1758aea9a970bcc1be83389a9300e407d4d4787be10ca6a2c3050699350e2028d418f7e1f2269fc22f143134f60c981289a7712bc21d4c5d8b5e16d42bd8c5c9a731b643a54af197a60d341a7824715e134de26384c913312f76185830d07ad0bf617e82ff0ed90b9617284ad17b91ab6356875e9a6b0df43a64d338d221802698c5610e9134be2718cbd07c2280a696c2e306c20f2a695c5df0db6136a114c5c9045134a632286e09a4f0e1c64c4d25899e0c2437b4cd382c2334a691c54d174d348626284de9a3f05fc0c6859282fb0dd40be83b28f9b15ac34d87cd0fb5241e18089069a3b0c0c68dc4c50dc105f60be835a9a3316ec2ef438585f6041c1c24d178db6181268ac6a10e421d72689c7c90b7a26ba3f1c62d0e02173412286128cdb0e1c3a544478cda111c3f14d118986136a34bc6970e95343e418890514052ab61cb8aac9a1b1214244858e9a170c244434d0987a60f3c26d4cb19962336c50149bd81b226f2683c92911fa20a45014d0589961bda02bc05702712ad637f8ab499830f2c66083c49a070bec19c4d018c660fea1c2c385067133fe37e8305072e0d3267ec9370032003c00b88a299f715643a64c6f8e3e1c74427800f18dd33e61ef85f299ef19e439b4c8199e2320267acc7b0cfe2392679c6810d122f02678c6790d0a2f064998bc099032554495867f0032003c6404cef912e19e44494ced871e0e343c44ceb831604ca637c84f0e3a1c7c6374ce98376165a673cccf05f62282021c045008604da672c46108be138a671c3db07ba1bda670c7cf0ed61de43dd8301120e0fba66fc4850912165266bc4dd08ce137a290c4c302c214f466b852099bb335c2b54cdb87a60f3c26f4cd98fae15aa66bc4c30a32137266ac5610225334e26185350aba148265dc715031a32ea0c1c18103061d32668c48b09121d22667c3d307aa1b82666c7150aca32ea665c3ed0ed92ae655c85f299931a443094cc7844e0cb2662c65d0e6d330e1bb874c85a30d941684cc1872a2b8a65fc103026532f6261853509b932ee1c5874c97530fc45d44cb986ee2d421afc15f06bd0b461e583c5072a0b4265bc94b196b32cc4a04c7b91b631ea659c4c1193932c60228043026932be2b28112995b0dfc1c08776995712743b587d099531a1433a8c7c994f1c541bb8aa498fb223463e4ca58c9a1aca651c34d06a2067c650c0cf0255327e4548019001e005c4434c9d81ce326e2a284dc99331c545524c9784562c5264ac6110c2e0b0435a4c93856e1aca648c3e50bc5323e29a85410f9d321624d8497190932363bb87bf080d322e2dc860498d7003c6354c6d86ca31b2644c365190f1a0439f4c858aba159450140cd898a04140664c8390de21e433f8c73801e31ca640c0170fe131fe26284dc98fb006400b800f101d31ee00c8017001e21a2636c8c318d931e61838217064931d618388a298db31d46364c7782062b0a3d7c0070f5e09ba63ac73b0e7e1c7438f8689001d31ce00b80190fd1))) (q (q (ReplayFast.packedGroup 6 0x26fc19283271bce08841a88ed3819e1f7275cc5b91da622344df8eb90dd20c146fe8de69da716e47674eb99d720c92768cecd11193b3e10385e09d9b081c62f4ecb8c6a0ba45dc4ec981ee03e43ee4d2f8c5e34ba757c2fb1d5d3b1e461870f13dd3b1606c89929d8703b442a4ec18aee103275fcd0901c21db275ecb8d0ef93aee32e8eb983fa178275bc5670e993ad61798b289d671a2433b80189d631ce423d873a9d5f0e1c19b4ead81de243a755c0ed09b93aa625f84dc9bff1bbc6ff4ea78da211cc3654ea5840a243a751c66f0d421b3a750c6251d3f0f946e74d0b860e342a74ec74d055e1d2274dc08b0fd93a6611088869d2f0f2c1e282ed15353a5637587609a0317cc2f784751a013a4e17483ca9d231c7464f4e8f840e2aaa746c671193d3a2e338873897cf13345f34e8986fa0ddc44e4e878f1a1e5c0894e859c660d340fd82bb074d3a0e33d866f19f933261178cc89d031a0c3398cfc9c6f081c43e4d4381ce27a2080c723020130ae1e88d4281b71bf461540cd81b60332697c48f09261852670c3cf19c113862708d2e9aff0f3c71b4c8589123212080c4590201303e2448c0e8a431c642904d438912350a090c011024134de0068d7e9a1f0f4c69b4b0f9262343a520ce2914812c0e5818b0e82f702c40bd4de98c5637a2615c39f18552b9e37c8ae699a71c6466940cd85fe033272dc2dd1cb50d163748344969718845a54e1f8c6e387a70cc6371c31389637e8e249b731bec6dc4b498e062d225a9c5c516a52ea633d8ba88f2301243c84c8399e6320a596c703165938fe3818e3e9b7f18b46df4a8f8cf22a3a679c67719e539fe33a8cf093e31c844f84bcf8b962f3a639c86f18e531ae4618c6a8c13013c304481f80a2207a208c0510821103e028840e9cfb1b8c37282bb0586196a732c93b001e399273dc50d1a7539e61b18d5c9cef033c0ab4e758dc61ce432e8b4a9ce703640aa4e718dca2f42737c26305660922736c0f91cd70884194417b82f6076a6afc1091abd2dce0de8b729cd3023c032812d02ad399e1f4820b0bc5399649d8019002e1faa731c5b90c4217826bacd7509d5398612187011ab1397e17383ac98970b9c6254e5d81da2d9a72dc21d189510a6282842909fd350e2b0855d1a852c0e31b8b029cb318dc2f64d598c56356272bc71d1cab19d439c43458dea0d142824e53947a08fc16a8e53005e096a206c0510819394e048806d147939465e98c2d0139393e6f6806d04bd393637a84fa8f630d943d84e4b85ce01741314e49801a00b46c3803b04c617c415985c50491391e0738b3a9c8b173411e8612991718846454e4399f61412720c7090e9538fe26681250a09324631085b9192138f624d81c50b2d38ee24d85949c731884170c5b905c1281e0168031140e0ca271bc3e307d2266271ac561154a1b5c2734e3386a2067c1a64e318c9a1b4a717c75b0791383e2278e0e9c5b134437b4e2b842608841ed4e29809a013c1a84e278a8e1cba712c23f073a0d32711c25b005e0982710c2dd00ba2fca3e5c30b0f95345e68b84ea9c3f018c1fa84349bef090c1a840d581aa37da70ec2f10dc1386e1bf86990e9538660318e17844a098a70ac5450b25384e32e8ad89c23084c11087ea946b0c1c51a4e0f88b21552706c36f0e99382e1248b989c1310d4703c47707fd27961f689e49c0b102c21b4e03892a163a700c6670e5937fe1cc86a90ebd33b667687890aca1d32090c30d17a6048404e4dfd892612443ae4dfb8c9a1ada6fcc2fb070e0cfa090c121069d13861e983cf09c10eb6034826283c307141d6835903c20a844d84df7833204aa6fac5731be71c8c3b04245861609141a846098c12103a6f8c03107fd37be18583d89bdb096c059825e9bd71c245c44b2d861a2cb26f4c5c5044a08541ec8616948f1b64396434b948e0d2a30cc6ff0c62102c30c4de78132026c1d44d058e461bec68249a188aa1fd41ec804d0df62682187c019002e003c22d830f19c537965af87269bc30e5c1e14dd58e16197c3944dd1840e36326e7c4df1b331b6c2ef4d1385e6276262ec5bb1a2517562ea8de3118d0d4e17382d517a6027408d835292070f942a68bb290131be440445d5900e22ec46085d5119e32fc101820b18ba0c5c06e89af1206199432f8d8b8f92362629f8d9898bb1b6455e890f18b932fe18e831501ba03bc36c82f7157a26bc62ec7290a7e153c6c54ac1840e199c18a86d90e5117562ea8c5d108517562ea88b91582218c636c2071bb12b061b282db158131762ea88b901ca0c7410382030416218c63688c3100e22ec46085330aa6154426e84e318d6131426183eb1b112bc63808af0983f1a8452948098d5e0e643af45d5983e232c6f188c70c3e03cc6e884130baa201c45d88c1063a0c5c0fe820304160bc417982f9121e375444e876d0efe2e3c2998809108606d409c83b9014e016a404c36f1186202440388c100d614346f08cad11a21bf454b809103a2317260fc0f3183e210c0da831705e20bcc1d9889d06de090c3808cbf06a9307e6e8806b0c6203cc1888de3118e143418b82f105e6373c44e82430e020d446c38c1e9bc715145c741318206014c0984dd59baa0ec26f0c1b907720b1c466863904c5377e05383909bbb046c0ab4ddb82b2064c0aa4dcf918620241798dcf113a) (ReplayFast.packedGroup 6 0x38d45a6858f0e221c4c203845f1a81206e40d831496a711d45a942458e020912606c3e5181a2ce25a9ca8f0cf20fec01e8b529e6f124c49f4e9d9d3a1f1c3a4419d899a049406b819d1c7d3cd612183050b9a084c7424c3f805e00f421a4bc78aee047c28484ff0dda13f40288eef15520b0c5e38bb895f714242bb86a50c5e3b1c61f898b0ec61bb415f8afb01393ca612c813d0a013bd620f8acf00b13b7e794876083c31bcc1218ef51dbd030e06181e09e6700ec2f84ee7872e39e47734f11801e00647884f318e421c8c00c4f1b87be1b3424a841c947f19e478d42479e3e091c51f4d5984863bdc6ac8def06a13cbe06c84dc9e5b046c53d4f2b84860d4a600c72118013ca62c0809c9e4f090c1a982609e4b017c0ac4f2381b2053a790c24306953c7e0e781c90139262631789889e3b1c8c2be875c9e3717143138a8f18aa1b243658a79017612e278cc1a307413c5e08c81549e2b0dbc1d94a8d843e2a32789c3f10be13c4600b88489e1f054c0ac811d00ca0272786c81511d6244448c8dc50eed3c2e007801700321fc23aac6ef0dda0d3c3aa84fe9e132bac4ba46af8d5e3baa5e3c9ed178d3c1e3648f0581761b2a781cba50cf22a3c20684251d713c0634385f29dff38a45dc8a96952308ec5484efd8122076a77dc36f0d2215643b141e18362078277cc06701393bde02f824306960d447718d871486053a77ac62b16053bce02f8c3102aa290c01c82589de300c41fd4e658ae239926ddc6391b753bbe38d875c987f1a9461f4eed858e096a61fc62f187d3bae30d881f0c2536e631786a50c2930fe61f8db89dd31aac2e5861a9dcf1c6c3e24ee58cea17ca771c6f30486185c7118dee9dc32554312891c9dbf090c6f78d589dbb08fc04e4edb899a1bda6f7c30d1bdd3b6600b801a9daf141c2d94ecb8aa63b2a76ac00f002e00643fa4ed1802e006400787f29d971a145364ec78d4a36e275cc6a50c5a1b22759c62d16dd3ab600c87e099eb23943388cf49d2f19fc25286c88f8b1f145294e79809a013c1a54e518a461d72727c91f146221aa702c0d9026537f6117836f0695379e32e8a6c92db25b42b74a3b8b2e14642b746598cb207ea04cc099147536ce04c8e789b4302647594d5d81323a5a1a9c09906a50c3e04c830e824302640904d4981323942660c0991b6529ce04c8a7295c3026457049f7813227da5f6c0991ab92bc604c8af095d702645754bd381323302168c09905a1003e04c800e802f026400b4019813200625e5c09917a5290e04c8a42977302645e54a9b81322a6a592c09917d92a5e04c8a9685a702641694a4181322902571c09915c5293604c8a4c92fb02644be49ed813227b24e9c09913a523ce04c88f291e30264478409d81320272031c06307e638124ffc62b0b8a37a45818e4e93e702d405d82608a5b14b437b44618b2611842ca49bf86ee0eca4d8c3051ac119b638a866c92770f7c21a493781e61372499c221092124be00387a3041924ae20184e69227077c4d848a98a9e1cba446c56115a1206e756831c892715844fd449181f20cb2246c10309d9114e1118a868893045c1a8409988920264499848d09261b22228c703164911264468913126e123404c849312661b3c163845108a61124248881b12763b546354491891a026424989330d9e0b1c45484910761249617a8ccd134a27341bb871506b6008c1d883b30186078240dc6fd1bf91246248849306de0df440d4913926618d431c892b1206244a46dc54311870f945d9488d813224cc246849311b60ba4367486f84360cb2427c3630e7d1f761b18a4b1a922aba263c3e50bc9123e081850489071bec6d042e183fa317a04cc933013211446798ec71d01026e1658a028133120c437865d1266114c24684490926026446d82e91d961b44495868f0c3a18bc127892f1da20d8c19286ef1d71026649984830cba11442298099125632047418635137d02661d5886f0cba114c22485d30d1e0264170848f1119026604d80990922124c49d82870ec6131c1d0448f840e317c497862f04862ee445482c713fd0b864f983ab045e197424784910c3a18bc31c824f125e244c6f388c311520c1411d832506521cc4263893b109e1f7471f82e11249213e07c8cb9109d27ce5dc82c713e637f449d88c31dab0ddc1d849f384960b1c3748329118627cc4548ec986e20ec24f9c23b13e63b244274ed385e60df419b448390de24cc241845308921a3c49b8ecb11b618d432e89bf937e2ee2767c6350446273a697c78f05920b2c3c449bf858e124424983b115b20dbc40dc7631275120e4998d2f125e19742288453190226fc2418de71151120e2418d2f125e197440d8ecf1da137f638d8dfc9d9f0c141938a35064a0d4401c8ed290371ba462f81fd040e0c944464483937e34bc497865d013602643988ecd111a187c6f388a9060a131c49d83a709060d341a589130e0618e440d81fd15bd206e12f832900d63282263c6fd1bf9120e30f85b91036120c04d80990e820e9c1a6834b0e06040c49284031aea13ac645869318be177c26384c903be35fa6f3c8c311b6026c04c849109260cbc17d837107421d8c49d871506b20ec413e8c5e937f34bc49785b90cba12342498a0905d218744df83631bcd26fe2dc8eb90dde1b8c38d89bf1bcf3b3c44649bf946a)) (q (ReplayFast.packedGroup 6 0x15840de8595092a289421c4f979f2e3e747cf882d120224b449285d49f3f187c7b08f810ac21234230cf5d090e11827cec11f01463e440358157033a08bc7cb89f708023da47cdc5b91f07187c302419d833a0d2a7b3c61f080615842464c5b8ac2329c7b388bf18b63e0a7cbcf8f01463e447cb84111f32254c494882911fa118449f4f9980d618dc5488439086e0fd45278bdd022e055c05c8a409f2f028c7c98f959bc6224a7c9c06b023e055c7c7819d00d6047c0ab834f06961bd40bb823f09fe2c0470c4f918146103c4fb84979ed2378c24b4f8f812602547c6c3a71cf13e2e49f89531f1324647c3c5611f0b188c7c1c40309193e06491882111ea24944624dfd994e22fa246c48d1bf927de08f89f69eff0c14380811f157e27dc1228f7d81ee3bf607c83d89bdf03642a28b5499c31c0c08f89f7157e055420780611bdd2afe381811f02aa054c0588a4088c306f42b083b91aa20ecc2ca84610a722afa64dcdeb11cd1ad624a859682ef1bd46f78b488187232441488fd1252030c4e640a381461ad44748ce1128e25442608c9b01463bf444d830502ee045c232ce11065105de0518efd11361ad44af88e919c22544182850f00d6104c4a38939121a053c0d385451efa1b9c19481fd0436088c708887d12b2035c0ad819103b6027c0bb8c5f0b2e14e4232866119553df60518efd11360c140ce834e9ec7132406084ea9dfb028c75bcde312a139ae1088259059e0b7404e4ce192a21c0c08f850b14ae103c670830513f6156471f87eb1c22330a670c9511bc6226a24bc88f1ec622220cec1951dfa0e9a051c49701460c140ce8117027e26fc194419d8146125c35a819d00d6338407b80f9137e235411d8a6f04bd338624b86b511be028c0ce850b127a13042098825124e252c5ba81fd0436088c4df8873129202fc62f8a5108d219841f688c70e2a0ddc75b8ce094df18e44a649bf8426088446a419d881e143c3818a57033a03dc49bc0f911a90676182819d1cd62352051c49711be209447c89270d6a252c44889370206047c08d8145127a26fc56885670ad203cc6e389cd062e0c7453786d905ee009c70d89af15b61e6479e81630772028c0b949bf927a224441389170c46100c27586df0db618144a6822f15d6277412c4937937e390c287806b126d3dee3b687a5046d26fe285840f137e390e06c89cd118d26fe3818a57033a235402f8937829e069c4df88c6892f24dc18284971c86045c09f83291edf084c11088689c87125c49b8e4311ba143c2608f6f1937036464d4f6f80d615840a78e15834e3852721c6b5060a1c0c285834f081e235c1b785451c86137426d80d907ca271c4704497926e125c081811f022e04fc182888d1c770ca45fac21304421fd224bc9371c7601ac35a8497082227ec2b08bf506ee3dbc0de854506ee1c543a583b50b2e250c34882c7092a098c36684350442088c7034e3b926e143c24bc3050d6a1c0c2858a571c520d3c20784970ab2141471f8e2b07b6330e07c8328892f0dbc24b874d0e2a232a24bc74d0e9e1c5424588bf100e22ec2a28496926f1ad466188831c7615642b088dd0e06047c285840f0a0a12fc49b4e3b9986220c71d8f409bfb139c36b86db0e9a37f43024f419e9e237271dc6b511c6202c46c850b11ae3d0445c8715199a0e243a486930a8a03cc71d84e09e833d043a649378a8a24da7bcc205135d2afe1bf80ad1af22afc50140c380460bd41bb871506b626fc06183b09e973d2c4404f779bc637ac44c419d861a0672661ccc30a1606f47bacf5b0ac238526c8c0d91b213dce4a085611ecd3dc65cc88969edf18e47b7856112853b7673c8edd06953dbe31c874d0e2a2332661c50f023e1c0c35a8cc301b23dbc1bb8de311013dbe2078f6d9936390e25f86d71c85330e35a850f023e1c0c2078f6d0dea0c3418585050ab215146614f6d8a1e047c381834f06a208ec1b786b5081e06746ad805f1ed72bbc0a74f699bc622527b2c27f0bc1330e7b38f65198622fa7b3c8cb19871c546614f659a12164c68681a7029e017c3dc88bd06ee125a7b1c4031e753d861e883d311ea158427344979c7a164c2c7874d0e9e06c424b86991af13d7e44688709ebb011402484ec9eb7378c4474ef980963be27acc67f18f93bde33c86330bdd356e6f1880e8d6b1c0477b83051c52090c588834d1c66047c08b813f028a3c247ac8eeb05861ad47ad82131ab53d6e3808243162204fc5ba4f598b9a39ac1ee4f578e02090c5888117023e0c14719834d1c520ca41098221074e3d561ee8f5385863baa7a8c0f701f221a27a7c545177d3d0638a88b89def3d0446f88e91dee3d3646e88b90e2a3d0a77bc2430e02047c596824510d2002477b862f11c93d067a088911e8f26a44634f419e82226c4408f471e97329c4474f498baa23227a3c2430e02047c5968245101e002477b862f112d3d1665388809e832cdc7a0850e9e8715841218701154a1d241b78691069a1bcc7754b3784861c04035863114ee09840fe82c7062a0ec41788b369e83090c380811f165a3c841a8824506de0bc41d883b3062e0b1c0d380d91dc6053c3178f3f80be006a71dc1bb1c753cf60d581b90eed371e17c8dc69aa30e046a84f3b8ac235ea646c487191938d61e88e3511e93ce60228049175e20826a0c561154a) (q (ReplayFast.packedGroup 6 0x8bc7764e998c56256a5fbc37d1da60ec44d1822f058e2fda628c37d05e60ecc18b81b1038a038419e8d4b1da6044411a893118a121b6432886d0ff6219c49288628c13028c44f88051dfa3af443f8e89113a1c543a685590ac222ac7a58e990c122184797897a8c133a240de889d0e2a1d342b088ab0ab20ed44028f4b1d3215140de88a71142200c16382c9059622cc3048d0b110e0ca40ee80d91365182602f8e6d04c609644fb86390c113d2e07b84cd0232055403589d69d7b028c75e4efd81463bf44308ebd10fe25ec10d8f2f86ce12446854efd8146227c45088031d7a21fc0de85451d12227438a874d0ac222ac28588a51dfa22bc31283e50e960ed456985970592321277ec1bd076a088c16388b30c6a2a1c13186f302960ca274cc2131d313af644f88a71142200c492889c8b1735441d883b305920b2c3bb87891d7a15042c58d790e993af65ad80f51d7e3ade48781ff06293a163ca81109c9b24243848cce9c8715841be8d350db21b5c3888713066e158c273874f0b2a0ab42ff8e3b8d361f1c3f784990ef537f61fa85f49bdf1304262811098ff038463f4de99d7a01626a0c0f90035331e07c8cc69a73047427e4ca78ce2320a62dc2a3054e34e419b4bff85960eda512ca2f007a10da4fbc6e91c990cf60228047067923c61f58b4d08d617923dec1fd0bc5125e33b8017001e1f82232cc85083909562728e351e762a9424384070e221c4c6a087bd0a821e3a122c87507ca21aa0cec6e10e8a180a0bdcc9112b1028e0ce88e912a2028c478889b060a06f42a2846500be01ac0bd8921048a164c2ac8255128e130420184dd175e03645ff4465833a028c478889b1e8638442328a770c5e258a232c19d11e2226c0518f4312a2151424b894709823cbc0ce88f11136028c23244978e06125a122c95f0e02090c5888f35048911961828f4308c9265e143873691e3067475b42558e06047c55f84ff01b23aa2122c1170fd506760ce88df048a028c12a8f7f1e9909560ce88df0146238c12a806b11ae103c7c388dd0e0627da12ac19d11be091418280a31e8609543818e6d11ba21a410988279bde0ca212ac0a3048a3d0c0ce88e311be203424b841111ba15847c288d7132e23920cec245060a028c0ce804b00be019412a87011efe090c54b8b111c66045c04e8f351ea909560ce8065048a0c1405182550dce209c07b811701ae054c0c881da904f1c0c035805311e2316c7c58305104e3dcc2b08f851bf9209e48a8bf5104d23c638186e500d60c14512894d0926250a12ac19d00ca091418280a304aa03dc08b8a4102a50956051819d00d6103c4fb8053048a09544788c5b9296245c49e89490c3e100c1f2841e91e301ac62d805f060a1fd452b813d1c750956035805f00960c141118329027a3a1458883dd04aa2f420cec245060a028c7a1819d0e02090c7c78e331e12329c31888f114ee084c11083d8994f0c1438082431c663c244a683050e02090c7bf8b1102060d347a18d5b1bd224545fa893f04b2290c0ac893781b22cea0cec0a3048a0c140ce8ca70e0610447368ce10c72253420883051cda338431b8639126d33867a18437145e282c54883f5009e0f5a653c19d014609147a18f8f092e10447cc8997129a24de49b8ca71199265e7cc83050c7239cc517822104c524de2088f43060a38ec07c8f9f145d125e08f8ce113ee295c77e419d814609147a18305126e1c0c24b894b122e24f44df84c108060ca407c88d5047613ac081819c892f1c0c24b8f531285125e38186e5060a265c2b08a25092e254c721891a892f125c30f8f96944b088c31a832901f22f424cbc7031e860c145fa8997065224fc07c86351ce124de20780a3048a3d0c4fb8a251296245c49e8403175e040c0aa8a57126d2896051840f13ee3e3c1228f43144a3d2c4aa89971ea7256c7c3891c932f250430f85b9132d3d2e1828223065203e400d8e85847617247424a259e860c145128e7304c62a64110822317ea1fcc3f88f670fc13d0e07b811702a939ce57582eb023629046ee4a258c6a28944a9894112361584721c3e515a228b40818e72944b18d430e84970b72124c4cbc305122a0f942f181fd104f265c59d44979f1224fa230c30d00350916051846111223d0c4138497048a28920cec19d02ad28964138e4302363c244a6424584861c04413805f00ca091408b811b11aa027451287ca848b1c041228351061a23527a1c4611122252c46f882511f2249c1978dc701e62e3c18b831d0a9614f436c86dd0dbe0bdc70d84df004e2e343bc8007121e1e7c3e787a91e7a1a4c11b83b90766180c656861f0596083a721ce4302a911860518461101a3d0c24b8f4c9e87220c7a088e301461c0c4fb840f0e06047c051806b02ae067411789f708023e4c79bcf9b11c137a62b084e90dae3d0a6adc2430e0218ac6f48a76944b17347a94461814611847c784971e96090c3808f810ac23d0c65386d709d2040c7908a5706a23bcc18688bc892f090c380811f13ee2cb47908a571de60f62230c497144a1c0c7ad8f690ac2187c2468f6108c1125e51287030822028c79b849700d618dc21b8a9107ea356c08b8157034e3dd27d0c0d916a93e7e31c89429f3b012c0aa4f978ac2329c2468403117d3e465cd83fb0bd928960518f9100d63e742088f97111e) (ReplayFast.packedGroup 6 0x197462f4e358426228a6ccc3050a121c0c08f8abf1b32295c7be4d978bee0c1404084111b5625ec6fc850d00d63d0c5098d9709823ce4118874b1c361d3434985670ad2241424988790652036466b8bff1405365e2fb8d969bf323ac40a8919122a21ac260874b1c361d343498bff181e37262a583eb09b52ffe0dc8bfe9b5717dc208891f0a1a01ac50989609b531b9432d4d99860a1424381811f157e2d247c78a5701f203dc1ed410f8c460c141978f391b523e14201810f0daa1d0e3a18600821f15a42b38403098213ac118874b1c361a4c2018e6d021e36ac194410f8c4607f41098c9111fa1fc405f8d99021d36ae26080d901ee2cf466b87f112ae341c54581b917fe21d26d4cf3904620c144a2893f11ea25ec46285b907ca29445a588710e2a34741048201050a386c4d78f3d076936663c987970f1e1e341f08ace9b2f10444a18a138c72284a6c8c3d107aa180269ac4c1125534863808305048638cc1a68f8f0c5e3c245758e23074e024403684af1a4134be33c897d150d34867c7834d1c662bac04e82c30da1347e49d85de99db1d1c6ba4ce9900a090411e89ed1cee221a66ac02d007634ea28fc51f098a058a666c8cf06ce218a664c32519772884657c21b042608843f44c9b9d5e33243a54ab384322aca647c02709c5321632487c698a3011474340818e820eac0404c438cfa1b4a613c4cd024a13fa60ac6390d91272e613847d182a0af44e5408181022b7465c88c698731b5c26f44938442084c00d40818102124c56e4bf7936601bc0bc4b359c662bac12c449381ce070c4dc836f06ee3a241828493118a1c0c59a4b9b86121fa25bdc30512f52d4e1538982968f151450a813900422722040c08111222b740e183b306ee220256ec08515ba2c1e1bb884295bb02144dc885294df084c1108848810302140408c429393138c2cb81390152339420d849d00b61e0c3e9409b9b4e026a09bc0a5026d249667b8b53151d244e5be8ea5160923c61f584e28103021404088530e66231a040c08511e20f4c5378541124a070c5b589c916fa2d1c1be808112252496042884d124a210a537c08507a623c4686892516b603b442149138dbe0bdc17c8b2b00421db45c687930f760fbc20d84170b2a3cec65740818dbe0bdc17c8e5d16560fb43b6877f0f26016c0408cd5014923fe389855d0e990f4e1e983cf1656211a478c045168e1fda322cd531a5e365a051c02311fe03043224085810a028c45b88e916e62542248ca351442384424887ea8f6b03dc07c87ea8c8b0ec41d988fb01560a8c48941e78dae335c6bc4085810a237c05188ad06fa231c0f38a6f00d63abc1d8822f1b55170e4df832c83cf22b446382fb0e2a0df441288f9124e1ed47578ac31a6a1d2c27284c1021608bc2b38691055a103437085fd03ce19144a582390c2a1e9430e878f0eda170c66b802311e129ae1848a6a95ab088402f898d931a098a534ca2111a921b62e38ee48f83171c33a8b9a8f6b22b41be8825124e04bc38a82fb1d5e2b0c3a58cbb055a0ecc1ad8f3d02be3a123d1c62515a5182611088a289c300447a544998f121ddc6e4881a810b02140518c9b1bd621b445a41b182aa084c11081191145030e3108e74810b030c30481b1010a220c45c83871932102445c836709322192236c3eb0cd211b224cc2fb070e1c54669835b1592099c136815f199a0e1c38a85451016234c46c812f09c237e408887930f2e1e3c3c6849919d113863a6880d1016234c46c822f09c2235c03588e50c72098412f8aeb0646376a270c545190a165c0dd816b09c102160d886091d3202123d0c61f14d116363128c0c810b3d3c47f88fb1016234c46c812f0b1a15140798c7f133e285401380848b1b0bcc6d443b7815a165a12ac0f51a99030e06186090362220c2048545076e0d9c12a8864876f143c46e806b0ac20eda2c5cf2309b9102651a8a21126621a21dbc4c115a213742c981031b21095628588d70a8a22e41c382fb04aa23841f28625181a2b2426d82811b310956111825501ee03e443485c9041d095611183290de6083e54388e4836321b430440c3818606c20e2c0e11a4102163bc87730eda1e5c08880850102347c6768711191d06c60798c388187030c287806b082618241be82f3160e38d411881b104aa267c10781c484ab0df41188e3508260bcc58380f5038b3e0472182550ac6071456e41b18c6e2fda061c50b09ca18241be858b025e0cf43d082311346083c06188eb124a22fa061ced31a960df413d812f076e06c407084c509be0f9406143b787a20f3c47e8d090c4a0ecc2c6841c841f082c06141b183be0df4118833d0362001c31287a3041d08c624584890e9d06c61be833d0462021404085650362347c69a83b70e220b343da8c8e846304443c987970f2a1db43e08231046610243bb8ad516f51e867698d4b04f60bcc2e989a303be0c5c6a980f501c2044410787a10f2d21b61be89b88b171824436858b1e82314474cc3871171314617988ff09ca202c469812f062e0c5407a80e103fe1dcc3cb8111199a22e22c5cc510a1e01ac1be82f3160e2fdc71a86391262162a628c4e5025e31441be82f307660c5c0d880f501c20cf46a589a3022207fc103879311fa1db2628c4e5025e3bb46288e991d793bb631a8ebd86fa268c0fe8ed30762))))) (q (q (q (ReplayFast.packedGroup 6 0x128631282310b121d041d587d11f1e1e0465d8d9909411e060d581b907ca189466a82c91e7a1e443c0841d1dea127c0788ce48fa30f9459e8171169912861f2823110c6219c43887151cde1d32236c4af0a1a0ec41d982c7034e2a742d985510ab21d3c3488ca70d9d089e7b38e4e842f3124365416f86262b742468d21046205bc44b8831046203cc1d883b316620c7418b81b903562cdc10386d91f5a256a0b7c7250b121d041d58305042e2ffc1d883b31b320b1c164816f12b6090c7ab8df701ee04f4249825882df06ac41887870fa224140878d970942079c6bc816f02e211b210bc87906ce29d41138a21042d3486246831315ba21546908dbb907e3eec56e4d2190b21d041d58f55108620f438a874b07621a441638d2110ae33546dd884a99ab2d2c1428c90891b33542468d2312ad12362468e7793521752246cdcb0e820eac182848d1a4625746fb8f35022e39b44514dcb9a46226266ac31301371fdc423884d0136216a583c01100122122189c3131d1125ce45980f314fe2294257831d040e18e4540886086270c4c1bb836f15ba2c1c4b9850311912cc648e8dcb112d25ce7da8b3112e62322598c8cd1cf23ecc3a084af0a1a335429985530aa22d5463580d90ce239dc04b86a30b0e1b3c59885b299ab143446684af060a16b42ac8d7b0802373466a4973900e23041828fb9117e25cc1f28b3d0a9614f406c80df01e231743dec7bd06513eee079885914fe212c257831d040e18e4540883c86270c4c56e4fb786ee348c4674add8e820eac56e431386ee232418983770a071754440431386262c1c20985031d113a760358a7c8a070dbc182848d1b9a3a1a189c37711923a247db837f07020ddc1b78b07118222ec40388bf119e220431283e50e122e9c0e28d890e52152432f8a030626027c56788c50802047c2818edc862713041f28b3d01ea317437083130bc53366668878f19b23a727dcc61f0c4a373448d4fb79d120c141bb836f091a37344654fb5908623147d9c30508a135c62b08d70842f006c10b8878990f0d9c6434fb18a0a27d42984faf8cf617d27d6ce1b13053eae0818ab69f5319ac33187ce9f4f14ec7d2c4c309b9127e3c387d1093d36760848d9d16513e8e31c8aeb15313e7e0e58ddc9f3700f41eb4a778a1a01ac5098a771da610427cbc63300c20fd473d4e8d8cfe3a327c9c67f18dd3e3e6cc88209ddb03e41158328891b261404083ab1e9612347c74ce18c46187c48c448d8bee1d043848d990822251466a891f0c46100c2464cd59dda143431c8cd519c13e3e4c283050756348c46783771b2e18d41118b4f1cda0ca41b580f70452228a71ac2211c69365e0408741075636640878d968093012402386049e97216c423884d0fee2c1c04d4def9bde1b82628c74b0d36192456447ab85f63abc564874b055a19247a5869b0f561fba489c06b0a1a284a0c2c945023e216a064c185019231423ccc6d919a1058e1c08dc701ce06d44898799195a01bc0b981790a7a058a673c8bb0e2a339a6fbc7011bed3e2e55b8703064a0c9c51a8e79024a00e46714f898f02016a7c2c00f0032338a7c0cf3317a13d4e77c84329e970bec38a8f531d5d32ee1828367197629d2071c24f1e9500a6071802899c301ac6704ebf81ea3afa793c7011e4d3dfe31284c69ab31c046ac4eff8dfa3bfa5b2c63116c905fe1e7817e9e97090c7a5402987d200a271dc48b1c7539d63728e74966b38a459a4c5d87aa317279ac7011e693bce0048ef295f71bec57d4d598c563562724c2251c9139ae0098e6a9e571c047954bc78dfa2f1a771c6e91dc51d5637e875496cb142c5b240638c62018a646c0491919078637481e097cb18ac5f24c13839e304a281c5090a05309e3818c269e3b1bec78e4c018df23002774c6f91dd13df61b18a3490df0d844374e818d023a02741c6791d05342e1828d0a9eeb019412c4b7b96f620fa7b9c04d024e02720bfc81b02fe0c5a6a5c1b5189f039c0994985930a2582051cd4b0766264c05189a2956303e407b88a2930b24144988831189e026e384874b0102162404d83b1054e2ac204dcba70a7615243848b950e960ec41d98569054e026c4c24c4f86ee2332586c62b189d2a363818b0c8d0f1a1c4be8a8c8c9f193c2e84f698cba2d2a756c68518e5393e3928e4f10d61c7438f8b191b43005c0078eac892f21ac6d084969633154c58c4f6786ce21aa7aac3670d0228c439f855318dd3d4e1ac8f4d83c608e2487c3cf07aa177a0bfc027121d028e0bf80a29e9708fc125805494f329e41ff40558da21b4c33886b6805301c4104805500513d0631c8aeb075a08fc12d43ad8c722bac1d6809c9e5f08ec12d4f23844634ba77ec5530e6d3bb6286806b1426055408f841099d301ac286862f04c6097c5758ddb01f233a2737c4c1145a38742b384db01e2037c2a58c5c9b0b39bc6c24ee580d6143431c84af142639ec2088ed30442381c1ff844f056d3b4e31c806b0a1a097c13182b315d627b472ec11d02ad38762608e1d1cb93af603281588e87055c11f89ec891b1b543a1848c9d3318d433c897d0bd93a1e1d587410102366448d84110a1a01ac509895a8c37186c20084ea9cef14344f6815302b2046c77c4e758dd617347368ce29cbb130451684db01b203c406f854b0a7a0ca462e87bc9c87) (ReplayFast.packedGroup 6 0xc140538c23050e1bec55b87cb0206049467182211c0a0ca2093c0a7050e2aa437d88ad03861d842a28c6880ef14ec1458899128a1ecc1458371116a1c8c3908cfd06ea0dcc1b78961060a1bec41b8ab70f9638943e88127024a228c7b981a715d601dc02e84ad01791ece14588990a760dcc1ba83710f66070c14588b5128a0dbc3e8c961060a1bec49a8837106a2adc6e687cb1c4a049c0928f7312ba228c5758e35013e01747a083b904c6247c4c1863519aa255a3d9c28b128a0dbc554894e8f3315140ba453b919a23141b7828b0a761e6437d88c7119e070c3b0875f0ab215f43508c6b0cfe2a0c2c947ab8a8223c229dc53b0f331c6c4674609891218223cac4e51e7106060c08cea8833181c301841908090c0649183008e871c84391800f1e623b62343c9bb11a1182624385fd9af6248a29dcaa911890e061108b7486ff2bac5f74377824a2ada195c1c319bd0c0647a882114050b362a4866b0e5d0a2e4c386d71a85079e2ac8c52814f2d440538fb682ff3344384893482c731742f140a7814e32e40bf81631101060e180826b1591029e04081b501ce32e46a583b30772010c09c8cdb119a2304081836f07020dfc74480a71e46079c1828df7156e260c46488cb118a060c2dc861f1c39060e0538cd513c9058e0738cdb036a010c1d98b7d0f32058a0bfc1b501ce0ecc1dc804302720e041bf80a7059a260c3d9817f111505c633c873881470c1c10d832a800f026c051848d15ba1d041d58183051624144188931123a001c44b82230ad621e446683770e2a0ec43a6874b17fe0b1c1648a6b0a7618ac4ad81710d2622cc6cc830512860ca42608c0f01b2335a29dcd371e7e098a003c931106224140798b8f1b8e26b46ec817f159a0c5c2a5853d03fa1f241ef83e70db21b7417b8a89000e256c3d486231c361a4c11b86028517028c04d8add075619e47918e990c6a1a1c1b48a4c8307028c246809b15ba060c466828b10f215ac4d4889685170ddc03586370516225c111898c851724c441883b3076206e40d582c902fe1dda0c1c3ab0cf212bc319897d0da62fb42f7828b1e460da2051cfb70146348c49a883507620ecc05588cf0e2a1d2c0c18b5281473edc4c2809b0c6a12341d5827b1a4624d441a80a307620ecc1648f3d02fe0dac44c8b4f04461bcc56a8bd08147348c4c2809b091a2b7429d88b5091a261404d863500d6348c41a8909126a3edc05183b111320b1c111826282ff03cc0bf8acc8a7718d42868f9700d6284c7cf8a9100a22bac5278261022e1d0a250c71f0aa233da246cf4b10b2026c56e8d2f03fa3c8c41f89a5108511b618980f5040a0c72189ceb7135d0a9e1f88fae821f18e474e409b8136255408788af15ba0a9c43a8d2312ae0c4c1b38c8714622c642a8871d1e150c4e4d68892854f026c189810f115e24a441488c90f2205c617d871507620ecc16481ab1e7a1e545618eaf0e9617f46f7409b854e0c4c250846d02e20a9c189810f01362b742c4853b091a1eac31c84af0a1a18223d5c8bf0f231c543d5448d87620ecc5ff82c70592069c0d587910c3e08c419e85f704f623ac207848d0e9a37e42ac850909fa31dc45f453b87620cf4118853a8c130ec41d982c7034e2a742a884f688db05c41538313021e026c23688790f0215ae10d8367151628846a0832c88db0c4c08782a701362b742c4846d12b615ac48e86090f0326b444b460980d618c428683b107660b1c0d3826302b203dc249456b926220c41d8853b87661f443c0446d87620ecc66a81a7123a1434035815702062b0c4664171854e0c4c087809b15ba2614236861d0c3e18941d98d2312ba247c286806b142639ec20583df128a2d340b88a2c88db11b4250c231067a0ec41d981b90356316c4c1446d9a462424118833d17fe028c1d883b311320b240d5878d01161e243ed87ed091a11b43a5448d8daa35e41f586690bbd11b648485890e9a1564236869b088a16ec569856b07da130417e86e088db0b1c41b8cd5123e36ac286863900d63b4c2708a990c110a9e189810f01362b7444e87150e96348c45a897310fe22cc4028691054e187430f862511622294257806b19d21b2473d82211c0d0a9e69188b512e6227438a846d10fe22cc4508803114e1d045ff83b107660a9c0d5808b0f121fb4246869b18a22b4c18183011995123640285f719aa3b94452446d916625cc430887f06ce2c6464385511d2228c213ec5df08d6136a113c53b1a21026e04d884082df3e4c39f409b95ba026c6dd885901363d54421883d0e2a0bec3d58ac90b72187c1d8827d1ec9043e0b78313125223f4414810f112603cc6ec831707620ecc36c81b903561d2c1538f3d1d4a260a087c3ab0e822b742468d2102de2554189882b0e4a36641d882c7044e254c772810f1231089e1828f571bee04f44ba416f9a4212341898add02de089c0798dd9062e0ec41d98dc714fe082c10386d9037206ac236874b054e3c32113c22710021284444850d095e18e40358a7715023e7c73d8fa3007a08b2250c3b107660f943ff82310b12069c0dc81ab0fa2223c3c08509023e260c0a982a701b230e43a5422784620ec41d982c7034e12841138791953a143425785511b5d089e18287250e820eac40a82271b320b2448a88bf1e7a1c543df8d97080e3a1c5d781031bed)) (q (ReplayFast.packedGroup 6 0x162404043b591c61624182895f0dfa0ed41438c771dfe39b40478065198603dc53581171e86332c588814f14f2093c05c8d97099a142c06b840f02d214bc2824d97882210d42874cc3860a3bfc0328e6d0dfa35cc3f9823b166a256a1dac8e3076a31de03b8856876b25742a383b50446086c63b8952876b29ac47181bd060a0ed466187f2876b1bf43e58d4306de0b1c1da4043808626e263bcc7710ed362e03b8d6d10ad361611087f29ae739b410987f29adb0c146a5c325064e288401c8a350fe5350e185823b1eea3bfa6a0c92d105a1c3c0bec37105f63b241d9833706b205f415180ab1bae3d3269ecba712bd34de337867b001d33a6311840319d1190632086e09a5f01ac318825e859b369c1668d8a95e7132c27d8af30afa0212690c6371bf911e601b847907fd34461128e4a99f318bc7718dcc99e7133408c850098c71c541ad8ac902ba057c6314b2f95c60f220c5c1cf0795044619d8337031604420fbca9b165e07da676c00d04323402675c13b019e34f2356c7210d59318638786e097db18cc5f640eb81d63182674c1091b3a35d477d84ec99cb1c2c32f872699b712cc368438b84ea07ea0c4c38b06b606243a64cd784320c1c1944ccb860a271a65dc6fd069a2e645dc4cb981ce357a1c4c2bb04e10aa61c4835905521d2a646cced09d9310e31a88e495d3113422c868a93bf113422c868e92db13a4273810d19191f6e11d8e6a88c718d462143918dfa18bc57441c3801600cc0968c128087070c2a38ba71b4a0a940218b8b1b121cbc39589df0b2e337c23186d70e16063c0568a030f1a0e441e887db12d930361f28625144e038407a816318190dde1828376994f0b5c6a78258990f00c46c24c83809a3e72357c2410d5d2ed6395870f176a218a63bc6670e5d31960c9812a98b7199c4c04c538e4235ca628c7230a6131262f386f685431c3c394835902fa0ec4150827f130530ee111863504c530e60f581ef069930ce0e88f1f0109308e20186230c092ffe23385de97df122c74d869c97270de416483b0970319ec36947d187e21f425b5c30d18752d4e1218db896a303946af4b45842a096a59bc1091ad92cc63e587e8965f1d6c4e24b2b8e3633da29ac1df0ed113661058dc482c7150429a84d902c52c8625f8b2e95ab33cc641867110f124be119892e80bb017410e803e95530a8c1d84a9d81ce27aa24bc86b0d12125a545c4b315c92a1652180b104c129de08184bf0a0929d671f816688531414214840e92fb18e457c4927955215dc37d8eef0586345476381b5104a0e843b9819f081e141437a84cb0fa106d633f8efc80ef06d403b492385e60bd444e48f99cfe32043388954904b06541d047c38c4a0f9474f8a8509c51e5e54f86030c9207a23cac0ed13091dce25785771dad15b63ed856c8a7703b453f407780ee0eca20cc18d0ad90be67b4893e819319ec31986c8814f172467c407780ee029c06481138226226a064c0c900ee029c145896506de06d407388d106e222dc4b182f90a6615144a88d5712b20c142728dcd08222cf449084af0c7204e4516805312750be606482ab81ce2d52064c077014e032444d80a700ee044e0768aa08193029c03b80c912a2044c073830500ee029c4a3836f1f562d12064c077014e0a2c4b280e706de0a1c0898947019214ec39a80a7051601dc4b28b2112c619c4732865d0cf225646198ea11241060625785ac819301dc053828b12ca039c14388d1036a0dcc08987370a6604e41978077014e24e407381b51a9605d40bc80a10191044e0538b9300ef06d4089807717021e540c081bf890e12246bd4113814e29d4143807701da0dbc0898aa9062e06b617a88c482270dbc53a80a71246070c0df81ad00ee03b447c8825124e0c5c36e86df05e60bd417b82f916560e445828027055e0aac3b987790f2e1f0c08981350832252c2eb894c924725f4491882100ee2e040c0497d94ee25f403b804319be060253bca77065e0dbc0538a75050e2aa4493882500ee060607680a7030129de1b780a714ea0a1c554897d115929d603b80ed0516293618b82f5119d060618b83b905ea0a940c08ddf16d526164c988b492fb2e0403b48f1918e0dc4456465791e21cea29dc3051f1501de03b84c10a76195c4be8c9d112125f603b853b0cae261443f86fd014e0a1c1b78df50ebe225c350897d18f9261603b853b0cae0dc444046578cae1bf405382871309285e3af873b1852279675887390c9a1f424c6c0d9155d195e4c6865706e2130464e88c68caf130464e88ac857b195c15e86b2931b2634053828706de27940848d4a93cb139437c84110dce04bc40288b301ce279450b8551094215cc29887370ec61aec35c86a90b6216b40c8851302ce0274034800b1c11285e4598c9f0ce229b4509c53316a927962a98a1c931b029c143836f0ec21d7c6fa855918a622cc350897d193d1f4622d87d08edf0d9c50b453b8516226429d86fd0ede352a4c2c36f0ede24f66328ad08edf0c143b7453b851622d4093c371119d01de29d837106de01dc09388ab1286029c37e82870ec21d7c2ac86a1130a27ec49e49859bea3b544bec67f0aa629b2093c0770a76049c1b780a7050e2aa444886fb12e71d843d9c55913f5049e0da836f06e21ecc09348f195521bec7588c290aa91f4600b8f848f67) (ReplayFast.packedGroup 6 0x20bc40089a90f1520be40280091a1638a2416c22310551e2e049808d012a2e82070c31701ea03843c5481b9b8e3cf47bc881a8fe70b0c35b47ef80d6047c34b8a491e3d1f3637e871b072e1d823ddc21f1e01050e78f814314911e4607a8acd004e0c723c5c31305991e0e26c87c88d2f142c5e246778ab20fba2b2c6fb15363b7a2a7c4b3012218e43688dfb151514fe1748c570dfa1edc78f8dff1dfd128602f8e16876b08ec5a241f785d219e431a86cb022e292478f8c5707921adc5ce8bcb089e2a2c7c84081810222544d488ca831313044b841818f061fba040c18911c6020445888cb06e206044dc894a836b171c229418192b6062447180770312238c04088b1119635044ae81810cba06d44a983b50f16355c250895f050e0d9c2a985651da106d62e980810312238c04d895f050e29b449381b50a9e13044a041818312238c04088b1119635044ae837105f624b4480882d0a7e252c03b885703ee254c04d895f050e256c49381b508222504260854f14da19c476885170ae619dc19c83370216060448d87c31efe0f9407881df09b634642a58998830314340c046778c4a244c48d454f8a66154476884db07ca246c257897c83ef232c29f894b0312238c04088b11a8225741da895f050e3b2c2a7855103ee3b441b3873512b615962e386a119da196c1c482710ec60ac42cd8ea28a9f062447180811162232c6a0895d076a257c595895a876b06241da453f8312238c04088b11382232a1f7c71514090e96048809703b107de2a985510d2e395476840cd82be0332083c107035204ca0c4c95b07de232c1b1895d010222c417d836110ee20bc0fb88570a7e252c0e9854f128214241d2895f070e1c3c564818905520d6c5ca874b04da05843e643a58aee0e922a7c53f129607dc42b83ef11960d8c4ae836110ee153c4af82e90a9a074c38783c90cee18d42b24677905e23ca2a7c08111620fbc465836312ba0d8443b838705f624045ca85670e1e1d2c56482a904da1f1c2a78ba68acb38044a9453f87de0d8c4ae8b8b119507de1f788cb06c625743878b8907de0d8443b836312ba232c04088b1120207dc4af83870e1e0bec5d3854f0a7e2ca41c28da719b107de4a5856512a60fbc465836312ba1c3c41781f70cee0fbc1b1895d11961c3c4a5856512a615344178791153627444db479187de0d8c4ae88cb0e1e15944a981f70b4e2e8a1e0c6e51d2907de41781f7164a27bc1d2857b16c62b8c71743a58b6612d454d83a5079107de41781f7078215cc2bd8ae3198219ec3378ed0878316bc2d6876307821aec539467783ee19dc3b186a913a60f2436185b08cef16842bd8b2e83ef20bc1de8a9b03ee271433d866f0ae63b422b2c3ef11960d8c4ae870f06c2299443b441b8ee62c9461a43ef87de106c04088b10aca252c0db892d120220b465c80208acb256c1f7895313d220bc2b2895f0cee1e2e33c87390e7e154c34b46779a4625722b2c39913a6357222fc32d064a1bcc7c043ef883627a41b7845f12ba0fbc43b856512962c6434b8afd0e72154433b8ed08d2f1c7c38e8ed08acb039c0db8545010222c409c84dd00a61b7c69f833687df0fbc22f878b12b90fbe299841b0aca117c4ae8081116227a41b78901105a1a5c383828711960bec0db82a907dd1a5e22f895d0e72365c4f4845f12ba09ec39c88cb1d62106c2b280811162174c1b7882f1da21a2c07387c312361a5c183879112be0e647058a9a8d2f02044588cb5064a07c4682879112bd159622f894b12ba106c4f4836f105e232c2b281a713a60a7c1cc86970f172bf439f871f0e3a330c768469792be24b4480882d0a66039c0c18bf68acb117c4ae89e9105e0f2c15a8565073602622b2c94b01020ea40d185650aa61544768871d1b2e1ce22b2cafd0b621c7c38e8b571da1117e4dd88ca8837215c5108a3512661fca1f7c7150e9a15942ae8ac90e96165c1368e3a8043151407381390266285465e8b5f0b2607ac20d80a9020e008422f83ef0f761e2c3c3876b0ade0e3434b4c5985aa0f0a4f4c9e907852c2e1f689c893d30ba44ad41eb8a8a2c2a040c8cb13d2215c0408305137625741b18325155e00e441781eb1efa1fcc0678a4918b231de1e583c5072a026262cc82f13a632da4f4c9bb010225741b18d6c83d702040f58aaf06c625742a689e9072e34f24f4c1eb060a0ca43818b6b187236120f5c8cb01b202040f58a4b06c625742a68c5883d707ac3818081105e0c8c01c87f316d62cb41ca839717960e4c04c824f13d20f2a5e3c54d176927a60ea80b91296257c38a8b8912ba01544ad41eb83d6005400680fa83d707ac284894b0102232c1828b8b12ba0d8c6a541eb810220bc18284511796073c381811f06a22afc0ab8c3101b203dc03387f3081e07ac5a484bf14960d8c4f4895c9427199c6c7408191c601dc42b8c770102252c6c58a13023e14242bb84fd178e103a509c8e300ee215c63b808112960c144178e251dfe27b40328a1317c303dc5f04a13905e02044a588e300ee215c1828c771c4a27b47368eff12821bf46b987f30652350c52b80d9027e02ec50985b49b17362c6cc836a9b17362c4714d9991c601dc42b8c77060a3bfc736821b011e019453587db0fe5365e338895a998719fc4ad4c7792be0ed6471800780ee001a040c8e3076a))) (q (q (ReplayFast.packedGroup 6 0x28fe0048a9a946f002454b42d380120b4a502c00915c527fe0048b0093db00244f6409d8012027204cc009013127e60bb811f186127c611e85ca93d700244438d0b0dfa338a4f4c639096636b24f2c6270c26090c2c549d386c60f2a3a8c5590ea11fce35483990ec517de2fb87f28a9f17dc2a741f78bee07da4e8c5f719250af62fb82bc810329c404046af8d5e02024e2cb0d010126866978080931333e40404391872202024bacc53010125c62fb8c8692d317dc65244298bee10a24afcb5301012576604808092b7326c040495395ea020202ac5f700a9252e72280808c37186c040464f8bee193a4a0ce75010124b66fb8080924f373404049259cc2020248dca890101244e49280809203356c04048f39e560202471c9f9010107860f08080919728fc04048b19312020243bcf090101215e7908080848f091c040483b9802020241bceb9010120ce7748080905f3acc040482d9e060202415cafb0101208e5f28080903b2d9404048179e4e0202409cd5901012046775808080c7018c040480d93fe0202404cab50101186630c8080900b202404042b78bee0ada080c5f70201200657080808ffb315404047f995ce02023f1cc9501011f666df80808f1736f404045d78bae0202382ca8f01011c066db80808dff2e9404046f995e2020235bc7e301011ace4f880808d632f3c04046ab97560202353cbf101011a9651b80808d3f2dbc040467795da020231dcb090101090612080808c1b1834040423d847a0202205c40b010118c635380808c5f1aac040462d8d3e02022e6c5cd0101090e12180808c1f183c040462b8df20202314c6ff0101189e31780808c2f18ac04046158c620202309c7010101184631480808c1718b404045e98bee204a2e8c5f70d6509262fb82488b97185404045c58c2602022c5c6170101120e308808088b717dc35844118bee25a2207c6a501010efe305808083e317dc0f841e38bee1742075c5cb010102562e28080812717dc208408d8bee1ada028c5f70c75013e2fb840e809b25d4040404b8c4e0202020c5f70e09004e33786c880230ba4608400983c6162c1df8051009a116c411800900ee1fe428484fd0aee001c41d4009901a024c04680951742116c41183bf03c6014402689bb106e0d8c07583ef0ab2002428484fc80130efc22d89bb106e0d8c07588230b12013c02580130012004458384830a0e205c02087fc81d7208c009800900221fac2bb88b08083039c29081e3070a0bec408881d00820e1c561866d07de2b240c1810519ba19243ec87d7135e1e3c2a580ea8907078c1978051009a120c27e86771075116e00980090022116c2f4880d06c622f44dd88368bd3116c03b87f903c6013c02580130012013400888bd06e23b241d982c7034e0964191814e88b7004c00480110bd221a4003878b106e0efc14387390e763ac42a8845a8f17004c00880090bd221a41df8801102e00244dd854d1b3e2ecc1f2878a900301dc3fc8051009614342a68833176612bc6a3478b969e20aa2f4c5e90ff20efc0e9804b009a053c06c84c103c60cbc04a809309ba27ac2998837112a1d041d483c48bd313040f180130012004408480e7153a137441b8533112a2b0c45e43bf83c60efc2c5c9ad10010efe0f1858b0026004400488d50a8a2014027804b009a215c41686e90dde1bd46cf8b8b106e1e2c4118b551a4e17a406c87eb112a053c500847b1c1e15546148523077e1d7450c82610d721a2a3c5c013002200240f18051009a14142ac83ef0fd62254500857d08f615522f4c0130012004446a8b8b106e162c42b882f07be15143c581e3011a014402584e516aa349c28780d90fd62254196817114022fec2f48434905b004c004801111aa162c42b88050a8a1e2c193832501b22d54411850b102e2cec416458b8026004400488d50a8a2014049808d00960134434808503b627ec2ac858b00a2013425f84c110ee208a417c0130022002446a8545100a0144026882f10d202145a688230df6136c59089fa905f004c008800911aa15144028051009601344178837169a208c50a84db01b203cc25f880106c60c9c0a786e9034e232a417c0130012004441788d4919731a4282482f8a862eca402c1e3012a024c046880500262c1c4178b7d100122c641180510026002402680110fd60a1c37d89a10a0a1d7437a89e4912b0a1c57e482f80262c1c3c5851500ee20ba43bc6fb0a0920be406804f00960044417825904c218e4249482f85d220ca3feca190fd104de0e081368f1720bc41180090022004c46a878b160e1ff4028804d09fa15640db859281d303a46a64857802600240088363117a2e2c41b482f80261e2c58381e30012004465c88d4900b0bec5d047fd80260044004854511a91e2e009801100122354025804d02ae320c0d380d90a8a01440268b551816164a0f1c805012a20bc37e809303c63e3222dc45b0ce220ca0f1c805009e20bc37e883b0096078c4008a190ffa1e2c41b88331d9e299c415478b900a20bc374836313620c9441581fd100a20bc38080810dc6390c39c46438dc628c20f1c78b100a0134027834b06de20bc37e883b0e2a0bd41ad816102be2b2438080810e06208c419804b1022207402082e904c2096431a863903fa20ac40b831b14a238e473180ef07c6078c3218998905f) (ReplayFast.packedGroup 6 0x162425c44bd8b1212f225bc589096d16162c485848b0716242c140c38b66030a2d8c5b1018516be2d780c28b5b16b406145b58b6a030a0e8c1d1018507560ea80c28397072c06141cd839a030a2b8c571018515462a880c28b4f169c06141d383a6030a2d0c5a10185142628480c28a0f141c061450d8a1a030a2cfc59f018516a62d480c28b4b169406145ab8b56030a255c4ab018512d625a80c28b47168c06144b18962030a257c4af018516762ce80c28b37166c06145798af2030a2bdc57b018515d62ba80c28ae715cc06145778aee030a254c4a90185154e2a980c28947128c06145998b32030a4c5c62d15ed23064d488c091df15142c7482b800e24e23fcc019002e003c3ea458b8c52102c2c5427f84fe030c20980851262189c2458939081e262c3fc8a3f11b220ac206869f0b961bac1208701013920ae415881980ee21323fcc40f0ff23b043b1427f84fe122e6688715118109fe498848b0c4a09fc494448b89160f7c2438485083909fe49c80850b1209fc3b9c41b1269122e2438485091624a4303c6251b29122e042841b126a1c144984421890e12143108d94883712242428420810b02140618489090a106c49a84218a86163a20dc41b1261021604285b9125224c421086dd16fa1dcc4264421810a170436e88ef0106206424384851222188c18a831716fa371c21080231bd1106e04285b912521b742db89dd150d021604289290c3e2e52042c9310c6a122c2438b950c0e188c117891108361d04515877313da0212515cbcf1099106e49c8a2b0ee6213403b860908362362515c0c31a1a14cc6ab8543126927b61748b848ee718d4286806b095e34ec21c80930ee624e400388d905d228ac2f585d88ee712bc56289ed0ee508c61be8230979f1ccc4604b95890e122c300495b8e1e0bd44d28981199e111a3c1c38712b5111e3c18446859f0b74167809c96372b9c11f8b1b14912dde5ca804c84f302bc13c4b1185b60d841e1426585f60cdc1ac822f04ca0b1256ec2c104912b6e31c85d894d32c5c14c4449861a11224dfc65d12992546109823d0c4e273a4a7c30704260ca24a6c54d1bc9252631a8bd0922f18dc58a48f185f6318246fc1cf1d79231e78e840c9003281440040c3918e26ec06148d5860a29246098ae714e62ddc0a748ad860a24b240bc61500d6205a448c95f10ee01ac206487384860ba45cc8a7313110abe157869c905b17241ee45c38ec61c844e843a58392281218fc40b19e509fe38d882c83730c1477640e3881e1d72061c0c3074a0c7c456808511be3d1c448894f0b8623c40718223129226fc19181fd06ce21cc46381b9129a1c6c5d586270bae103c380867f133a0e8454b82bf158a09842e58427097106e617d80bf066e0ce452882350466040c13f81a7035606e40a78adb00d60fa448b427f85f6187c19b8233046a29442dc85e1017e0ebc165827f06ae0fb40ae8ada863f3d1c44880e304460e942e1831f137e0c8c4a780c3022e24b4042871b0dfa3bfc58880650496093c0a780b9129a2be436981f10cfe1bdc267801681c73d1c44883a5025e030c46f8a6b01c60ca473688d515ba254453486fd1dfe295c6a18065027e2bb44a64a69874a3d1c448894f01c60ca406188df025e2b741438a6b1cda235406c88c7115a23c417d894d0d562524534863900d6129c12f4a69929e1f0c48b40e39e8e22441d2894f14d6030c37986e90dde0c1418388d500be02144a68ca701c6092412c825f152e1b046da45c39e8e224451a8a2114d2170a429c6270b951aae2e48452874b030c46f807710a5038e31385d70e021aac1d040c3929e3d1c44883631efa2f3c534894d05d2274c1e183a5032a027405880b9187625245e98309019e0c940fe8bdd1dce21dc2a780e3122e030c1a84bdd813a253417483c317ba189c504840f07512f761248c911732245a5e9c94f1e8e22441b18f7d179e29a43ee80fb137e392c62582490c4d29a67a3889101f229a25e7cf471122253c1b18327065a0c244df4bcb8e3a03ac316865a978b189c17486710c5a1b2a5dcc18318c51266573815686e716e41ba849906e6374c1d84bab8e3618ac5d2437586ea06ac1d94ba5881e189c465c75f0eba1b2c78381a3056a29c41d0482d881e232c4164ba18252067c0c983c6972b26240328a7296df29cc1e44b65872e14fa5b1c11b06952d5e12189a096a7046c04e4ac382122b0a5a7c25b048202725a2c1c501ea3172597c65d175a2bfc4b04b25878a0acc0c980b701392c8607c8b199442006a586c2e70ec92c2632e8c7118bd00260048c768fdf00243f741438012050a2b2c0090ac914fe004853e83ef00240fb441b8012106a583c00918652c060048cba95f700247cd4a8580122a121bfc00906fd2bd60048fa2875b00241d64af180123d024a0c00912812bb60048e7295d700247cc48f3801223ca573c0091e3d2b8e0048f0e90ef002443b42478012091a3e2c0090f8920ae004882a902f002440b48138012204a1a9c00906a52b860048e2a956b00246a448018012200254dc00917b91be600486f8952f00245754a8f8012338a544c00917a50b4600482d087af00241eb43dd80120f7222ac00908a9293e0048a4e88af002422b43db80120f6a225c0090895275e00489d694e700245e54a438012290a538c0091771)) (q (ReplayFast.packedGroup 6 0x88c4d28882909b024404686ce80c301844ad444780c2111a070c06101c120de0308bb886e701841b9482b80c22d120bec06102f9206e030881a8043018401042cd80c20b323fcc06119550a8603082a0800b0184002416380c2058a3eac0611f511f3e0308998893f018424f47c980c2260a322c0610c891e3e0308d788f1b01846bf478980c232fa3c3c0611a1d1dee0308cac8eef0184501477580c232c23b5c0610ed51dce03087748e4b01843c746ff80c21f3a358c0610ef51a9e030878c8caf01843c4408b80c2022a304c0610f0d181e03087c88bfb01843bb45c380c223da2c0c061153d159603089b28957023c25585b10b6a14242c344a38af216c2244c4a90b69110624484a30882159444b444188821bac31a82e9154617b22b2c20f03fa2694466453f924a090c596840c8a5b090c47144a38882083c38f871d0dd6005c00c8afb0bda18d45e0448b81da0c6a244c223041d121e0ea8a7288831c7c38e8cf0887f0d8c525420f841e10fc38f86eb195217bc31a8896887f1c7c38e86eb0ba610fc00b8019001e0f5c64085f2887f1bac34285f307be03cc566443d800e0a1a107c6ef064a0d8c3758287000e083a212c00718f50cce36e83331845106e5aa8a2d0a8a0f7c28683f1896210ca1bbc6bd04fd08a6295852c830b18d4114417f907a01dc43240a78a9a2534271865d014d020e1118a3f07320e5c6888ded049217245e840638a861c9403183971aaa1caa031c0630106036a031c8b3072e020c03188b3098226345b040838a86298c1b0806309ca0ba404183c9187602c462683050dfa2ab4712853f0242319206dc2e907850226173809905aa16042e18564810f0d8c57f83c3078a0ba416a89ff12d21d8a031c0631156021c45a83630e36195a043c9bb1139018e18286fd155a018c043809903423082043c063060a389432a83c90ab23852031c3051c4a2ab41748de118ae2c441b180db013a02c461d806306ee020c0c28e3512ae0eb4042ce47123d020e2a18bb480c72f1c4a240618ee6121c24485fd00c2018c2bb860880c7018c04189110c46018449a8b950daa261a041c441087e10f40448087010605fc0428d0682ff20ac031408589162364003893900c602144458077109a01ac20d817f0a0e018411186371416098c1598249060e172468285f107e210942ab85ac8917141c0308485091628fc304448b8a0e1214303848b12721bec3b0876309461bb427f8123013a1aa449846078a0e01ac0e981570792047404c44a38836141c24589390ec21bb4390872309fe1fe409484a3039a030a20dc50700c6021444583050e06309c20d884d00ee23642428ab514e608fc6a2448589620754061441b80c602144458703060a047c55f8a570fa905fe283841b00c60214445806102fe24e437d84fb099a2b8220dc4850a0e27dc27e8063010a222c10c841b018512162838063010a222c6138c1b16ea03ec01d802d0866106e257893080c7018c498421999d60ca2031c0631252121c24282190c0e244210cc21900c224d420d84ae8433018410c89110c12018449a86a7106e2a5c32e87010e0e1ca210cc06304310c064ff85ac84ff15ec3b141bf8816141c218406380c6244413f888b012a185c1118bd10bde122c49c8931081e1bfc4638d3680c71844220843f087a02240438083037e0c04314840b0c7608f43b98507091624e4358857709f6132c26683db00c61fe2460c22314d51f5607c87d48ee701843b948a784462eea415c61f0b722e5240cc4b5147d18260bf8938865716bc05c85ac80c32c3446c832b0c1224c403088a7000e24e4210c6fb0aee3452030c32b161a236430480610aee20aa030c32b126220642d684af1222018458688d9088210fc21e8089010e020c2108d07000e355a40ccb0d11b20cac30485091031229e1958553170920be2a9873e865720bc195884c905f0184042888b105e23647be8363144224cc3ea482f837a337a378c4af0da50866378892880c311040418089087a10fc043806112221bc4683848b12721c6c10c46f1890e12143034219922624c2030c0611182222a030c2190c2a0182118c5771835086658688d90c56184c49c8231114d01860308b0d11b2110421f843d0112021c0418077013624c40df884d012a3bdc382830104320c7c57d4061961a236403b884d00c2142c304458b8b9a08f42c54061961a236403b884d1272110421f843d0112021c04186f1105e0c2418387d500c206fc180840b09f61ac421b857d07e61fe2417c9390de225d441748ef887210dc237800e905f24e438d8b0d09121214498840f119619fc3ae87f911de15ca378c441087e10f4044808701061bc40df8301081620bc498432b961a0cac46c4b0d89122c3424288c111160d8c5e7873b0a66163a5e7c489090a1c7438f87f90b1e14cc5e94b0d9182222c1b18b0d179e1c7c3fc855317a71cfc33f8930979f1cec7588b858aa21fe2586c8c111160d8c38e87390ce224c2583c5770eb92bde04e8a050c621b423cbc50d03a616d2002c0050f2d00860db802085531c541544ac584fe3032515c0471ef50dfe047837e93db18e44f6431f8a160c7a4eec1cf1619032625280c88b67024458345898c6a3012287c5890a1d14562c485148a23162428841d98b1207620edc58903b515562c485548973) (q (ReplayFast.packedGroup 6 0x1a4420085cb0c3a101c052842308ce1f1a203c561154a1d3c36b871109ce101c3df892889eb074c1e444918ee6319a247c4a907f5106e1848eda8627171c177c6351f2106fe332865f1b12371c22340d181da267a020c0d1008201dc42e40d181a206fc4b240d191d20344182804110ba26c421f83631efa1f74557828701a6033c49682ef1966251c38186f70c9e07c439e844f15450bbe1b1827995ee2b820dfc8e901a2258c13c81be85671c0c5398bdf156906fe468896310fa2604174865d0cce25641118ecf0c6a2e72068c0d1037d07766af8020837f010442e807711d22564073822312c618d46d98ecf05d225944df8b9c81a30344343896481a307741f2892112ee010442e807711d20a1c0ee83e512422bf429980e716aa251c26e84bf06c61ce432e8eb11efa0f7c0df8c5f03fa0cb419280d10fd600b46c38263056609220dfc62908160bbc28381bf0b3613ea177c555036e148c247813283bb010442e807711d2039c27185330a9a22544b24041921a20e4189895903ba1ba4020892107ca1894343896512f621f446a8669132e19842e4413d880616e41f28d35175e38e43008acf031a0ab45698bee8083077403582ef0a1a142c4a384c10836024c020813d11d215140de84db0b2e0f7c24a89770869106e0ee8613116e258c087887d05de1434189895915422e544b242ef80d6077424886e91cda0c4c1778615145e183c4d0826106460b1c6ed81590132069c3b842ef89ea251c03581dd0dd239b424886e50626024c0208a2f027a3d0c31c8e110fd60ca411d80d904b207ec14482b108360bba27ac96303ba01ac3748e6d062618e451784f509f213840ab8e11034e2b6c16382e90ee30ee447441dd92e22484035877107be287c0ee89630d5718e4257843a83bb25c44908a1f062625643b883ed07d601ac2a286ab12ca33940ee8ddb02b21cbc2d9866703b621bc43e41dd921a20e406c87b51f4a13740ee84c50f9d2af634b811f15791aae4b88921143e15143b883df00d61aac47481bd0b2e12544bb843a943f25c4490806b0a1a142c4a3854516aa036450f8965154222dc1828b751c22045c0a78abd8b66290250fc545062625643978667143d2a863558b7311d11dc64b889210ee22a84286850b128e13042a284da954301ac30e831312b2187c4b18a95154208f43da8ddb02b216cc04e4aa1862625644b1861f0c3a01ac4d082611c222a5c07b8dda952b090454a4a55860a090c71988768ee325c44908a550626256448688390bbe1dc46e74a55862625644868839132e136c27184c3098a135c07884d5143f21f4087896289ab19a433084d4932f1974299854d132e25924b8c31312b2243441c83e50c4a1a1c4b2828709220d9c43e88d50cba19a43308a830b91235631283e50bbe3a7c3b8c5e51a321b6c2de802301be136c3bc853d0a961bfa355c3630921190631382430f15172626d84e30986131407884d709ab08043e7431392c619044b2877109aa230411181b90fd617242f88bd107be15341898b4d128d06e6111800d00be12840dc825f05ae0922320c77109aa23044b186ab0c8206e43f54641844619e435585f512e21faa26ac2230c2e025446089b309aa2f4446884a1058e090c45b89631d920ba447444d5812a08f448b87ea827b11b470884d5023602645ba8e1101f204f452a87ea89ab11b470888d501f21fac522823b14e60b9c7ba446d81ee045c46a43138a1618cc035831318761fac54b8ab3023a19740ab8e2703950c4e035850b0232018450f889a859b0b346e3846c80c3243441c8c0112ca36246e3879108d2152455084d500c20c4c16640619072234417a870f1302190403044699b8e36243958bb30e5e2af43858469062a03842234c01984a355a5fdc0f309c52406409811712012fde54b86ce97e31d7c25a8a7097cb188c6b54bdd8d4234542bd82d293a3046c0a743738c3e0dca13fc9d104fe02625e9c5ed08de1b225e7c7090e562e2429984b519f616c25cec5ef0d960b045ce4bc78ae6038a402c2231c262712400c701100a20025dcca05077609fa5dac1cd0af2030a5cac6671c4d2e160ca81d896c30bac2a74b4583fa2bc2586c2c716b12a261828f2c8d5b0ad41588da90d5913de31c82e909ed276e38185510a46132c5ec8505023e1452243ca89090e2b822b2c20907d2178a19fc36f077a0eec0ab815902060c8c4ed833e838f071c2b24b03873628fc04c81d507952bde53981d500112b960af81610f9d2b861e183c5039a0262566c39b01312a8e22c8554874f18c420783a693ab086c121862713a92a7e16f8ae494030d9c500429d853a0a5c057895b832a256a519c5e118be16dc46c427985be086c1b08a89162228cc539839304f1298e0a383ca9497141c2d642d385a61b3a505c1cd03aa02723b7c2870edd280e1078cf693670254111861714162c0c5e849998c721b2a4c6c4af0871260e25a80c282e30d8c107817092eb12d42d58b6e81570bec1b88ec9076602ac150495b85760272378c6390de124e637d85770ec124d62bd875b12632a5c368452d8c2614b2494c7e70d35244e2a8855308492446107891291ef027435186ca91c707540e68af691b30c1430986f6802718b400940e38c56038a463c923062d222e1b1832c88831c6c57e420f887a110445c820f03fa) (ReplayFast.packedGroup 6 0xf241cb8963111a250a168c1f70ee2026413081c7042a091c0288b65042609440a182e7020607f40bdc17b111e03cc3ce417b85a23e1c0bd42d1911a2482128c1c70286074c0ac82e7022e09441098bda84a3071c0a181d302b200e41738117048e07dc3b8809904c207f43fa82510fe232441ea4251838e00e408b810303ee1dc404c8261048e18dc5e187e0828709440a182d1022e09bc06c846d0c1109460a182d1061a045c55681f7069627b428782508287050c0fb87710132071c0068211069227b45b2850f09ea25d453989290ec90d260e38215028607dc3b8809904c2091c028850d07920dbc1cb889512850b460a181f70ee202641308247038e0d245b7822505a210bc2878499896a01421a4c7f503ee1dc404c8261048e0d240818baf08060f563f0863900350d263fa834b06de0e5c3f588bd1932094400d41f7838e092c11f8ae703ee0d1c1e442d1806a242a0fbc23f15ce00243d68349072e29cc1b7823f15ce055c0e3826f0496091c19181f71136225c3b9854f07a907de11f8ae704de03640e381fd173e07dc1688aab119d07de13781c706462f6c01c80d90496093c12381fd14720db40fb84988f5b071c11f8ae704960f223cec54516b91dce28482508ee30e545b14609838e07f444b8499955623321a9c6fd072e2d9461083c90b06074a19dcc2f0b690b9e524849884df2924573814e84a329cc17381c714922b9c126814f0072121c4ba8765051e24a2126c1c7049a0194539834a838f09bc12881c70fde24720e3c26f038e250a128c26f038e250c123860906762044128814f01b2055c1a987030a1211441b78413009e3db2304c26f0fda258a137c1c706762044128814f01b2055c3f682e904c618d413789470082226c46889590a120bd4530896506320b4471b426f848e0cec3b8881104a2055c0a782e915b60f24027834906de036413787ed06760024408825102ae053c0e382e9079229cc1b7850912ea1d940198917179e01fc1b2894487ab013c06c826f9eda143a0e3c33b102209440a78771045e00243f68353048e1dcc40b88b70776098c0e3892112c638e45b641c7867620443b9881704de23340e3891c84df094419d8009048e0d4c3f687711022053c0ab8773102e22dc1dd8a7306de139411789750eca00cc4b589171c7201fc1b28bcf123d071e38a82470ee208bc408833b04a20d4c0a78773102e22dc06c8e3914e6027c1b783ab025e308c36e83d50b8216fc4b58ac906b605840ae82a91062195c3048b0f0f5a1e742a581c704dd25ae128833b0012091c1a987ed0ee220440a781570ee6205c45b83bb04c629cc1b784e512ea18d45e7876512ae00cc168892980fe245e23e84e691e7225c31a88928dab1b5430148b7845e0f241a782e904a61e3c48e8e3912a91e3e372878e84a31dc419d806504a22dba40bc06b0a1a055a3b9c247067600243f68817116e0f2417489631bd6258421f8772916f0dbc53983bb0a9e22564b18c991199205e27288110676205c53980650a1e055a40bc8110ee20cec3db83c91dba09442878ddc90231dc411f88108ee30cec004877101320eec5b1481182360d1c3db809c86770cec58d47ed86a63bfc1cb87b68fa3100c68b47c795ce237c5a981528f6b15145fd478f9e6639c225bc03b0066242c25b847308e22ae23b9cf4f112d1d3e3fa87e11f0e1faa230c5230b050d4e3a7835304b22c6c1a083c886a702640e4874f0236053c06c86e906a6094c3798461007617c418282e9112e0ba417883ab14362c7c4aa446185d20c2c230474f8dd21d3c1288352848f23cc5bb8817048d1dc612c874f96361be60328b6e848f2474309824311e6233412389430e9e249c37c835106de0e5c032811712c6096438a84930e96225c34882f5102216dc4bf474f923a091c206892512aa250c1828dc1112d091e1218a8d023e0c140f08247112e25544fc8b430a1114b649289010a5a204c0f08927081a01941618f728e7b07440e5809c837f06fc3c444698a8611a2389c9a911991a6e37d850912721d74195869b0b5d1c463ae87610d3729c416188248d0f154c2a88bc08c7f16c42d7850d0975183e16582c90bf908e630e820f1cfe08e42f785f514be188c37985c70fa224720dfc1bf145117ee2d885af095e144a27cc4af0b69139e22684a90b62068c2c3446785d230ea203c50d17a90e3e25786c8871b10542c74137826e00041c38deb119d0cee16a8ae6833b14cc32e8c16826f00041be8387117200041b7837d070e067409b8843119a0cec313838d014a07f44d18880871b0ba44f387b7169d0cf611e8454867722e406d88cc8663089448b4239812a17ba09bc561021213b4200800106620cec117819d09d21b5c69886910b960e341c78f5d026e022c3f687a90db608e40ef861d0d3618fc2f086170c4e2552198c6df066213a20cec4c100020e1c1be856115a23cec1988335067a067430e861f1e9e220445c88cd1b66232219ec6d50bf634c2052c3631171016617489ed0d9601ac54c8adc800335c42b084e5067a3d844b58aa50e9e2b1c08686d70e261c44348833709ce08bc15684010bfe172c71d861d0b1e0294304808b12da1e3c3be87a908ce108c02c8001047102962b08aa50e260cf42728f610e9e1c444b5810d158e0cdc15686d709ce17fc71d858f045e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x163418d81c502c500fe09d811f00be055428588d704de1424441803f04ef204c5a188e0807f04ec08f82770dea017c0aa826f110603cc2858509029e1c0c027850514c2065c4ff88e7013a16cc057857d05ba00fc1a542dd827616cc377805f0682396c54282591336089439c8eb100a219c463d42778276047c02f815504de220c079850b029e1c0c54684511482290c057803f807e310c250403f91720bd4470831903fa081c01f8865035a0fe2137c703023e295c09d8305125a2adc7a88abf0a16013c0308e6d10d1018608f84cd01ae38fc0cd852f02d1017613b86fd00ba0054185823b04de23144a18b3503fa2fd41a4405d80ba09dc37e8061089209bc57d894305a3097c12c86fd05d62cd43608a710dde1d7a030c06105ee24fc1ea805d05ba0f5c12182e705a239b444742e784ee3bfc047805d05ba2bec17342dd80ba0bdc13b800b061a045c53d82dd07fa0b9e578894285bb017417b82e708de11dc127824b0da6250a030c05d05ee09dc37e887100c20c342248eff118a0b7417381ad03fa086c1a442e780160ffa0d6c44f08ee01e4534406180ba2bec1eb887104ee09bc4a1805d007609dc16f804d15b606b45ba888e80bb01844a186270c720b9c438827707020b44447830512f63bfc4a2806500ba1fd408b80f7029e23145c581d080bb03e402e438184220872173c061128618e448a862705ee24fc1c0842f192207f4173442f84ee1bf4224821d03fa2fd41a488c48703245411d824f05cf09dc1978b4b1922199c1038945111e1c6c5358b7508b627aa02ec07500b9018613b8741027623741c0842f1dfe023c032843705ce1f6c16e8e2104c61fd410d806085cf10dc13b8eff05ee11b42a7800b05cd153e13b8eff011e250c54b80650fea28e408b8f4301ee053c28781d088db09dc77f806515320bac4a142e780ca023c4a18a9704c62fd4173445b81b203e46b1888e886f09dc77f808f1122250a217c30d06161fd42178871048e0b7c4a1442f85ee24fc1eac305111e0bc44ec4381928609dc1c08eff160227a40498242870301ac13b86f3060a0e444478093086e0d4e6f1850c85ef09dc17b806b0c6e2404548809312860d4c4f48eff0de60c3419887f486a709dc37e806b1202024c575863707ea2a6c2158eff1c4a023c17583ad0bd61b4a1a4c9a5111d0bde13b86fd05ee0054185823b042a09bc59a894285ef103449282770e8204ec46e82f70fea2304030c061111d0bde20682f712490c7670c80bb1c3d0bde12682e7911e0b460d68277928e04ec00388dc8463019404e41ad809e06b46f18509046106b60d689a684df017c032826f0fe9018618680611dfe2c9a128cc231c7217043b441f78dce0d3a030c117061a05ec0e3806503ee018437e834f04a20dbc06c8276858b18d449a4277862e1b7417b82f5009222ec43183b307620b2440d406190fa16cc0a780d91ac62564030896283ef019408b80bf04f607dc41c890d0b66053c06c8dd9062e1e4453f82f70ed107de13d8065017e094406c81f7139a174c40388bb063a0c5c17b87910ed1094608b830d0dfa09dc1a741f781b227347a4417b84a205ec43581f7135509de1b78f6a83ef086c535417b84a20c3409d88d7025e09dc0328eff124205ec44488c1013505ee13b81f7123224744fe817a84ef0944186813b11ae09dc097809b12423bfc48c8117009e07dc4448f4301ee053c0d381d10a1e15146348e3e84ef23044d5426f86163bfa128c1ef123908761858d4305d63bfa0f7c9ab142207bc31a821d060a04ec46b812f16ea03e404d87e1008208ec37e8b34843b0c1409d88d7025e019410e41ef8276235c09781ef11120c14128806502f60872128c2170fc2093607c8380842f08ec109825e83df071c10b81ef01b2273445f421780ca0bac1318a9904c207f43f0822f044a24642dc8c5f0cba085a0f7c13b11ae04bc0f782510236072c0a7805f0499094609d88d7025e2a5c04e823f04c2388c126c17b0fc20c2c10eceff013624820f7c1ef123208740fb886b048e1f8411d821104b5091e02f8bf2843b0b7c43581f7966622fa0f7c13b11ae05043f08b0d0941071e09d861d0c46187c48e88d7123205040bd81c70fc2089425081b9058e0bac54b8889023607bc591814e83df1e3c01d80070bea378c4908d370aea29c46f941c78c46247430f89190c3a05ec09d88d711820c3408b8889000e248453d8a9704c607f44d288be82f7019402f81410fc20c3477f89210276001c46b4143847e02720a0c30b0476085462283b505620b7c5dd8274827704ec12681c704ae050437c413b838e091c0fb877102761fbc08f8703151a2cb4027826f05ce0d2c52b86f50a0a00e4284839708aa161209dc1f70ee202640e3814305ce040c08b8251027605ec01c84550fea22341a987ea82f704ec128814305ce045c0e3817b044608944078f4f0fe905ee0a1813b04a20b9c08b810303ee091c0e381fd03de27b45b2874f044205ea0f7c14311be1f1c0e382e7022e04ec57d8251048e024c0fb8771013209840288433097a1134227844b043a0d4c1c9845b04ee0b1209dc2510286091c04981f70ee2026413081c7001a07b40f7821505a218e409d87c711be0e4c71282c508b6113c1ff84bd086504ee0fb877101320984168863904a2050c17381030276) (ReplayFast.packedGroup 6 0x12bc2d641558c2a162a05ec85f10ca05fc0aa800710fa2a2413a839d14e23be410e8347047609343f480f714d63d0c665814f03fa142c43a80b90486093c04980bd08690876432800710fa1bf40bf8449151232bc10e427590ca001c43e86fd02fe0c141a781171cda2cc210ecaf110f1055642f886b02fe0c14432803f09ca1034003887d1c4a3bfc736806519920dfc53587e90476085c10e815500a231141bb827486ff32bc1918f43022e143c39e814e86ef21f437e803f09ca0c143fd84590e420d74311813d10ea171c4608e2c86bb090c4194357939a218a1a4cc0317090d1633a8eac8687068c23041f9827620f20f9c7350e3a1164315883b0c5e1acc3ae838903f2005435281f3106613c4268434180e201bc17d8836867718dc131431d94160f2218dcb6114e50c66259837e85ef140427e852b0b090b761a583c918ca07540c9800b002a08b412c8af100d90b3e2e786590ded06660cc8530857b0e545398099172d09be31c826e82ab1734419838a82932704466411b8ae615442d840bd87be294203ac09d1df207441f881570802360a030c2430c2600fc2728eff14e21bcc1a586af16a500ce030811b05ba00cc05e8075029102f616e803300c20744032811b007e1304449850d111201d40a780d916cd01d6032808f0fb60b3c0e8811702aa203c1218e2100ea0af405e403380c20b740e88065011e046c097809b11361bf401f84c11126139444b8891152e12d404980bd08f227a4444840305ee00cc5b8814e806700fc09f80331c72295c407822f08910bde0e8833a85bb046c097809b11361bf40308eff14e21bbc3af87610af602743548896857b12c424c41ef84760c2c0fd8b350579058e533889882871c946d1411b8286089402f800b0ba6018444b88f303de058c08d81cb029e00ec02e85f5073e0dda0a1c007028509be035850d1319050e030889b028608ec407830d022e29ec77f806503a2225c25a8a97152609bc03f80bc84df174c44b88f3152e2e020a1c89b0dfa1124407814314ad07be25083b5101d058e54b81410942203a0aac11b022e019472d87db101d0186030812f0286026c0aa834703dd0556030803f0206058c08b87cb101e225c0aa8091025e018401f81430136226c449811b0ffe139444880930c3e04f4444803d93d200f41d641ef9136018401f81431126046c08b87ff09ca0d0c44b8b01112207bc310813c82ab04bc03081430136226c08d809d14e205520a1c11b022e040c01f84e504de01ac31b89011522024c4078225063a050c12f426f89ca10344448bc31249058e37e888d1135055601f8061020604bc04d889b0dfa3894377893c80c300fc030885709ca0d2c1178a4505ba0194173826f02c6055405b86fd069e1bbc186880f0a1e3864449861f0b72180c34887b30ecd0b7616e82e781b215145aa803e85bb018476e803f10ae0d2c1178a4509ca09bc0cb805d0dfa3bfc37986ef061a1d9c407869100be05542878331112609de30f8aca84df00fc2728153029e01ac287416380ca16cc0a7406180c2090c01f8881098215140b184db0ffe2e2c44c85b9112616dc1ef826f07c222246778e5884df06f42a284c109ba14e407880df0b01058e03081630a8a090c117803f098229c42728093184605ec26d83df13d2225a0bbc3570db20d72030c06102ee203c22486fd00b905de52b86fd02c700fc7a2889a80c300fc02e8a711de613947b8850e80bb001c44d403f80ba00fc1b789b90039017601f805d0e06047c284806102ee2a3411f82430292290404e88170346013c60d414980ca07440ab406180ba142401f8703023e30c477981d10682290201fc05d0e06047c22886f5007e14240bb84ff186215e40e88edc807f017408f8857069608bc228801d00c216e430f8605080200fa030c06100ba11443798fb30a1605dc1988f9480c3007402e811f10ae0d2c228804f007f1ecc1a2401d80ba1c0c08f8a57027609bc441801d01b200fc43480390076018446b81630a12052413b804f05ba2984228834b11ce1bcc1a28b4311c221b42f887bb150e17cc1298369096e1a1476e857f18f509de09d827685bb0dbc09d805d003a1c0c08f8a57007e21a40b185090a8a0524030803300be036402782dd0a0a15645af874d0b1e23a424a8a7111ca0bac05e42dd8a12007406c82dc82c704ec02e8703023e295c01f886900c2007402f80d902ae058c7798195047e090c04e804f03a22d2416ec5451d51058e08f845110ae1bd40278b4880c3007401d803900be047c09d86970a1601844708e190c6e348452180b708763b743638473097a072a030c05f0d2e007401d881d0a1600e408f85b900c211441a586f5045e2d242008f8280c3017c7798a43032a08bc11f8263013a187405c84330802181201fc05d02761c0c08f830d165a13345b5822f048600fc03586970a162af45208a4319e61d5405c84011e6e18dc1318c49087500fe09d805d04de220c00e8b2d048608bc38184cd061a036408f88d7009e2d2428285090ab215140e38a6111ce2d0c470820f0dee16dc302838d14290076381811f14ae04ec00e8869061a2cb45b58abf0486142c0278060803b04ec137888310161c0c08f801d00be053c0aa85090a16235c01f8091012e08fc5208edd05e20ad412c826103fa089430e88e107ca)) (q (ReplayFast.packedGroup 6 0x924542432186c60c84192822106fa110438d87c515fe11ec7be8a17151e28fc1cc80d303aa2a1412486f70aaa0efc728432186c60df438d86e906420fa47258d87005a28fc6a7826313fe1d821f4c30906c60ae407d43e39efa0d8c1118d61141e1bcc1848e4907ae17c2034c36306fa21bc3d88a5d028e01a451f42b986fa2b9c1cc8c5884e709cc13882b90b890e561b2802686fb0f1456683ca850b1ccc7a441139dce04ec020811310b90a0e0728d62846f0d9446741e58b7202f42dc86250bc6100c3128acf1c72100c31285b90c020ab4100808b080616e431280490c02177c20e87a30cd21e1c1ca849e830f199c0b9c9811101032e2dc8049000e04f2063ccd50771031633086690e4902f63128564811726e45ac82c9037a189414283e907c60f3c2dc80bd011635446a9818f030e165420a8c8b0c02031462f86610e4a1f9415740c584020a0c11b8a2b02e61e9406280c7068a1c9205ec6250b720bf405e842e811716e43128049050a0f3c1f48b5905920b2c2fe87a70cae06f41fc81e50d621f7c1f187770cc2317c1008283046e26bc045837d0ade165420a8601068a031c065817287f316e4312804916b20b2c16486b10fbe06f41428c8b1c72180c20a83f90b2a1d1c2b7442f882a180217ec42f0b2d07960f282fd046d0fe614283b3017b189421984450b72012421b87a707f22fbc3a3874506fa164c2ca851b082a1b8464581e501790fe631285b90abe0fe42c985950a3a146c20a86e103ca322a21bc7e70ef61a72219ce3d093610be28c859487f3063c1bd8595082a02f2045c4030c020ab42ad80490116158c32286570eda0bf426483448117100c30082ad009202f451587a90992022c1cac4eb031a24aa142c1bd0b7218942ef85e3050a0ee21c8c6690cc218941f28d090b910dfe37e86fb11550d4e380862b081e1b2c50288ca848b1c04315840f0c4e2e9404c86ca83bb1c541ad818315c905fe261853d09b50446257848e81d31e4c08840a19e0a12e2039c9cd112d018e38a878280c306dc2a280ed05e6008407489c8804f009c42f8061135a2182013c37f06a6009c030886110ce1fec07381dd06a6009c0738063082615140db80e7142a0fac1f6813902f202840398f890f09018e2e982451429009e0bf886506c6219c3fd806310ea0e4432e802711aa21aa013c17f10ca0d8c031887507221974013861510f2286c25788e313a50c4619c82f118e230f2013c06110c20c440bf886510ce1fec30f85b915c20dbc62f85df03fa009c19282f106720cdc082892e872320bc39f87390aa21c74639406380c6083c39c435382fe21941b1883d144232bc0bf886506c60cb419280f906a50e3650d8998815b02b43fc43458c8e34a2031c3450aa2018a1c0cc7f0eda3afc647899e86770dec19c417f90c605fc43d806110c21fec05542a380d60cea0bfc06110c227041c082c702fe14cc2a8855318e6001c43e82a310f22b5435084af0d9d0a8e1d5871d0c7a0b1c030886106e20bec15186750e720da419b822f044621b47788258854721ac030886105f6219c3fd8875048a189419b84db09c60a8c36b84c501e2135c1ac81df0f5d05fe0bf887d10f2280c1c5c077013505fe38d8879165621d45368ad50ae6038c30f874107561fec0bf869b10e2024c09e826f10d50e060308ec910c10dde67287270cca1bfa1abc0950be217cc025868c86a70c1c5cd42ff8e161c3430342f7895e143406141f985fe346a031c20f0e750186030806307210186030835710be0d8c1bf406380c20d5c42f838103f221f437e839718720c14556838b1aca21ec43c82e900c507e643181f902060e040fe8061027620f417b885f195e04947af42f785ea122a0fcc1f910d60e040fe87fb05ee0c14186830b10be1fa4562822510e90bde03083530e8207e41a78351072a0ddc438813b0486145402782f686ef07e44358f8704850d4e0fc886b0c261c0c7c3887083f301840fc835310e2130464e8376871700e406787e886a70d4c1c0870316d630e43f48039005e0e341c5883c871b142c269438b86a61c0c5b5838103fa32bc42f838b09150d4e030835305790dde030838d14e612c41c98a0b06ee141c24285b50a4613dc43c435380c20e5c1a98a72871b0ddc3818b6b07020d5c657885e86ef21c41c6883d070207f41bb839180c2121c43c4377960a018442f8363153a21ea03ac3c507220f0a033c4c10a1a02440338075137a05621abc37706ad0e2e17a886286ef0ddc030438187020e2a1eacb2507850e460e68a0487170e2c431438d827601821c5c85f05ea018418b837781da07e2031c305065e018c1bb438180c210fc1bfc87b1376218a1bbce2506390d4e5b08878868f189c36842bd8486185415e41e18c26090c0f0834c84fb026418e42758fe6282c2d842518dd60e42126c721183d03d61178acb048502f63008605055a08da030c865017a218c003817f10fa00fc26080f50ba6018412280f309bd01860bf803f017a0bd4260825510ce1fec0358061062a07f41018b571b8e16e43bc86e10e321c5c37f83eb04f903d60bf803f09ca219405e800710fa1bf443a80f500d62404049835315d503d643a817f007e139405e886305ea219c3fd886b081a249418a89cd1b8e03d412640618c3e21e403082eb0099093629a8250843b) (ReplayFast.packedGroup 6 0x6c7a188c10a1a3b822e0c8cd0b1726ec4b04585946a2c622c1c3051c4915961b18f7d14422c84249888a852b0a540134563807e227a2a7c371154d14560ab80cf02b113ce0e984219a5a009a1f9c4af0c661b4a1c4c5510ae608721b9c5c7050e1a8432d876f19da09c41c482b10ec6166c7514369947616521b3c3f314f10d9635887d285c70b8c0dd836306a6031a171c1bb06c61ce457e852310b20b8c42e875d0d7201a20ddc6e303750d4e57e8eb10aa90d261a4802710b20d940dd8a308693078c42082fb10b20b8c4ec883e85c71d040f18363018e0ba44e9834907850936420884305f627620ddc24d004e210c0f1884105f61c6c42e838718de117438380c70fee211c2a2835b086e0d040c1815d02c2057c133826d0f9e1ddc07881bb02f10936637871d10b21a241b282e313963222114c48d108907c61b3802683c72164114885503c6211406382e91086151412680091dce0f0c42e836f14e61c540f880b10e9a212c28a804d0ab215842c6804f10a207f45e684fc849b078c4228843045221541b18365107e2ccc013422983c621140638679140608a44258911049a013c174863510ba3e1c369885108e2276c2aa422983c6211433c820f1406031c319822907ea11d454d85550a4a148c37b87cd0bce35bc174842d04c508a63198171107e19e406385ed0de63d3c42882e915160aca0f8cb6110e5078e0f1883f1bc6031a0f1c48d10ba031c0de8f15060a249c1a78e250e36031c3af876103420d4c35081e31942160c1948ccb03e208a20f1c71b0ebe031c1828e25124e0d3c3b081a106a61a8404e87cb0afa2dac2798f1114de1bdc33f89b503c50d4e38d875f0ba225a422784590aaa1cda190cb0315c10c6e2b885ae83c30af40f042518ae2132c61385310b5e07340b340c7818e21620b7c4af0c16238a063c09f10ba123442280c702de20fc6448027140621545998842838b0c6c15e416f95fa0d8c0b740c7838a19c404f885d091a211417486f110960714338855318de14cc04f885d091a211439c8363107e03cc59c80c70b8e2152063c363107e03cc4258b3905de215204fc7f70e821c6c063809f0aa60714338842115f20d4c42884af0b36212c68a86e51f22188c09e8854813f29b433f86711e2215cc1908275108a16b408d871b01c633dc42a80c704a2210437e809f0ec2212c538839f0a0e02c404984351c0e30fc57843218cfe19c478885730e3612d435d875d0ec61bf451f884104a22112063c0c7064219c45364321818e0c8437e8a1d14da210478886c504a215cc13a884486431c6c06383210eba1ae45364321818e15cc788867f14d90b462548bf6818f18e442581c50d421c6c16888410dfa0c84063875e85a318740e286710842214431c884b0e361d043fb89ad107e280439c81f3027a18d442a425190b20944162c9c11085094633c88550ce219fc788865d091a21741d587f7108e210c46a83711096094425781a7023509461d98844848b088c78941c58aa2153a063c39714e2027c42a80c710b61c6c33c8739136e0da2063c397108a210c538836f013e21540e284b515de1c3c3958533058a16c204fc0c7013e210a063c25110b6031c12688450e361bf44b9409f84a2216c0638245049a211404580270fee211c538809f06e62dea128c0c7038b2e2c42140c78dfa09140e282510e0e031c4c3885a838b031c42d82450c46210c38787290cba071441f8a71096a0e7c39587290a66199c01382d30d221d6c10d80f50b6202c416842518ebe24e4348855f10a10716063885b0fee211c0dfcac1037d031e12285b90c461bf43a0832f0fee211c38d824d108a031c1f2813d04a2214441f8577127207142f18e670eba0dbc10186910c062aa451540c7849a211438d82450dfa1a04338867f004e3c442b985510eba1aec2d881a7018d157e20187a084a3280453680270aa2154c0f28f1108422142126c71b048a1bf41cb87cd049a294c34882511e2215f461488511656100c3d0885484a319fc57f883f01e609445958c8910aa009c747884284a319fc57f883f01e61c6c238867f1d620d94421802705ea0ba43698635163e2152122c2510489156e025853f8cf62f4a122c8430a7e216c38789ef048914fe209853f081a257a2a7c5531e2114fe2078f1d0a9e19c429f454f8e36091229fc67f1e210b9617280268a73182c3fe45358456184458a452f8ce219fc21242a19d920bec16582a08a3b19f4013451b8a0e15dc24244f781be1352228c4af08a113c62bb869a89a700cc43f42698d2a09a4325421f8c6e087c2ec44c985c60d94340829d078512f62578796896f1c7474544b18032003c00b83d8893f01dc42a449b8b9a0f7224cc07710a1123e10f802688f31b447538473897227cc04880b508df2a64124437d863a0df43b0446d87620b2c6d386b11b121f5445486fe88c3024c137445b8ffe220c055888088a31cf406144459126189444444418a66360221bc2fb070e2b22219c53f04862032217c4031a6634d213ec57b04f9105603b883e87f30b8c01343e994e21d82190c6a117e20c821dfc6711eb10df62bd8098864319cc5ee42b5856a1d7a034c71b15fe0d8c7be8069088211ec3e283e306fa18ac190888b064e0884379830907b2115c34f868a86fb0d8c1be871b0f8a3df40438a3f0732))) (q (q (ReplayFast.packedGroup 6 0x208c013437d98f2009a1b6c643004d0dae458802686c309ec4ef435d88c6009a051c0a3004d0d4e518802686431624013410f821e009a188c86f004d0b7e740802685b71ec401342d592f6009a167cc89004d0af6549802685372a04013429994ba009a14bca7d004d0a4e50c8026852309ec51c42898512009a03fc27b00fd0a3e1498026851b0a34013427f84f61a3a13ec2db004d01ee13d807a84e309ec13842798532009a129c29b004d01e603c8026845b09ec1164239852e009a10dc27b06d5084613d836c83e719cc01341ef8d06009a0d5c681004d05f6148802682d708440134149851e009a080c2df004d021e10d802681070d8401340738df62c1a034c5c31451018609b8060800300043898896803714242d74001803601cc1978149119a000411189c50c2e19741f1898112c100060418859000205244668955010e247403489610e1e1534691896306420d840138bad0e5901a600d861500e6020c42c80e70002233417d814901a60d8c0348387020205ac57e86eb0dc61c743f1840b1652250a0b5c5330d0e03ac32687fd02d5040639c873f0e3a1a1a043c0e707ca3a84271865d0a66153442789608107052446685650b1500060a4801b119a00040f9806992c60a1c2b2806910b2185c30a80e712aa1f0c48e400180e623341c380010e2a006c17d8149120a20c45c589610aca216407380210e9a157421b82a90cda1eac642401b919a01cc0a4801b12c60e1c0418001010e216404488970aca07ca043c545120a20c407381b700422c2c50a40838036258c0a480870106225c3778d2312c2083c38e836312aa104434383250b723aec39f4083919a01cc00d8963070e1c5417d8149120a20c4041885901ce348c4b08087112e2bf41b185330aa21a1c39c863d1cae197447c8ad508220c442dc81050dc2060c26184e307d60fb43e74087919a020c39988588107233403982fb010e006c0be8149119a258c38a83630355006e039832f0292020c37486ef020207bc4b089ad112e0c241838493003608e449c837d12860b5454e84f510b108e651f83990492312a0f7c149020201cc06987808203020c37786e9029223342a28b8b12c204045c7889682032bf41b1810106a5020e0a488cd01061c4c44b81ef03e72e2c4b041ef8e820a1c6b0836315fe25ec574835281130bec4d3408382922334041808910b207cc069c36306410226041814900e60ae41b187808107233403982fb0106021e4d38896810725842a688cd0e1e05241908361004e021c041808912860aac42c81d309ea1edc04c827f0af6113c4c8863e81131534466814900e6022449c84f5063a0f243a18859053e069c22e80e7129a0e140bc85210cc601bc3ba408386420d840138a3f077607bc4a186fb0aee146c53289550446020c1948c4b04b2019407d80cf01a610a20f7c54d03de2cbc39641ef8446029e7d08328810f05241908361004e23343878073065e29944aa8223065203640f7891d010e0e640538248810f1534043894319d21cb442c865d118239b427a801b04a62aca0f7c54d0c6e397c51f808702d72d544a140878aee02243b182c1063901ce13e88cd029222cc09d885900e608e40b58733112e255407382bd045e09e41cb808712c229840f742798b7223340a4813b10b21ccc44b80e712c61c540d5843f06c607f413c8545036e163430186050f56164c3498c2a857b23340a488b302762164399889719fe258c38a82bd0fba06aa15ec8cd029233fc4b18715165a250c2c58d6506c6033c13c834b0ac2383213ec8cd029222cc09d885904721ccc44b892d0b161f740678d648473052409d8859119a0c140f9c733112d01ce45988cd029204ec42c80e70b16052446689b100e507be1cb8e2504fa19520d5c98712c105ae7708411057a249a0a4c1ef12aa23940b58713112e01dc2a2800710b2258c0a488b3060a1bf401f8eff09ca01940d58b7503fa124c2c6811708922474496814f049e024c20885b9017224ec2f141ab80ee06ac42c41ef91ca05ac4668713112e01dc42c8545037a2cfc4598ccb03573e8401f416b91ca1c4c44b816b02fa01dc42c417d926616120b5c8e50e26225c03b800710b2258c2e0843d02fa13940b583050b063bfc39e806517c2160c39e83051dfe39b437e832f092627ac5ba8d430476295c09f80bb0b6a046c34384d1059d05ae472807710b2233400389630b8210f40be88b305f605aa0b6c6f3128105ae472816b0e321c5c0b6417d928600fc28486fb0aee24e4278875d133a154c1618711013a030c0cf8817097505b603b88590e26225c2b58027087a05b4459837107620b24165833906ea0ecc0818b0f034e205c2a5891d07c22d320b6c4e512c62414418832f060a2a242c185c702d905ae472807710b21c4c44b856b004e10f44b18905106205f40b588b3007e0c14544858309ca05b67368eff0e7a019c48e840d02da24941ae89550d0e379c46a416d9166258c1828eff00ca00fc37e88311a6a04f4217855912aa16dc3ae88c1044607bc4f5416b80ee0bec1b883b303560ce41ad8ec902da057c0b5860f16aa3a120bec8e5087a1c4c44b807710b215ac41885c7116605f44a185090df615dc2788be70aa21a1c0f98493047210420bec37105f61304370817d0bf20cda2e3c61d060a39b477f8065042e) (ReplayFast.packedGroup 6 0xe443e68da119d2327a071c2750b6a15dc289408185b23072039c0730a3601cc53680731756029c040810b18f612ec00b8019001e0f5c1ec80e30af6166c38d8073021a05347a98da10aee3b5426085591255053635482b50d9d0436071859b00e615ec3ab8bf681c7029c040871b18f6038c08681510dfa1bec64f839102b605346d0415b935a31f42e38019001e005c1ee845305dd0546086871b01c6029c0408073001e006400b83d907ba0f5c1ed8c7b0976042c3ae84fb0d520e44228873d1b42030c311842f0d7e17b4785410d80e629b2040c0730aa229b2039c10b014e1c6c33f808103da31ec2b9821d0b5a16bc19588d7092a01cc14f40818102043433f865d0216029c0a8815b169636820adc71b0ae62d2c4bc4151814e0e240a6c019001e005c25d83d904dd043633f86790216029c38d8f0b0ae6154410e85ad0b5e0cac14f8919092a01ce0a680730e21020633f80a70e36038c2b98019001e005c1ee83d90101042e053871b021615dc2b9859919ee043433f81ab19ea006400780171daa12ec1ee83d90a1a36841778080821b042c2cc8a6c82171c6c0868495095212d425785a5029a25e414f807302a21d72039c36f0e3633dc07180a70dce1d6453680730cba06ac5a588af105223f446488e105f6188c20182ef0a2e31440ad8339066e05dc20e810b046609b41f383e10f9d0bbe17c8f0a853f1d8c0a8c6bb14d9053637e83e8821b029c38d810d12721d843b183c10dce1bf434886a9029a054404e829f0b4e1cf40c88a1d0a6212ea14fc71b01c6029c2d8811b0aa60e4464f84bb0a1a26b44bc8c7d17ca114c2dc8f0a82a31c6c08689390ec21d8c0a686fd014e05442d8811b0aa6003c64f84bb135a0bac3b28c7d00fe171a0a8c71b021a1d843b186a90dfa038c2d380b7016229b435c846e829b1aa434886e70e36038c04980a702a207b447088dd0b62287453685b90c3e31ec32e86b918a206445f2809d11ae02c468f410d814e04340a681ed0b620744521871b01c6054405381ed011e26745368cf5053e141c265804f14ea314214fc09101261594289414d821a1c6c07180a700ee031c286850903a225e42d8811b0aa60e4400c800f002e188c1ee899d0dfa10bc78588f905dd043638d80e3014e13c403b80c70a1a14244bc810d0a6615442a983910032003c00b8623177e0f7440780cb1e1623e41118d00821b1c6c07184f100ee031c286897914e20dbc053874119ee16c40d38711148620940a68759143a1b3c14f82bf00e606ac260825903fa3244457882911920bec495810d075e0b2c78586a70a2e15b2278ca7106de1c6c07180a711a6202c45c889f05f6054447085b90c3e07b42d8871114861bec3ac8a1d0d9e237463d81ab1652145c063850d017a235a0f6c5510aa631ea0a8c0a70e3633dc2a584f0814f1a8433881ed14da05442d280a686e715ac46b41518d4207b43b181510bd628fa17cc3e503c9054638d81ed01c61a8433887630eba01cc73e86fd104a030c25782f912f2100c24a83a1033e29b4299862316aa03646bb815085f31a8438d81ed0eba01cc37e80e3013e104403b8ce911ad07b633886a106e5029e38d86710d9e1ab4039875d0e721b943748bb90cb629b414482710a6607b40538b9085a32ce447040738e3601cc27b891505a20be227bc4af12fa12bc38d8073072213dc13a821d11ba143424c44f7895e1c6c039857b0ae63b5433f84f70d9e1434502837f89322372168c5730af61c6c039837f1daa19fc168437f8ce20dce53686710af6166c5fb42f98e3601cc071875d06fe0be41c883730b8b26b444742f98e3633dc17c8a6c872315442a98ed486e71c6c2e380e300e620843a0867114da0dcc299893f07222d2a27bc67f0aa61b3c2448a1d056a27fa076c0ed148e0c5a22dcc2511050fde0ac814f09de364a017c6f3005e2f8a1b3c6f30bda0fdc7c8433b8c620cea1acc87f08b6226219dc6e90de6090431385c485430dc415040bd87ca23543e180bd09ee178a133c43108720d9c6f84161940a13d20aec70f06b20d6c396826702c2057419d463f87222352317cbc700810556285806b0c721f64314840b02aa2bcc477462193d2027230aca6711cd18465998ac1119d183e03285151cd1182613e839507950c6e2a8831a8c0f142c0aac62902a917e657385148867249420684e5007e10ca033c50d00d63774033404191a201044d4889a8be703cc65e45eb83aa260a2f3c63919b5009e13e802682ab18540358155063e293a2e8c0f91e49173e24d84828b9b12a4169406780ce0272233c06b08cd171e0d581f10e721bbc16a45c18b6a16c42b885128b2712a45c0458b85d218d4729831c8b13040437845858c26190219dc6b10fa90436086833a8b0701dc42d456b80ee212a237c46f04c115960478a8b13d200f470344bb803212ea2aec03b1af9152e342851b8aa629b2278c55118f5134630f843d0001132626280df09b9104644f80771081028e0518a2108221fc225dc017001e01dc424442f8b7210ba10fc49f11c1009e10f802684f713240134247848e009a139c27b04e5124e13d8ae8846f08dc013435784f60d5a16ec27b05b906b60d6802688c7272c01342d385a6009a21fca9f004d10f64ea8026853b0a740134411998e009a0c2c185004d0f8e58880268763)) (q (ReplayFast.packedGroup 6 0x29403d80e7010204bc01581b5113e026c2fd80bd167a02dc46b40bd98ca03542678530816f12bc1828639125a01545b08b78813701cc00e855114060104040838b0aea00ac04d861d0c3e18944c488d7074e12bc368409b80e6007438f85511406010439b865d00f602041c588dd0a5615d40738b3d14662d1446b407b818e007438f85510b8e00ac03980411406145c040809b11a6202c05b807b03fa29ac56d88d70c4a02f4313826304b6017c19e40bd8b7202f205bc5710996142427085310b5e06440b3407b803a154438f87370cba00ac7bf88d704de024c31384af04de01ac368860d04c10176135826d0f9d00ae00e85510e3e00ac39b86c70b6215d454b402b803a154438f873b016e290c0398041003a1544501871f0056017406381d70322064c0cb85310dea1b9c265838b014a23740da834f113d017616b873c805700742a8871f00562a5c0cb85ad0d8e1cda015c01d0aa21c7c2d0802b152e290c0c881930a621bd40fb402b834e0b1c1dc8883135a227a00ec073008200ac2978073008200ac00e80d3084a12a402e86270da5017603980410056017406984251226046c1c581f9018e171c08584a91cda0bac16b807b02a2120428683fc83f31cdc38386eb005622e40858a1d0952007431386d304322a5c25181f8843300ac0398041025e007405b81d7032624b43138783113d07e601588dd00e6007410c84e703f1086652181f9924e227c0dac1090a9e340a0a8c4a90602122208dc02b00ba01cc020838b1106034c21284a9010200743138c6d0535034e00e871d0e72189c00e811b0c5a2f2c36582b1051209c44a589f10c52103202ec01d005601cc0208a030cf2025402585531226046c7c8401d80e60104015801d140619e448980d3036a017431a8151177a1f041f981fd042a095c22b82d7160a031c286873d0a2906d622d8a0281a7007401580730082280c0da8912803b00742578073008200ac1c58cf501a601cc020838b010216e430f871d0e6e14cc0fc82ab11ba141c25786390d921a4413384010c0107e606384610a1a1bc416b8a970af211420f6c80b11a616e430f8a590bbe047e10484d481a718e415b401d805601cc020811f084a19fc25489130216013c1c5808111ae034c44185c7003a13940f68e6d07fa120403d85b3095507b62898218803b19fc039804112261cdc376873f014a1c542e3880b11a6042c50e84a911ba007410c81ed0b6215e42778a970d9e02342fb82c106aa227c17d81f883db01cc02089130e6e1bb415b85a10852064c0f64219895219fc0398041122612242d6819703db2a5c42681d6803b237400e850919e612242808f6f0431047e03980410ce21c74040838b11ae034c44185c70e6e1ce429980a505a2039c063818904ea158a069c0f307ca26b445c8733018e28b42b140d18e7a1424571408187162382015c02b01022f1408f867f19020064007801709360f640d586250fc227941378e8d018e0344069880e81a3081c068411f81022f14174802b0c3a0434369891109523c2c3128da081030ba4015861d0c46187c47c810d0da6246425481511b4100ae04086710e3a00ac063810d02a20a1408689951112224c0738a83167100ae0408bc503a6020425b83950ce2113c039804103da142408f84af176a030c50286cf0d4602744c7802b00fd047e338871d132a013c08f829f10fe03cc49186710e3a265418b887e853f19c438e8995138626b44408151112609d66488b4b043b0a0421b41f98b72324410486e103f2130c26a88d4823f1c0c08f8cf302a630c407f41ed810204ec338871d132a07b40eec1dd10fd07b603980410ce21c744ca81dd1102223c086871505f613040a888930b721b820eec0f3118d056e0e983ca82a319c42278312823712bc305898a821b0ba437840e38b7619842f0409f81ce1482040c081013e0d8c39c882f0dde003c00b82e913a60c9c0e980fa813f02040398041013e11742a984a9143a280c16780e31126220417486f10da61b3c44486270bee023416084f5018e00a4085834d0ffe221443f838705f610dc13681dc82171bbc39b40e3813e154c04084a9140601cc17486d30d9e189c2fb84f5050a031a04fcc7d013e031c3998c6a814f039c59c409f827626b464f40818cfe06ac640800f0102027c0538e8d01a6344c1df40d38c4e0ba44e9816f141607540368a94814f19fc0078019002e0f641ee89e4813f19fc0078017010232040d5865d15be07f41038c7d01f6222a040c1d30cfe020463e83631d25020633f8019001e005c1eb83d9190206ac32e82071efe2b7c6d084af0c16143421840738e36029c03980810cba06ac04f8afd01c615cc64083bf01a63742071c09f00e609d440c829e81a719fc38d8c810c4a187c4008da0813f020433f8073014e038c04f85510a66042c0698c7c8217039c5ad40e381021cd415c8072810301cc053871b15fe020425484b514da28fc2998551127231f45df8390810301cc07181d3014e046c040855315fe31f409d82b90022327c1ca8d131e150206039808101c609d42bd8a05013a1b3c3ad87b681c701cc04f810b0102282c086827501c615ec0a6ca050de1043604f810b00e60204505811b15fe029c2a98c7d00223c2c39985d482171c6c03980a7095212d42578a3f0bae24e4536859b0aa2) (q (ReplayFast.packedGroup 6 0x3a085c1a1033103f60fb81230d76042c318827b0966027436184a50c5a280c06d8363072a182c07e81dd002e059438f84cf0a62068406b41dd84f6036c1b181f70c5a048c25286bb00f631ac63e801910e602244434115802e059408a40fd81fa03fc00a822d0bb1048e06d836304f60074439812308160772091c27b10e6118435e80db0e6219fc318862d03ee280c1b183950c160074133831f024617640358c3f0521048e28881230c520c3a091c09d0a2218a4265857f02463ec20fbc01d04f6036c1b181f70e0a0f7c1fa860b0e6a1ed41748461067619dc365842b085a20fc40786310bf107de06d836303ee39dc13d83c7003a182c06d862908160f642858363067620fa1eccbd917ae155219dc0db003a06dc39a853306750f1e06d836304f621cc1e341f783ee224a1e3c1dd0039036e1e3871f0e72036c13d82e907960f0c0ca860b07b61b4421382f507b10f6e318860d173202721ecc4b30d8e296c04e41dd87b204dc0ee43d98b8a22aa133c4311be210e2091cf731011036e091827b17da090406d831f0139036e17480db032a0f2a091c3c70e3e1cec29185250e72113413d8bed0c1600742e586310d7a1aec133887313da14444048ba10016048c1ff8620878f0f6c1e3827b096e0f6400b43db84f612dc1ec8018878f09ec1e384b7001e0f66252867f08c10f1e13d83db08ae126c1ec83d70896118c31485390c6227944f482e90c0e02745d085050346065c1e34463803a3b5409b89e5193d0cee35a846084f700746f1827b003a118c488833b1676224a19dc36305d2120213dc4631222036400e85451a120cec3ff889305d2163431f81fd072a09ec1e5446385d2118c44483630903274c19d83c3028e065402682f50751118e2318911123227342ea446381b20cec079888886770ba41b18d6513a6288c1e1833b032a0ea2230c627163911766f1801c88a3182c66d444f86da214a217c50b01250e3e305838e88531a441df442597fa211220ec3af013901a66ea8ac10f12371c1018068881f0dbc1cf8195113e22e406182fb0a0e0ff659488dc87e72a5c6d842d383e60b4a1f4c62709050f9e348855f06d90ea63a083a8811b1d0404643a38e820e8a1eec7410b0d01063ae804087ab1d8402043c18ebe01021dfc76300810ebe2bd804087370e6c0204399873201021cec39d00810e7e1cf8040874f15f40204397872e01021c8c6a900810e26350804086db103c02043658eb201021afc75b00810d763a9804086ab18ac02043538e46010219ec72100810cae37d8040800b1bf402040038006001218fc2eb0ac90c6e227846284eb18a413a408f8276162a01ec08f0079070e09d81c28537151414d42698b7e09a2189c0950ab50c0e2868450838b0e5c0e241b98c6a06e20f3c08703cd0c0617585e68547025429a41418c6a0502025c2230545004e025801285f318d445342f58c4e2a5214eca4305390bbe080835c85bb0bac545429f8aa20a7a08dc5d302350a9e31982a685b30e541b642d18ce22f2a112c2251a410ae61828926856f09b447342458c6e091215ac573008103be03b8293018d037607780dd0f9d05d60ba817900e22b92158c3051a8a0f541a7429f8e3e2bf214dc0e7036e05e20e4c0990392397214ac045008e2dfc40142939bc622040de8077107e2cfc269428986a60002142c5e904f109d618f816d0a7109c60808627048d09b600e800084af15dc020415b85d2056a128c0f71e2d08663778b6883f326ec46441f791920bd40fb8081135a04ec45741f79d860c5a0f3c08304fa0a520ebc5fd0eee26bc136830306bd028605086c8836b18c415f85ca83230d9424e416794e60eec25a86d282a3141c2b880c2823723e4741896081ab251409b88b4817b045c3f840b7803a247a04dc29304fa2c5c14a4073914a0bc415940558b06239a015c8ab153a210200dc5710035007604d8073008202f40638055003a1c7c2a8802b15fa0b3c5018517050a02da04dc05500e602f400e871f0aa200ac2b884cb0a62035425a809b0d8e1b1408d89f513ae16ac1e4819b15ae0ea415f800b00da098208dc0d50056026c363801d0aa21c7c4ba825081ab00742a8871f198a046c0158055003a154405e871f018e280c57e80e7050a035208dc055003a154405e85c10056280c30e8ce111c503564498e9f1111015600e8551095e01542b88a4a80ab035425780bd003a1c7c2a8802b15fa0b3c501807305d218e443981c500aa08fc16e40d5805612bc00e871f0aa22bf405e80c701ce0b3c501811b01aa042409981a703ce16c208dc02b003a1c7c2a88afd059e280c44788ab1a2624fa06ac87f18da22ba05ec01d0e3e15440158afd00e602f428484bd059e280c28b8041016e00742a8802b059e31b400e85511406034e4d488c8817b00742a88a0300560b3c38f8afd03a612f418d85af0aea16d425a809d0ab210340398517008202dc6368919127e130449586310482214a05bc8850ffe224c440888f11121c5426083e509be03c406f89070ef2372446a86610dfd026e00e855100f71c7c39b402b803a154438f8dc300e6010400e8551140601ec01585510ae21c7c2658531016e0c6c28380810716039c04d40b7825e06440eb808106560e2c073850701371f0c46b402b803a1544501807300820e2c46e871f0e76) (ReplayFast.packedGroup 6 0x7400388e7028a030200ac00f0cba14cc00e8143002a305c0a28b8f1131050e007865d0a66007400a8143184a052c41f414387ea003c32e8533182e0074006889901bf1ccc46740b381ce2d544a2401780ee1232007c01d004a003c1c880b30a460c0c00b89e30b05005e0078391004a02cc2918303001a12bc22d801702a2037a094c4c11d55037e2998c25111e0aac41f40b3801e0034326847b184a31f2007c47b001e0a5c3768353067a01a2007c0250cba14cc00e800f0a46149c317804101261ba406f80b302522d345aa83df01b20694257801d0a1a10c4319832706520d840be4129804a003c293862f01be1974299801d177e1cbc44c40df81be2374612814b111d037e049826f093102ce1fa8024801f0094257800f01661b4406f82ed140a0fdc1d783be81bf19441f480250cba14cc049826f003a0692059c6390049005e50583990459003e00e80b3004a11ec13f86390032005c00783d7096212bc368843107f2143419d40b3804a12bc23d866f0c6634dc2588019002e1b441eb8431086a166428680b3077e0fdc19d4069802e12c412b832b09f6141428483bf033e0cec1cb8128804b01a4337847b004a00744f18cfc804b082c32e8533003a145c29185270c5e0a4414b872f106a242448f88b5128a2d542608b4d0806009406f892b07c216045d78be5031a0ccc1a281428417007400689e30183309444c40698cba14cc00e835700d203040068b9f1125030623d806905a2246400e85330cba0d5c47e88290cba14cc14b893f16aa13045a6802507c20fa469a84030ab213ac7b183bf05220dbc4578333066e08cc4d782ff0e4d01a623d80690c3a33841b6812307d101a600e847b077607cc31e8393074601a414b89150a662d345aa865d06ae2c4c1f58025052e2454260881511d6176c100820b0ab213a406087cf0e1a1cb2105c29104150eee00e839308f60e8c0348297122a14cc260865d06ae3684291862f052216e4105c8a511e222fa034c393102a23ac00e85330cba0d5c23d864d001a0db46d0888918be145c105806887470d4c19e8da087270074299865d06ae0f9432e844086af247c4ab862507ca34aa14bc2570656010213bc64d07e908b62ce8393141505160a284f308f600741748557003a11641b08427045718d42154145801a05141748635044630ec50383d8828b051432e8533003a305c2228956828b189c0a2416590b6255c48f80e71d41052e00683f4828b003423d801d05d20fd436885570b521164210842704fe10ac131835700620f62006c01d04ee003414b4015845201dc0a5400d8c9a007423d814504fe1134006864d003a11ec0a2827f04ee1af42ab8015074608ac0468357006230ea006c64d003a11ec0a2827f04ee155c00a83a3001a0eea00ac015003a11ec32682770aae1494293814504fe197429983bb08c202541168d250c520592230c08d089b0b0476743bb8c9a007423d814504fe1af41dd839106da092476743a381f6335c22a427788f6193400e814504fe1af432686b9003a109c2154145828a09dc041848684ef09dc28e83a3003a19741c5839106da27844ab82df0a460c0c222cb4b123d09de32e8533003a09da1d1c01d052f197429981a5834a09de47388b90e1e1c9a0d2c72f0b05051628e86bd0c9a1ae423d865d0a6600740a281a1045e0b0421c8411043e06942c180770fee09ce0558842834b1a444738c1704ee0db20a2c6bd0c9a1ae423d801d028a0b040d041458d7a193435c847b003a05140d0c42704b5052e60b88e6828b08bc39e84f30a3a1aec35c847b003a0a5c0878065013a052c0a285990342054a0a2c01d0d761a4423d80c3028a06941b783a306da338430185b912de22ba0a5c14b04e510ae1318adb14d6017c215443994161082216c2c3011a11bc03283f6851f056c00e83f7042212d414789dc885720b45e84427844609fc04343ff803a155a1fbc39b073202721fac639095e2822096c50d00d6101c2ae86aa8073002c02f8259007205640a7850902590fa6313835500820f042cd81a31261042e091862f06aa042a1ecc6d104c612d403643c78c4e090c12d43bb872e0f2418e859d07270e441df433b897631ea125c24f04961b42168c353067a3c2a148c005008109ee0e9801d14e612d4139c0c30483148c2ab422d812a23620d2c1a50a52155a0fbca7307260eec25a808d0da10776002839707a90666257860b0875059660b885b116a233c561894482470d543758353067a042e258848281fb03f403d836d06aa0a1c020810b0a461cea085c07b06da0d5414383c1073628141cc809d02162f1400784b1002e126c1f440fd8c4e03f2085c67f095a1b3a07ec07b06aa0a1c1b683c1077a0d8c1ca839b140a0e6404e845112220e5c1b780410d963a9c368865d0ce202d418783a7081a172c117829104c6002c0fe803907ee036c47d88891126111426340db914a21fc457853b108101ee13d860b01b60e541b1807b1d2e03f4091810b1419048e30586130d6e048c00784b1002e173a091c0eb04e60b42085c01d0e6219c4746830f001e005c00c81370c521fd207ec07b04f6182c07e8a0508a21b4404e860b0482172c21382f481fb1c7c0fb80fd0246042a07ec0fd0247132c1e340fd84f60f1c2bf880880f707dc09186bb04f6129431680fd00f6))))) (q (q (q (ReplayFast.packedGroup 6 0x38cc368869101e906fe03b87f7108e06fc41f421980ee031c3fb82731081032e10c803f044e032a033c73d00ce00fa113c54d118600045c1858902f6044a10cc227128a032e00080cb001f040428684af001e1bc2065c91f0c4a0f9c065836b04320b7a113c54d1186089c000810f0157205445280ab117d089e2a688c30002089c30f8291173e2222113c0010202230c113872f11121974378422780020a546e38dd51b12089c32e86650b12044c157813d114a23ac14b42af915623d414bc4471345089e6e3890f1b1a1cbc39484d90a920bfa011c26d004507ce1c8800083df0e7c61640f9800a03e2011c0510046239c33389811171077e689888282ff12bc1378093012e0f6c1f941438486214a011c023056d03e611f80f881a3034419483910dde0a5a074c243089d008e5cf88830a9a0144472802311ae12bc2c4810f028607cc0f7884518f6039c15a8b550b5a141c46e40238a9a0f94011884501ce138a011c6250a9a0f945a688d3101604bc2b1802309b6138c0bf84c90cbe199436f80f109ae170c39281df01d1044e1b6836a80470f9411380230a922fa2034c1130a12095c19582970dda0d4c27f82df00d204742e6400f801e0b7c15a85ac85230db45c1838e83330d541b6860b03321e2c1c7847704fd094e461888884970e441254113867a0e2414b4097812e044a127c50d09f1031e063885a84970e741df420d87ca284a011c3e50c4a3a842f285df1a32008c2de882b0ed61e7c106421986a618ba109c60b08a23a9c11541f98cba04320e6c12d097904ae1cb813b000a0734505823f14920d3410c830d03ba095c09541d9875e16c20c5c1430b59044e1d7830281a704245948403055e35d2067c2e90c4e04fa028c05101a6224a028c1f912ae014400e8954817328140c5405192aa094c0fc895700a2238407e836311fa20a417489d314460c941e1819501b2084c07b80cf10aa076404880b90a8a2d5449f8021115e1c0c08983510496093c718808c84a707e44ab805111c20d8c47e8829060a0c2418388af0fe2094c09b802112662152129c1f912ae014447086ef15fa0d8c39c88f90a460c1418383090dd203f402083910d72092410989ce82a305442da423986be16c210fc5b102861b3a09fc36d0da23a9c25a822a817b156421440bb872e001415840a383aa359a040c4930aa90146051805112ae15345db4051919201444578371029501461d58081043e0c140028e6d017a0eac10f803f098213941828e6d01020014143839f073a02740328239003a1cf453c8be104261fc41948a570476085c09f810304b2207c1f880bb00a2030c0b6835f0c3508e61d5821f060a02041ce839f013a019401f84e5000a255452a8093063e143c7a18213104d02f61a787cb0179084e11082130fe103e61ce834c814707e41d5895703e2028c10f80f901ee0df43f840a3893e255c0f880a280fb222400e88990c46100c6ba87a11c820424449836f011e21fa01ac253047200d403e427b90fe20fc08484ec84ef0a4400088990ffe221413b88890c46100c720874d0d221a4c34c85690572224c2dc827b07ca2b3a15cc7ff110a18d415c888308da0c84080851d1e350ae67098a0c85232a94136427b8ad2159c60786b10cca2ffc1bb427983a6030a13bc4e501262a94137800084cf0e5c00283c084570d541b683f702460582105c6f3192e07ea0e5c9610396239c174822a8397001c10581cb000108b628483af1a71072e07b8e3501f203641158a9705ae0ebc0e58303123e08b44ab882d129108b648488350c7e0f9429984df0b5e13042848944845703dc71a80d9121220d456d822b123e255c31f83e50c4a14f451384df098a047c750420b84160b9c45a420b906a03640de854507662cfc1dc837b06f20b2c353879909ba1e6c28f41fb861231d20d2c3af0131067612b83d4831b233c0c4c9c1116905f637781f10e7505ae2418297081905861b683c082b70e5c1e441538276037e06f885a829726e4136414584263cba08cc2b9116900e600a801d05d2056c01c80110c6a128408885f50642088c1084039803a255c00a810d123e14cc01c85090312251201cc01d12ae00540868039028a052a01cc01d12ae051400e8957027622d40e982e90792056c00a810d02a6166c25a809d07ee0b0c15f82bb119e1b2c01c82fb0e2a189c2dc804f0dc213f44fb84bf023213ec45186e503f6084c108816a82a7058450281d3002a030c367825705860ea20a5c1d3140a0f2400e81510952052c13d88b482a3005406186cf0a460f741af414b940a00540e983c9096a027416186cb003a0aec15f84a9065e14cc31a8039029613cc03e8899180e09e20a5c957123e242441a863e828b074c17483c9003a0054086891f0346067c0618153095203641ff852513ae030659e8944816712bc060801d0ba614cc0a286910f4210040598639029502ce28685070166216a0a5cbd704cd051600a84af1829030600e85d3121220d400a853301820db41c588e70c7e043448f40c1803a174c4848835002a14cc1c7891f06ae18941f284db09c6130c262811f09ad005600e800f002a050c08d80c10716239a060c0c1003a11ec00a814304ee33f20a1c19d001d0056007865d0a66305c00a800f000e148c00e88e70182074c17b40c1801e19742998c17001e) (ReplayFast.packedGroup 6 0x45c0ca819707a9045e54b81db012211ba06dc06b0c72317c0fe8adb04be0b5c1248307104d022e035850b02b2055c7a8811d15e901a6182812d09ca39b407c8093151e0c7c08b8a4117c101260218883001e01247a785628093014405681df008701240078127015a06f4028800100d2036c021808b0c4e0db408c865d0cd2199c330883512122d6416382c905961b344dc84950b2a0bf40c787768233022c08c4043923e010c42540db800201a4024800f00a202b406d8001050e02641b7814a81b7022c2b540698092003c0288127015a06f403481490c4e0db40b680db0cba19a43338661106a242445a83b9058e1b34322849505f905b61aa830514aa249c07c839f0461036e028800f015a06f4024806901b5052604580ab972a247a034c28701560d54313836d013201040d18a9700d23a9c25c806502922672055c08b117e2cfc0744049801e014409380ad015601240b686670b0504667138119137105b671385828093014400780ad024e02ac0008639082606f4035854502da19a43338661106a01241aa8a55116a165c1dc83b306f605fa0b6c06b0156000431c81bd0a8a05b41aa8a5501b505fe16482cb0321036e713818c8157000431c81bd01560a1c0de80770a8a211c3fb83b30772165c1b782c7092a0264369861f0cba036a055c06b050e18e42a280ab0cba19a4330873700920d541b68275014501262a285b90c3e012468485970b9212541ef8154815701ac143863901562a5c0b6835506da02640d1804082db187c69583df0b2e12540aa40ab80d60a1c31c826115b607f462f835506da090c04c82f50155058611981e882b7067c0ca814e82ab10ec217843482a32aec237414981320e7c43b412d84760c2c7198af4824f0a4c007411986de049c08c40e9914a03a4272803e822704b446b403380660d62056c00f00a202b414381490002171c0d581130b7206f430f87370a0614cc1d983b900920dd415283b70f910526056800f0002171c0a1cde3110504fe0f88408827b0fac69540ad827a01dc056885b027a003c0288293010e1514000810f123e0f9459d80d9065a2d34666803f031102b609e800f00a2389c32f866511b6150c68481bd16b2165c29b80ac827b003c473854717d504b60aa88dc820b220c47388d3101611a206dc1bd16b20b24165863f1a56052c1f589fb0b2e063c0c840ab9e320102051c36d01320d0c02040819d621ce4040873a81330d540b04079800a078a033c36d0a71003e136800e804707740d2815a801f003c03c800f004622d4033813f10b602644a2825701450266084809901470efc0a1813c81331564568406780a2003c01188b506de0e6c1fb88cf0132028c17d80ab01b6020c09682570292216c19c8105013e019c08fc85b01ce242441a8051123e059408f8b40829322d40328509067d04b61fb80a301060e6c45a88cf05f607541b789451652031c307812d029212d4000414983aa27742d881c308fa01fa096c083073602641fb81d506be167c0b686cf0001036e0118899019f26b445a40c386560672055c0ab0001008e007802300f304ac096815a8047008c007800105d2033c18e84f507920e4406583bf04ae168c367865d077e15640288079153a2604462407990861c3c4288841109609942018e39066a13b2011c051001e0fdc0ea802300f2199c00084b513c216c203cc023001e0fdc0ea839b01320e641cb836f00a2000406784b5043e16e406185b106ba0d941c48015021a013c21080790a12036c28182fb11e229dc19c4079814602640bf81d500ca1d9403c8149061e096429281f50491008e00783f703aa0e6c04c825706be008c00084b507ea1b3c0a8851302db02643b281c308fe01fa011c00f07ee028c1af82b504ae0e6c1cb836f010605b400084b500460b941698ed51d6a31f20bfc1d50132000428984b502a105b600783f70146020c000839b01320fdc25a86cf05ca0b4c1478f10828707cc505413f83a604f61e4812d85d20002068c0cf0001032e1c883f48157187430f813e80cf141c2424023896a0ad41af82e505a6327a007c26d0046019c028800f00ee031c3338a2880cf003c02880670156139401f832b0a12095c5f3812d1c6a072c06880008157019c284825700a2032c00080ab027a0b5c18140ab98b622fa033c051004602ac4a2817f000a050c18280f902da019c48f416d88260f9420681e5048611240b689e50001050e4a28033040e00040a1891f00d609bc04b809310ed050e2098c9107ce10340a1417f825a072c0bf891f0a1a01ac2038ddb0e7a0004257839107e505fe4a284130c4a0f9420681e506aa00041f38627090616dc37987bc825b22d468983588157008c028817f019602ac019830501f21cf400080e9025a093a074c40d02f603a2055c051004605fc06586671d9a02ac00082430a1a01ac0cc417f800205fc06588a5102a0a8445f40cb8c4a0832055c81511d60b32034c36d068d003e011807700a2032c00780c7043200040df8087060a07bc07c83ad120615aa007c0510046032c055850904ae0004007806903160e441b6809d009e08b2055c0cb09ca00fc28482570002040409e854d118602aa0c5c1d1130504f6257818b0de1032e03b80cb018e1fdc24c8219000a000408081bf010e0c14268843d027a15ac5788639095e)) (q (ReplayFast.packedGroup 6 0x5424481250a2501a6028891f07ca1894073812f0006289c10e8164801b0ba4257816f07ea043443983c9001a18c42d881a3075100a601e800307160adc02182e900ba039c00e88cf121220d40288069116a0c14045891f0052027415980c0813b01441f28091063a0dbc028861f0b72177c52886690cc208041408ae502ed022e17480e70c72071418e83c9149228f40d3813080d3014430f85b900061c54097801d05f60e1c5948945019a1b84261811f095e0fd405985070d221d442d6405d800600f41c582b70086031c001801d119e1c540e9805100720ba409d84bd09ea0174313895100d210340da83a90346067c0cd85b109522ac40ad805f03f6228c08a80d70dce254a034c509003616bc2e8857903f6228c0b480f7099a259a02ec01d119e04ec45a82fb0b7201744bf894480bb00e425e804f003a247c17484f503a6142400d85b5091216bc2e884b519fa15e40fd809d057e0aec16183e51696294432e81fd1cfa30647948328807b000402d80031bd600f4021805100ba216c0dd82e306c603f439c86e91611017601e804300060144174813b00ba24cc0458835121222d40348137123e251431c806b0a162a641288a4e811724cc1748f7d1442274c1e187b9079a115c22a844b15ce01a46d082bf13d9017609d82e9000601441b18835121222d40348137123e25140358adb0a160c8c0d8403d80060e2c0288615007a016e07381b7168d00f60218003071608a420480030716010c052800307160144469880b00d2235c055863900d6016c01e88dd026e227c3098a5480b7000c38a838b00a2234c405806911ae15142dc861f19a6016c68e81ed07be0fb40aa805d092a10dc6b48562807b01ac303850b0116102c17a8ddb007a076a055c0030716202c469854500a203647a88b3b11ae18e40358217113e04dc1c388dd0116069c1a081788137018c45c404380060144021809b112e00740b1404380060144533809b112e010c028809b015620fc10481b70a8a039c4e4404380060e2c4418043113102ae04d80030716220c055813b10fd02ae04d800300a20e2c4418897113203f430f88850ffe220438a838705f610dc1548eaf07de19b447f835b0306192411785ff02be27b4444878d08c9026e0288207134a140a040c66715b2000a02dc5410cd204f2021c2e90006014407e861f003a317c64880e30cba19a444485450c721b4c36584950d22163c61587a0801f0cac1a983a707a9000e021800300b6003c0288b890e1e140a02dc04300b6000e001808704fa020c1f183cb07ee0a7405780b103ce194c04d40718102000202dc00300e22264042885b001e000c028805b013f054c45a405b921220d42a282f304aa04a40db80f3142a122c1f28203070204e408385f300b5021644c80f302762612038c04300060e541438288808701c400080850006010c1aa895106da189c17482130d963a9c368827f0456048c05a895301d6098c20682210836115a042c085013e22640c38050813f0214021800301fa225a040c36d0102247a042c0710c220142040c2e9042501c6001804300df03f4000404380a202ac04080430006003c00080ad172a01c445a806f119d01c61748b95000a0e5c182834f01f20f240c9809d010a0b7432e82e115e101be0568b95121220d41c2854501ce0a6c04f84e300e2317c100806e815b2e5442d40ab800602040288001050e26541b180bb0cba3df417489d307860fdc1cc80b104920b8412c408180a2020430880b88103000c028800f0086020441f81b7050e187c055839704ce1a4407a834b0206313a055c00f00860144040883f10fe02ac4408885070a027e0db85451c8e32e40738a15013e04e41f680c500b502ae028804301022204028800f0086020441f861f18be082410085b90bbe21fc44287ff070a01be0db85450536039c1f5809f02ea2d7c037826903ad020614180790499010e02880810086003c0558b95106a24240344081815a000c1b18081015302a41e183a5078902e60c38898815b0144021800f000202b405c87ff110a01a205cc051001e010c0008b43015b222468980e881530e6c05c83f68087010c00040818006003c14383630101010e028800300d604ec174863915b611bc0fe83911c861b2a001c0430006235c469880b015a003c02880698a8a18fa024c30707ad000e0288043015a003c02488450006036c000836d06aa0a1c04c830100820dbc0d1809d073a0afc44f88b90c320bec1fe40038086003c02880ad01b600040218051015a104c0248845001e0a0c441854501ce000c5e4830501f200141438639008607bc54b8af1013a05147b782dd0c9e106a001c84501ce151430f81b711a6202c44f82ab142a0fac1f68139020e132426e8cbd0dbe016c3b68725040208cc001405b8efe1f5c02d856f01521642024c0010c72014402180ad001e01ac024806906aa0db40b682f512963d4406d82870132056c1d04069808602b4007805100d2036e5ca88e680d301240358001050e036c0028069007d036e0078043009200042a28051022e237406d80f10bba2d32078c00100920a1c028800f015a010c40588d30812029444f811711ba036c32e873700d618e4330866905f615142dc84c916aa2d3407883df02aa12942aa85170f9e09ac0b04117850e01ac31c832b0116) (ReplayFast.packedGroup 6 0x57c08a811f1945004e00680350025019e20c8bae806b05d4035813e802700d4009802900c601541498424806b005c0148883188208a2014c075001b00a41368029001a004e0098000801b01bc014803500d200040418095025202cc00682e901ee00c40894035806a01ba009c09506da189c03384af0192004c085406f80de01c40798a4c80e32e7c037cdcb06b200a4068406780ce02541b681570245010644f88d310160102033c355012a0db40b54063882a220a020c2f301c100a601480d500c500a603180410252020c0338129012a020c0598125027a051411e83d702b604b4014821b0519019e04a807100a9018e031806f014205641aa80950002031403380a280df0104149889f11060bcc40588d3012a239c070812902d201c2020c06f019a0102038c0b301520f7c32e85431762311a020c06f00c6049432e8e2700e2104c020406f80de026208cccb90041026604c88b5173e21fa04cc063013204a41aa80951e720464071812700e2104c20681650905049e2a18d090599046608c8b9f1e9e251208cc899111e150c5a683df02c1026607182f3000204a41b682e91d4e048c0938b870131038e44c809b97162202031c0630136035604a80db0001026e06a8293113e04dc46e8629012a04a404d40cd86c604a40668f7d01ae020c18480e307ae046206ac06f00c501a600388e680c7018c03480d50a86305c32e812480d3060c45a80010c52025431380688307060c32e8709188d060e031812581060492031c0631bd60352031cde3110221fc314809500c6189c44b416586da0002050c183000101061aa809512c20db4313816502460284020848302360e9c2064187813a00020afc61302bd000e6cd8002830b119c00141839222000a0bfc82d000505f6105800282f30a9c001402f805e000a0bbc3670005046e08d800282eb14b400140118022000a0b8cbbd000505be4e3800282db164c001408f811e000a0b4c48f0005009e013800282cb0c4c0014163848a000a0b0c3b10005057e219800282b70a8c00141418282000a025c04b00050566107800282af14fc001415582e2000a0a5c1b90005004e009800282930be400141459182000a09fc901000504f64d9800282730cc40014131830a000a096c4a1000504a630b8002824f25740014125938a000a04ac095000500a622f8002804300a4010411f8c76000a08ec3b50005046648d8002822f089400141159996000a089cc3b0005043e17780028193032400141078642000a07ecf91000503e677b800281ef2f4400140f59d9e000a078ca5f000503ae70f800281d3386400140e39c92000a06dc4530005035e5078002819b358400140c59406000a060cba9000502ee0148cee81730af400140b78cde000a059c5f1000502c610a8002815f18cc00140ad8cf6000a055c5ed000502a62f78002814f17d400140a58a3a000a04ec6350005021e33c80028107088c00140818c6e000a03ac0030c260784219406980c6233a02ec211015101461a9833d18f900d640280028053174c001c03500a2153404e8081000600a460b865d010d01460148081013a014402e80c701ce01a459c80a5010601d2052c91f053e125c0434069810200a404e808300d201d6000807508720b0c1fa4087810e09f404183e3053a0f2a034c53300ba031c073808100520274041805100d218945a0800104da07f40b283e30cba0a74210406980d2247a04ec08100ba0274000854d000602940fc8c16814b15340288b9f107e029c444409d8052020402e80c70002022c04e8733046d0276040801d00ba031c243879480bb0174040802909e60002045c26d113101760408051014a022c5cf800100ba094a045c08100520274014808b0101029604080290a9a0274045c13b135a022a04ec1d30c122262045c1d30c1222d2040c00307160adc691800280f702dc48e406982fa0b5202ec1d3039900d60018deb006901363488e40806b000c1c5804d000200a40288a1b00d200d4040805d1c8e216a02ec05107ca00a416785330b8e138c073883e806b00a4028805d006a226449b831080d300a450d800100d2020403d891f113218e40418311010e0a6401681fb064901ee001802900a20e540d582cf00f614cc2e385b90c3e1ffc41f8889071a10fc34884950f42180c6b48597080a069c0e081af0f7e00242fe823510fd01a602e8035123e043c44c4035872a06ac01a405d91ce04fc441404d80a22d0c02e802900060e2c50d8001009a020402d80688103000c030c05b045101360148003009a04ec45a88a500f60b6c035863902a1013600180510052239c46b889f0ac606ac03586390ac20e3402682610d22187c11786d50e910176000805d1686014202ec05d07a60bcc0308b7d00d300a4001805110b60b641a4884280c30cbc001829500c208a202ec003026e0e2c014805d022603f413889450c0e247a02ec003026e00a41c58a1b00ba02241978029143608dc45f806b0c7205441e1405d80a2187c2dc8003071600a447388d711ba06ac03586390a160e3434887a10c0610041178a2504b9010e72f82b2806b0b3c18d82db0c12073c4ad8034807b00cc441402980a20204000803d0086000c1c582b7003a0ba4467805d025e00a4313800d00d222d41828487124e090c2c288ad078e0ef40b381a11c6a))) (q (q (ReplayFast.packedGroup 6 0x19ac33184bf0db61c942828103026a04cc20b81a90c0218141568656802f000c42280e70012005c0a4808302f20cec1a982b5137e000c25780af0de203c454b840f07a9005e00184af015e15344228883002e1b4c32e80ec802f000c22d8883095e00244228a97075e103c2d685b10a0e069c0c9837f166e269c44f82f1000a0d3a008c00311ca211414588e7010e039c0c380110106029c1ef8a148023000c0a1400f80062394422810707be039c50a84e30a9a0ada004c003002e002469182b680130184001c00300220e5c00080090006003c1748113022a051c1e44011803600040048003001e020c0b880f505d202740898115004200b436880b500d9000e00d8025000600440004003801a0094004800f0002020c0c380f505d211e41c88003049202a4059894f015a23b2008c009001e020c0c382e90226004418e83c90122051c036802f0651004617480090226009c1de8010804f00240078a6301ad00960128027001222cc0aa88b4804f0094004800102aa00d407a4025803637ac004800f0002020c0c3817101ea0ba4089802107b200b4017816e8043009c006401b801a00240a28083001e00040c3814b02fe03da009c0671af5002600980090036074c0c3800100222e8a004c01b00260094010812b001200ac0ac8210804b004c01280c701160394000801d130900ae1cb827d02560f22012cb9f00550046174800f07ee12d400886d1004a08e2015c00d0002004c00d800f111220fc311818705d205b4028802110fe014c015888f080604246ce827b1aea0dbc05e402b801e22243ff88850186039c1b7854d0046220417d815c8053003402280470fa2205200dc013003600a4000801d005600c40c382e9027613d445a892306de0c540fe84a704b500c6000818705d213d41b78ad90cba0134365402b801a007444c82e90e1213d41b78276805300a400d8001001a004c00e800f030e0ba4034802b1132031c03d88b50212188c20182f3191a2ca2015c01d001e1c24018829515b2197436586910e92159c0158ad90cd6369c17989a3132639340ff80dc806300340078889107e21fc2018d9d04f61d1c03e402b801a210445280e517ca1b7418b40298026006c272800100520174009818700d226b40154029801a0004007805b1111008e0d980568037004c000801d004600a40358001030e0ba409d8031001a074c17483c9030e04ec0a8806502da142400e8039003616bc08d8cfd0af223da018cce7006101ae47a8945030e0ba40184069801e023c03584868053008c009800100d200a2035c00d03ee02dc0b3406985d2061c00e83d301be00c6384872b15b2369c235865d0d961a443a4874b0a32063c2484023801a004c00080a507f200c40e9818702d204ec3658023079100c600680290002003c018805b122901760068001003a003c02d891e8063003400980010062016e3118053820e043c1ef84950846014c05c4031801e212c072810f13260c5c25a80728053004c000801d1b95008e0b8842c8027004c011813b004600c4000800d001e061c174802908f20e445734029801a003c0c382e9079211e41c4842c804700c4011800101c6054c2a38b890e5e1c1c32e81dd0022156470140238046016c491802916fa216a02dc0230062226443f800d112e003c4448623107e1ffc442888102e60bec1c285371b4e1974335872500221f5c3f2849501a60da40e08777070608d419b405981fa11d405540319eee004e6f18001017600c441f813b002500c60f584950021008e0078001030e0ba40b481070172096c018806d035a0fea009c00d001e00040c38087018a0ba4369847108e5003e009813b0026000400680af001e021c02c4013801e09b4009800f02aa0002009c0131eb632cc7a7883e8027004c007870300b6078a009c05b108220fc0448842801f01ac006800f00ba004a010c12b0045004e009896100262264010806910b603944c988b50422121a035c00d00d6024c00080210a1a12f425780af17ae090413c406b8042143400084bd095e01aa009cd23001a003e000800f01260084086801500250176000802100b901ae5da801502990176006814901ea0fd4013c2c10119004e01084af00d2032c08680eb141602b403f85b106321072007c0210a0e095c195848507ee003c06186ed067a13ec258801300010086010806b004e01744a28f4f1131009e010802700d706140004027804e008202ec02100d60174042406b8042009c02ec50b00d607240254027804e37ac02e8000804301c4010894500de0204041817d104d01c603780750102020c72f854700e2045400080f505d208fc07480fb02422e9c002406f804201bc42d894511322d4404f406f804201bc41f885101e630da037c54717fa039c5aa888e80871974053402180de216c04a8909106a13940218020812b22640a9885b121220d42728021804222d2037c06f012a010e18280810106010a04ac07100eb26ec42140719716227445d8807023101be03785470102026c0798bfd00020ba408e80e910920c341598bf91cbd01be2728de3110a1ffc41f802110fd01a6052810c806b08bc75788ce80532ff43fb812680271bac060400d801a004c01a80688027003401a8029002603bc441800d0c26004c62081e28027003401a8013001a01a618286130486) (ReplayFast.packedGroup 4 0x143c02f812d02ee1b9457640118006021c08b817f10d202c407c4005804200040158005000600340048293000e00cc01f8141002a13040bd892b080615641258baf0e7a040c0a7805f005e228a002c02b000200140018009030e0504434805f025a0b5c54b873d13a10016001800911ce00ac0008187007e05042728deb10d2001402f812d152e0bac1cf8ddb146e0044287402b800600841ac802d0526001c0008035002b002404b802b152e00543784035819e00c60068295000e0b341e883cf088623ac45086231b222e4c00781810d3900be3dc83cd059900b6001835911ce000c02080208057002400684af0a1a09bc2d68257012500860008021004f00240c38101020e050412383d68043000c0008021004b0074149845d1105008600080a5030e0404083801f0042008e088810e80430024006816900be00dc142825c803f000c1498104803700340048001028a052c041818702fe05bc02480b2802f000c01e8008801f003c20f8ef5040a007a007c12f0013000c00780770012005c063805500f20b142084017802e020c2a68bb30e5e061c1ef8042802f000c00780770526018c5cf80c680231bcc09c400f8006003447288451016234c004800f00220adc073854d002e0dcc027862316aa0dfc4a6832b04ae008c2718fa709ba)) (q (ReplayFast.packedGroup 3 0x242445a807b128a0bcc3118403062a07f40ff8205171a1db43be87d7001e004c1ef85170236029a005c01105260014005801d000100860048509065633ca00ec023020d004600188e700062e7c441400580020014008808701fe2f6c01d8187014d004600280d900020044149802b003a005c003801f8012003401f80150982071c26f83cf00520b34526401d8056009c000401180060024008801f11ce116c0028001030e0504434854d17b600ec6c3812d174e029c11f8a970d8e1cf40ec40118006220c44f8ec5000b000c0008005003a0a4c44180c5135a227c0018009010e00740c3803f02820044272886900b2) (q (ReplayFast.packedGroup 2 0x58c1eb8a6105ae2a5c00c85750019003e0018001000a04c4083800707ad00260e58008801b0c0c004400b80960022003c00902960032002c1450011000e0018005004a0002002c00100220a4c002800b002e001c079801e800b000c0088293000a002c1ac800d000e02fc0008187002a013c01882950042) (ReplayFast.packedGroup 0 0x40078003000a020c0c38171000e006c0bf80d901b603dc05980090016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2480439 : (runProg 6 (evenMask 217) (s2480439,get4 s2480439 0) p2480439).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2213 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3896 := (m.pairC 2 1 11 0 (by decide))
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
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3916 := (m.pairC 2 1 35 0 (by decide))
  have Z3917 := (m.pairC 2 0 38 0 (by decide))
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3919 := (m.pairC 2 1 38 0 (by decide))
  have Z3920 := (m.pairC 2 1 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3924 := (m.pairC 2 1 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3926 := (m.pairC 2 1 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3928 := (m.pairC 2 1 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3930 := (m.pairC 2 1 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3932 := (m.pairC 2 1 55 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3936 := (m.pairC 2 1 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3938 := (m.pairC 2 1 62 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4000 := (m.pairC 21 0 26 0 (by decide))
  have Z4001 := (m.pairC 21 0 28 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4004 := (m.pairC 21 0 32 1 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4017 := (m.pairC 25 0 26 0 (by decide))
  have Z4018 := (m.pairC 25 0 28 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4021 := (m.pairC 25 0 32 1 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 35 0 (by decide))
  have Z4039 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 38 1 (by decide))
  have Z4042 := (m.pairC 26 0 42 0 (by decide))
  have Z4043 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 49 0 (by decide))
  have Z4045 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 61 0 (by decide))
  have Z4049 := (m.pairC 26 0 62 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 35 0 (by decide))
  have Z4054 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 38 1 (by decide))
  have Z4057 := (m.pairC 28 0 42 0 (by decide))
  have Z4058 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 49 0 (by decide))
  have Z4060 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 61 0 (by decide))
  have Z4064 := (m.pairC 28 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4080 := (m.pairC 32 1 35 0 (by decide))
  have Z4081 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 1 38 0 (by decide))
  have Z4084 := (m.pairC 32 1 38 1 (by decide))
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
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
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
  intro h14 h28 h30 h42 h44 h56 h58 h59 h60 h64 h84 h92 h93 h106 h122 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u78 := (R u14 Z652 14)
  have u20 := (R u84 Z970 84)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u60 Z3052 60)
  have u188 := (R (R u60 (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) 60) u64 64)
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
  have u145 := (R Z3477 u205 205)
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
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2480439 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3904,(R u1 Z6 1),(R u1 Z6 1)⟩,Z871,Z1765,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u7 Z304 7),(R Z4018 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1083,Z1957,Z2794⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4093,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,(R u57 Z1253 57),Z2220,(R u121 Z3040 121)⟩,⟨(R u7 Z713 7),Z1563,Z2427,Z3353⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3923,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z904 84),(R (R Z1843 u44 44) u164 164),Z2650⟩,⟨⟨(R u7 Z335 7),Z4036,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u7 Z1132 7),(R Z2036 u56 56),Z2834⟩,⟨⟨Z531,Z4113,Z531,Z531⟩,Z1322,(R Z2299 u173 173),(R u121 Z3142 121)⟩,⟨(R u71 Z749 71),(R Z1600 u93 93),Z2468,Z3493⟩⟩,⟨⟨⟨Z88,Z3943,Z88,Z88⟩,(R u84 Z950 84),(R u37 Z1880 37),(R u37 Z2706 37)⟩,⟨⟨(R u1 Z389 1),(R Z4054 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u71 Z1174 71),(R u57 (R u42 Z2067 42) 57),Z2892⟩,⟨⟨Z577,Z4142,Z577,Z577⟩,Z1378,(R u42 Z2340 42),Z3211⟩,⟨Z776,Z1646,(R u57 Z2503 57),Z3647⟩⟩,⟨⟨⟨Z182,Z4000,Z182,Z182⟩,(R (R u84 Z1021 84) u92 92),(R u37 Z1907 37),Z2760⟩,⟨⟨(R u42 Z450 42),Z4073,(R u42 Z450 42),(R u42 Z450 42)⟩,Z1222,(R (R (R u42 Z2142 42) u58 58) u170 170),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u185 185)⟩,⟨⟨(R u14 Z609 14),(R Z4163 u56 56),(R u14 Z609 14),(R u14 Z609 14)⟩,Z1537,Z2388,(R Z3260 u128 128)⟩,⟨(R u1 Z817 1),(R u42 Z1723 42),(R (R Z2563 u58 58) u178 178),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z3908 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,Z883,Z1791,Z2630⟩,⟨⟨(R u7 Z316 7),Z4022,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1104,(R u37 (R u7 Z1973 7) 37),Z2799⟩,⟨⟨Z503,Z4099,Z503,Z503⟩,(R u121 Z1271 121),Z2256,(R u57 Z3106 57)⟩,⟨(R u7 Z720 7),Z1568,Z2435,Z3384⟩⟩,⟨⟨⟨(R Z61 u130 130),Z3927,(R Z61 u130 130),(R Z61 u130 130)⟩,Z908,Z1852,Z2676⟩,⟨⟨(R u7 Z341 7),Z4040,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u7 Z1145 7),Z2051,Z2841⟩,⟨⟨Z540,Z4120,Z540,Z540⟩,(R (R Z1338 u92 92) u122 122),(R u101 Z2311 101),(R (R (R (R Z3180 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z759 14),(R Z1605 u93 93),Z2476,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3947,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z969,(R u101 Z1889 101),(R u37 Z2716 37)⟩,⟨⟨(R u1 Z398 1),(R Z4059 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1184,(R u57 Z2080 57),(R Z2906 u128 128)⟩,⟨⟨Z585,Z4147,Z585,Z585⟩,Z1385,(R u42 Z2346 42),(R (R (R Z3232 u59 59) u64 64) u191 191)⟩,⟨Z790,(R (R Z1657 u92 92) u128 128),(R u121 Z2523 121),Z3665⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4004,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1027,(R u37 Z1911 37),Z2772⟩,⟨⟨Z454,Z4078,Z454,Z454⟩,(R u84 Z1226 84),(R (R (R Z2193 u44 44) u59 59) u171 171),(R u121 Z2938 121)⟩,⟨(R (R (R Z649 u69 69) u78 78) u93 93),(R (R Z1547 u78 78) u93 93),Z2401,Z3317⟩,⟨(R Z833 u145 145),Z1728,Z2580,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3913,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u84 Z891 84),Z1817,Z2641⟩,⟨⟨(R u71 Z321 71),Z4027,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1120,(R u101 (R u71 Z1999 71) 101),Z2806⟩,⟨⟨Z515,Z4103,Z515,Z515⟩,Z1288,(R (R Z2272 u106 106) u124 124),(R u57 Z3116 57)⟩,⟨(R u71 Z733 71),Z1579,(R (R Z2457 u44 44) u176 176),Z3390⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3931 u56 56),(R u65 Z65 65),(R u65 Z65 65)⟩,Z928,Z1865,(R u84 Z2683 84)⟩,⟨⟨(R u71 Z365 71),Z4045,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u71 Z1158 71),Z2055,Z2853⟩,⟨⟨(R (R Z567 u28 28) u140 140),(R Z4124 u56 56),(R (R Z567 u28 28) u140 140),(R (R Z567 u28 28) u140 140)⟩,Z1353,Z2325,Z3193⟩,⟨Z768,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z2485 u128 128),Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3952,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1002 84),(R u101 Z1895 101),(R u101 Z2734 101)⟩,⟨⟨(R u65 Z421 65),(R Z4064 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1210,(R Z2112 u106 106),(R Z2910 u128 128)⟩,⟨⟨Z594,Z4152,Z594,Z594⟩,(R Z1391 u92 92),Z2358,(R (R Z3237 u59 59) u191 191)⟩,⟨Z802,(R u37 (R u1 Z1672 1) 37),Z2537,Z3689⟩⟩,⟨⟨⟨(R u14 Z264 14),Z4009,(R u14 Z264 14),(R u14 Z264 14)⟩,(R (R Z1070 u69 69) u93 93),(R u101 Z1933 101),Z2781⟩,⟨⟨(R u42 (R u14 Z458 14) 42),Z4083,(R u42 (R u14 Z458 14) 42),(R u42 (R u14 Z458 14) 42)⟩,Z1235,Z2207,(R u121 Z2942 121)⟩,⟨(R u14 Z665 14),Z1554,Z2409,Z3322⟩,⟨(R u65 Z847 65),Z1750,(R Z2591 u122 122),Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3917,(R u65 Z33 65),(R u65 Z33 65)⟩,Z899,Z1828,Z2645⟩,⟨⟨(R u71 Z331 71),Z4032,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1125,Z2026,Z2824⟩,⟨⟨Z523,Z4108,Z523,Z523⟩,(R (R (R Z1312 u28 28) u58 58) u154 154),(R u37 Z2278 37),(R u57 Z3124 57)⟩,⟨(R u71 Z742 71),Z1588,Z2462,Z3445⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3937,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z940 u20 20),Z1869,(R u84 Z2692 84)⟩,⟨⟨(R u71 Z369 71),(R Z4050 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,(R u71 Z1167 71),Z2059,Z2886⟩,⟨⟨(R (R (R Z572 u28 28) u44 44) u140 140),Z4130,(R (R (R Z572 u28 28) u44 44) u140 140),(R (R (R Z572 u28 28) u44 44) u140 140)⟩,(R (R (R Z1364 u28 28) u59 59) u155 155),(R u14 Z2333 14),(R (R Z3206 u122 122) u128 128)⟩,⟨(R u14 Z772 14),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u57 Z2490 57),Z3613⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z3956 u56 56),(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R u84 Z1017 84) u92 92),(R u101 Z1901 101),(R u101 Z2746 101)⟩,⟨⟨Z440,Z4068,Z440,Z440⟩,Z1217,(R u42 Z2135 42),(R u57 Z2925 57)⟩,⟨⟨(R Z598 u92 92),Z4157,(R Z598 u92 92),(R Z598 u92 92)⟩,(R (R Z1469 u30 30) u157 157),Z2382,Z3255⟩,⟨(R Z806 u78 78),(R u101 (R u65 Z1698 65) 101),Z2548,Z3753⟩⟩,⟨⟨⟨Z289,(R Z4013 u56 56),Z289,Z289⟩,(R (R Z1075 u69 69) u93 93),(R u101 Z1938 101),Z2790⟩,⟨⟨Z480,Z4089,Z480,Z480⟩,(R u57 Z1245 57),Z2216,(R u121 Z3036 121)⟩,⟨(R (R (R u14 Z678 14) u30 30) u142 142),Z1558,Z2415,Z3327⟩,⟨(R u65 Z854 65),(R Z1759 u106 106),Z2598,Z3896⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3905,(R u1 Z10 1),(R u1 Z10 1)⟩,Z873,Z1773,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u7 Z306 7),Z4019,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1088,Z1958,Z2795⟩,⟨⟨Z493,Z4094,Z493,Z493⟩,(R u57 Z1254 57),Z2221,(R u121 Z3041 121)⟩,⟨(R u7 Z714 7),Z1564,Z2430,Z3359⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3924,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u84 Z905 84),(R (R Z1844 u44 44) u164 164),(R u60 Z2655 60)⟩,⟨⟨(R u7 Z337 7),Z4037,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u7 Z1135 7),Z2048,Z2836⟩,⟨⟨Z532,Z4116,Z532,Z532⟩,Z1331,(R u101 Z2304 101),(R u121 Z3143 121)⟩,⟨(R u71 Z751 71),(R Z1601 u93 93),Z2470,Z3495⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3944 u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u84 Z952 84),(R u37 Z1883 37),(R u37 Z2710 37)⟩,⟨⟨(R u1 Z392 1),(R Z4055 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u71 Z1175 71),(R u57 (R u42 Z2070 42) 57),Z2895⟩,⟨⟨Z579,(R Z4143 u56 56),Z579,Z579⟩,Z1379,(R u42 Z2341 42),Z3225⟩,⟨Z777,(R (R Z1654 u92 92) u128 128),Z2511,Z3651⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4001 u93 93),(R u84 Z183 84),(R u84 Z183 84)⟩,(R (R u84 Z1022 84) u92 92),(R u37 Z1908 37),Z2762⟩,⟨⟨(R u14 Z451 14),Z4074,(R u14 Z451 14),(R u14 Z451 14)⟩,Z1223,(R (R (R (R u42 Z2143 42) u44 44) u58 58) u170 170),(R u121 Z2935 121)⟩,⟨⟨(R Z625 u5 5),(R Z4164 u56 56),(R Z625 u5 5),(R Z625 u5 5)⟩,Z1539,Z2389,(R Z3261 u128 128)⟩,⟨(R u1 Z823 1),Z1724,(R (R Z2565 u58 58) u178 178),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3909,(R u65 Z21 65),(R u65 Z21 65)⟩,Z884,Z1799,Z2633⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4023,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,Z1113,(R u37 (R u7 Z1974 7) 37),Z2802⟩,⟨⟨Z509,Z4100,Z509,Z509⟩,(R u121 Z1276 121),Z2258,(R u57 Z3110 57)⟩,⟨(R u7 Z722 7),Z1569,Z2439,Z3385⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3928,(R u65 Z62 65),(R u65 Z62 65)⟩,Z910,Z1855,(R u84 Z2677 84)⟩,⟨⟨(R u7 Z342 7),Z4042,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u7 Z1146 7),Z2052,Z2843⟩,⟨⟨Z541,Z4121,Z541,Z541⟩,(R Z1339 u122 122),(R u101 Z2313 101),(R (R (R (R Z3181 u30 30) u58 58) u64 64) u190 190)⟩,⟨(R u14 Z761 14),Z1606,Z2479,Z3506⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3948,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u84 Z997 84),(R u101 Z1890 101),(R Z2722 u181 181)⟩,⟨⟨(R u1 Z405 1),(R Z4060 u93 93),(R u1 Z405 1),(R u1 Z405 1)⟩,Z1196,(R u121 Z2102 121),(R Z2907 u128 128)⟩,⟨⟨Z587,Z4148,Z587,Z587⟩,(R Z1388 u92 92),(R u42 (R u14 Z2347 14) 42),(R (R (R Z3233 u59 59) u64 64) u191 191)⟩,⟨Z791,(R (R Z1658 u92 92) u128 128),(R u121 Z2525 121),Z3666⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4005,(R u84 Z187 84),(R u84 Z187 84)⟩,Z1028,(R u37 Z1913 37),Z2773⟩,⟨⟨(R u42 Z455 42),Z4079,(R u42 Z455 42),(R u42 Z455 42)⟩,(R u84 Z1227 84),(R (R (R Z2194 u44 44) u59 59) u171 171),(R u121 Z2939 121)⟩,⟨(R u14 Z653 14),(R (R Z1550 u78 78) u93 93),Z2404,Z3318⟩,⟨(R u65 Z840 65),(R u42 Z1729 42),Z2586,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3914,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u84 Z892 84),Z1818,Z2642⟩,⟨⟨(R u71 Z327 71),Z4028,(R u71 Z327 71),(R u71 Z327 71)⟩,Z1122,(R u101 (R u71 Z2000 71) 101),Z2817⟩,⟨⟨Z519,Z4104,Z519,Z519⟩,Z1296,(R (R Z2273 u106 106) u124 124),(R u57 Z3117 57)⟩,⟨(R u71 Z736 71),Z1584,(R (R (R Z2458 u44 44) u64 64) u176 176),Z3424⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3932 u56 56),(R u65 Z66 65),(R u65 Z66 65)⟩,Z932,Z1866,Z2685⟩,⟨⟨(R u71 Z366 71),(R Z4046 u56 56),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u71 Z1161 71),Z2056,Z2855⟩,⟨⟨(R (R (R Z569 u28 28) u44 44) u140 140),(R Z4125 u56 56),(R (R (R Z569 u28 28) u44 44) u140 140),(R (R (R Z569 u28 28) u44 44) u140 140)⟩,Z1355,Z2329,Z3194⟩,⟨(R u14 Z769 14),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z2486 u128 128),Z3547⟩⟩,⟨⟨⟨Z141,Z3953,Z141,Z141⟩,(R u84 Z1003 84),(R u101 Z1896 101),(R u101 Z2736 101)⟩,⟨⟨(R u65 Z422 65),Z4065,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1212,(R u42 Z2122 42),(R Z2911 u128 128)⟩,⟨⟨(R Z595 u92 92),Z4153,(R Z595 u92 92),(R Z595 u92 92)⟩,(R Z1392 u92 92),Z2369,Z3252⟩,⟨Z803,(R u37 (R u1 Z1677 1) 37),Z2541,Z3696⟩⟩,⟨⟨⟨(R Z270 u5 5),Z4010,(R Z270 u5 5),(R Z270 u5 5)⟩,(R Z1072 u69 69),(R u101 Z1934 101),Z2783⟩,⟨⟨(R u42 (R u14 Z459 14) 42),Z4084,(R u42 (R u14 Z459 14) 42),(R u42 (R u14 Z459 14) 42)⟩,(R u57 Z1239 57),Z2209,(R u121 Z2943 121)⟩,⟨(R (R (R u14 Z673 14) u30 30) u142 142),Z1555,Z2411,Z3323⟩,⟨(R u65 Z849 65),Z1751,(R Z2592 u122 122),Z3866⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3918,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u84 Z901 84),Z1831,Z2646⟩,⟨⟨(R u71 Z332 71),Z4033,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1126,Z2029,(R Z2829 u56 56)⟩,⟨⟨Z525,Z4109,Z525,Z525⟩,(R (R (R Z1313 u30 30) u58 58) u154 154),(R u37 Z2281 37),(R u121 Z3132 121)⟩,⟨(R u71 Z745 71),Z1589,Z2463,Z3446⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3938,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u84 Z945 84),Z1870,(R Z2694 u124 124)⟩,⟨⟨(R u71 Z370 71),(R Z4051 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u71 Z1169 71),Z2060,Z2888⟩,⟨⟨Z573,Z4131,Z573,Z573⟩,(R (R (R Z1365 u28 28) u59 59) u155 155),(R u42 Z2335 42),(R (R Z3207 u122 122) u128 128)⟩,⟨(R u14 Z773 14),Z1634,(R u57 Z2493 57),Z3632⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3958,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R u84 Z1018 84) u92 92),(R u101 (R Z1904 u69 69) 101),Z2748⟩,⟨⟨(R u42 Z444 42),Z4069,(R u42 Z444 42),(R u42 Z444 42)⟩,(R u84 Z1219 84),(R (R (R (R u42 Z2138 42) u44 44) u58 58) u170 170),(R u57 Z2926 57)⟩,⟨⟨Z599,(R Z4158 u56 56),Z599,Z599⟩,(R (R Z1470 u30 30) u157 157),Z2383,Z3257⟩,⟨(R Z808 u78 78),(R u101 (R u65 Z1703 65) 101),Z2551,Z3754⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u78 78),Z4015,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,Z1076,(R u101 Z1939 101),Z2791⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4090,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,(R u57 Z1248 57),Z2217,(R u121 Z3037 121)⟩,⟨Z705,Z1559,Z2418,Z3328⟩,⟨Z859,(R Z1760 u106 106),Z2606,Z3901⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3906,(R u1 Z15 1),(R u1 Z15 1)⟩,Z881,Z1787,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u7 Z314 7),Z4020,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1089,(R u37 (R u7 Z1962 7) 37),Z2796⟩,⟨⟨Z496,(R Z4095 u56 56),Z496,Z496⟩,(R u121 Z1265 121),Z2222,(R Z3050 u124 124)⟩,⟨(R u7 Z716 7),Z1565,Z2432,Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3925,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z906 84),Z1845,(R u60 Z2661 60)⟩,⟨⟨(R u7 Z339 7),Z4038,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u7 Z1137 7),Z2049,Z2837⟩,⟨⟨Z535,Z4117,Z535,Z535⟩,(R (R Z1336 u92 92) u122 122),(R u101 Z2307 101),Z3158⟩,⟨Z754,(R Z1602 u93 93),Z2472,Z3500⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3945,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z958,(R u37 Z1885 37),(R u37 Z2712 37)⟩,⟨⟨(R u1 Z395 1),(R Z4057 u93 93),(R u1 Z395 1),(R u1 Z395 1)⟩,Z1177,(R u57 (R u42 Z2074 42) 57),Z2897⟩,⟨⟨Z581,Z4145,Z581,Z581⟩,Z1381,(R u42 (R u14 Z2342 14) 42),Z3226⟩,⟨Z778,(R (R Z1655 u92 92) u128 128),(R u121 Z2516 121),Z3661⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4002,(R u84 Z184 84),(R u84 Z184 84)⟩,Z1023,(R u37 Z1909 37),Z2770⟩,⟨⟨(R u14 Z452 14),(R Z4075 u56 56),(R u14 Z452 14),(R u14 Z452 14)⟩,Z1224,Z2170,(R u121 Z2936 121)⟩,⟨⟨Z638,Z4167,Z638,Z638⟩,Z1541,Z2392,(R Z3262 u128 128)⟩,⟨(R u1 Z825 1),(R u42 Z1726 42),(R (R Z2567 u58 58) u178 178),Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3910,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z885 u20 20),Z1813,Z2639⟩,⟨⟨(R u71 Z319 71),Z4024,(R u71 Z319 71),(R u71 Z319 71)⟩,Z1117,(R u101 (R u71 Z1988 71) 101),Z2803⟩,⟨⟨Z512,Z4101,Z512,Z512⟩,(R u121 Z1277 121),Z2267,(R u57 Z3111 57)⟩,⟨(R u7 Z723 7),Z1571,Z2450,Z3386⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3929,(R u65 Z63 65),(R u65 Z63 65)⟩,Z915,Z1857,Z2679⟩,⟨⟨(R u7 Z344 7),Z4043,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u7 Z1148 7),Z2053,Z2847⟩,⟨⟨Z545,Z4122,Z545,Z545⟩,(R (R Z1340 u92 92) u122 122),(R u101 Z2316 101),(R (R (R Z3183 u30 30) u58 58) u190 190)⟩,⟨Z764,Z1614,(R Z2482 u128 128),Z3519⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3949,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z999 84),(R u101 Z1891 101),(R u101 Z2729 101)⟩,⟨⟨(R Z410 u137 137),(R (R Z4061 u56 56) u93 93),(R Z410 u137 137),(R Z410 u137 137)⟩,(R (R Z1205 u20 20) u56 56),(R u121 Z2106 121),Z2908⟩,⟨⟨Z590,(R Z4149 u56 56),Z590,Z590⟩,(R Z1389 u92 92),(R u42 (R u14 Z2348 14) 42),(R (R (R Z3234 u59 59) u64 64) u191 191)⟩,⟨Z794,Z1659,(R u121 Z2529 121),Z3668⟩⟩,⟨⟨⟨Z189,Z4006,Z189,Z189⟩,Z1032,(R Z1931 u166 166),(R Z2776 u56 56)⟩,⟨⟨(R u42 Z456 42),Z4080,(R u42 Z456 42),(R u42 Z456 42)⟩,Z1228,(R (R (R Z2195 u44 44) u59 59) u171 171),(R u121 Z2940 121)⟩,⟨(R u14 Z656 14),(R (R Z1551 u78 78) u93 93),Z2406,Z3319⟩,⟨(R u65 Z843 65),(R u42 Z1732 42),(R Z2588 u122 122),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3915,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u84 Z894 84),Z1819,Z2643⟩,⟨⟨(R u71 Z328 71),Z4029,(R u71 Z328 71),(R u71 Z328 71)⟩,Z1123,Z2011,Z2819⟩,⟨⟨Z520,Z4106,Z520,Z520⟩,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z2275 u106 106) u124 124),(R u57 Z3118 57)⟩,⟨(R u71 Z739 71),Z1585,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3425⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3935,(R u65 Z67 65),(R u65 Z67 65)⟩,Z935,Z1867,(R u84 Z2686 84)⟩,⟨⟨(R u71 Z367 71),Z4048,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u71 Z1163 71),Z2057,Z2856⟩,⟨⟨(R (R (R Z570 u28 28) u44 44) u140 140),Z4128,(R (R (R Z570 u28 28) u44 44) u140 140),(R (R (R Z570 u28 28) u44 44) u140 140)⟩,Z1358,(R u42 Z2330 42),Z3204⟩,⟨(R u14 Z770 14),(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z2487 u128 128),Z3551⟩⟩,⟨⟨⟨Z156,Z3954,Z156,Z156⟩,(R u84 Z1006 84),(R u101 Z1898 101),(R u101 Z2740 101)⟩,⟨⟨(R u65 Z424 65),Z4066,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u84 Z1213 84),(R u42 Z2124 42),(R u57 Z2923 57)⟩,⟨⟨(R Z596 u92 92),(R Z4154 u56 56),(R Z596 u92 92),(R Z596 u92 92)⟩,Z1393,(R (R Z2377 u78 78) u106 106),Z3253⟩,⟨Z804,(R u37 (R u1 Z1678 1) 37),Z2542,Z3750⟩⟩,⟨⟨⟨Z285,Z4011,Z285,Z285⟩,(R (R Z1073 u69 69) u93 93),(R u101 Z1936 101),Z2784⟩,⟨⟨(R u42 Z460 42),Z4087,(R u42 Z460 42),(R u42 Z460 42)⟩,(R u57 Z1242 57),Z2213,(R u121 Z2944 121)⟩,⟨(R (R (R u14 Z675 14) u30 30) u142 142),Z1556,Z2412,Z3324⟩,⟨(R u65 Z851 65),Z1754,(R Z2593 u122 122),Z3868⟩⟩⟩,⟨⟨⟨⟨Z35,Z3919,Z35,Z35⟩,(R u84 Z902 84),(R (R Z1839 u44 44) u164 164),Z2647⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4034 u93 93),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1128,(R Z2034 u56 56),(R Z2830 u56 56)⟩,⟨⟨Z526,(R Z4110 u56 56),Z526,Z526⟩,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R u37 Z2284 37),(R u121 Z3136 121)⟩,⟨(R u71 Z746 71),Z1597,Z2465,Z3469⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3941,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u84 Z947 84),(R u37 Z1873 37),Z2700⟩,⟨⟨Z386,(R Z4052 u93 93),Z386,Z386⟩,(R u71 Z1171 71),Z2061,Z2889⟩,⟨⟨Z574,Z4140,Z574,Z574⟩,(R (R (R Z1366 u28 28) u59 59) u155 155),(R u42 (R u14 Z2336 14) 42),(R Z3209 u122 122)⟩,⟨(R u14 Z774 14),Z1635,(R u57 Z2497 57),Z3644⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3959,(R u84 Z179 84),(R u84 Z179 84)⟩,(R u84 Z1019 84),Z1905,Z2753⟩,⟨⟨(R u14 Z446 14),Z4071,(R u14 Z446 14),(R u14 Z446 14)⟩,(R u84 Z1220 84),(R (R (R (R u42 Z2140 42) u44 44) u58 58) u170 170),(R u57 Z2927 57)⟩,⟨⟨(R u14 Z602 14),Z4160,(R u14 Z602 14),(R u14 Z602 14)⟩,(R (R Z1471 u30 30) u157 157),Z2385,(R Z3258 u128 128)⟩,⟨Z811,(R u101 (R u65 Z1704 65) 101),Z2560,Z3756⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u78 78),Z4016,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,Z1077,(R u101 Z1940 101),Z2792⟩,⟨⟨(R (R Z489 u78 78) u106 106),Z4091,(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,(R u57 Z1250 57),Z2218,(R u121 Z3038 121)⟩,⟨(R u7 Z707 7),Z1560,Z2420,Z3351⟩,⟨Z864,(R Z1762 u106 106),Z2607,Z3902⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z3907 u93 93),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z882,Z1788,(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u7 Z315 7),Z4021,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1092,(R u37 (R u7 Z1971 7) 37),Z2797⟩,⟨⟨Z499,(R Z4096 u56 56),Z499,Z499⟩,(R u121 Z1270 121),Z2254,Z3105⟩,⟨(R u7 Z719 7),Z1566,Z2434,Z3382⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3926,(R u1 Z45 1),(R u1 Z45 1)⟩,Z907,Z1851,Z2674⟩,⟨⟨(R u7 Z340 7),Z4039,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u7 Z1139 7),Z2050,Z2839⟩,⟨⟨Z538,Z4118,Z538,Z538⟩,(R (R Z1337 u92 92) u122 122),(R u101 Z2310 101),(R (R (R Z3179 u58 58) u64 64) u190 190)⟩,⟨Z758,(R Z1603 u93 93),Z2474,Z3501⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3946,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z961,(R u37 (R Z1888 u5 5) 37),(R u37 Z2714 37)⟩,⟨⟨(R u1 Z396 1),(R Z4058 u93 93),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1182,(R u57 Z2076 57),Z2901⟩,⟨⟨Z583,Z4146,Z583,Z583⟩,Z1384,(R u14 Z2345 14),Z3231⟩,⟨Z783,(R Z1656 u128 128),(R u121 Z2519 121),Z3663⟩⟩,⟨⟨⟨Z185,Z4003,Z185,Z185⟩,Z1025,(R u37 Z1910 37),Z2771⟩,⟨⟨(R u42 (R u14 Z453 14) 42),Z4077,(R u42 (R u14 Z453 14) 42),(R u42 (R u14 Z453 14) 42)⟩,(R u84 Z1225 84),(R (R (R Z2191 u44 44) u59 59) u171 171),(R u121 Z2937 121)⟩,⟨(R (R (R Z646 u69 69) u78 78) u93 93),Z1544,Z2394,Z3263⟩,⟨(R u1 Z827 1),(R u42 Z1727 42),Z2577,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3912,(R u65 Z23 65),(R u65 Z23 65)⟩,(R Z887 u20 20),Z1814,Z2640⟩,⟨⟨(R u71 Z320 71),Z4026,(R u71 Z320 71),(R u71 Z320 71)⟩,Z1119,(R u101 (R u71 Z1997 71) 101),Z2804⟩,⟨⟨Z514,Z4102,Z514,Z514⟩,(R Z1282 u93 93),(R (R Z2270 u106 106) u124 124),(R u57 Z3112 57)⟩,⟨(R u7 Z725 7),Z1572,(R (R (R Z2456 u44 44) u64 64) u176 176),Z3388⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3930,(R u65 Z64 65),(R u65 Z64 65)⟩,Z917,Z1861,(R u84 Z2680 84)⟩,⟨⟨(R u71 Z362 71),Z4044,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u7 Z1149 7),Z2054,Z2850⟩,⟨⟨Z546,Z4123,Z546,Z546⟩,Z1341,(R u101 Z2317 101),(R (R (R (R Z3184 u30 30) u58 58) u64 64) u190 190)⟩,⟨Z765,(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z2484 u128 128),Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3950,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u84 Z1000 84),(R u101 Z1892 101),(R u101 Z2732 101)⟩,⟨⟨(R u65 Z415 65),(R Z4063 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u84 Z1209 84),(R u121 Z2109 121),(R Z2909 u128 128)⟩,⟨⟨(R Z593 u92 92),Z4151,(R Z593 u92 92),(R Z593 u92 92)⟩,(R Z1390 u92 92),(R u14 Z2349 14),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z801,(R u37 (R u1 Z1666 1) 37),(R u121 Z2532 121),Z3670⟩⟩,⟨⟨⟨(R u14 Z261 14),Z4007,(R u14 Z261 14),(R u14 Z261 14)⟩,(R Z1046 u5 5),(R u101 Z1932 101),Z2780⟩,⟨⟨(R u14 Z457 14),Z4081,(R u14 Z457 14),(R u14 Z457 14)⟩,Z1232,Z2203,(R u121 Z2941 121)⟩,⟨(R u14 Z663 14),Z1553,Z2408,Z3321⟩,⟨(R u65 Z845 65),Z1735,(R Z2589 u122 122),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3916,(R u65 Z32 65),(R u65 Z32 65)⟩,Z895,Z1822,Z2644⟩,⟨⟨(R u71 Z330 71),(R Z4030 u56 56),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1124,Z2022,Z2821⟩,⟨⟨Z522,Z4107,Z522,Z522⟩,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z2276,(R u57 Z3123 57)⟩,⟨(R u71 Z740 71),Z1586,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3427⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3936,(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z938 u20 20),Z1868,(R u84 Z2689 84)⟩,⟨⟨(R u71 Z368 71),Z4049,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u71 Z1165 71),Z2058,Z2858⟩,⟨⟨(R (R (R Z571 u28 28) u44 44) u140 140),Z4129,(R (R (R Z571 u28 28) u44 44) u140 140),(R (R (R Z571 u28 28) u44 44) u140 140)⟩,(R (R (R Z1363 u28 28) u59 59) u155 155),Z2332,(R (R Z3205 u122 122) u128 128)⟩,⟨(R u14 Z771 14),(R (R (R Z1631 u28 28) u64 64) u160 160),Z2488,Z3610⟩⟩,⟨⟨⟨Z159,Z3955,Z159,Z159⟩,(R u84 Z1008 84),(R u101 Z1899 101),(R u101 Z2742 101)⟩,⟨⟨Z436,Z4067,Z436,Z436⟩,(R u84 Z1215 84),(R u42 Z2126 42),(R u57 Z2924 57)⟩,⟨⟨(R Z597 u92 92),Z4156,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R Z1468 u30 30) u157 157),(R (R Z2380 u78 78) u106 106),Z3254⟩,⟨(R Z805 u78 78),(R u101 (R u65 Z1692 65) 101),Z2547,Z3752⟩⟩,⟨⟨⟨Z286,Z4012,Z286,Z286⟩,(R (R Z1074 u69 69) u93 93),(R u101 Z1937 101),Z2788⟩,⟨⟨Z469,Z4088,Z469,Z469⟩,(R u57 Z1244 57),Z2214,(R (R u121 Z2945 121) u122 122)⟩,⟨(R (R (R u14 Z676 14) u30 30) u142 142),Z1557,Z2414,Z3325⟩,⟨(R u65 Z853 65),Z1757,Z2594,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3920,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z903 84),(R (R Z1842 u44 44) u164 164),(R u60 Z2649 60)⟩,⟨⟨Z334,Z4035,Z334,Z334⟩,Z1129,(R Z2035 u56 56),Z2833⟩,⟨⟨Z529,Z4112,Z529,Z529⟩,Z1319,(R u37 Z2294 37),(R u121 Z3137 121)⟩,⟨(R u71 Z748 71),Z1598,Z2466,Z3488⟩⟩,⟨⟨⟨Z87,Z3942,Z87,Z87⟩,(R u84 Z948 84),(R u37 Z1879 37),(R u37 Z2703 37)⟩,⟨⟨Z387,(R Z4053 u93 93),Z387,Z387⟩,(R u71 Z1172 71),Z2064,Z2891⟩,⟨⟨Z576,Z4141,Z576,Z576⟩,(R (R Z1367 u59 59) u155 155),(R u14 Z2339 14),(R (R Z3210 u122 122) u128 128)⟩,⟨Z775,Z1640,(R u57 Z2499 57),Z3645⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3999,(R u84 Z181 84),(R u84 Z181 84)⟩,(R (R u84 Z1020 84) u92 92),(R u37 Z1906 37),Z2758⟩,⟨⟨(R u42 (R u14 Z447 14) 42),Z4072,(R u42 (R u14 Z447 14) 42),(R u42 (R u14 Z447 14) 42)⟩,(R u84 Z1221 84),(R (R (R (R u42 Z2141 42) u44 44) u58 58) u170 170),(R u57 Z2928 57)⟩,⟨⟨(R u14 Z605 14),Z4161,(R u14 Z605 14),(R u14 Z605 14)⟩,(R (R Z1472 u30 30) u157 157),Z2386,(R Z3259 u128 128)⟩,⟨(R u1 Z814 1),Z1712,(R (R Z2562 u58 58) u178 178),Z3757⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u78 78),Z4017,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,Z1080,(R u101 Z1941 101),Z2793⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4092,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,(R u57 Z1251 57),Z2219,(R u121 Z3039 121)⟩,⟨(R u7 Z710 7),Z1562,Z2421,Z3352⟩,⟨Z869,(R Z1763 u106 106),Z2613,Z3903⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2480439 ok2480439)
